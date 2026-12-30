import Gln.GaussianModel.AllRanks.Growth.Defs
import Gln.GaussianModel.AllRanks.Growth.Pencil
import Gln.GaussianModel.AllRanks.Growth.LatticeShape
import Gln.GaussianModel.AllRanks.ShtukaField.ScaleShiftLattice
import Gln.GaussianModel.AllRanks.ShtukaField.Genericity
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence
import Gln.GaussianModel.AllRanks.Heights.Pencil.MonomialModel
import Gln.GaussianModel.AllRanks.Heights.ShortVectors.ShortPoint

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far Finset Real NumberField
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] (W : AllFields τ L) {n : ℕ} [HasField n] {I : Type} [Fintype I] {Y : FarRule L n Unit} {ρ a ν D : ℝ}

theorem exists_replace {J α : Type} [Nonempty α] (s : Finset J) {M : J → Ω.Sub Unit} {M' : J → α → Ω.Sub Unit} {P : J → α → Prop} {e : ℝ}
    (h : ∀ b ∈ s, ∀ Z, ∃ y, P b y ∧ exc Z (M b) ≤ exc Z (M' b y) + e) :
    ∃ y : J → α, (∀ b ∈ s, P b (y b)) ∧ rk (s.inf fun b => M' b (y b)) ≤ rk (s.inf M) + #s * e := by
  classical
  suffices ∀ Z, ∃ y : J → α, (∀ b ∈ s, P b (y b)) ∧ rk (Z ⊓ s.inf fun b => M' b (y b)) ≤ rk (Z ⊓ s.inf M) + #s * e by simpa using this ⊤
  induction s using Finset.induction with
  | empty => simp
  | insert b s m ih =>
    intro Z
    rw [forall_mem_insert] at h
    obtain ⟨y, p, le⟩ := ih h.2 (Z ⊓ M b)
    obtain ⟨z, q, le'⟩ := h.1 (Z ⊓ s.inf fun b => M' b (y b))
    have same (c) (k : c ∈ s) : Function.update y b z c = y c := Function.update_of_ne (ne_of_mem_of_not_mem k m) ..
    refine ⟨Function.update y b z, by simpa +contextual [same, q] using p, ?_⟩
    rw [inf_insert, inf_insert, Function.update_self, inf_congr rfl fun c k => by rw [same c k], card_insert_of_notMem m, ← inf_assoc, ← inf_assoc]
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_right_comm _ _ (M' b z)] at le'
    push_cast; linarith

namespace Counter

variable (𝒞 : Counter Y ρ)

def IsFar : Prop := ∀ b, 𝒞.least b = genericCount W ⟨𝒞.approx.toLayout, 𝒞.approx.coeffs b⟩

structure Good (a : ℝ) (x : FarPoint n) : Prop where
  linear : x.α ∈ linearAt x.g
  regular (ξ) : 𝒞.Regular (constants L).incl a ((x.model W).scale ξ)

instance {x} : CoeFun (𝒞.Good W a x) fun _ => ∀ ξ, 𝒞.Regular (constants L).incl a ((x.model W).scale ξ) := ⟨Good.regular⟩

def step (I : Type) [Fintype I] : ℝ := (𝒞.slack + 35) * 𝒞.δ * unit I ρ

variable {W 𝒞}

theorem Good.mono {b x} (h : 𝒞.Good W a x) (l : a ≤ b) : 𝒞.Good W b x := ⟨h.linear, fun ξ => (h ξ).mono l⟩

theorem _root_.Grand.Growth.Approx.count_scale {ε w} (A : Approx Y ε w) (x : FarPoint n) (ξ b) :
    solCount A.frame ((constants L).incl (A.coeffs b)) (A.kernels ((x.model W).scale ξ)) = x.count W ⟨A.toLayout, A.coeffs b⟩ :=
  x.sameCounts_scale W ξ ⟨A.toLayout, A.coeffs b⟩

theorem _root_.Grand.Growth.Approx.test_scale {ε w} (A : Approx Y ε w) (x : FarPoint n) (ξ η) :
    A.test (constants L).incl ((x.model W).scale ξ) = A.test (constants L).incl ((x.model W).scale η) := by simp only [Approx.test, Approx.count_scale]

theorem IsFar.eventually_low (h : 𝒞.IsFar W) : ∀ᶠ g in recedingFilter n, IsStable g → ∀ α ∈ linearAt g, ∀ ξ, 𝒞.Low (constants L).incl ((FarPoint.model W ⟨g, α⟩).scale ξ) :=
  (eventually_all.2 fun b => eventually_le_count W ⟨𝒞.approx.toLayout, 𝒞.approx.coeffs b⟩ 𝒞.δ_pos).mono fun _ l s α m _ b => by
    rw [Approx.count_scale, h b]; exact l b α ⟨s, m⟩

theorem IsFar.eventually_good (h : 𝒞.IsFar W) : ∀ᶠ x in generic W n, 𝒞.Good W 2 x := by
  filter_upwards [eventually_isLinear W, (tendsto_lattice W).eventually h.eventually_low, eventually_all.2 fun b =>
    (tendsto_count W ⟨𝒞.approx.toLayout, 𝒞.approx.coeffs b⟩).eventually_le_const (lt_add_of_pos_right _ 𝒞.δ_pos)] with x lin low le
  exact ⟨lin.2, fun ξ => ⟨low lin.1 x.α lin.2 ξ, by simp only [Approx.test, Approx.count_scale, Fintype.sum_bool, h _]; linarith [le true, le false]⟩⟩

end Counter

namespace Factors

variable (F : Factors I Y.sites) (𝒞 : Counter Y ρ) (ξ : I → ℝ)

def far (x : FarPoint n) : L.Sub Unit := F.kernel (constants L).incl fun i => (x.model W).scale (ξ i)

def Slides (g : GL (Fin n) 𝔸) (ν : ℝ) : Prop := ∀ ⦃α a⦄, 𝒞.Good W a ⟨g, α⟩ → a ≤ 𝒞.slack → ∀ (β : linearAt g) (Z) (C : Finset Qbar), ν ≤ #C →
  ∃ c ∈ C, 𝒞.Good W (a + 9) ⟨g, α + c • β.1⟩ ∧ exc Z (F.far W ξ ⟨g, α⟩) ≤ exc Z (F.far W ξ ⟨g, α + c • β.1⟩) + 𝒞.step I

end Factors

theorem exists_size_model (s : Finset (Pos × Cond n)) (x : FarPoint n) (ξ) : ∃ B ≥ 0, ∀ y ∈ s, HasSize ((x.model W).scale ξ y.1 y.2) B 0 :=
  ((eventually_ge_atTop 0).and (s.eventually_all.2 fun y _ => (eventually_ge_atTop _).mono fun _ =>
    HasSize.of_height_le₂ (by rw [FarPoint.model_scale]; exact RankTwoForms.Planes.Frame.bdl_monomialModel _))).exists

theorem lucas_model {s : Finset (Pos × Cond n)} {N K X g θ ξ V} (box : ∀ x ∈ s, Boxed N K x.1 x.2.1) (ne : N ≠ 0) (sh : Shaped X g) (α : Fin n → 𝓞 (Fld n)) {p : Nat.Primes}
    (big : N < p) (v : PosDiv V) (z : 0 ≤ θ) (le : V ≤ (θ * exp ξ * log (p : ℕ)) • W.splitting.div p) 
    (fermat : ∀ c : 𝓞 (Fld n), RankTwoForms.Planes.Fermat (W.Integral V) p (embeddingInAlgebraicClosure₂ n c)) (m : ℕ) : letI T := FarPoint.model W ⟨g, intDir α⟩
    ∀ x ∈ s, distAt V (T.scale ξ x.1 x.2) (T.scale (ξ + m * log (p : ℕ)) x.1 x.2) ≤ 2 * K ^ 2 * θ := by
  intro x mem
  have ⟨_, _, w0⟩ := And.intro sh.pos (And.intro (density_pos g) x.1.2)
  have K0 := (inv_pos.2 w0).trans_le (box x mem).width
  rw [FarPoint.model_scale, FarPoint.model_scale, exp_add, exp_nat_mul, exp_log (mod_cast p.2.pos), mul_comm (exp ξ) (_ ^ m), mul_assoc]
  refine ((levels W).lucas (p := p) (θ := θ / (x.1 * density g)) (by positivity) m v (by positivity) (le.trans_eq (by congr 1; field_simp)) fun t h => ?_).trans ?_
  · obtain ⟨y, -, rfl⟩ := (box x mem).exists_int sh h
    rw [show FarPoint.site ⟨g, intDir α⟩ (fun i => (N : ℚ)⁻¹ * y i) = ((N : ℚ)⁻¹ : ℚ) * embeddingInAlgebraicClosure₂ n (α ⬝ᵥ (y ·) : 𝓞 (Fld n)) by
      simp [FarPoint.site, dotProduct, mul_sum]; congr! 1; ring]
    have := RankTwoForms.Planes.fact_infty (W := W) v.nonneg le
    exact .mul (.of_den v.nonneg le (by simpa [ne] using Nat.not_dvd_of_pos_of_lt (by omega) big)) (fermat _)
  · calc _ ≤ 2 * (θ / (K⁻¹ * X ^ n)) * (K * X ^ n) := by gcongr; exacts [inv_le_of_inv_le₀ w0 (box _ mem).width, sh.le_density, (box _ mem).card_le sh]
      _ = _ := by field_simp

theorem isPencil_model {s : Finset (Pos × Cond n)} {N K X g h ξ} (box : ∀ x ∈ s, Boxed N K x.1 x.2.1) (K0 : 0 < K) (sh : Shaped X g) (h0 : 0 < h)
    (range : exp ξ ∈ Set.Icc 1 D) (α β : Fin n → Qbar) (C) :
    IsPencil (Pencil.line W) s h (h / (2 * K ^ 2)) (D * (K * X ^ n * K)) C fun c => (FarPoint.model W ⟨g, α + c • β⟩).scale ξ := by
  have ⟨_, _⟩ := And.intro sh.pos (density_pos g)
  have (w : Pos) (l : Cond n) : ∃ M, (w, l) ∈ s → (Pencil.line W).Member (levels W).sites (D * (K * X ^ n * K)) (2 * K ^ 2)
      (fun c => (FarPoint.model W ⟨g, α + c • β⟩).scale ξ w l) M := by
    have w0 := w.2
    have scale := (levels W).scale_width (l := ξ.exp * (w * density g)) (by positivity)
    obtain ⟨M, mem⟩ := Pencil.exists_member ((levels W).frame (ξ.exp * (w * density g))) (by rw [scale]; positivity) (l.2 / w) (vectors g l.1)
      (FarPoint.site ⟨g, α⟩) (FarPoint.site ⟨g, β⟩) fun t => l.1 (address g t) / (w * density g)
    have e (c : Qbar) : FarPoint.site ⟨g, α + c • β⟩ = fun t => FarPoint.site ⟨g, α⟩ t + c * FarPoint.site ⟨g, β⟩ t := by
      funext t; simp [FarPoint.site, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    simp only [FarPoint.model_scale, FarPoint.frame, e]
    rw [scale] at mem
    refine ⟨M, fun m => mem.mono ((levels W).sites_frame _).le ?_ ?_⟩
    · rw [mul_assoc, mul_sum]
      refine mul_le_mul range.2 ((sum_le_sum (g := fun _ => K) fun t _ => ?_).trans ?_) (by positivity) (by linarith [range.1, range.2])
      · rw [mul_max_of_nonneg _ _ (by positivity), mul_div_cancel₀ _ (by positivity)]; exact max_le (le_of_abs_le ((box _ m).abs_le _)) (by linarith)
      · grw [sum_const, nsmul_eq_mul, (box _ m).card_le sh]
    · calc _ ≤ 2 * (K * X ^ n) / (1 * (K⁻¹ * X ^ n)) := by
            gcongr; exacts [(box _ m).card_le sh, range.1, inv_le_of_inv_le₀ w0 (box _ m).width, sh.le_density]
        _ = _ := by field_simp
  choose M mem using this
  exact ⟨M, fun x m => .of_height_le₂ (mem x.1 x.2 m).bdl (mem x.1 x.2 m).ht_le, fun c _ => ⟨_, .refl h0.le _, fun x m =>
    ((mem x.1 x.2 m).near c (by positivity)).trans_eq (by field_simp)⟩⟩

theorem exists_slides (Y : FarRule L n Unit) : ∃ K ≥ (1 : ℝ), ∀ {ρ} (𝒞 : Counter Y ρ), 𝒞.IsFar W → ∀ᶠ X in atTop, ∀ g, Shaped X g →
    ∀ {I : Type} [Fintype I] [Nonempty I] (F : Factors I Y.sites) (ξ : I → ℝ) (D), (∀ i, exp (ξ i) ∈ Set.Icc 1 D) →
      F.Slides W 𝒞 ξ g (K * Fintype.card I * D / 𝒞.depth ^ 2 * X ^ n) := by
  obtain ⟨N, K, -, K1, box⟩ := exists_boxed Y.labels
  refine ⟨8 * K ^ 4, by linarith [one_le_pow₀ (n := 4) K1], fun 𝒞 far => ?_⟩
  filter_upwards [eventually_shaped far.eventually_low] with X low g s I _ _ F ξ D range α a good l ⟨β, mem⟩ Z C many
  have ⟨_, _⟩ := And.intro s.pos 𝒞.depth_pos
  have i₀ := Classical.arbitrary I
  have D1 := (range i₀).1.trans (range i₀).2
  have lin (c : Qbar) : α + c • β ∈ linearAt g := add_mem good.linear (Submodule.smul_mem _ c mem)
  obtain ⟨c, m, r, le⟩ := F.exists_mem (T := fun (c : Qbar) i => (FarPoint.model W ⟨g, α + c • β⟩).scale (ξ i)) (c₀ := 0) (C := C) (j := (constants L).incl)
    (θ := 𝒞.depth / (2 * K ^ 2)) (H := D * (K * X ^ n * K)) (fun i => by rw [zero_smul, add_zero]; exact good (ξ i)) l (by positivity) (by positivity)
    (fun i => isPencil_model W box (by positivity) s 𝒞.depth_pos (range i) α β _) (fun c _ i => low g s s.stable _ (lin c) (ξ i)) (many.trans_eq' (by field_simp; ring)) Z
  rw [zero_smul, add_zero] at le
  exact ⟨c, m, ⟨lin c, fun η => ⟨low g s s.stable _ (lin c) η, (𝒞.approx.test_scale _ η (ξ i₀)).trans_le (r i₀).le⟩⟩,
    le.trans (add_le_add le_rfl (by have ⟨_, _⟩ := And.intro 𝒞.δ_pos (unit_pos I 𝒞.ρ_pos); unfold Counter.step; gcongr))⟩

namespace Factors

variable {W} {F : Factors I Y.sites} {𝒞 : Counter Y ρ} {ξ : I → ℝ} {g : GL (Fin n) 𝔸} {α : Fin n → Qbar} {c : Qbar}

theorem _root_.Grand.Growth.alike_smul (ne : c ≠ 0) (η w) : Alike ((FarPoint.model W ⟨g, α⟩).scale η w) ((FarPoint.model W ⟨g, c • α⟩).scale η w) := by
  simp only [FarPoint.model_scale]; exact FarPoint.alike_smul ⟨g, α⟩ _ (l := id) ne (by simp) (by simp) (by simp)

theorem far_smul (ne : c ≠ 0) : F.far W ξ ⟨g, c • α⟩ = F.far W ξ ⟨g, α⟩ := congrArg F.join (funext fun _ => (Y.val_of_alike _ (alike_smul ne _)).symm)

theorem _root_.Grand.Growth.Counter.Good.smul (h : 𝒞.Good W a ⟨g, α⟩) (ne : c ≠ 0) : 𝒞.Good W a ⟨g, c • α⟩ := .mk (Submodule.smul_mem _ c h.linear) fun η =>
  (h η).congr (T' := (FarPoint.model W ⟨g, c • α⟩).scale η) (.of_alike fun w => alike_smul (W := W) (g := g) (α := α) ne η w)

variable (W F 𝒞 ξ g) in
def Level (a b : ℝ) (Z : L.Sub Unit) (j : ℕ) (α : Fin n → Qbar) : Prop := 𝒞.Good W (a + 9 * j) ⟨g, α⟩ ∧ b ≤ exc Z (F.far W ξ ⟨g, α⟩) + j * 𝒞.step I

variable {Z : L.Sub Unit} {b : ℝ} {j : ℕ}

theorem Level.smul (h : F.Level W 𝒞 ξ g a b Z j α) (ne : c ≠ 0) : F.Level W 𝒞 ξ g a b Z j (c • α) := ⟨h.1.smul ne, by rw [far_smul ne]; exact h.2⟩

namespace Slides

variable (s : F.Slides W 𝒞 ξ g ν)
include s

theorem card_lt (h : F.Level W 𝒞 ξ g a b Z j α) (l : a + 9 * j ≤ 𝒞.slack) (β : linearAt g) {C : Finset Qbar} (no : ∀ c ∈ C, ¬F.Level W 𝒞 ξ g a b Z (j + 1) (α + c • β.1)) : #C < ν :=
  not_le.1 fun many => let ⟨c, m, good, le⟩ := s h.1 l β Z C many
    no c m ⟨good.mono (by push_cast; linarith), by push_cast; linarith [h.2]⟩

theorem eventually (h : F.Level W 𝒞 ξ g a b Z j α) (l : a + 9 * j ≤ 𝒞.slack) (β : linearAt g) : ∀ᶠ c : Qbar in cofinite, F.Level W 𝒞 ξ g a b Z (j + 1) (α + c • β.1) :=
  by_contra fun inf => let ⟨_, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf ⌈ν⌉₊
    (s.card_lt h l β sub).not_ge (card ▸ Nat.le_ceil ν)

theorem exists_int [Nonempty I] (h : 𝒞.Good W a ⟨g, α⟩) (a0 : 0 ≤ a) (l : a + 9 * n ≤ 𝒞.slack) {P : (Fin n → Qbar) → Prop} (most : ∀ᶠ α in directions g, P α) (Z) :
    ∃ β, P (intDir β) ∧ F.Level W 𝒞 ξ g a (exc Z (F.far W ξ ⟨g, α⟩)) Z (n + 1) (intDir β) := by
  obtain ⟨⟨Q, o, ⟨γ, lin, q⟩, sub⟩, B, mem, span, -⟩ := And.intro most (exists_basis_linearAt g)
  have key (S : Finset (Fin (frank n))) : ∃ x : Fin (frank n) → Qbar, Q (∑ i, x i • intDir (B i)) ∧
      F.Level W 𝒞 ξ g a (exc Z (F.far W ξ ⟨g, α⟩)) Z (#S + 1) (∑ i, x i • intDir (B i)) ∧ ∀ i ∈ S, ∃ z : ℤ, z = x i := by
    induction S using Finset.cons_induction with
    | empty =>
      obtain ⟨c, x, y⟩ := ((s.eventually (j := 0) (a := a) (b := exc Z (F.far W ξ ⟨g, α⟩)) (Z := Z) (α := α) ⟨by simpa, by simp⟩ (l.trans' (by simp))
        ⟨γ - α, sub_mem lin h.linear⟩).and ((sub_left_injective (b := 1)).tendsto_cofinite.eventually (o γ q (γ - α)))).exists
      obtain ⟨z, e⟩ := span (α + c • (γ - α)) x.1.linear
      exact ⟨z, by rw [e]; convert y using 1; module, e ▸ x, by simp⟩
    | cons i S m ih =>
      obtain ⟨β, q, lev, int⟩ := ih
      obtain ⟨z, x, y⟩ := (((sub_left_injective (b := β i)).comp Int.cast_injective).tendsto_cofinite.eventually ((o _ q (intDir (B i))).and
        (s.eventually lev (l.trans' (by gcongr; exact (frank_le n).trans' (by simpa [m] using card_le_univ (cons i S m)))) ⟨_, mem i⟩))).exists
      refine ⟨β + Pi.single i (z - β i), ?_⟩
      rw [card_cons, show ∑ j, (β + Pi.single i (z - β i) : _ → Qbar) j • intDir (B j) = ∑ j, β j • intDir (B j) + (z - β i) • intDir (B i) by
        simp [add_smul, sum_add_distrib, Pi.single_apply]]
      exact ⟨x, y, (forall_mem_cons ..).2 ⟨⟨z, by simp⟩, fun k h => by simpa [ne_of_mem_of_not_mem h m] using int k h⟩⟩
  obtain ⟨β, q, lev, int⟩ := key univ
  choose z e using fun i => int i (mem_univ i)
  rw [show ∑ i, β i • intDir (B i) = intDir (∑ i, z i • B i) by ext; simp [← e, intDir]] at q lev
  have step : 0 ≤ 𝒞.step I := mul_nonneg (mul_nonneg (by linarith [n.cast_nonneg (α := ℝ)]) 𝒞.δ_pos.le) (unit_pos I 𝒞.ρ_pos).le
  have := frank_le n
  rw [card_fin] at lev
  exact ⟨_, sub _ lev.1.linear q, lev.1.mono (by gcongr), lev.2.trans (by gcongr)⟩

end Slides

theorem _root_.Grand.Growth.site_int (g) (α : Fin n → 𝓞 (Fld n)) (t : Fin n → ℤ) : FarPoint.site ⟨g, intDir α⟩ (t ·) = embeddingInAlgebraicClosure₂ n (α ⬝ᵥ (t ·) : 𝓞 (Fld n)) := by
  simp [FarPoint.site, dotProduct, mul_comm]

variable (n) in
theorem exists_short : ∃ C : ℝ, 1 ≤ C ∧ ∀ {Y : FarRule L n Unit} {ρ} {𝒞 : Counter Y ρ} {I : Type} [Fintype I] [Nonempty I] {F : Factors I Y.sites} {ξ X g ν α}, Shaped X g →
    F.Slides W 𝒞 ξ g ν → 1 ≤ ν → 𝒞.Good W 2 ⟨g, α⟩ → 18 * n + 11 ≤ 𝒞.slack → ∀ T : Finset (Fin n → ℤ), #T ≤ ν → ∀ Z, ∃ β,
      (𝒞.Good W (18 * n + 11) ⟨g, intDir β⟩ ∧ (∀ t ∈ T, β ⬝ᵥ (t ·) = 0 → t = 0) ∧ ∀ i, house (β i : Fld n) ^ n ≤ C * ν ^ (frank n - 1)) ∧
        exc Z (F.far W ξ ⟨g, α⟩) ≤ exc Z (F.far W ξ ⟨g, intDir β⟩) + (2 * n + 1) * 𝒞.step I := by
  classical
  obtain ⟨⟨C, o, short⟩, C', o', basis⟩ := And.intro (Pencil.exists_short_over (Fld n) (frank n)) (exists_bounded_basis n)
  refine ⟨(frank n * C') ^ n * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast fieldRank_pos n) o')) o,
    fun {Y ρ 𝒞 I _ _ F ξ X g ν α} shaped s ν1 good l T card Z => ?_⟩
  have n0 := n.cast_nonneg (α := ℝ)
  have step : 0 ≤ 𝒞.step I := mul_nonneg (mul_nonneg (by linarith) 𝒞.δ_pos.le) (unit_pos I 𝒞.ρ_pos).le
  obtain ⟨β, ne, start⟩ := s.exists_int (P := fun α => ∀ t ∈ T.erase 0, FarPoint.site ⟨g, α⟩ (t ·) ≠ 0) good zero_le_two (by linarith) ((T.erase 0).eventually_all.2 fun t m =>
    directions_site_ne g (t := (t ·)) fun z => ne_of_mem_erase m (funext fun i => by simpa using congrFun z i)) Z
  obtain ⟨B, lin, span, small⟩ := basis shaped
  let φ := Fintype.linearCombination Qbar fun i => intDir (B i)
  obtain ⟨a, eq⟩ : ∃ a, φ a = intDir β := span _ start.1.linear
  rw [← eq] at ne start
  let P j γ := F.Level W 𝒞 ξ g 2 (exc Z (F.far W ξ ⟨g, α⟩)) Z j (φ γ)
  have smul {j γ} {c : Qbar} (h : P j γ) (ne : c ≠ 0) : P j (c • γ) := by simpa only [P, map_smul] using h.smul ne
  let f (γ) := sInf {j | P j γ ∨ 2 * n + 1 < j}
  have mem (γ) : P (f γ) γ ∨ 2 * n + 1 < f γ := Nat.sInf_mem (s := {j | P j γ ∨ 2 * n + 1 < j}) ⟨_, .inr (Nat.lt_succ_self _)⟩
  have le {j γ} (h : P j γ ∨ 2 * n + 1 < j) : f γ ≤ j := Nat.sInf_le h
  obtain ⟨γ, low, ne, size⟩ := short (embeddingInAlgebraicClosure₂ n) (f := fun γ => f γ) (ε := 1) ν1 ⟨fun {c} γ ne => congrArg _ (le_antisymm (le ((mem γ).imp_left (smul · ne)))
      (le ((mem (c • γ)).imp_left fun h => by simpa only [inv_smul_smul₀ ne] using smul h (inv_ne_zero ne)))), fun γ δ S h => by
        replace h (c) (m : c ∈ S) : f γ + 1 < f (γ + c • δ) := mod_cast h c m
        obtain rfl | ⟨c, m⟩ := S.eq_empty_or_nonempty
        · simpa using zero_le_one.trans ν1
        have small : f γ ≤ 2 * n := by have := le (γ := γ + c • δ) (.inr (Nat.lt_succ_self _)); have := h c m; omega
        exact (s.card_lt ((mem γ).resolve_right (by omega)) (by grw [small]; push_cast; linarith) ⟨φ δ, Submodule.sum_smul_mem (t := univ) (linearAt g) δ fun i _ => lin i⟩ fun c m k =>
          (h c m).not_ge (le (.inl (by simpa only [P, map_add, map_smul] using k)))).le⟩
    a ((T.erase 0).image fun t i => (B i ⬝ᵥ (t ·) : 𝓞 (Fld n))) (by grw [card_image_le, card_erase_le, card]) (forall_mem_image.2 fun t m => by
      convert ne t m using 1
      simp [FarPoint.site, dotProduct, φ, Fintype.linearCombination_apply, mul_sum]; rw [sum_comm]; congr! 2; ring)
  have few : f (fun i => embeddingInAlgebraicClosure₂ n (γ i)) ≤ 2 * n + 1 := by
    rw [mul_one] at low; have := le (.inl start); have := frank_le n; have : f (fun i => embeddingInAlgebraicClosure₂ n (γ i)) ≤ f a + frank n := mod_cast low; omega
  obtain ⟨x, y⟩ := (mem fun i => embeddingInAlgebraicClosure₂ n (γ i)).resolve_right (by omega)
  rw [show φ (fun i => embeddingInAlgebraicClosure₂ n (γ i)) = intDir (∑ i, γ i • B i) by ext; simp [φ, intDir, Fintype.linearCombination_apply]] at x y
  refine ⟨_, ⟨x.mono (by grw [few]; push_cast; linarith), fun t m z => by_contra fun h => ne _ (mem_image_of_mem _ (mem_erase.2 ⟨h, m⟩)) ?_, fun j => ?_⟩,
    y.trans (by gcongr; exact mod_cast few)⟩
  · simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at z
    rw [dotProduct]; simpa using congr(algebraMap _ (Fld n) $z)
  obtain ⟨i, top⟩ := Finite.exists_max fun i => house (γ i : Fld n)
  grw [mul_assoc, ← size i, fieldRank_mul_finrank, ← mul_pow, Finset.sum_apply, RingOfIntegers.coe_eq_algebraMap, map_sum]
  refine pow_le_pow_left₀ (house_nonneg _) ((house_sum_le_sum_house ..).trans ((sum_le_sum (g := fun _ => house (γ i : Fld n) * C') fun k _ => ?_).trans_eq (by simp; ring))) _
  exact (house_mul_le (γ k : Fld n) (B k j)).trans (mul_le_mul (top k) (small k j) (house_nonneg _) (house_nonneg _))

end Factors

end Grand.Growth
