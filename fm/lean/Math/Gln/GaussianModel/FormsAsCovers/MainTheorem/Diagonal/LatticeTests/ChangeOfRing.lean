import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.LatticeTest

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Transport FormsAsCovers.Language Finset Filter Topology
open FormsAsCovers.Tests.Mods (res)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module ℝ G] [BigLength R]
  {ρ : B →+* Module.End R V} {b : ℕ} {N : G → Submodule R V} {Z : Submodule R V} {η : ℝ≥0} {x : ℝ} {a c : G}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

variable (𝒜 ρ Z c) in
def gen (a : G) : Submodule R V := ⨆ x ∈ 𝒜 (a - c), Z.map (ρ x)

theorem mem_gen {x v} (m : x ∈ 𝒜 (a - c)) (k : v ∈ Z) : ρ x v ∈ gen 𝒜 ρ Z c a := Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem m ⟨v, k, rfl⟩)

theorem gen_le {U} (h : ∀ x ∈ 𝒜 (a - c), ∀ v ∈ Z, ρ x v ∈ U) : gen 𝒜 ρ Z c a ≤ U := iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 (h x m)

theorem keeps_gen : Keeps 𝒜 ρ (gen 𝒜 ρ Z c) := fun a b x m _ k => gen_le (U := (gen 𝒜 ρ Z c b).comap (ρ x)) (fun y n v o => by
  have := mem_gen (ρ := ρ) (x := x * y) (sub_add_sub_cancel b a c ▸ SetLike.mul_mem_graded m n) o
  simpa) k

theorem gen_spans (A : Rich 𝔸) (𝔹 : Axes 𝒜 r) [Same 𝔸 𝔹] (n : 𝔹.h ∈ A.nef) (l : a - c - r • 𝔹.h ∈ A.nef) :
    gen 𝒜 ρ Z c (a + 𝔹.h) ≤ ⨆ i, (gen 𝒜 ρ Z c a).map (ρ (𝔹.x i)) := gen_le fun x m v k => by
  obtain ⟨u, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (mem_span (A := A) n (by convert l using 1; module) m)
  rw [← DirectSum.decompose_of_mem_same 𝒜 m, ← e, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, map_sum, LinearMap.sum_apply,
    add_sub_right_comm]
  refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, mem_gen (DirectSum.decompose 𝒜 (u i) (a - c)).2 k, ?_⟩
  rw [DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (𝔹.mem i), ← (𝔹.central i _).eq, map_mul]; rfl

theorem gauge_spans {M N : ℕ → Submodule R V} (z : Fin (r + 1) → Module.End R V) {η} (first : 𝔤 (M 0) (N 0) ≤ η) (keeps : ∀ k i, (N k).map (z i) ≤ N (k + 1))
    (spans : ∀ k < b, 𝔤 (M (k + 1)) (⨆ i, (M k).map (z i)) ≤ η) : 𝔤 (M b) (N b) ≤ (r + 2) ^ b * η := by
  induction b with
  | zero => simpa
  | succ b ih =>
    grw [(𝔤).triangle _ (⨆ i, (M b).map (z i)), spans b b.lt_succ_self, (𝔤).iSup_le_sum,
      sum_le_card_nsmul _ _ _ fun i _ => (((𝔤).anti_right (keeps b i)).trans ((𝔤).map_le ..)).trans (ih fun k l => spans k (by omega))]
    exact (add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (n := b) (a := (r + 2 : ℝ≥0∞)) (le_add_left one_le_two))) le_rfl).trans_eq (by simp; ring)

theorem exists_growth (A : Rich 𝔸) (c : G) {δ : ℝ} (pos : 0 < δ) (a : G) : ∃ k : ℝ≥0, ∀ {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V]
    {ρ : B →+* Module.End R V} (Z), (∀ t > (0 : ℝ), ∃ x ∈ 𝒜 (t • 𝔸.h), ρ x = 1) → Grand.ParametrisedFamilies.gauge R (gen 𝒜 ρ Z c a) ⊥ ≤ k * Grand.ParametrisedFamilies.gauge R (gen 𝒜 ρ Z c (c + δ • 𝔸.h)) ⊥ := by
  obtain ⟨t, p, d⟩ := ((eventually_gt_atTop 0).and ((IsAmple.polar (A := A)).eventually (a - c))).exists
  obtain ⟨m, z, l⟩ := A.toAmple.exists_small ((r / δ) • (𝔸.h + (t • 𝔸.h + (a - c))))
  replace z : (0 : ℝ) < m := mod_cast z
  have ample : IsAmple A ((m : ℝ)⁻¹ • (𝔸.h + (t • 𝔸.h + (a - c)))) := ⟨_, inv_pos.2 z, by convert A.nef.smul_mem (inv_pos.2 z).le d.1 using 1; module⟩
  have eq : ample.axes.h = (m : ℝ)⁻¹ • (𝔸.h + (t • 𝔸.h + (a - c))) := rfl
  refine ⟨(r + 2) ^ m, fun {R _ _ _ _ _ ρ} Z one => le_trans ((Grand.ParametrisedFamilies.gauge R).mono_left fun v k => ?_) (gauge_spans (b := m)
    (M := fun n => gen 𝒜 ρ Z c (c + δ • 𝔸.h + n • ample.axes.h)) (N := ⊥) (ρ <| ample.axes.x ·) (by rw [zero_smul, add_zero]; rfl) (by simp) fun n _ =>
      ((Grand.ParametrisedFamilies.gauge R).eq_zero ?_).trans_le zero_le)⟩
  · obtain ⟨x, o, e⟩ := one (δ + 1 + t) (by positivity)
    have := keeps_gen (b := c + δ • 𝔸.h + m • ample.axes.h) (x := x) (by convert o using 2; rw [eq]; match_scalars <;> field_simp <;> ring) v k
    rwa [e] at this
  rw [succ_nsmul, ← add_assoc]
  exact gen_spans A ample.axes ample.nef (by convert add_mem (A.nef.smul_mem pos.le l) (nsmul_mem ample.nef n) using 1; rw [eq]; match_scalars <;> field_simp <;> ring)

variable {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] {𝔹 : Axes 𝒜' r} {φ ψ : B' →+* B}

variable (𝔹 𝔸 φ) in
structure Proper : Prop where
  mem (g : G) : ∀ x ∈ 𝒜' g, φ x ∈ 𝒜 g
  h : 𝔹.h = 𝔸.h
  central (i y) : Commute (φ (𝔹.x i)) y
  noZero : 𝔸.NoZero (.range fun i => φ (𝔹.x i))

namespace Proper

variable (p : Proper 𝔸 𝔹 φ) (A : Rich 𝔸)

abbrev axes : Axes 𝒜 r := (IsAmple.polar (A := A)).axesOf (fun i => φ (𝔹.x i)) (fun i => p.h ▸ p.mem _ _ (𝔹.mem i)) p.central

instance : Same 𝔸 (p.axes A) := IsAmple.same (𝔸' := p.axes A) (IsAmple.polar (A := A)) p.noZero

include p A in
theorem rounds {E : 𝔸.Mod R} {f} (h : Rounds (ρ := ρ) b N η E f) : ∃ (F : 𝔹.Mod R) (g : _), Rounds (ρ := ρ.comp φ) b N η F g ∧ (∀ t, PartialClassEmbedding.value t F = PartialClassEmbedding.value t E) ∧
    ∀ (y : Form 𝒜') (z : Form 𝒜), y.g = z.g → φ y.x = z.x → ‖res y F‖ = ‖res z E‖ := by
  have := Same.refl (𝔸 := 𝔸)
  obtain ⟨F, g, o, hl, times⟩ := h.restrict (𝔸' := 𝔹) (.id G) φ p.mem p.h fun K s a =>
    (Grand.AxesMap.Affine.saturated_iff (f := (⟨.id G, φ, p.mem, p.central, p.noZero⟩ : Grand.AxesMap 𝔹 𝔸))
      fun i => (IsAmple.polar (A := A)).pow_mem A.mem ((p.axes A).mem i)).2 (s a)
  refine ⟨F, g, o, fun t => by simp [PartialClassEmbedding.value, chi, hl], fun y z d e => (Language.Thick.exists_support _).choose_spec.2.unique ?_⟩
  refine (Language.Thick.exists_support (res z E)).choose_spec.2.congr_fun fun j => sum_congr rfl fun n _ => ?_
  rw [Language.Thick.homologyLength_restriction, Language.Thick.homologyLength_restriction]
  simp only [Language.Thick.timesRank, times y z.cen e, hl, p.h, AddMonoidHom.id_apply]; rw [d]

end Proper

theorem Test.Has.comp {T : Test 𝔸} {φ : B →+* B} (h : T.Has ρ b N η x) (p : Proper 𝔸 𝔸 φ) (e : ∀ δ > 0, φ (T.ξ δ).x = (T.ξ δ).x) : T.Has (ρ.comp φ) b N η x :=
  let ⟨_, _, h, t, l⟩ := h
  let ⟨F, g, o, v, k⟩ := p.rounds T.rich h
  ⟨F, g, o, t.congr' (eventually_mem_nhdsWithin.mono fun δ p => (k _ _ rfl (e δ p)).symm), v _ ▸ l⟩

open Test in
theorem Test.Has.transfer [NeZero r] [Algebra ℚ R] {T : Test 𝔹} (h : T.Has (ρ.comp φ) (next r b) N η x) (A : Rich 𝔸) (p : Proper 𝔸 𝔹 φ) (q : Proper 𝔸 𝔹 ψ) (k : Keeps 𝒜 ρ N)
    (unit : ∃ z : Form 𝒜, z.g = 𝔸.h ∧ ρ z.x = 1) (e : ∀ δ > 0, ψ (T.ξ δ).x = φ (T.ξ δ).x ∧ ρ (φ (T.ξ δ).x) = 1 ∧ ∀ y, Commute (φ (T.ξ δ).x) y) :
    T.Has (ρ.comp ψ) b N (next r b * η) x := by
  obtain ⟨w, lt, le⟩ := le_next (r := r) (b := b)
  obtain ⟨z, d, one⟩ := unit
  have ample := IsAmple.polar (A := A)
  let A' : Rich (p.axes A) := IsAmple.richOfAmple (𝔸' := p.axes A) ample
  have same : ρ.comp (p.axes A).toSpace.ring = (ρ.comp φ).comp 𝔹.toSpace.ring := MvPolynomial.ringHom_ext' (Subsingleton.elim ..) fun i =>
    congrArg ρ (((p.axes A).toSpace.ring_x i).trans (congrArg φ (𝔹.toSpace.ring_x i).symm))
  have fair : IsNearlyRegularLattice (p.axes A) ρ (next r b) N (2 ^ (r + 1) * (3 * r + 6) * η) := by
    have f := (h.isNearlyRegularLattice_of_has fun _ _ _ m => k (p.mem _ _ m)).mono le_rfl (δ := 2 ^ (r + 1) * (3 * r + 6) * η) (by gcongr; norm_num)
    exact ⟨fun n l => (p.h ▸ f.finite l :), by rw [same, show (p.axes A).toSpace.deg = 𝔹.toSpace.deg from congrArg (zmultiplesHom G) p.h.symm]; exact f.flaw⟩
  obtain ⟨E, f, o, thin⟩ := (exists_rounds r (wider r b)).choose_spec.2 A' (.of_form z (ample.pow_mem (𝔸' := p.axes A) A.mem (d ▸ z.mem)) (one ▸ Function.bijective_id)) k
    (more_def r _ ▸ fair.mono le le_rfl)
  rw [← more_def] at o thin
  have has {χ} (q : Proper 𝔸 𝔹 χ) (eq : ∀ δ > 0, χ (T.ξ δ).x = φ (T.ξ δ).x) :
      T.Has (ρ.comp χ) (wider r b) N (more r (wider r b) * (2 ^ (r + 1) * (3 * r + 6) * η)) (PartialClassEmbedding.value T.t E) := by
    obtain ⟨F, g, o, v, n⟩ := Proper.rounds (𝔸 := p.axes A) ⟨q.mem, q.h, q.central, fun i => ample.pow_mem (𝔸' := q.axes A) A.mem ((p.axes A).mem i)⟩ A' o
    obtain ⟨c, pos, dom⟩ := ((eventually_gt_atTop 0).and (ample.eventually T.γ)).exists
    have t : Tendsto (· * c) (𝓝[>] 0) (𝓝 0) := ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds
    refine ⟨F, g, o, squeeze_zero' (.of_forall fun _ => FinPart.norm_nonneg _) ?_ (by simpa using (t.mul_const ‖E‖).const_mul (more r (wider r b) : ℝ)),
      by simp only [v, sub_self, abs_zero, NNReal.zero_le_coe]⟩
    filter_upwards [eventually_mem_nhdsWithin, t.eventually_lt_const one_half_pos] with δ (u : 0 < δ) l
    exact (n _ ⟨_, _, p.mem _ _ (T.ξ δ).mem, (e δ u).2.2⟩ rfl (eq δ u)).trans_le (thin (by simp [(e δ u).2.1, Module.End.one_eq_id]) (mul_pos u pos).le l
      (show Dom A _ (T.ξ δ).g by rw [T.powers.deg, mul_smul]; exact dom.smul u.le))
  have := cost_filtration_const_pos (r := r)
  have l := ((has p fun _ _ => rfl).mono (w.trans le_add_self) le_rfl).unique (h.mono (δ := more r (wider r b) * (2 ^ (r + 1) * (3 * r + 6) * η)) (by grind) (by
    rw [← mul_assoc]; exact le_mul_of_one_le_left' (mod_cast Nat.mul_pos (by omega) (by positivity))))
  refine ((has q fun δ u => (e δ u).1).congr (δ := ‖PartialClassEmbedding.value T.t E - x‖₊) le_rfl).mono le_self_add (NNReal.coe_le_coe.1 ?_)
  rw [next_def]; push_cast at l ⊢
  grw [Real.norm_eq_abs, l, ← Nat.le_ceil]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
