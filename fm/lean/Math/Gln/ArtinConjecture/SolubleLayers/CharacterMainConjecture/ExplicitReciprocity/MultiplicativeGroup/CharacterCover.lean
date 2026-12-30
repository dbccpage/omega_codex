import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
open Filter Topology
namespace ArtinSoluble.C.Rec.MultiplicativeGroup
variable {p : ℕ} [hp : Fact p.Prime] {K ι κ X Y : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Fintype ι] [Fintype κ] {u : ℂ_[p]} {ψ ψ' : AddChar K ℂ_[p]}

noncomputable def bc (z : ℤ_[p]) (n : ℕ) : ℂ_[p] := algebraMap ℚ_[p] _ (mahler (n + 1) z : ℤ_[p])

theorem norm_bc_le_one (z : ℤ_[p]) (n) : ‖bc z n‖ ≤ 1 := by rw [bc, norm_algebraMap']; exact PadicInt.norm_le_one _

noncomputable def pw (u : ℂ_[p]) (z : ℤ_[p]) : ℂ_[p] := (∑' n, bc z n * (u - 1) ^ n) * (u - 1) + 1

theorem continuous_padicPow₂ (h : ‖u - 1‖ < 1) : Continuous (pw u) :=
  ((continuous_tsum (f := fun n z => bc z n * (u - 1) ^ n)
    (fun n => ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_subtype_val.comp (mahler (n + 1)).continuous)).mul continuous_const)
    (summable_geometric_of_lt_one (norm_nonneg _) h) fun n z => by grw [norm_mul, norm_bc_le_one]; simp).mul continuous_const).add continuous_const

theorem padicPow_natCast₂ (u : ℂ_[p]) (m : ℕ) : pw u m = u ^ m := by simp [pw, bc, mahler_natCast_eq, ← binom]

theorem eq_padicPow_of_continuous (h : ‖u - 1‖ < 1) {f : ℤ_[p] → ℂ_[p]} (hf : Continuous f) (e : ∀ m : ℕ, f m = u ^ m) (z) : f z = pw u z :=
  congrFun (PadicInt.denseRange_natCast.equalizer hf (continuous_padicPow₂ h) (funext fun m => (e m).trans (padicPow_natCast₂ u m).symm)) z

variable (p) in
theorem tendsto_mul (a : K) : Tendsto (fun N : ℕ => (p : K) ^ N * a) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (LF.norm_p_lt p K)).mul_const a

theorem char_pow (ψ : AddChar K ℂ_[p]) (a : K) (N : ℕ) : ψ a ^ p ^ N = ψ (p ^ N * a) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow]

theorem frob_near' (h : ‖u - 1‖ ≤ 1) (N : ℕ) : ‖(u - 1) ^ p ^ N - (u ^ p ^ N - 1)‖ ≤ ‖(p : ℂ_[p])‖ := by
  rw [norm_sub_rev, sub_sub, add_comm]; simpa only [sub_add_cancel] using frob_near h N

theorem char_lt (h : Continuous ψ) (a : K) : ‖ψ a - 1‖ < 1 := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 ((h.tendsto 0).comp (tendsto_mul p a)) 1 one_pos).exists
  rw [dist_eq_norm, Function.comp, ← char_pow, ψ.map_zero_eq_one] at hN
  have n0 := pow_ne_zero N hp.out.ne_zero
  have h1 := norm_one_add hN
  rw [add_sub_cancel, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) n0] at h1
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) n0, ← norm_pow]
  exact (norm_le_of_near (frob_near' ((padicComplexIntegers₄ p).sub_mem h1.le (one_mem _)) N)).trans_lt (max_lt (LF.norm_p_lt p _) hN)

theorem char_near (h : Continuous ψ) (a : K) (n N : ℕ) : ‖(ψ (a / p ^ (n + N)) - 1) ^ p ^ N - (ψ (a / p ^ n) - 1)‖ ≤ ‖(p : ℂ_[p])‖ := by
  have := LF.p_ne p K
  rw [show a / p ^ n = p ^ N * (a / p ^ (n + N)) by rw [pow_add]; field_simp, ← char_pow]
  exact frob_near' (char_lt h _).le N

theorem char_smul (h : Continuous ψ) (a : K) (z : ℤ_[p]) : ψ ((z : ℚ_[p]) • a) = pw (ψ a) z :=
  eq_padicPow_of_continuous (char_lt h a) (f := fun z => ψ ((z : ℚ_[p]) • a)) (h.comp (continuous_subtype_val.smul continuous_const))
    (fun m => by rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, ψ.map_nsmul_eq_pow]) z

theorem lattice_nhds (b : Module.Basis ι ℚ_[p] K) : ∀ᶠ a in 𝓝 (0 : K), ∀ i, ‖b.repr a i‖ ≤ 1 := eventually_all.2 fun i =>
  ((b.coord i).continuous_of_finiteDimensional.norm.tendsto 0).eventually_le_const (by simp)

section
variable (b : Module.Basis ι ℚ_[p] K) (P : K → Prop) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ (z : ℤ_[p]) a, P a → P ((z : ℚ_[p]) • a))
include zero add smul

theorem lattice_ind (h : ∀ i, P (b i)) {a} (ha : ∀ i, ‖b.repr a i‖ ≤ 1) : P a :=
  b.sum_repr a ▸ Finset.sum_induction _ P add zero fun i _ => smul ⟨_, ha i⟩ _ (h i)

theorem field_ind (h : ∀ i (n : ℕ), P (b i / p ^ n)) (a) : P a := by
  obtain ⟨n, hn⟩ := ((tendsto_mul p a).eventually (lattice_nhds b)).exists
  simpa [LF.p_ne p K] using lattice_ind b (fun a => P (a / p ^ n)) (by simpa) (fun _ _ => by rw [add_div]; apply add)
    (fun _ _ => by rw [smul_div_assoc]; apply smul) (h · n) hn
end

theorem exists_char {u : ℕ → ℂ_[p]} (lt : ∀ n, ‖u n - 1‖ < 1) (h : ∀ n N, u (n + N) ^ p ^ N = u n) :
    ∃ f : AddChar ℚ_[p] ℂ_[p], Continuous f ∧ ∀ n, f (p ^ n)⁻¹ = u n := by
  have ev (x : ℚ_[p]) : ∀ᶠ n : ℕ in atTop, ‖p ^ n * x‖ ≤ 1 := (tendsto_mul p x).norm.eventually_le_const (by simp)
  have up (n N) := eq_padicPow_of_continuous (lt n) (f := fun z => pw (u (n + N)) (p ^ N * z)) ((continuous_padicPow₂ (lt _)).comp (by fun_prop))
    fun m => by rw [← Nat.cast_pow, ← Nat.cast_mul, padicPow_natCast₂, pow_mul, h]
  have (x : ℚ_[p]) : ∃ y, ∀ n (z : ℤ_[p]), z = p ^ n * x → y = pw (u n) z := by
    obtain ⟨N, z', e'⟩ : ∃ (N : ℕ) (z : ℤ_[p]), z = p ^ N * x := (ev x).exists.imp fun _ a => ⟨⟨_, a⟩, rfl⟩
    refine ⟨pw (u N) z', fun n z e => ?_⟩
    rw [← up n N, ← up N n, add_comm]
    exact congrArg _ (PadicInt.ext (by push_cast; rw [e, e']; ring))
  choose f hf using this
  have add (x y) : f (x + y) = f x * f y := by
    obtain ⟨n, a, b, ha, hb⟩ : ∃ (n : ℕ) (a b : ℤ_[p]), a = p ^ n * x ∧ b = p ^ n * y :=
      ((ev x).and (ev y)).exists.imp fun _ a => ⟨⟨_, a.1⟩, ⟨_, a.2⟩, rfl, rfl⟩
    rw [hf x n a ha, hf y n b hb, hf _ n (a + b) (by simp [ha, hb, mul_add])]
    have := continuous_padicPow₂ (lt n)
    exact PadicInt.denseRange_natCast.induction_on₂ (p := fun a b => pw (u n) (a + b) = pw (u n) a * pw (u n) b)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => by simp only [← Nat.cast_add, padicPow_natCast₂, pow_add]) a b
  let F : AddChar ℚ_[p] ℂ_[p] := ⟨f, by rw [hf 0 0 (0 : ℕ) (by simp), padicPow_natCast₂, pow_zero], add⟩
  have c0 : ContinuousAt f 0 := (PadicInt.isOpenEmbedding_coe.continuousAt_iff (x := (0 : ℤ_[p]))).1
    ((continuous_padicPow₂ (lt 0)).congr fun z => (hf z 0 z (by simp)).symm).continuousAt
  exact ⟨F, continuous_of_continuousAt_one F.toMonoidHom c0, fun n => (hf _ n (1 : ℕ) (by simp [hp.out.ne_zero])).trans (by rw [padicPow_natCast₂, pow_one])⟩

theorem untilt {T : AddChar (PInvertedNaturals p) ℂ_[p]} {a : K} (h : Tilts T fun n => ψ (a / p ^ n) - 1) (n N : ℕ) :
    ‖(T (ppow p (-(n + N : ℕ))) + 1) ^ p ^ N - ψ (a / p ^ n)‖ ≤ ‖(p : ℂ_[p])‖ ^ N := by
  have := LF.p_ne p K
  rw [show a / p ^ n = p ^ N * (a / p ^ (n + N)) by rw [pow_add]; field_simp, ← char_pow]
  have h1 := (padicComplexIntegers₄ p).add_mem (h.le (n + N)) (one_mem _)
  have h2 := h.near (n + N)
  rw [sub_add_cancel] at h1
  rw [sub_sub_eq_add_sub] at h2
  exact pow_near ((norm_le_of_near h2).trans (max_le (LF.norm_p_lt p _).le h1)) h1 h2 N

variable [AddCommGroup X] [Module K X] {D : Disc p ι X} {w : AddChar X ℂ_[p]} {b : Module.Basis ι ℚ_[p] K}

variable (K w) in
noncomputable def ch (x : X) : AddChar K ℂ_[p] := ⟨fun a => w (a • x), by simp, fun _ _ => by rw [add_smul, w.map_add_eq_mul]⟩

variable (D w b) in
structure Pre : Prop where
  cont : ∀ x, Continuous (ch K w x)
  tilts : ∀ x i, Tilts (D.T x i) fun n => ch K w x (b i / p ^ n) - 1

@[simp] theorem character_apply_eq_smul (x : X) (a : K) : ch K w x a = w (a • x) := rfl

theorem algebraMap_mem (z : ℚ_[p]) : algebraMap _ ℂ_[p] z ∈ CompletedUnramifiedField p K :=
  let ⟨τ⟩ := LF.nonempty_emb p K; τ.commutes z ▸ LF.emb_mem_Wf τ _

namespace Pre
variable (h : Pre D w b)
include h

theorem lt (x) : ‖w x - 1‖ < 1 := by simpa using char_lt (h.cont x) 1

theorem isMor {R : Subring ℂ_[p]} {E : Disc p κ Y} {φ : Y → X} (hφ : ∀ a : K, (fun y => w (a • φ y)) ∈ E.holIn R) : E.IsMor D R φ := by
  intro i e
  obtain ⟨n, m, rfl⟩ := exists_nsmul e
  simp only [AddChar.map_nsmul_eq_pow]
  refine (E.holIn R).pow_mem (x := fun y => D.T (φ y) i (ppow p (-n))) (Disc.Approx.mem fun _ _ ε hε => ?_) m
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (LF.norm_p_lt p ℂ_[p])
  exact ⟨_, (E.holIn R).pow_mem (sub_mem (hφ (b i / p ^ (n + N))) (one_mem _)) (p ^ N), fun y _ => ((h.tilts _ i).pow n N).trans hN.le⟩

theorem exists_holIn_smul_eq_mul_sub_one_add_one {a : K} (m : (fun x => w (a • x)) ∈ D.holIn (CompletedUnramifiedIntegers p K)) (z : ℤ_[p]) :
    ∃ g ∈ D.holIn (CompletedUnramifiedIntegers p K), ∀ x, w (((z : ℚ_[p]) • a) • x) = g x * (w (a • x) - 1) + 1 :=
  ⟨_, series_mem (R := CompletedUnramifiedIntegers p K) (M := 1) (a := bc z) (fun n => (norm_bc_le_one z n).trans (by simp)) (fun n => ⟨algebraMap_mem _, norm_bc_le_one z n⟩)
    (sub_mem m (one_mem _)) fun _ => h.lt _, fun x => char_smul (h.cont x) a z⟩

theorem mem (a : K) : (fun x => w (a • x)) ∈ D.holIn (CompletedUnramifiedIntegers p K) := by
  refine field_ind b (fun a => (fun x => w (a • x)) ∈ D.holIn (CompletedUnramifiedIntegers p K)) (by simpa using Disc.const_mem (one_mem _)) (fun _ _ f g => ?_)
    (fun z a m => ?_) (fun i n => Disc.Approx.mem fun _ _ ε hε => ?_) a
  · simp only [add_smul, w.map_add_eq_mul]; exact mul_mem f g
  · obtain ⟨g, hg, e⟩ := h.exists_holIn_smul_eq_mul_sub_one_add_one m z
    simp only [e]; exact add_mem (mul_mem hg (sub_mem m (one_mem _))) (one_mem _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (LF.norm_p_lt p ℂ_[p])
  exact ⟨_, (D.holIn _).pow_mem (add_mem (Disc.T_mem i (ppow p (-(n + N : ℕ)))) (one_mem _)) (p ^ N), fun x _ => (norm_sub_rev _ _).trans_le ((untilt (h.tilts x i) n N).trans hN.le)⟩

theorem span (B : Module.Basis κ ℚ_[p] K) {a : K} (ha : ∀ i, ‖B.repr a i‖ ≤ 1) :
    ∃ A : κ → D.int, ∀ x, w (a • x) - 1 = ∑ j, (A j).1 x * (w (B j • x) - 1) := by
  let S := Submodule.span D.int (Set.range fun j x => w (B j • x) - 1)
  have le : D.holIn (CompletedUnramifiedIntegers p K) ≤ D.int := Disc.holIn_mono inf_le_right
  have := lattice_ind B (fun a => (fun x => w (a • x) - 1) ∈ S) (by simp [← Pi.zero_def]) (fun a _ f g => by
      convert S.add_mem f (S.smul_mem ⟨_, le (h.mem a)⟩ g) using 1
      ext x; simp [add_smul, w.map_add_eq_mul, Subring.smul_def]; ring) (fun z a f => by
      obtain ⟨g, hg, e⟩ := h.exists_holIn_smul_eq_mul_sub_one_add_one (h.mem a) z
      simp only [e, add_sub_cancel_right]; exact S.smul_mem ⟨g, le hg⟩ f) (fun j => Submodule.subset_span ⟨j, rfl⟩) ha
  exact ((Submodule.mem_span_range_iff_exists_fun _).1 this).imp fun A e x => (congrFun e x).symm.trans (Finset.sum_apply ..)

theorem frob (x i e) : D.T ((p : K) • x) i e = D.T x i e ^ p := by
  rw [← AddChar.pow_apply, (h.tilts ((p : K) • x) i).unique (T' := D.T x i ^ p) ⟨fun _ => (h.lt _).le, fun n => ?_⟩]
  have t := h.tilts x i
  have := (LF.norm_sub_le_max _ _ _).trans (max_le (pow_near ((norm_le_of_near (t.near n)).trans (max_le (LF.norm_p_lt p _).le (t.le n)))
    (t.le n) (t.near n) 1) ((frob_near' (t.le n) 1).trans (pow_one _).ge))
  rw [char_pow (ch K w x), mul_comm] at this
  simpa only [pow_one, character_apply_eq_smul, mul_smul, AddChar.pow_apply] using this

theorem rad_frob (x) : D.rad ((p : K) • x) = D.rad x ^ p := by
  simp only [Disc.rad, h.frob, Pi.norm_def, nnnorm_pow, ← NNReal.coe_pow]
  exact congrArg _ (Finset.comp_sup_eq_sup_comp_of_is_total (fun r : NNReal => r ^ p) (pow_left_mono p) (zero_pow hp.out.ne_zero)).symm

theorem small : ∀ᶠ a in 𝓝 (0 : K), ∀ x, D.rad (a • x) ≤ D.rad x := by
  filter_upwards [eventually_all.2 fun i => ((continuous_const_mul (b i)).tendsto' 0 0 (mul_zero _)).eventually (lattice_nhds b)] with a ha x
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have e (T : AddChar (PInvertedNaturals p) ℂ_[p]) (n : ℕ) : ‖T 1‖ = ‖T (ppow p (-n))‖ ^ p ^ n := by rw [← ppow_nil, ← ppow_add T 0 n, zero_add, norm_pow]
  refine (ge_of_tendsto' (((tendsto_p (p := p)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).max (tendsto_const_nhds (x := D.rad x)))
    fun n => ?_).trans (max_le (norm_nonneg _) le_rfl)
  obtain ⟨A, hA⟩ := h.span b (ha i)
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty ⟨i, Finset.mem_univ i⟩
    fun j => (A j).1 (((p : K) ^ n)⁻¹ • x) * (w (b j • ((p : K) ^ n)⁻¹ • x) - 1)
  grw [← hA, norm_mul, (Disc.mem_int.1 (A j).2).2] at hj
  have h1 := norm_le_of_near ((h.tilts (a • x) i).near n)
  have h2 := norm_le_of_near ((norm_sub_rev _ _).trans_le ((h.tilts x j).near n))
  simp only [character_apply_eq_smul, smul_smul, one_mul, ← div_eq_mul_inv, div_mul_eq_mul_div] at h1 h2 hj
  rw [e _ n]
  exact le_max_iff.2 ((le_max_iff.1 (h1.trans (max_le (le_max_left _ _) (hj.trans h2)))).imp (pow_le_pow_left₀ (norm_nonneg _) · _)
    fun l => (pow_le_pow_left₀ (norm_nonneg _) l _).trans ((e _ n).ge.trans (norm_le_pi_norm (D.T x · 1) j)))

theorem tail_mem (M) (a : K) : (fun x => tail M (w (a • x) - 1)) ∈ D.holIn (CompletedUnramifiedField p K) :=
  series_mem (norm_lc M) (fun n => map_ratCast (algebraMap ℚ_[p] ℂ_[p]) (lc (n + M)) ▸ algebraMap_mem _)
    (sub_mem (Disc.holIn_mono inf_le_left (h.mem a)) (one_mem _)) fun _ => h.lt _

theorem log_add (x y) : P.padicLogarithm (w (x + y)) = P.padicLogarithm (w x) + P.padicLogarithm (w y) := by rw [w.map_add_eq_mul, padicLog_mul_of_norm_sub_one_lt (h.lt x) (h.lt y)]

theorem norm_log {ρ : ℝ} (hρ : ρ < 1) : ∀ᶠ a in 𝓝 (0 : K), ∀ x, D.rad x ≤ ρ → ‖P.padicLogarithm (w (a • x))‖ = ‖w (a • x) - 1‖ := by
  obtain ⟨B, hB, l⟩ := Disc.exists_bound_lt (Disc.mem_int.2 ⟨Disc.mem_hol (sub_mem (h.mem 1) (one_mem _)), fun x => (h.lt _).le⟩) (x₀ := 0) (h.lt _) hρ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (LF.p_ne p ℂ_[p])) hB
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (x := 1 / 3) (by norm_num) (LF.norm_p_lt p ℂ_[p])
  filter_upwards [((continuous_id.div_const ((p : K) ^ N * p ^ n)).tendsto' 0 0 (zero_div _)).eventually h.small] with a ha x hx
  have l : ‖ch K w x (a / (p ^ N * p ^ n)) - 1‖ ≤ B := by simpa using l _ ((ha x).trans hx)
  have l1 := l.trans hB.le
  have h1 := (norm_le_of_near ((norm_sub_rev _ _).trans_le (frob_near' l1 n))).trans (max_le le_rfl (by
    grw [norm_pow, pow_le_pow_of_le_one (norm_nonneg _) l1 (Nat.lt_pow_self hp.out.one_lt).le, l]; exact hn.le))
  rw [char_pow] at h1
  have := pow_near ((norm_le_of_near h1).trans (max_le (LF.norm_p_lt p _).le norm_one.le)) norm_one.le h1 N
  rw [char_pow, ← mul_assoc, mul_div_cancel₀ _ (by simp [LF.p_ne p K]), one_pow] at this
  exact norm_padicLog_eq (this.trans hN.le)

theorem exists_lin (x : X) : ∃ l : K →ₗ[ℚ_[p]] ℂ_[p], ∀ a, l a = P.padicLogarithm (w (a • x)) := by
  let f : K →+ ℂ_[p] := .mk' (fun a => P.padicLogarithm (w (a • x))) fun _ _ => by rw [add_smul, h.log_add]
  have c : Continuous f := continuous_of_tendsto_nhds_zero f (squeeze_zero_norm' ((h.norm_log (D.rad_lt x)).mono fun a e => (e x le_rfl).le)
    (by simpa using (((h.cont x).tendsto 0).sub_const 1).norm))
  exact ⟨⟨f, fun z a => congrFun ((Padic.denseRange_ratCast p).equalizer (g := fun z => f (z • a)) (h := fun z => z • f a) (by fun_prop) (by fun_prop)
    (funext fun r => map_ratCast_smul f ℚ_[p] ℚ_[p] r a)) z⟩, fun _ => rfl⟩

theorem tendsto {S : Type} {l : Filter S} {x : S → X} {y : X} (t : ∀ a : K, Tendsto (fun s => w (a • x s)) l (𝓝 (w (a • y)))) (i e) :
    Tendsto (fun s => D.T (x s) i e) l (𝓝 (D.T y i e)) := by
  obtain ⟨n, m, rfl⟩ := exists_nsmul e
  simp only [AddChar.map_nsmul_eq_pow]
  refine (TendstoUniformly.tendsto_of_eventually_tendsto (F := fun N s => (w ((b i / p ^ (n + N)) • x s) - 1) ^ p ^ N)
    (Metric.tendstoUniformly_iff.2 fun ε hε => ?_) (.of_forall fun N => ((t _).sub_const 1).pow _) ((h.tilts y i).tendsto n)).pow m
  filter_upwards [(tendsto_p (p := p)).eventually_lt_const hε] with N hN s
  rw [dist_eq_norm]; exact ((h.tilts _ i).pow n N).trans_lt hN

end Pre

theorem exists_pre (b : Module.Basis ι ℚ_[p] K) : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module K X) (D : Disc p ι X) (w : AddChar X ℂ_[p]),
    Pre D w b ∧ ∀ ψ : AddChar K ℂ_[p], Continuous ψ → ∃! x, ch K w x = ψ := by
  obtain ⟨X, _, _, w, c, bij⟩ : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module K X) (w : AddChar X ℂ_[p]),
      (∀ x, Continuous (ch K w x)) ∧ ∀ ψ : AddChar K ℂ_[p], Continuous ψ → ∃! x, ch K w x = ψ := by
    let X : AddSubgroup (AddChar K ℂ_[p]) :=
      { carrier := {ψ | Continuous ψ}, zero_mem' := continuous_const (y := (1 : ℂ_[p])), add_mem' := fun f g => Continuous.mul f g
        neg_mem' := fun {ψ} f => Continuous.comp (g := ψ) (f := Neg.neg) f continuous_neg }
    let _ : SMul K X := ⟨fun a x => ⟨x.1.mulShift a, Continuous.comp (g := x.1) (f := (a * ·)) x.2 (continuous_const_mul a)⟩⟩
    have e (a : K) (x : X) (y) : (a • x).1 y = x.1 (a * y) := rfl
    let m : Module K X := .ofMinimalAxioms (fun _ _ _ => rfl) (fun _ _ _ => by ext; simp [e, add_mul, AddChar.map_add_eq_mul])
      (fun _ _ _ => by ext; simp [e, mul_assoc, mul_left_comm]) fun _ => by ext; simp [e]
    let w : AddChar X ℂ_[p] := ⟨fun x => x.1 1, rfl, fun _ _ => rfl⟩
    have (x : X) : ch K w x = x.1 := by ext a; exact congrArg x.1 (mul_one a)
    exact ⟨X, _, m, w, fun x => (this x).symm ▸ x.2, fun ψ c => ⟨⟨ψ, c⟩, this _, fun x e => Subtype.ext ((this x).symm.trans e)⟩⟩
  choose T hT using fun x i => exists_tilts (a := fun n => ch K w x (b i / p ^ n) - 1) (fun _ => (char_lt (c x) _).le) (char_near (c x) _)
  refine ⟨X, _, ‹_›, ⟨T, fun x y e => (bij _ (c y)).unique (AddChar.ext _ _ ?_) rfl, fun x i => ?_, fun t ht => ?_⟩, w, ⟨c, hT⟩, bij⟩
  · refine field_ind b _ (by simp) (fun _ _ f g => by simp only [AddChar.map_add_eq_mul, f, g]) (fun z a f => by simp only [char_smul (c _), f]) fun i n => ?_
    have l (x) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (untilt (hT x i) n) tendsto_p)
    exact tendsto_nhds_unique (l x) (e ▸ l y)
  · rw [← ppow_nil]; exact (norm_le_of_near ((hT x i).near 0)).trans_lt (max_lt (LF.norm_p_lt p _) (char_lt (c x) _))
  have lt (i) (n : ℕ) : ‖t i (ppow p (-n))‖ < 1 := by
    have := ht i
    rwa [← ppow_nil, ← ppow_add _ 0 n, zero_add, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hp.out.ne_zero)] at this
  choose u hu using fun i => exists_tilts (a := fun n => t i (ppow p (-n)) + 1) (fun n => (padicComplexIntegers₄ p).add_mem (lt i n).le (one_mem _))
    fun n N => by simpa only [ppow_add] using frob_near (lt i (n + N)).le N
  have nr (i) (n : ℕ) : ‖u i (ppow p (-n)) - 1 - t i (ppow p (-n))‖ ≤ ‖(p : ℂ_[p])‖ := by rw [sub_sub, add_comm]; exact (hu i).near n
  choose f cf hf using fun i => exists_char (u := fun n => u i (ppow p (-n)))
    (fun n => (norm_le_of_near (nr i n)).trans_lt (max_lt (LF.norm_p_lt p _) (lt i n))) (ppow_add _)
  obtain ⟨x, hx, -⟩ := bij ⟨fun a => ∏ i, f i (b.repr a i), by simp, by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]⟩
    (continuous_finset_prod _ fun i _ => (cf i).comp (b.coord i).continuous_of_finiteDimensional)
  refine ⟨x, funext fun i => (hT x i).unique ⟨(hT x i).le, fun n => ?_⟩⟩
  replace hx (a : K) : ch K w x a = ∏ i, f i (b.repr a i) := DFunLike.congr_fun hx a
  rw [hx, show b i / p ^ n = ((p : ℚ_[p]) ^ n)⁻¹ • b i by simp [Algebra.smul_def, div_eq_inv_mul],
    Fintype.prod_eq_single i fun j e => by simp [e], norm_sub_rev]
  simpa [hf] using nr i n

theorem det_mem [DecidableEq ι] {A : Type} [CommRing A] {R : Subring A} {M : Matrix ι ι A} (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)

open Matrix in
theorem exists_isMult {c : Emb p K → ℂ_[p]} (e : Fintype.card ι = Module.finrank ℚ_[p] K) (hc : ∀ τ, c τ ∈ CompletedUnramifiedField p K) (h0 : ∀ τ, c τ ≠ 0) :
    ∃ (G : Cover p K ι) (w : AddChar G.X ℂ_[p]), G.IsMult w c := by
  have b := (Module.finBasis ℚ_[p] K).reindex (Fintype.equivFinOfCardEq e).symm
  obtain ⟨X, _, _, D, w, h, bij⟩ := exists_pre b
  obtain ⟨B, -, hB⟩ := exists_intBasis p K
  set M := of fun σ τ : Emb p K => σ (B τ)
  have un : IsUnit M.det := (norm_pos_iff.1 (hB ▸ rootDisc_pos)).isUnit
  let q (x : X) := (fun j => P.padicLogarithm (w (B j • x))) ᵥ* M⁻¹
  have q1 (x) (a : K) : P.padicLogarithm (w (a • x)) = ∑ τ, q x τ * τ a := by
    obtain ⟨l, hl⟩ := h.exists_lin x
    have e : q x ᵥ* M = fun j => l (B j) := by simp [q, nonsing_inv_mul _ un, hl]
    have : l = ∑ τ : Emb p K, q x τ • τ.toLinearMap := B.ext fun j => (congrFun e j).symm.trans (by rw [LinearMap.sum_apply]; rfl)
    simp [← hl, this]
  have q2 (x) (y : Emb p K → ℂ_[p]) (e : ∀ a : K, P.padicLogarithm (w (a • x)) = ∑ τ, y τ * τ a) : q x = y := by
    simp only [q, e]
    change y ᵥ* M ᵥ* M⁻¹ = y
    simp [mul_nonsing_inv _ un]
  have q3 (τ) : (q · τ) ∈ D.holIn (CompletedUnramifiedField p K) := by
    simp only [q, vecMul, dotProduct, padicLog_eq_tail_mul (h.lt _), ← Finset.sum_fn]
    refine sum_mem fun j _ => mul_mem (mul_mem (h.tail_mem 0 _) (sub_mem (Disc.holIn_mono inf_le_left (h.mem _)) (one_mem _))) (Disc.const_mem ?_)
    rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, adjugate_apply, smul_eq_mul]
    refine mul_mem (inv_mem_Wf (det_mem fun _ _ => LF.emb_mem_Wf _ _)) (det_mem fun _ _ => ?_)
    rw [updateRow_apply, Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _, LF.emb_mem_Wf _ _]
  clear_value q
  refine ⟨{ X := X, D := D, rad_zero := ?_, add_mor := h.isMor fun a => ?_, smul_mor := fun _ => h.isMor fun a => ?_
            frob := ⟨p, 1, one_pos, by simp [h.frob]⟩, contract := fun a ha => ?_, q := fun τ x => (c τ)⁻¹ * q x τ
            q_mem := fun τ => mul_mem (Disc.const_mem (inv_mem_Wf (hc τ))) (q3 τ), q_add := fun τ x y => ?_, q_smul := fun τ a x => ?_ },
    w, by simpa using h.mem 1, h.cont, by simpa [AddChar.ext_iff] using bij, hc, h0, fun x => by simpa [h0] using q1 x 1, b, fun x i => (h.tilts x i).tendsto⟩
  · have := h.rad_frob 0
    rw [smul_zero] at this
    exact (norm_nonneg _).eq_of_not_lt' fun l => (pow_lt_self_of_lt_one₀ l (D.rad_lt 0) hp.out.one_lt).ne' this
  · simp only [smul_add, w.map_add_eq_mul]; exact mul_mem (Disc.isMor_fst.comp_mem (h.mem a)) (Disc.isMor_snd.comp_mem (h.mem a))
  · simp only [smul_smul]; exact h.mem _
  · obtain ⟨n, hn⟩ := ((zero_div (p : K) ▸ (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).div_const (p : K)).eventually h.small).exists
    refine ⟨n, fun x => ?_⟩
    have := hn ((p : K) • x)
    rw [smul_smul, div_mul_cancel₀ _ (LF.p_ne p K), h.rad_frob] at this
    exact this.trans (pow_le_pow_of_le_one (norm_nonneg _) (D.rad_lt x).le hp.out.two_le)
  · rw [q2 (x + y) (q x + q y) fun a => by simp [h.log_add, q1, add_mul, Finset.sum_add_distrib], Pi.add_apply, mul_add]
  · rw [q2 (a • x) (fun τ => τ a * q x τ) fun y => by rw [smul_smul, q1]; exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring]; ring

variable {G : Cover p K ι} {w : AddChar G.X ℂ_[p]} {c : Emb p K → ℂ_[p]}

theorem pre (h : G.IsMult w c) : ∃ b : Module.Basis ι ℚ_[p] K, Pre G.D w b := h.coord.imp fun _ t => ⟨h.cont, fun x i =>
  tilts_of_tendsto (fun _ => (char_lt (ψ := ch K w x) (h.cont x) _).le) (char_near (ψ := ch K w x) (h.cont x) _) (t x i)⟩

theorem bijective (h : G.IsMult w c) {I : ι → Emb p K} (hI : Function.Injective I) : Function.Bijective I :=
  (Fintype.bijective_iff_injective_and_card I).2 ⟨hI, by rw [card_emb, Module.finrank_eq_card_basis h.coord.choose]⟩

theorem size_eq (h : G.IsMult w c) (x) : G.size x = (-Real.log (G.D.rad x))⁻¹ := by
  rw [Cover.size, ← Module.finrank_eq_card_basis h.coord.choose, div_self (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), Real.rpow_one]

theorem size_mono {r s : ℝ} (h0 : 0 ≤ r) (h : r ≤ s) (h1 : s < 1) : (-Real.log r)⁻¹ ≤ (-Real.log s)⁻¹ := by
  obtain rfl | h0 := h0.eq_or_lt
  · simpa using Real.log_nonpos h h1.le
  exact inv_anti₀ (neg_pos.2 (Real.log_neg (h0.trans_le h) h1)) (neg_le_neg (Real.log_le_log h0 h))

theorem size_smul (h : G.IsMult w c) : ∃ B, ∀ (a : K) x, G.size (a • x) ≤ B * ‖a‖ * G.size x := by
  obtain ⟨b, H⟩ := pre h
  obtain ⟨δ, hδ, s⟩ := Metric.eventually_nhds_iff.1 H.small
  have p0 := LF.p_ne p K
  have fr (x : G.X) : G.size ((p : K) • x) = ‖(p : K)‖ * G.size x := by simp [size_eq h, H.rad_frob, LF.norm_p, mul_comm]
  have zp (n : ℤ) (x : G.X) : G.size ((p : K) ^ n • x) = ‖(p : K) ^ n‖ * G.size x := by
    have (n : ℕ) (x : G.X) : G.size ((p : K) ^ n • x) = ‖(p : K) ^ n‖ * G.size x := by
      induction n with | zero => simp | succ n ih => rw [pow_succ', mul_smul, fr, ih, norm_mul, mul_assoc]
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, this]
    · rw [zpow_neg, zpow_natCast, norm_inv, eq_inv_mul_iff_mul_eq₀ (by simp [p0]), ← this, smul_inv_smul₀ (by simp [p0])]
  refine ⟨δ⁻¹ * ‖(p : K)⁻¹‖, fun a x => ?_⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp [size_eq h, G.rad_zero]
  obtain ⟨n, -, l1, -, l2⟩ := rescale_to_shell_zpow (c := (p : K)⁻¹) (by simpa [LF.norm_p] using hp.out.one_lt) hδ a0
  rw [inv_zpow] at l1 l2
  rw [norm_inv, inv_inv] at l2
  have := zp n ((((p : K) ^ n)⁻¹ * a) • x)
  rw [smul_smul, mul_inv_cancel_left₀ (zpow_ne_zero n p0)] at this
  rw [this, size_eq h, size_eq h]
  exact mul_le_mul l2 (size_mono (norm_nonneg _) (s ((dist_zero_right _).trans_lt l1) x) (G.D.rad_lt x))
    (inv_nonneg.2 (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (G.D.rad_lt _).le))) ((norm_nonneg _).trans l2)

theorem exists_psi (h : G.IsMult w c) (z : P.Roots p) : ∃ v : G.X, v ≠ 0 ∧ (∀ τ, G.q τ v = 0) ∧ ∀ a : K, w (a • v) = psi z a := by
  obtain ⟨b, H⟩ := pre h
  have ev : ∀ᶠ a in 𝓝 (0 : K), psi z a = 1 := (tendsto_norm_zero.eventually_le_const one_pos).mono fun _ => psi_eq_one
  let ψ : AddChar K ℂ_[p] := ⟨psi z, ev.self_of_nhds, psi_add⟩
  obtain ⟨v, hv, -⟩ := h.bij ψ (continuous_of_continuousAt_one ψ.toMonoidHom (EventuallyEq.continuousAt ev))
  replace hv : ∀ a : K, w (a • v) = psi z a := hv
  refine ⟨v, ?_, fun τ => ?_, hv⟩
  · rintro rfl
    exact one_ne_zero ((existsUnique_psi z (1 : AddChar K ℂ_[p]) (by simp)).unique (by simp [← hv]) (by simp [← hv]))
  refine (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap ℚ_[p] K ℂ_[p]) (fun τ => c τ * G.q τ v)
    (LinearMap.ext fun a => ?_) τ)).resolve_left (h.c_ne τ)
  obtain ⟨N, hN⟩ := ((tendsto_mul p a).eventually ev).exists
  have := h.log ((p ^ N * a) • v)
  rw [padicLog_eq_tail_mul (H.lt _), hv, hN, sub_self, mul_zero] at this
  refine mul_left_cancel₀ (pow_ne_zero N (LF.p_ne p ℂ_[p])) ?_
  rw [LinearMap.zero_apply, mul_zero, this, LinearMap.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [G.q_smul]; ring

theorem exists_limit {U : Ultrafilter Y} {f : Y → ℂ_[p]} {n : ℕ} (hn : n ≠ 0) (h : Tendsto (f · ^ n) U (𝓝 1)) : ∃ y, Tendsto f U (𝓝 y) := by
  by_contra! no
  have (s : Multiset ℂ_[p]) : ∃ ε > 0, ∀ᶠ x in U, ε ≤ ‖(s.map (f x - ·)).prod‖ := by
    induction s using Multiset.induction with
    | empty => exact ⟨1, by simp⟩
    | cons y s ih =>
      obtain ⟨ε, hε, a⟩ := ih
      have := no y
      simp only [Metric.tendsto_nhds, not_forall, ← Ultrafilter.eventually_not, not_lt, dist_eq_norm] at this
      obtain ⟨δ, hδ, b⟩ := this
      exact ⟨δ * ε, mul_pos hδ hε, by filter_upwards [a, b] with x a b; rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]; gcongr⟩
  obtain ⟨ε, hε, a⟩ := this (.X ^ n - .C 1 : Polynomial ℂ_[p]).roots
  obtain ⟨x, a, b⟩ := (a.and (Metric.tendsto_nhds.1 h ε hε)).exists
  rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C _ hn)] at a
  exact b.not_ge (by simpa [dist_eq_norm] using a)

theorem isBase (h : G.IsMult w c) {I : ι → Emb p K} (hI : Function.Injective I) {v : G.X} (h0 : v ≠ 0) (hv : ∀ τ, G.q τ v = 0) : G.IsBase I v := by
  obtain ⟨b, H⟩ := pre h
  have := LF.proper p K
  have cont (i e) : Continuous fun a : K => G.D.T (a • v) i e := continuous_iff_continuousAt.2 fun y =>
    H.tendsto (fun a => by simp only [smul_smul]; exact ((h.cont v).comp (continuous_const_mul a)).tendsto y) i e
  refine ⟨hI, ⟨fun _ => Disc.mem_hol (G.q_mem _), by simp [G.q_smul, hv], smul_left_injective K h0, cont, fun ρ hρ => ?_, fun ρ hρ U hU t => ?_⟩,
    fun τ n => (n ((bijective h hI).2 τ)).elim⟩
  · obtain ⟨B, hB⟩ := size_smul h
    have pos : 0 < G.size v := by
      rw [size_eq h, inv_pos, neg_pos]
      refine Real.log_neg (norm_pos_iff.2 fun e => h0 (G.D.inj ?_)) (G.D.rad_lt v)
      ext i a
      obtain rfl | n := eq_or_ne a 0
      · simp
      have (T : AddChar (PInvertedNaturals p) ℂ_[p]) (e : T 1 = 0) : T a = 0 := by rw [← norm_eq_zero, norm_addChar, e, norm_zero, Real.zero_rpow (by simpa)]
      rw [this _ (congrFun e i), this _ (congrFun (norm_eq_zero.1 G.rad_zero) i)]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_pi (cont · 1)).norm continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨max 0 (|B| * (-Real.log ρ)⁻¹ / G.size v), fun a ha => ?_⟩)
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    have := hB a⁻¹ (a • v)
    rw [inv_smul_smul₀ a0, norm_inv, mul_right_comm, le_mul_inv_iff₀' (norm_pos_iff.2 a0), size_eq h (a • v)] at this
    exact le_max_of_le_right ((le_div_iff₀ pos).2 (this.trans (mul_le_mul (le_abs_self B) (size_mono (norm_nonneg _) ha hρ)
      (inv_nonneg.2 (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (G.D.rad_lt _).le))) (abs_nonneg B))))
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  have one : ∀ᶠ a in 𝓝 (0 : K), Tendsto (ch K w · a) U (𝓝 1) := (H.norm_log hρ).mono fun a e => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (.congr' (hU.mono e) ?_)
    have t : ∀ τ, Tendsto (G.q τ) U (𝓝 0) := (bijective h hI).2.forall.2 t
    simpa [h.log, G.q_smul] using (tendsto_finset_sum .univ fun τ _ => ((t τ).const_mul (τ a)).const_mul (c τ)).norm
  have (a : K) : ∃ y, Tendsto (ch K w · a) U (𝓝 y) :=
    let ⟨N, hN⟩ := ((tendsto_mul p a).eventually one).exists
    exists_limit (pow_ne_zero N hp.out.ne_zero) (by simpa only [char_pow] using hN)
  choose f hf using this
  replace one := one.mono fun a => tendsto_nhds_unique (hf a)
  obtain ⟨y, hy, -⟩ := existsUnique_psi z ⟨f, one.self_of_nhds, fun a b =>
    tendsto_nhds_unique (hf _) (by simpa only [AddChar.map_add_eq_mul] using (hf a).mul (hf b))⟩ one
  obtain ⟨u, hu, -⟩ := existsUnique_psi z (ch K w v) ((H.norm_log (G.D.rad_lt v)).mono fun a e => by
    simpa [h.log, G.q_smul, hv, sub_eq_zero] using (e v le_rfl).symm)
  simp only [character_apply_eq_smul, AddChar.coe_mk] at hu hy
  have u0 : u ≠ 0 := fun e => h0 ((h.bij 1 (continuous_const (y := (1 : ℂ_[p])))).unique (by simp [hu, e, psi_eq_one]) (by simp))
  exact ⟨y / u, H.tendsto (x := id) fun a => by rw [smul_smul, hu, mul_assoc, div_mul_cancel₀ _ u0, ← hy]; exact hf a⟩

end ArtinSoluble.C.Rec.MultiplicativeGroup
