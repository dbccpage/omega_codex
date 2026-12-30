import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]
variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Algebra K₀ K] [IsScalarTower ℚ_[p] K₀ K]

namespace Ind
variable {C : Rec.Cover p K₀ Unit} {τ₀ τ₁ : Emb p K₀} {ξ : C.X}

theorem rad_eq (x : C.X) : C.D.rad x = ‖C.D.T x () 1‖ := pi_norm_const (ι := Unit) (C.D.T x () 1)
theorem rad_nonneg (x : C.X) : 0 ≤ C.D.rad x := norm_nonneg _
theorem q_sum (τ) (x : d → C.X) : C.q τ (∑ i, x i) = ∑ i, C.q τ (x i) := map_sum (AddMonoidHom.mk' _ (C.q_add τ)) _ _
theorem q_zero (τ) : C.q τ 0 = 0 := (AddMonoidHom.mk' _ (C.q_add τ)).map_zero

theorem eq_zero {x : C.X} (h : C.D.rad x = 0) : x = 0 := C.D.inj <| funext fun _ => AddChar.ext _ _ fun a => by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  have {x : C.X} (h : C.D.rad x = 0) : C.D.T x () a = 0 := by
    rw [← norm_eq_zero, norm_addChar, ← rad_eq, h, Real.zero_rpow (by simpa)]
  rw [this h, this C.rad_zero]

theorem scale (h : C.q τ₁ ξ ≠ 0) : ∃ ρ₀ > (0 : ℝ), ∃ ρ < (1 : ℝ), ∀ R > (0 : ℝ), R < 1 → ∃ (a : K₀) (e : ℝ), 0 < e ∧
    (∀ x, C.D.rad (a • x) = C.D.rad x ^ e) ∧ ρ₀ ≤ R ^ e ∧ R ^ e ≤ ρ ∧ (ρ ≤ R → ‖a‖ ≤ 1) := by
  obtain ⟨a, Q, hQ, e⟩ : ∃ (a : K₀) (Q : ℝ), 1 < Q ∧ ∀ x, C.D.rad (a • x) = C.D.rad x ^ Q := by
    obtain ⟨a, N, hN, e⟩ := C.frob
    exact ⟨a, (p ^ N : ℕ), mod_cast Nat.one_lt_pow hN.ne' (Fact.out : p.Prime).one_lt, fun x => by
      rw [rad_eq, rad_eq, e, norm_pow, Real.rpow_natCast]⟩
  have Q0 := one_pos.trans hQ
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [eq_zero ((Real.rpow_eq_zero (rad_nonneg ξ) Q0.ne').1 (by rw [← e, zero_smul, C.rad_zero]))] at h
    exact h (q_zero _)
  have en (n : ℕ) x : C.D.rad (a ^ n • x) = C.D.rad x ^ Q ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, e, ih, pow_succ, Real.rpow_mul (rad_nonneg _)]
  have a1 : ‖a‖ ≤ 1 := by
    by_contra! k
    obtain ⟨B, hB⟩ := Disc.exists_bound (Disc.mem_hol (C.q_mem τ₁)) (C.D.rad_lt ξ)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / ‖C.q τ₁ ξ‖) k
    have := hB _ ((en n ξ).trans_le (Real.rpow_le_self_of_le_one (rad_nonneg _) (C.D.rad_lt ξ).le (one_le_pow₀ hQ.le)))
    rw [C.q_smul, norm_mul, norm_emb, norm_pow] at this
    exact this.not_gt ((div_lt_iff₀ (norm_pos_iff.2 h)).1 hn)
  refine ⟨.exp (-Q), Real.exp_pos _, .exp (-1), by simp, fun R h0 h1 => ?_⟩
  obtain ⟨l, l1, l2⟩ := exists_mem_Ico_zpow (neg_pos.2 (Real.log_neg h0 h1)) hQ
  have Ql := zpow_pos Q0 l
  refine ⟨a ^ (-l), (Q ^ l)⁻¹, by positivity, fun x => ?_, ?_, ?_, fun k => ?_⟩
  · obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
    · rw [Real.eq_rpow_inv (rad_nonneg _) (rad_nonneg _) Ql.ne', zpow_natCast, ← en]; simp [a0]
    · simpa using en n x
  · rw [Real.rpow_def_of_pos h0, Real.exp_le_exp, le_mul_inv_iff₀ Ql]; rw [zpow_add_one₀ Q0.ne'] at l2; linarith
  · rw [Real.rpow_def_of_pos h0, Real.exp_le_exp, mul_inv_le_iff₀ Ql]; linarith
  · rw [norm_zpow]
    exact zpow_le_one₀ (norm_pos_iff.2 a0) a1 (neg_nonneg.2 ((zpow_le_one_iff_right₀ hQ).1
      (by linarith [(Real.le_log_iff_exp_le h0).2 k])))

theorem small (hξ : C.IsBase (fun _ => τ₀) ξ) (h : C.q τ₁ ξ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x, (∀ τ, ‖C.q τ x‖ ≤ δ) → C.D.rad x < ε := by
  obtain ⟨ρ₀, h0, ρ, h1, S⟩ := scale h
  obtain ⟨n, k⟩ : ∃ n : ℕ, ∀ x, (∀ τ, ‖C.q τ x‖ ≤ 1 / (n + 1)) → C.D.rad x ≤ ρ → C.D.rad x < min ε ρ₀ := by
    by_contra! k
    choose x hq le ge using k
    have T τ : Tendsto (fun n => C.q τ (x n)) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 0) :=
      (squeeze_zero_norm (hq · τ) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left (Ultrafilter.of_le _)
    obtain ⟨a, ha⟩ := hξ.zeros.near ρ h1 (.map x (.of atTop)) (eventually_map.2 (.of_forall le)) fun _ => T τ₀
    have ha i b := tendsto_map'_iff.1 (ha i b)
    obtain rfl : a = 0 := by
      simpa [C.q_smul, h] using tendsto_nhds_unique (Disc.tendsto_of_T (x := x) (Disc.mem_hol (C.q_mem τ₁)) ha) (T τ₁)
    have := ge_of_tendsto' (ha () 1).norm fun n => (ge n).trans (rad_eq _).le
    rw [← rad_eq, zero_smul, C.rad_zero] at this
    exact this.not_gt (lt_min hε h0)
  refine ⟨1 / (n + 1), by positivity, fun x hx => lt_of_not_ge fun ge => ?_⟩
  obtain le | le := le_total (C.D.rad x) ρ
  · exact ge.not_gt (lt_min_iff.1 (k x hx le)).1
  obtain ⟨a, e, -, E, l0, l1, la⟩ := S _ (hε.trans_le ge) (C.D.rad_lt x)
  rw [← E] at l0 l1
  refine l0.not_gt (lt_min_iff.1 (k _ (fun τ => ?_) l1)).2
  rw [C.q_smul, norm_mul, norm_emb]; exact (mul_le_of_le_one_left (norm_nonneg _) (la le)).trans (hx τ)

theorem contract (hξ : C.IsBase (fun _ => τ₀) ξ) (h : C.q τ₁ ξ ≠ 0) : ∃ N ∈ 𝓝 (0 : K₀), ∀ c : d → K₀, (∀ j, c j ∈ N) →
    ∀ (x : d → C.X) (R : ℝ), 0 ≤ R → R < 1 → (∀ j, C.D.rad (x j) ≤ R) → C.D.rad (∑ j, c j • x j) ≤ R ^ 2 := by
  obtain ⟨ρ₀, h0, ρ, h1, S⟩ := scale h
  obtain ⟨δ, hδ, k⟩ := small hξ h (pow_pos h0 2)
  choose B hB using fun τ => Disc.exists_bound (Disc.mem_hol (C.q_mem τ)) h1
  refine ⟨{c | ∀ τ, ‖c‖ * B τ ≤ δ}, eventually_all.2 fun τ =>
    (tendsto_norm_zero.mul_const (B τ)).eventually (ge_mem_nhds (by simpa)), fun c hc x R R0 R1 hx => ?_⟩
  obtain rfl | R0 := R0.eq_or_lt
  · simp [fun j => eq_zero ((hx j).antisymm (rad_nonneg _)), C.rad_zero]
  obtain ⟨a, e, e0, E, l0, l1, -⟩ := S R R0 R1
  rw [← Real.rpow_le_rpow_iff (rad_nonneg _) (by positivity) e0, ← E, ← Real.rpow_pow_comm R0.le]
  refine (k _ fun τ => ?_).le.trans (by gcongr)
  rw [Finset.smul_sum, q_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun j _ => le_trans ?_ (hc j τ)
  rw [smul_comm, C.q_smul]
  exact norm_mul_le_of_le (norm_emb _ _).le (hB _ _ ((E _).trans_le ((Real.rpow_le_rpow (rad_nonneg _) (hx j) e0.le).trans l1)))

theorem wf_le : CompletedUnramifiedField p K₀ ≤ CompletedUnramifiedField p K := closure_mono (Subring.closure_mono fun _ h => h.imp_left fun ⟨τ, a, e⟩ => by
  have := Module.Finite.of_restrictScalars_finite ℚ_[p] K₀ K
  obtain ⟨σ, rfl⟩ := IsAlgClosed.surjective_restrictDomain_of_isAlgebraic (E := K) τ
  exact ⟨σ, algebraMap _ _ a, e⟩)
theorem completedUnramifiedIntegers_le : CompletedUnramifiedIntegers p K₀ ≤ CompletedUnramifiedIntegers p K := inf_le_inf_right _ wf_le

theorem expand (b : Module.Basis d K₀ K) (τ : Emb p K) (a : K) : ∑ i, τ (b i) * res K₀ τ (b.repr a i) = τ a := by
  conv_rhs => rw [← b.sum_repr a, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, mul_comm]; rfl

theorem q_tmul (b : Module.Basis d K₀ K) (τ : Emb p K) (a : K) (y : C.X) :
    ∑ i, τ (b i) * C.q (res K₀ τ) (b.repr a i • y) = τ a * C.q (res K₀ τ) y := by
  simp only [C.q_smul, ← mul_assoc, ← Finset.sum_mul, expand]

open TensorProduct in
theorem nonempty (hξ : C.IsBase (fun _ => τ₀) ξ) (h : C.q τ₁ ξ ≠ 0) (b : Module.Basis d K₀ K) : Nonempty (Induced C b) := by
  obtain ⟨x, hx⟩ : ∃ x : K ⊗[K₀] C.X ≃+ (d → C.X), ∀ a y i, x (a ⊗ₜ y) i = b.repr a i • y :=
    ⟨(equivFinsuppOfBasisLeft b ≪≫ₗ Finsupp.linearEquivFunOnFinite K₀ C.X d).toAddEquiv, by simp⟩
  have sm (a : K) y i : x (a • y) i = ∑ j, b.repr (a * b j) i • x y j := by
    induction y with
    | zero => simp
    | add _ _ a b => simp [a, b, Finset.sum_add_distrib]
    | tmul c y =>
      simp only [smul_tmul', hx, smul_smul, ← Finset.sum_smul, smul_eq_mul]
      conv_lhs => rw [← b.sum_repr c, Finset.mul_sum]
      simp [mul_comm]
  obtain ⟨D, hD⟩ : ∃ D : Disc p d (K ⊗[K₀] C.X), ∀ y i, D.T y i = C.D.T (x y i) () :=
    ⟨⟨(C.D.power d).T ∘ x, (C.D.power d).inj.comp x.injective, fun _ _ => C.D.lt _ _,
      fun t h => x.surjective.exists.1 ((C.D.power d).surj t h)⟩, fun _ _ => rfl⟩
  have ev {R} i : D.IsMor C.D R (x · i) := fun _ a => by simpa only [hD] using Disc.T_mem (D := D) (R := R) i a
  have mor {ι Y} [Fintype ι] {E : Disc p ι Y} {φ} (h : ∀ i, E.IsMor C.D (CompletedUnramifiedIntegers p K₀) fun y => x (φ y) i) : E.IsMor D (CompletedUnramifiedIntegers p K) φ :=
    .mono (fun i a => by simpa only [hD] using h i () a) (completedUnramifiedIntegers_le (K₀ := K₀))
  refine ⟨{ X := K ⊗[K₀] C.X, D, q := fun τ y => ∑ i, τ (b i) * C.q (res K₀ τ) (x y i), rad_zero := ?z, add_mor := ?goal_a
            smul_mor := ?goal_s, frob := ?goal_f, contract := ?c, q_mem := ?m, q_add := ?qa, q_smul := ?qs }, x, hD, fun _ _ => rfl, sm⟩
  case z => exact norm_eq_zero.2 (funext fun i => by simpa [hD, rad_eq] using C.rad_zero)
  case goal_a =>
    refine mor fun i => ?_
    simp only [map_add]
    exact C.add_mor.comp (((ev i).comp Disc.isMor_fst).prod ((ev i).comp Disc.isMor_snd))
  case goal_s =>
    refine fun a => mor fun i => ?_
    simp only [sm]; rw [← Finset.sum_fn]
    exact Finset.sum_induction_nonempty _ _ (fun _ _ h k => C.add_mor.comp (Disc.IsMor.prod h k)) ⟨i, by simp⟩
      fun j _ => (C.smul_mor _).comp (ev j)
  case goal_f =>
    obtain ⟨a, N, hN, e⟩ := C.frob
    exact ⟨algebraMap _ _ a, N, hN, fun y i c => by rw [hD, hD, ← e, sm]; simp [← Algebra.smul_def, Finsupp.single_apply]⟩
  case c =>
    intro a ha
    obtain ⟨N, hN, k⟩ := contract (d := d) hξ h
    obtain ⟨n, hn⟩ := (eventually_all.2 fun i => eventually_all.2 fun j =>
      ((((b.coord i).restrictScalars ℚ_[p] ∘ₗ LinearMap.mulRight ℚ_[p] (b j)).continuous_of_finiteDimensional.tendsto' 0 0
        (map_zero _)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)).eventually_mem hN).exists
    refine ⟨n, fun y => (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun i => ?_⟩
    rw [hD, ← rad_eq, sm]
    exact k _ (hn i) _ _ (norm_nonneg _) (D.rad_lt y) fun j => by rw [rad_eq, ← hD]; exact Ser.norm_T_le y j
  case m =>
    intro τ; rw [← Finset.sum_fn]
    exact sum_mem fun i _ => mul_mem (Disc.const_mem (subset_closure (Subring.subset_closure (.inl ⟨τ, b i, rfl⟩))))
      (Disc.holIn_mono wf_le ((ev i).comp_mem (C.q_mem _)))
  case qa => simp [C.q_add, mul_add, Finset.sum_add_distrib]
  case qs =>
    intro τ a y
    induction y with
    | zero => simp [q_zero]
    | add _ _ a b => simp [a, b, C.q_add, mul_add, Finset.sum_add_distrib]
    | tmul c y => simp only [smul_tmul', hx, q_tmul, smul_eq_mul, map_mul, mul_assoc]

theorem exists_embeddings_extending (b : Module.Basis d K₀ K) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℚ_[p] Ω] (τ₀ : K₀ →ₐ[ℚ_[p]] Ω) :
    ∃ I : d → K →ₐ[ℚ_[p]] Ω, Injective I ∧ ∀ τ, τ ∈ Set.range I ↔ τ.comp (IsScalarTower.toAlgHom ℚ_[p] K₀ K) = τ₀ := by
  let := τ₀.toAlgebra
  have := IsScalarTower.of_algHom τ₀
  have := Module.Finite.of_basis b
  have := Algebra.isSeparable_tower_top_of_isSeparable ℚ_[p] K₀ K
  let e : d ≃ (K →ₐ[K₀] Ω) := Fintype.equivOfCardEq (by rw [AlgHom.card, Module.finrank_eq_card_basis b])
  refine ⟨fun i => (e i).restrictScalars _, (AlgHom.restrictScalars_injective _).comp e.injective, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨i, rfl⟩; exact AlgHom.ext (e i).commutes
  · exact ⟨e.symm ⟨τ.toRingHom, AlgHom.congr_fun h⟩, congrArg (AlgHom.restrictScalars ℚ_[p]) (e.apply_symm_apply _)⟩

variable {b : Module.Basis d K₀ K} (H : Induced C b)

theorem x_smul_pt (a : K) (i) : H.x (a • H.pt ξ) i = b.repr a i • ξ := by
  simp only [H.smul, Induced.pt, AddEquiv.apply_symm_apply, smul_smul, ← Finset.sum_smul]
  conv_rhs => rw [← mul_one a, ← b.sum_repr 1, Finset.mul_sum]
  simp [mul_comm]

theorem q_pt (τ) (y : C.X) : H.G.q τ (H.pt y) = C.q (res K₀ τ) y := by simp [H.q_eq, Induced.pt, q_tmul]

theorem isBase (hξ : C.IsBase (fun _ => τ₀) ξ) {I : d → Emb p K} (inj : Injective I)
    (hI : ∀ τ, τ ∈ Set.range I ↔ res K₀ τ = τ₀) : H.G.IsBase I (H.pt ξ) := by
  have r i := (hI (I i)).1 ⟨i, rfl⟩
  let e := (b.equivFun.restrictScalars ℚ_[p]).toContinuousLinearEquiv.toHomeomorph
  have le y i : C.D.rad (H.x y i) ≤ H.G.D.rad y := by rw [rad_eq, ← H.T_eq]; exact Ser.norm_T_le y i
  have cont i c : Continuous fun a : K => H.G.D.T (a • H.pt ξ) i c := by
    simp only [H.T_eq, x_smul_pt]
    exact (hξ.zeros.cont () c).comp ((continuous_apply i).comp e.continuous)
  refine ⟨inj, ⟨fun i => Disc.mem_hol (H.G.q_mem _), fun i a => ?_, smul_left_injective K fun h => ?_, cont, fun ρ hρ => ?_,
    fun ρ hρ U hU T => ?_⟩, fun τ h => by rw [q_pt]; exact hξ.ne _ fun ⟨_, e⟩ => h ((hI τ).2 e.symm)⟩
  · rw [H.G.q_smul, q_pt, r, ← one_smul K₀ ξ, hξ.zeros.zero () 1, mul_zero]
  · obtain ⟨i⟩ := b.index_nonempty
    exact zero_ne_one (α := K₀) (hξ.zeros.inj (by simpa [h] using x_smul_pt (ξ := ξ) H (b i) i))
  · refine (e.isCompact_preimage.2 (isCompact_univ_pi fun _ => hξ.zeros.proper ρ hρ)).of_isClosed_subset
      (isClosed_le (continuous_pi fun i => cont i 1).norm continuous_const) fun a ha i _ => ?_
    have := (le _ i).trans ha
    rwa [x_smul_pt] at this
  let A : Matrix d d ℂ_[p] := .of fun i j => I i (b j)
  have det : A.det ≠ 0 := fun h => by
    obtain ⟨v, ne, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine ne (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algHom_toLinearMap ℚ_[p] K ℂ_[p]).comp I inj) v
      (LinearMap.ext fun a => ?_)))
    have e : A.mulVec (fun j => τ₀ (b.repr a j)) = (I · a) := funext fun i => by rw [← expand b, r]; rfl
    have := Matrix.dotProduct_mulVec v A fun j => τ₀ (b.repr a j)
    rw [hv, e] at this
    simpa [dotProduct] using this
  have inv y : A⁻¹.mulVec (fun i => H.G.q (I i) y) = fun j => C.q τ₀ (H.x y j) := by
    rw [show (fun i => H.G.q (I i) y) = A.mulVec fun j => C.q τ₀ (H.x y j) from funext fun i => by rw [H.q_eq, r]; rfl,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ det.isUnit, Matrix.one_mulVec]
  have T j : Tendsto (fun y => C.q τ₀ (H.x y j)) U (𝓝 0) := by
    simpa using (tendsto_finset_sum .univ fun i _ => (T i).const_mul (A⁻¹ j i)).congr fun y => congrFun (inv y) j
  choose a ha using fun j => hξ.zeros.near ρ hρ (U.map (H.x · j)) (eventually_map.2 (hU.mono fun y => (le y j).trans)) fun _ => T j
  obtain ⟨a, rfl⟩ := b.equivFun.surjective a
  exact ⟨a, fun i c => by simp only [H.T_eq, x_smul_pt]; exact tendsto_map'_iff.1 (ha i () c)⟩

theorem per_pt (z τ) : H.G.per z (H.pt ξ) τ = C.per z ξ (res K₀ τ) := by
  by_cases h : C.q (res K₀ τ) ξ = 0
  swap; · rw [C.per_of_ne h, H.G.per_of_ne (by rwa [q_pt]), q_pt]
  have := (H.G.isPeriod_per z ((q_pt H τ ξ).trans h)).comp (E := C.D) (φ := H.pt) (.mono (fun i a => by
    simpa only [H.T_eq, Induced.pt, AddEquiv.apply_symm_apply] using C.smul_mor (b.repr 1 i) () a) (completedUnramifiedIntegers_le (K₀ := K₀)))
  rw [show H.G.q τ ∘ H.pt = C.q (res K₀ τ) from funext (q_pt H τ)] at this
  obtain ⟨_, ev, c, L, e, k⟩ := this
  let i := Subring.inclusion (Disc.holIn_mono (D := C.D) (wf_le (K₀ := K₀) (K := K)))
  exact Disc.IsPeriod.unique ⟨C.q_mem _, ev.comp i, c, ⟨fun f => L.theta (i f),
    fun f y h => L.teich (fun n => i (f n)) y fun n => by rw [← map_pow, h],
    fun ρ h k => (L.cont ρ h k).imp fun _ h f => h (i f)⟩, e, k⟩ (C.isPeriod_per z h)

end Ind

theorem exists_induced {C : Rec.Cover p K₀ Unit} {r} (h : C.IsInd f r fun _ => 1) {τ₀ ξ} (hξ : C.IsBase (fun _ => τ₀) ξ)
    (b : Module.Basis d K₀ K) : ∃ (H : Induced C b) (I : d → Emb p K), H.G.IsInd f (r ∘ res K₀) b ∧ H.G.IsBase I (H.pt ξ) ∧
      (∀ τ, τ ∈ Set.range I ↔ res K₀ τ = τ₀) ∧ ∀ z τ, H.G.per z (H.pt ξ) τ = C.per z ξ (res K₀ τ) := by
  obtain ⟨τ₁, ne⟩ : ∃ τ, τ ≠ τ₀ := by
    obtain ⟨_, -, -, B, -⟩ := h.roots
    refine Fintype.exists_ne_of_one_lt_card ?_ τ₀
    rw [card_emb, Module.finrank_eq_card_basis B]; simpa using Nat.lt_of_succ_le h.two_le
  obtain ⟨H⟩ := Ind.nonempty hξ (hξ.ne τ₁ (by simpa)) b
  obtain ⟨I, inj, hI⟩ := Ind.exists_embeddings_extending b τ₀
  refine ⟨H, I, ⟨h.two_le, ?_, fun τ x => ?_⟩, Ind.isBase H hξ inj hI, hI, Ind.per_pt H⟩
  · obtain ⟨t, ht, e, B, hB⟩ := h.roots
    exact ⟨algebraMap _ _ t, ht.map_of_injective (RingHom.injective _), fun σ τ => e (res K₀ σ) (res K₀ τ),
      (B.reindex (.prodPUnit _)).smulTower b, fun i => by simp [hB, Algebra.smul_def]⟩
  · rw [H.q_eq]
    exact hasSum_sum fun i _ => by simpa [H.T_eq, mul_assoc] using (h.q_eq (res K₀ τ) (H.x x i)).mul_left (τ (b i))

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
