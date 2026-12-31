import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.NonscalarStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CommutatorInKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Centralisers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.InterpolationNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative Module Polynomial Filter ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR
section
variable {p : ℕ} [Fact p.Prime]
theorem norm_natCast_padicComplex_eq_one {k : ℕ} (h : ¬ p ∣ k) : ‖(k : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h
theorem scalar_of_pow_scalar_of_spectrum_near_one {A : Matrix (Fin 2) (Fin 2) ℂ_[p]} (hA : ∀ μ ∈ spectrum ℂ_[p] A, ‖μ - 1‖ < 1) {k : ℕ} (hk : ¬ p ∣ k) {c : ℂ_[p]}
    (h : A ^ k = c • 1) : ∃ c : ℂ_[p], A = c • 1 := by
  have ne := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ_[p] A
  obtain ⟨a, ha⟩ := id ne
  have hc : a ^ k = c := by
    have := spectrum.pow_mem_pow A k ha
    rwa [h, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq] at this
  have a1 := AbsoluteGenusZero.norm_eq_one_of_norm_sub_one_lt (hA a ha)
  have a0 : a ≠ 0 := by
    rintro rfl
    simp at a1
  have e := geom_sum₂_mul (X : ℂ_[p][X]) (C a) k
  have u : IsUnit (aeval A (∑ i ∈ Finset.range k, (X : ℂ_[p][X]) ^ i * C a ^ (k - 1 - i))) := by
    by_contra u
    rw [← spectrum.zero_mem_iff ℂ_[p], spectrum.map_polynomial_aeval_of_nonempty _ _ ne] at u
    obtain ⟨μ, hμ, u⟩ := u
    have e' := congrArg (eval μ) e
    rw [eval_mul, show eval μ _ = 0 from u, zero_mul] at e'
    simp only [eval_sub, eval_pow, eval_X, eval_C] at e'
    have z : ‖μ / a - 1‖ < 1 := by
      rw [show μ / a - 1 = ((μ - 1) + -(a - 1)) / a by field_simp; ring, norm_div, a1, div_one]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hA μ hμ) (by rw [norm_neg]; exact hA a ha))
    have z' := AbsoluteGenusZero.norm_pow_sub_one_eq_of_norm_natCast_eq_one z k (norm_natCast_padicComplex_eq_one hk)
    rw [div_pow, sub_eq_zero.1 e'.symm, div_self (pow_ne_zero _ a0), sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero, div_eq_one_iff_eq a0] at z'
    subst z'
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, geom_sum₂_self] at u
    have := congrArg norm u
    simp [norm_natCast_padicComplex_eq_one hk, a1] at this
  have e' := congrArg (aeval A) e
  simp only [map_mul, map_sub, aeval_X, aeval_C, map_pow (aeval A) X k, map_pow (aeval A) (C a) k] at e'
  rw [← map_pow, hc, h, ← Algebra.algebraMap_eq_smul_one, sub_self, u.mul_right_eq_zero, sub_eq_zero] at e'
  exact ⟨a, e'.trans (Algebra.algebraMap_eq_smul_one a)⟩
theorem commute_sq_of_scalar_on_subgroup_of_spectrum_near_one {G : Type} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) ℂ_[p]) (U : Subgroup G) (hU : U.index ≠ 0)
    (hs : ∀ u ∈ U, ∃ c : ℂ_[p], ρ u = c • 1) (he : ∀ g, ∀ μ ∈ spectrum ℂ_[p] (ρ g), ‖μ - 1‖ < 1) (g h : G) :
    Commute (ρ g ^ 2) (ρ h ^ 2) := by
  let K : Subgroup G := (Subgroup.center (GL (Fin 2) ℂ_[p])).comap ρ.toHomUnits
  have mK : ∀ g, g ∈ K ↔ ∃ c : ℂ_[p], ρ g = c • 1 := fun g => ⟨fun h => by
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 h
    exact ⟨c, hc.symm.trans (by rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal])⟩, fun ⟨c, hc⟩ => tw_center hc⟩
  have : U.FiniteIndex := ⟨hU⟩
  have : K.FiniteIndex := Subgroup.finiteIndex_of_le (H := U) fun u hu => (mK u).2 (hs u hu)
  have hp : IsPGroup p (G ⧸ K) := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
    obtain ⟨e, k, hk, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.FiniteIndex.index_ne_zero (H := K)) p (Fact.out : p.Prime).ne_one
    obtain ⟨c, hc⟩ := (mK _).1 (K.pow_index_mem x)
    rw [hn, pow_mul, map_pow] at hc
    exact ⟨e, by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 ((mK _).2 (scalar_of_pow_scalar_of_spectrum_near_one (he _) hk hc))⟩
  by_cases hg : g ∈ K
  · obtain ⟨c, hc⟩ := (mK g).1 hg
    rw [hc]
    exact (((Commute.one_left _).smul_left c).pow_left 2)
  have : Nontrivial (G ⧸ K) := ⟨g, 1, fun e => hg ((QuotientGroup.eq_one_iff _).1 e)⟩
  have := hp.center_nontrivial
  obtain ⟨⟨q, hq⟩, q1⟩ := exists_ne (1 : Subgroup.center (G ⧸ K))
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K q
  have hz : ¬ ∃ c : ℂ_[p], ρ z = c • 1 := fun e => q1 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 ((mK _).2 e)))
  have k : ∀ x, Commute (ρ z) (ρ x ^ 2) := fun x => by
    have : x * z * (z * x)⁻¹ ∈ K := by
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
      exact Subgroup.mem_center_iff.1 hq _
    obtain ⟨c, hc⟩ := (mK _).1 this
    have e : ρ x * ρ z = c • (ρ z * ρ x) := by
      rw [← map_mul, ← map_mul, ← one_mul (ρ (z * x)), ← smul_mul_assoc, ← hc, ← map_mul, inv_mul_cancel_right]
    refine tw_sq e ?_
    have e' := congrArg Matrix.det e
    simp only [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at e'
    have n : ∀ y, (ρ y).det ≠ 0 := fun y => Matrix.GeneralLinearGroup.det_ne_zero (ρ.toHomUnits y)
    apply mul_right_cancel₀ (mul_ne_zero (n z) (n x))
    linear_combination -e'
  exact tw_comm hz (k g) (k h)
variable {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) {ψ : X.Q →* ℂ_[p]} {β m : ℕ} (h : X.IsCharacterOfSlopeAndLevel ψ β m)
include h
theorem norm_cocycle_le_of_norm_cusps_le {c : X.Q → ℂ_[p]} (cc : Continuous c) (hc : ∀ u v, c (u * v) = c u + ψ u * c v) {M : ℝ}
    (hM : ∀ i, ‖c (X.A.N.S.c i (ofAdd 1))‖ ≤ M) (q : X.Q) : ‖c q‖ ≤ M := by
  have n : ∀ q, ‖ψ q‖ = 1 := fun q => AbsoluteGenusZero.norm_eq_one_of_norm_sub_one_lt (HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := m) (by simp [character_pow_prime_pow_eq_one X h q]))
  exact p0_dn X.A.N.S ⟨⟨⟨{q | ‖c q‖ ≤ M}, fun {a b} (ha : ‖c a‖ ≤ M) (hb : ‖c b‖ ≤ M) => show ‖c _‖ ≤ M by
      rw [hc]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_mul, n, one_mul]))⟩,
      show ‖c 1‖ ≤ M by rw [twistedCocycle_one hc, norm_zero]; exact (norm_nonneg _).trans (hM 0)⟩,
    fun {a} (ha : ‖c a‖ ≤ M) => show ‖c _‖ ≤ M by rwa [twistedCocycle_inv hc, norm_neg, norm_mul, n, one_mul]⟩
    (isClosed_le cc.norm continuous_const) (hM 0) (hM 1) (hM 3) q
theorem exists_inv_conj_hom_preserving_character {d : X.D} (hd : χ (X.M.π (X.A.N.π d)) = 1) : ∃ σ : X.Q →* X.Q, Continuous σ ∧ (∀ q, X.A.N.j (σ q) = d⁻¹ * X.A.N.j q * d⁻¹⁻¹) ∧
    ∀ q, ψ (σ q) = ψ q := by
  obtain ⟨σ, c, e⟩ := exists_continuous_conj_hom_on_fibre X d⁻¹
  exact ⟨σ, c, e, character_conj_eq_of_prime_pow_dvd X h (by simp [hd]) c e⟩
theorem norm_eigenvalue_sub_one_lt_one₂ (hβ : ¬ p ^ m ∣ β) {d : X.D} (hd : χ (X.M.π (X.A.N.π d)) = 1) {T : End ℂ_[p] (X.KernelEigenHomomorphismSpan ψ)}
    (hT : ∀ l (y z : ψ.ker), X.A.N.j z = d * X.A.N.j y * d⁻¹ → (T l).1 z = l.1 y) {μ : ℂ_[p]} (hμ : T.HasEigenvalue μ) : ‖μ - 1‖ < 1 := by
  obtain ⟨l, hl⟩ := hμ.exists_hasEigenvector
  obtain ⟨σ, cσ, e, k⟩ := exists_inv_conj_hom_preserving_character X h hd
  have l1 : ∀ z : ψ.ker, l.1 ⟨σ z, (k z).trans z.2⟩ = μ * l.1 z := fun z => by
    rw [← hT l _ z (by rw [e]; group), hl.apply_eq_smul]
    rfl
  obtain ⟨h1, h2, -, h4⟩ := p0_up X l.2 (X.A.N.S.c 0 (ofAdd 1))
  obtain ⟨q0, -, hq0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (h.1.continuous.sub (continuous_const (y := 1))).norm.continuousOn
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  have r1 : ‖ψ q0 - 1‖ < 1 := HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := m) (by simp [character_pow_prime_pow_eq_one X h q0])
  set r := ‖ψ q0 - 1‖
  have hr : ∀ q, ‖ψ q - 1‖ ≤ r := fun q => hq0 (Set.mem_univ q)
  have it : ∀ n : ℕ, ∃ c : X.Q → ℂ_[p], Continuous c ∧ (∀ u v, c (u * v) = c u + ψ u * c v) ∧ (∀ q, ‖c q‖ ≤ r ^ n * M) ∧
      ∀ y : ψ.ker, c y = (μ - 1) ^ n * ((ψ (X.A.N.S.c 0 (ofAdd 1)) - 1) * l.1 y) := fun n => by
    induction n with
    | zero => exact ⟨_, h1, h2, fun q => by simpa using hM q trivial, fun y => by simpa using h4 y⟩
    | succ n ih =>
      obtain ⟨c, c1, c2, c3, c4⟩ := ih
      have d1 : Continuous fun q => c (σ q) - c q := (c1.comp cσ).sub c1
      have d2 : ∀ u v, c (σ (u * v)) - c (u * v) = c (σ u) - c u + ψ u * (c (σ v) - c v) := fun u v => by
        rw [map_mul, c2, c2, k]; ring
      refine ⟨_, d1, d2, norm_cocycle_le_of_norm_cusps_le X h d1 d2 fun i => ?_, fun y => ?_⟩
      · obtain ⟨q, hq⟩ := X.fix d⁻¹ i
        rw [← e, map_inv, map_inv, map_inv, hd, inv_one, Units.val_one] at hq
        have iv := character_mul_character_inv_eq_one X (ψ := ψ) q
        rw [X.A.N.inj hq, show ∀ x, c (q * x * q⁻¹) - c x = (ψ q - 1) * c x + -((ψ x - 1) * c q) from fun x => by
          rw [c2, c2, twistedCocycle_inv c2, map_mul]; linear_combination (-(ψ x * c q)) * iv]
        have b : ∀ x y, ‖(ψ x - 1) * c y‖ ≤ r ^ (n + 1) * M := fun x y => by
          rw [norm_mul, pow_succ', mul_assoc]
          exact mul_le_mul (hr x) (c3 y) (norm_nonneg _) (norm_nonneg _)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b _ _) (by rw [norm_neg]; exact b _ _))
      · rw [c4 y, show c (σ y) = _ from c4 ⟨σ y, (k y).trans y.2⟩, l1]; ring
  by_contra hn
  obtain ⟨-, θ, h0, -, -, h3⟩ := h
  have ne : ψ (X.A.N.S.c 0 (ofAdd 1)) - 1 ≠ 0 := sub_ne_zero.2 fun e => hβ (h0.dvd_of_pow_eq_one _ (h3.symm.trans e))
  refine hl.2 (Subtype.ext (funext fun y => (mul_eq_zero.1 (norm_le_zero_iff.1 ?_)).resolve_left ne))
  refine ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) r1).mul_const M) fun n => ?_
  obtain ⟨c, -, -, c3, c4⟩ := it n
  refine le_trans ?_ (c3 y)
  rw [c4, norm_mul (_ ^ n), norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (not_lt.1 hn))
theorem conj_operator_unique {d : X.D} (hd : χ (X.M.π (X.A.N.π d)) = 1) {T T' : End ℂ_[p] (X.KernelEigenHomomorphismSpan ψ)}
    (hT : ∀ l (y z : ψ.ker), X.A.N.j z = d * X.A.N.j y * d⁻¹ → (T l).1 z = l.1 y)
    (hT' : ∀ l (y z : ψ.ker), X.A.N.j z = d * X.A.N.j y * d⁻¹ → (T' l).1 z = l.1 y) : T = T' := by
  obtain ⟨σ, -, e, k⟩ := exists_inv_conj_hom_preserving_character X h hd
  ext l z
  have : X.A.N.j z = d * X.A.N.j (σ z) * d⁻¹ := by rw [e]; group
  exact (hT l ⟨σ z, (k z).trans z.2⟩ z this).trans (hT' l ⟨σ z, (k z).trans z.2⟩ z this).symm
end
theorem finiteIndexPartNonscalar_of (p0 : P0) : FiniteIndexPartNonscalar := by
  intro p _ B _ _ _ χ X hp β m ψ Δ U h hβ hΔ hU g hg g' hg' hn
  by_contra hs
  push Not at hs
  have rk := ((p0 p B χ X hp β m).2 ψ h hβ).1
  have : Module.Finite ℂ_[p] (X.KernelEigenHomomorphismSpan ψ) := Module.finite_of_finrank_eq_succ rk
  let G := Δ.comap X.A.N.π.toMonoidHom
  have hG : ∀ d : G, χ (X.M.π (X.A.N.π d)) = 1 := fun d => hΔ _ d.2
  choose T hT using fun d : G => p0_on X h d.1 (by simp [hG d])
  let ρ : G →* End ℂ_[p] (X.KernelEigenHomomorphismSpan ψ) :=
    { toFun := T
      map_one' := conj_operator_unique X h (hG 1) (hT 1) fun l y z e => congrArg l.1 (Subtype.ext (X.A.N.inj (by simpa using e)))
      map_mul' := fun a b => conj_operator_unique X h (hG _) (hT _) fun l y z e => by
        obtain ⟨σ, -, e', k⟩ := exists_inv_conj_hom_preserving_character X h (hG a)
        refine (hT a _ ⟨σ z, (k z).trans z.2⟩ z (by rw [e']; group)).trans (hT b l y _ ?_)
        rw [e', e, Subgroup.coe_mul]; group }
  let E := LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq ℂ_[p] (X.KernelEigenHomomorphismSpan ψ) rk)
  obtain ⟨a, rfl⟩ := X.A.N.surj g
  obtain ⟨b, rfl⟩ := X.A.N.surj g'
  refine hn (T ⟨a, hg⟩) (T ⟨b, hg'⟩) ⟨a, rfl, hT ⟨a, hg⟩⟩ ⟨b, rfl, hT ⟨b, hg'⟩⟩ (E.injective ?_)
  rw [map_mul, map_mul, map_pow, map_pow]
  refine commute_sq_of_scalar_on_subgroup_of_spectrum_near_one (E.toMulEquiv.toMonoidHom.comp ρ) _ (Subgroup.relIndex_comap_ne_zero X.A.N.π.toMonoidHom hU) (fun u hu => ?_) (fun d μ hμ => ?_) ⟨a, hg⟩ ⟨b, hg'⟩
  · obtain ⟨c, d, hd, e⟩ := hs (X.A.N.π u) ⟨hu, u.2⟩
    obtain ⟨q, hq⟩ := (X.A.N.ex (d * u.1⁻¹)).1 (by rw [map_mul, map_inv, hd, mul_inv_cancel])
    have : T u = (ψ q * c) • 1 := conj_operator_unique X h (hG u) (hT u) fun l y z ez => by
      rw [← e l y (MulAut.conjNormal q z) (by rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, hq, ez]; group)]
      show ψ q * c * l.1 z = c * l.1 _
      rw [((p0_mem X).1 l.2).2.2]; ring
    exact ⟨ψ q * c, show E (T u) = _ by rw [this, map_smul, map_one]⟩
  · refine norm_eigenvalue_sub_one_lt_one₂ X h hβ (hG d) (hT d) (End.hasEigenvalue_iff_mem_spectrum.2 ?_)
    rwa [← AlgEquiv.spectrum_eq E]
end ProPGrothendieck.FourPuncturedLine
