import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.RationalDescent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Main
noncomputable section
open Filter Topology
open PadicHodge (PadicCoeffField Qp Γ)
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {X : Type} {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {s : Γ p}
open Disc Disc.ReciprocityFractions

namespace Rationality₂
variable {g u w r P : X → ℂ_[p]} {c : ℂ_[p]}

variable (p) in
def big : Filter (PadicCoeffField p) := atTop.map fun s : Finset (Qp p) => .adjoin ℚ_[p] s

instance : (big p).NeBot := map_neBot

theorem big_fin : ∀ᶠ E : PadicCoeffField p in big p, FiniteDimensional ℚ_[p] E :=
  eventually_map.2 (.of_forall fun _ => IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x)

theorem big_set {S : Set (Qp p)} (h : S.Finite) : ∀ᶠ E : PadicCoeffField p in big p, S ⊆ E :=
  eventually_map.2 ((eventually_ge_atTop h.toFinset).mono fun _ hs _ hx => IntermediateField.subset_adjoin _ _ (hs (h.mem_toFinset.2 hx)))

attribute [irreducible] big

variable (E) in
theorem big_ge : ∀ᶠ E' in big p, E ≤ E' := by
  obtain ⟨S, h⟩ : E.FG := IntermediateField.essFiniteType_iff.1 inferInstance
  exact (big_set S.finite_toSet).mono fun _ k => h ▸ IntermediateField.adjoin_le_iff.2 k

variable (p) in
def Qb : Subfield ℂ_[p] := (algebraMap (Qp p) ℂ_[p]).fieldRange

theorem big_mem (h : c ∈ Qb p) : ∀ᶠ E in big p, c ∈ CoefficientFieldInCp E :=
  let ⟨t, e⟩ := h; (big_set (Set.finite_singleton t)).mono fun _ k => ⟨t, k rfl, e⟩

theorem mem_Qb_of_isIntegral (h : IsIntegral (Qp p) c) : c ∈ Qb p :=
  minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h))

theorem emb_mem_Qb (τ : Emb p K) (a : K) : τ a ∈ Qb p := mem_Qb_of_isIntegral ((IsIntegral.of_finite ℚ_[p] a).map τ).tower_top

omit [FiniteDimensional ℚ_[p] E] in
theorem zpow_mem_coefficientFieldInCp (h : c ∈ CoefficientFieldInCp E) (n : ℤ) : c ^ n ∈ CoefficientFieldInCp E := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t ^ n, zpow_mem (K := E) ht n, map_zpow₀ _ _ _⟩

variable (K) in
theorem big_emb : ∀ᶠ E in big p, ∀ (τ : Emb p K) a, τ a ∈ CoefficientFieldInCp E := eventually_all.2 fun τ => by
  have b := Module.finBasis ℚ_[p] K
  filter_upwards [eventually_all.2 fun i => big_mem (emb_mem_Qb τ (b i))] with E h a
  rw [← b.sum_repr a, map_sum]
  refine sum_mem fun i _ => ?_
  rw [show τ (b.repr a i • b i) = _ from τ.toLinearMap.map_smul _ _, Algebra.smul_def]
  exact mul_mem ⟨_, E.algebraMap_mem (b.repr a i), (IsScalarTower.algebraMap_apply _ _ _ _).symm⟩ (h i)

variable (E) in
theorem isCompact_coefficientIntegersInCp : IsCompact (CoefficientIntegersInCp E : Set ℂ_[p]) := by
  have := FiniteDimensional.proper ℚ_[p] E
  refine ((isCompact_closedBall (0 : E) 1).image (emb E 1).toLinearMap.continuous_of_finiteDimensional).of_isClosed_subset IsRingOfIntegersOfClosed.closed ?_
  rintro _ ⟨⟨t, ht, rfl⟩, h⟩
  exact ⟨⟨t, ht⟩, mem_closedBall_zero_iff.2 ((norm_emb (emb E 1) _).symm.trans_le h), rfl⟩

theorem big_char {χ : K →*₀ ℂ_[p]} {k} (hχ : HasIntegerWeights χ k) : ∀ᶠ E in big p, ∀ a : K, ‖a‖ = 1 → χ a ∈ CoefficientIntegersInCp E := by
  have := FiniteDimensional.proper ℚ_[p] K
  have pt (a : K) (h : ‖a‖ = 1) : χ a ∈ Qb p ∧ ‖χ a‖ ≤ 1 := by
    have : Tendsto (fun n : ℕ => a ^ n.factorial) atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2
      ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_factorial ((norm_emb (emb K 1) a).trans h))).congr
        fun n => by rw [← norm_emb (emb K 1), map_sub, map_pow, map_one])
    obtain ⟨n, hn⟩ := (this.eventually hχ).exists
    rw [map_pow] at hn
    obtain ⟨t, ht⟩ : χ a ^ n.factorial ∈ Qb p := hn ▸ prod_mem fun τ _ => zpow_mem (emb_mem_Qb τ _) _
    refine ⟨mem_Qb_of_isIntegral (.of_pow n.factorial_pos (ht ▸ isIntegral_algebraMap)), (pow_le_one_iff_of_nonneg (norm_nonneg _) n.factorial_ne_zero).1 ?_⟩
    rw [← norm_pow, hn]
    simp only [algChar, norm_prod, norm_zpow, map_pow, norm_pow, norm_emb, h]; simp
  have := (isCompact_sphere (0 : K) 1).induction_on (p := fun S => ∀ᶠ E in big p, ∀ a ∈ S, χ a ∈ CoefficientFieldInCp E) (by simp)
    (fun _ _ st h => h.mono fun _ h a ha => h a (st ha)) (fun _ _ h k => (h.and k).mono fun _ h a ha => ha.elim (h.1 a) (h.2 a))
    fun a ha => by
      rw [mem_sphere_zero_iff_norm] at ha
      have a0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one ha)
      refine ⟨_, nhdsWithin_le_nhds (((continuous_id.div_const a).tendsto' a 1 (div_self a0)).eventually hχ), ?_⟩
      filter_upwards [big_mem (pt a ha).1, big_emb K] with E h1 h2 b (hb : χ (b / a) = _)
      rw [← div_mul_cancel₀ b a0, map_mul, hb]
      exact mul_mem (prod_mem fun τ _ => zpow_mem_coefficientFieldInCp (h2 τ _) _) h1
  exact this.mono fun E h a ha => ⟨h a (mem_sphere_zero_iff_norm.2 ha), (pt a ha).2⟩

variable (D) in
def alg : Subalgebra (Qp p) (X → ℂ_[p]) where
  carrier := {g | ∀ᶠ E in big p, g ∈ D.holIn (CoefficientFieldInCp E)}
  add_mem' h k := (h.out.and k.out).mono fun _ h => Subring.add_mem _ h.1 h.2
  mul_mem' h k := (h.out.and k.out).mono fun _ h => Subring.mul_mem _ h.1 h.2
  algebraMap_mem' t := (big_mem ⟨t, rfl⟩).mono fun _ => const_mem

theorem alg_hol (h : g ∈ alg D) : g ∈ D.hol := let ⟨_, h⟩ := Eventually.exists h; mem_hol h

theorem mem_alg (h : g ∈ D.holIn (CoefficientFieldInCp E)) : g ∈ alg D :=
  (big_ge E).mono fun E' k => holIn_mono (R := CoefficientFieldInCp E) (R' := CoefficientFieldInCp E') (fun _ ⟨t, ht, e⟩ => ⟨t, k ht, e⟩) h

theorem q_alg (hL : L.IsStd U) {I v} (hv : L.IsBase I v) (τ : Emb p K) : L.q τ ∈ alg L.D := by
  refine (big_emb K).mono fun E hE => Approx.mem fun ρ hρ ε hε => ?_
  have := NormedSpace.noncompactSpace ℚ_[p] K
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hv.zeros.proper ρ hρ).ne_univ
  have S := hL τ
  simp only [Fin.sum_univ_one] at S
  have F := eventually_cofinite.1 ((S (a • v)).summable.tendsto_cofinite_zero.norm.eventually (eventually_le_nhds (b := ε) (by simpa)))
  refine ⟨_, sum_mem (S := L.D.holIn (CoefficientFieldInCp E)) (t := F.toFinset) fun i _ =>
    mul_mem (const_mem (zpow_mem_coefficientFieldInCp (hE τ U.π) (((0 : Fin 1) : ℕ) - i * (1 : ℕ)))) (T_mem 0 (ppow p (U.d τ + U.f * i))), fun x hx => ?_⟩
  rw [Finset.sum_apply]
  refine tail (S x) _ hε.le fun i hi => le_trans ?_ (not_not.1 (mt F.mem_toFinset.2 hi))
  rw [norm_mul, norm_mul, norm_addChar, norm_addChar (L.D.T (a • v) 0)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ (by exact_mod_cast PInvertedNaturals.nonneg _)) (norm_nonneg _)
  rw [ReciprocityFractions.rad_le] at hx
  exact (hx.2 0).trans (le_of_not_ge fun h => ha (ReciprocityFractions.rad_le.2 ⟨hx.1, Fin.forall_fin_one.2 h⟩))

theorem scale (c : ℂ_[p]) : ∃ n : ℕ, p ^ n * c ∈ padicComplexIntegers₄ p :=
  (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ReciprocityFractions.p_lt).mul_const c).norm.eventually (eventually_le_nhds (b := 1) (by simp))).exists

theorem quot (s : D.IsSys fun _ => P) (hP : P ∈ D.holIn (CoefficientIntegersInCp E)) (hu : u ∈ D.holIn (CoefficientFieldInCp E)) (hw : w ∈ D.holIn (CoefficientFieldInCp E)) (hg : g ∈ D.hol)
    (h : g * w - 1 ∈ D.ideal fun _ : Fin 1 => P) :
    ∃ c : ℂ_[p], c ≠ 0 ∧ ∃ r ∈ D.holIn (CoefficientIntegersInCp E), r - c • (g * u) ∈ D.ideal fun _ : Fin 1 => P := by
  have rem {u} (hu : u ∈ D.holIn (CoefficientFieldInCp E)) := s.exists_rem (fun _ => hP) (mem_hol hu) fun a => (scale (D.coeff u a)).imp
    fun n hn => ⟨(CoefficientFieldInCp E).mul_mem (pow_mem (natCast_mem _ p) n) (coeff_mem (isClosed_coefficientFieldInCp E) hu a), hn⟩
  obtain ⟨a, u₀, hu₀, eu⟩ := rem hu
  obtain ⟨b, w₀, hw₀, ew⟩ := rem hw
  obtain ⟨c, g₀, hg₀, eg⟩ := s.exists_rem s.1 hg fun a => scale _
  have sm (n : ℕ) (y : X → ℂ_[p]) : (p : ℂ_[p]) ^ n • y = p ^ n * y := rfl
  have pm {R} (n : ℕ) : (p ^ n : X → ℂ_[p]) ∈ D.holIn R := pow_mem (natCast_mem _ p) n
  rw [sm] at eu ew eg
  obtain ⟨t, ht, y, hy, e⟩ := descend_one (isCompact_coefficientIntegersInCp E) s (pm (b + c)) hw₀ hP hg₀
    (ofEq (sub_mem (add_mem (lmul (mem_hol hw₀) eg) (lmul (mul_mem (pm c) hg) ew)) (lmul (pm (b + c)) h)) (by ring))
  have : t - p ^ c * g ∈ D.ideal fun _ : Fin 1 => P := by
    rw [← inv_smul_smul₀ (pow_ne_zero b (ReciprocityFractions.p_ne (p := p))) (t - _), sm]
    refine lmul (cmem _) (ofEq (sub_mem (lmul (mem_hol ht) (sub_mem (lmul hg ew) (lmul (pm b) h))) (lmul (mul_mem hg (mem_hol hy)) (gen 0))) ?_)
    linear_combination -g * e
  exact ⟨_, pow_ne_zero (a + c) ReciprocityFractions.p_ne, _, mul_mem ht hu₀,
    ofEq (sub_mem (lmul (mem_hol hu₀) this) (lmul (mul_mem (pm c) hg) eu)) (by rw [sm]; ring)⟩

variable (U) in
theorem one_lt : 1 < p ^ U.f := Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt

variable {v : L.X} {Z : L.X → ℂ_[p]}

theorem xi_zero (hZ : Coord U s v Z) (a : K) : lubinTateCoordinateRatio U s Z (a • v) = 0 ↔ ‖a‖ = 1 := by
  have z (a : K) : Z (a • v) = 0 ↔ ‖a‖ < 1 := by simpa only [zero_smul, hZ.zero, sub_zero] using hZ.eq_iff a 0
  have Q := one_lt U
  have e : Z (a • v) * lubinTateCoordinateRatio U s Z (a • v) = 0 ↔ ‖U.π * a‖ < 1 := by
    rw [← z, mul_smul, hZ.smul, lubinTateCoordinateRatio, mul_add, mul_pow_sub_one (by omega), mul_comm]
  rw [mul_eq_zero, z] at e
  refine ⟨fun h => le_antisymm ?_ (not_lt.1 fun k => ?_), fun h => (e.2 (by rw [norm_mul, h, mul_one]; exact U.lt)).resolve_left h.not_lt⟩
  · have := U.max _ (e.1 (.inr h))
    rwa [norm_mul, mul_le_iff_le_one_right (norm_pos_iff.2 U.ne)] at this
  · rw [lubinTateCoordinateRatio, (z a).2 k, zero_pow (by omega), add_zero] at h
    exact U.ne ((map_eq_zero _).1 h)

theorem big_mor (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) (hv : L.IsBase (fun _ => emb K s) v) :
    ∀ᶠ E in big p, ∀ a : K, L.D.IsMor L.D (CoefficientIntegersInCp E) (a • ·) := by
  filter_upwards [big_fin, big_set (Polynomial.finite_setOf_isRoot (FiniteField.X_pow_card_sub_X_ne_zero (Qp p) (one_lt U)))] with E _ h
  exact smul_mor hL two hv fun t ht => h (by simp [ht])

open Polynomial in
theorem xi_poly (hZ : Coord U s v Z) (N : ℕ) : ∃ G : Polynomial (Qp p), G.natDegree ≠ 0 ∧ ∀ x, lubinTateCoordinateRatio U s Z (U.π ^ N • x) = aeval (Z x) G := by
  obtain ⟨t, ht⟩ := emb_mem_Qb (emb K s) U.π
  have Q := one_lt U
  induction N with
  | zero =>
    exact ⟨.C t + .X ^ (p ^ U.f - 1), by rw [natDegree_C_add, natDegree_X_pow]; omega,
      fun x => by simp only [pow_zero, one_smul, map_add, aeval_C, map_pow, aeval_X, ht, lubinTateCoordinateRatio]⟩
  | succ N ih =>
    obtain ⟨G, G0, hG⟩ := ih
    refine ⟨G.comp (.C t * .X + .X ^ p ^ U.f), ?_, fun x => ?_⟩
    · rw [natDegree_comp, natDegree_add_eq_right_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by rwa [natDegree_X_pow, natDegree_X])),
        natDegree_X_pow]
      exact mul_ne_zero G0 (by omega)
    · rw [pow_succ, mul_smul, hG, hZ.smul, aeval_comp]
      simp only [map_add, map_mul, aeval_C, map_pow, aeval_X, ht]

open Polynomial in
theorem step (hZ : Coord U s v Z) (mor : ∀ᶠ E in big p, ∀ a : K, L.D.IsMor L.D (CoefficientIntegersInCp E) (a • ·)) {Ψ : K → ℂ_[p]} (hΨ : IsSchwartz Ψ)
    (hq : ∀ a, Ψ a ∈ Qb p) (n : ℕ) : ∃ e ∈ alg L.D, IsSeparableRootModulo L.D (fun _ => lubinTateCoordinateRatio U s Z ^ n) e ∧ ∀ a : K, ‖a‖ = 1 → e (a • v) = Ψ a := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : K) 1) hΨ.1.isOpen_fiber fun a _ => Set.mem_iUnion.2 ⟨Ψ a, rfl⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one δ0 U.lt
  obtain ⟨G, G0, hG⟩ := xi_poly hZ N
  have G0 : G ≠ 0 := by rintro rfl; simp at G0
  have π0 := pow_ne_zero N U.ne
  obtain ⟨Y, hY, YG, YΨ⟩ : ∃ Y ∈ alg L.D, (∀ x, lubinTateCoordinateRatio U s Z x = aeval (Y x) G) ∧ ∀ a b : K, ‖a‖ = 1 → Y (b • v) = Y (a • v) → Ψ b = Ψ a := by
    refine ⟨fun x => Z ((U.π ^ N)⁻¹ • x), (mor.and (mem_alg (holIn_mono inf_le_left hZ.mem))).mono
      fun _ h => ((h.1 _).mono inf_le_left).comp_mem h.2, fun x => by rw [← hG, smul_inv_smul₀ π0], fun a b ha h => ?_⟩
    obtain ⟨c, hc⟩ := hδ a (mem_sphere_zero_iff_norm.2 ha)
    simp only [smul_smul] at h
    rw [hZ.eq_iff, ← mul_sub, norm_mul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 π0), norm_pow] at h
    exact (hc (mem_ball_iff_norm.2 (h.trans hN))).trans (hc (Metric.mem_ball_self δ0)).symm
  choose ψ hψ using hq
  obtain ⟨H, S, ⟨B, hB⟩, hH⟩ := hermite (pow_ne_zero (n + 1) G0) fun y => ψ (Function.invFun (fun a : K => Y (a • v)) (algebraMap _ _ y))
  have m (H : Polynomial (Qp p)) : aeval Y H ∈ alg L.D := Algebra.adjoin_le (Set.singleton_subset_iff.2 hY) (aeval_mem_adjoin_singleton _ Y)
  refine ⟨_, m H, ⟨S.map ⟨_, (algebraMap (Qp p) ℂ_[p]).injective⟩, mem_one.2 ⟨_, alg_hol (m (G * B)), funext fun x => ?_⟩⟩, fun a ha => ?_⟩
  · have := congrArg (aeval (Y x)) hB
    simp only [map_prod, map_sub, aeval_C, map_mul, map_pow] at this
    simp only [Finset.prod_map, Function.Embedding.coeFn_mk, aeval_pi_apply₂, this, Pi.mul_apply, Pi.pow_apply, YG, map_mul]; ring
  · have z := (xi_zero hZ a).2 ha
    rw [YG] at z
    obtain ⟨y, hy⟩ := mem_Qb_of_isIntegral (IsAlgebraic.isIntegral ⟨G, G0, z⟩)
    rw [← hy, aeval_algebraMap_apply_eq_algebraMap_eval, _root_.map_eq_zero] at z
    rw [aeval_pi_apply₂, ← hy, aeval_algebraMap_apply_eq_algebraMap_eval, hH y (by simp [z]), hψ, hy]
    exact YΨ _ _ ha (Function.invFun_eq (f := fun a : K => Y (a • v)) ⟨a, rfl⟩)

theorem xi_sys (hZ : Coord U s v Z) (n : ℕ) : L.D.IsSys fun _ => lubinTateCoordinateRatio U s Z ^ n :=
  (sys_add (hZ.sys.pow fun _ => p ^ U.f - 1) ((norm_emb (emb K s) _).trans_lt U.lt)).pow fun _ => n

variable {χ : K →*₀ ℂ_[p]} {k : Emb p K → ℤ}

theorem fixed {I} (ok : L.FractionHypotheses I v (onUnits (smooth χ k)) k) {a : K} (ha : ‖a‖ = 1) :
    χ a • L.act a (L.frac I v (onUnits (smooth χ k)) k) = L.frac I v (onUnits (smooth χ k)) k := by
  have a0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one ha)
  have : (fun x => onUnits (smooth χ k) (a * x)) = (algChar k a * (χ a)⁻¹) • onUnits (smooth χ k) := by
    ext x
    simp only [onUnits, norm_mul, ha, one_mul, Pi.smul_apply, smul_eq_mul, smooth, map_mul, LF.algChar_mul, inv_div]
    split_ifs <;> ring
  rw [ok.act_frac a0, this, ok.frac_smul, mul_smul, inv_smul_smul₀ (LF.algChar_ne k a0), smul_inv_smul₀ ((map_ne_zero χ).2 a0)]

theorem symbol (hZ : Coord U s v Z) (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K)
    (ok : L.FractionHypotheses (fun _ => emb K s) v (onUnits (smooth χ k)) k) {z : ArtinSoluble.P.Roots p} {ω} (hω : L.D.IsPeriod z (CompletedUnramifiedField p K) (lubinTateCoordinateRatio U s Z) v ω)
    (hχ : HasIntegerWeights χ k) {n : ℕ} (hk : k (emb K s) = n) (hn : n ≠ 0) : ∃ u ∈ alg L.D, ∃ w ∈ alg L.D, ∃ t ∈ L.D.hol,
    t * w - 1 ∈ L.D.ideal (fun _ : Fin 1 => lubinTateCoordinateRatio U s Z ^ n) ∧
    L.frac (fun _ => emb K s) v (onUnits (smooth χ k)) k = L.D.mul (t * u) (L.D.inv fun _ => lubinTateCoordinateRatio U s Z ^ n) ∧
    (t * u) v ≠ 0 ∧ (∏ τ, L.per z v τ ^ k τ) * (t * u) v = ω ^ n := by
  have hv := ok.base
  obtain ⟨A, hA, qA, A0⟩ := hZ.log
  have pe : L.per z v (emb K s) = A v * ω := by
    have := hω.mul (holIn_mono (by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact LF.emb_mem_Wf (emb K s) ⟨a, ha⟩) hA)
    rw [← qA] at this
    exact (L.isPeriod_per z this.eq_zero).unique this
  obtain ⟨e, he, sep, ev⟩ := step hZ (big_mor hL two hv) ok.schwartz (fun a => by
    unfold onUnits; split_ifs with ha
    · obtain ⟨E, h⟩ := (big_char hχ).exists
      exact inv_mem (div_mem ((h a ha).1.imp fun _ => And.right) (prod_mem fun τ _ => zpow_mem (emb_mem_Qb τ _) _))
    · exact zero_mem _) n
  have e1 : e v = 1 := by simpa [onUnits, smooth, algChar] using ev 1 norm_one
  have q0 τ (h : τ ∈ ({emb K s}ᶜ : Finset _)) := hv.ne τ (by simpa using h)
  have D := ok.toDisc
  have im := Finset.image_const (Finset.univ_nonempty (α := Fin 1)) (emb K s)
  simp only [Cover.frac, hk, Int.toNat_natCast, qA, mul_pow, im] at D ⊢
  have hA := pow_mem (mem_alg hA) n
  have z (a : K) : (lubinTateCoordinateRatio U s Z ^ n) (a • v) = 0 ↔ ‖a‖ = 1 := (pow_eq_zero_iff hn).trans (xi_zero hZ a)
  obtain ⟨t, ht, t1, eq⟩ := frac_one D (xi_sys hZ n) (alg_hol hA) (alg_hol he) sep (fun a ha => by
    rw [z] at ha
    refine ⟨mul_ne_zero (pow_ne_zero n (A0 a ha)) (D.ne a ?_), ev a ha⟩
    have a0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one ha)
    rw [onUnits, if_pos ha]; exact inv_ne_zero (div_ne_zero ((map_ne_zero χ).2 a0) (LF.algChar_ne k a0)))
    fun a ha => if_neg (mt (z a).2 ha)
  refine ⟨_, ?_, _, ?_, t, ht, t1, eq, ?_⟩
  · exact mul_mem he (prod_mem fun τ _ => pow_mem (q_alg hL hv τ) _)
  · exact mul_mem hA (prod_mem fun τ _ => pow_mem (q_alg hL hv τ) _)
  have t1 := sub_eq_zero.1 (vanish t1 fun _ => (z 1).2 norm_one)
  simp only [one_smul, Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Finset.prod_apply, e1, one_mul,
    Fintype.prod_eq_mul_prod_compl (emb K s), hk, Int.toNat_neg_natCast, pow_zero, zpow_natCast, pe] at t1 ⊢
  refine ⟨mul_ne_zero (left_ne_zero_of_mul_eq_one t1) (Finset.prod_ne_zero_iff.2 fun τ h => pow_ne_zero _ (q0 τ h)), ?_⟩
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (g := fun τ => L.q τ v ^ (k τ).toNat) fun τ h => by
    rw [L.per_of_ne (q0 τ h)]; simp only [← zpow_natCast, ← zpow_add₀ (q0 τ h)]; congr 1; omega]
  linear_combination ω ^ n * t1
end Rationality₂

open Rationality₂ in
theorem Coord.exists_rational {v Z} (hZ : Coord U s v Z) (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) (hv : L.IsBase (fun _ => emb K s) v)
    {z : P.Roots p} {ω} (hω : L.D.IsPeriod z (CompletedUnramifiedField p K) (lubinTateCoordinateRatio U s Z) v ω) {χ : K →*₀ ℂ_[p]} {k} (hχ : HasIntegerWeights χ k) {n : ℕ} (hk : k (emb K s) = n) (hn : 1 ≤ n) :
    ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E'), E ≤ E' ∧ ∃ r ∈ L.D.holIn (CoefficientIntegersInCp E'), r v ≠ 0 ∧
      L.F z (fun _ => emb K s) v χ k = (ω ^ n / r v) • L.D.mul r (L.D.inv fun _ => lubinTateCoordinateRatio U s Z ^ n) ∧
      ∀ a : K, ‖a‖ = 1 → χ a ∈ CoefficientIntegersInCp E' ∧ ∃ h ∈ L.D.holIn (CoefficientIntegersInCp E'), ∀ x,
        χ a * r (a • x) * lubinTateCoordinateRatio U s Z x ^ n - r x * lubinTateCoordinateRatio U s Z (a • x) ^ n = lubinTateCoordinateRatio U s Z x ^ n * lubinTateCoordinateRatio U s Z (a • x) ^ n * h x := by
  have ok := hv.fractionHypotheses_smooth hχ fun _ => by omega
  obtain ⟨u, hu, w, hw, t, ht, t1, eq, ne, val⟩ := symbol hZ hL two ok hω hχ hk (by omega)
  refine Eventually.exists (f := big p) ?_
  filter_upwards [big_fin, big_ge E, big_ge (K.map s.toAlgHom), big_char hχ, big_mor hL two hv,
    show ∀ᶠ E in big p, _ from hu, show ∀ᶠ E in big p, _ from hw] with E' fin le hK ch mor hu hw
  have hK : CoefficientIntegersInCp (K.map s.toAlgHom) ≤ CoefficientIntegersInCp E' := fun _ ⟨⟨t, ht, e⟩, h⟩ => ⟨⟨t, hK ht, e⟩, h⟩
  have hπ : emb K s U.π ∈ CoefficientIntegersInCp E' := hK ⟨⟨_, ⟨_, U.π.2, rfl⟩, rfl⟩, (norm_emb _ _).trans_le U.lt.le⟩
  have hP : lubinTateCoordinateRatio U s Z ^ n ∈ L.D.holIn (CoefficientIntegersInCp E') := pow_mem (add_mem (const_mem hπ) (pow_mem (holIn_mono hK hZ.mem) _)) n
  have S := Rationality₂.xi_sys hZ n
  obtain ⟨c, c0, r, hr, e⟩ := quot S hP hu hw ht t1
  have tu := mul_mem ht (mem_hol hu)
  have rv : r v = c * (t * u) v := sub_eq_zero.1 (vanish e fun _ => (pow_eq_zero_iff (by omega)).2 hω.eq_zero)
  rw [← mul_eq_iff S (mem_hol hr) (smul_mem_hol c tu), mul_smul_left S.isFin c tu, ← eq] at e
  refine ⟨fin, le, r, hr, rv ▸ mul_ne_zero c0 ne, ?_, fun a ha => ⟨ch a ha, ?_⟩⟩
  · rw [e, smul_smul, rv, ← val, mul_div_mul_right _ _ ne, div_mul_cancel₀ _ c0]; rfl
  have ad := L.isAdic (norm_ne_zero_iff.1 (ne_zero_of_eq_one ha))
  have S' := ad.isSys S
  have hr' := (mor a).comp_mem hr
  have hP' := (mor a).comp_mem hP
  have := cross S S' (smul_mem_hol (χ a) (mem_hol hr')) (mem_hol hr) (by
    rw [mul_smul_left S'.isFin _ (mem_hol hr'), ← ad.pull_inv S, ← S.isFin.pull_mul ad (mem_hol hr), e, map_smul, smul_comm]
    exact congrArg (c • ·) (fixed ok ha))
  obtain ⟨_, -, h, hh, q⟩ := descend_one (isCompact_coefficientIntegersInCp E') (sys_mul S S')
    (sub_mem (mul_mem (mul_mem (const_mem (ch a ha)) hr') hP) (mul_mem hr hP')) (zero_mem _) (mul_mem hP hP') (zero_mem _)
    (by rw [zero_mul, sub_zero]; exact this)
  rw [zero_mul, zero_add] at q
  exact ⟨h, hh, congrFun q⟩

end ArtinSoluble.C.Rec.Leg
