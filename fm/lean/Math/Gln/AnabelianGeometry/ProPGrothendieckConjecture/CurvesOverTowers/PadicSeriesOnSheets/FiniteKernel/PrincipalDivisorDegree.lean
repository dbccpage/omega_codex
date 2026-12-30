import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.MainTheorems.Reduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves Finsupp AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped Pointwise Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (U : CurveWithCusps X)
def placeDivisorDegree : (curvePoints₂ U →₀ ℤ) →ₗ[ℤ] ℤ := linearCombination ℤ fun o => if IsPlaceTrivialOnConstants ℚ_[p] o.out then 1 else 0
variable {U} {W : X.ValuationRings} {D : curvePoints₂ U →₀ ℤ} {g : X.Au}
theorem place_out_curvePointOfPlace_iff : IsPlaceTrivialOnConstants ℚ_[p] (curvePointOfPlace U W).out ↔ IsPlaceTrivialOnConstants ℚ_[p] W := by
  obtain ⟨s, -, b⟩ := s3_k.1 (curvePointOfPlace U W).out_eq
  rw [← b, pl_smul_iff, b]
theorem u3_g1 (v : IsPlaceTrivialOnConstants ℚ_[p] W) (n : ℤ) : placeDivisorDegree U (single (curvePointOfPlace U W) n) = n := by simp [placeDivisorDegree, place_out_curvePointOfPlace_iff, v]
theorem u3_g0 (h : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → D (curvePointOfPlace U W) = 0) : placeDivisorDegree U D = 0 := by
  rw [placeDivisorDegree, linearCombination_apply]
  refine Finset.sum_eq_zero fun o _ => ?_
  by_cases v : IsPlaceTrivialOnConstants ℚ_[p] o.out
  · have := h _ v
    rw [curvePointOfPlace, o.out_eq] at this
    simp [this]
  · simp [v]
theorem u3_gm (h : U.NormalisesGroupAndCusps g) : placeDivisorDegree U (D.mapDomain (normalizerActionOnPoints h)) = placeDivisorDegree U D := by
  rw [placeDivisorDegree, linearCombination_mapDomain]
  congr 2
  ext ⟨W⟩
  exact if_congr (place_out_curvePointOfPlace_iff.trans (pl_smul_iff.trans place_out_curvePointOfPlace_iff.symm)) rfl rfl
theorem u3_deg (hp : p ≠ 2) (c : U.C = ∅) {f} (m : f ∈ s3M U) (d : IsDivisorOffCusps U f D) : placeDivisorDegree U D = 0 := by
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing U
  have := isAlgebraic_of_gn gn
  have := isGalois_of_isAlgebraic_ambient (L := M)
  obtain ⟨_, _, _, -⟩ := gn
  have mm : ∀ z ∈ s3M U, ∃ y : M, (y : X.Ω) = z := fun z h =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2 fun γ => h (fixingAutInclusion M γ) (j.ge ((fixingAutInclusion_range M).le ⟨γ, rfl⟩))
  obtain ⟨f, rfl⟩ := mm f m
  choose O hO using fun b : Place (Qb p) M => exists_valuationSubring_extension (algebraMap M X.Ω) b.1
  have ik : ∀ b W, curvePointOfPlace U (O b) = curvePointOfPlace U W ↔ W.comap (algebraMap M _) = b.1 := fun b W => by
    rw [s3_k, j, ← comap_eq_comap_iff_exists_smul_eq, hO]
  have ij : Function.Injective fun b => curvePointOfPlace U (O b) := fun b b' e => Subtype.ext (((ik b _).1 e).symm.trans (hO b'))
  have od : ∀ b, D (curvePointOfPlace U (O b)) = AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b f := fun b => by
    have v := (pl_iff_exists_place_comap_eq₂ (O b)).2 ⟨b, hO b⟩
    obtain ⟨u, a, u0, -⟩ := exists_uniformizer_stabilizer_mem_group U hp v
    obtain ⟨u, rfl⟩ := mm u a.1
    have me : ∀ z : M, (O b).valuation z ≤ 1 ↔ 0 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b z := fun z => by
      rw [ValuationSubring.valuation_le_one_iff, ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, ← hO]; rfl
    have dv : ∀ y z : M, y ≠ 0 → z ≠ 0 → ((O b).valuation y ≤ (O b).valuation z ↔ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b z ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b y) := fun y z y0 z0 => by
      rw [← sub_nonneg (a := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b y), ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_div b y0 z0, ← me, ← div_le_one₀ (zero_lt_iff.2 (by simpa using z0)), ← map_div₀]; rfl
    have lt : ∀ z : M, z ≠ 0 → ((O b).valuation z < 1 ↔ 0 < AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b z) := fun z z0 => by
      have := dv 1 z one_ne_zero z0
      rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_one, OneMemClass.coe_one, map_one] at this
      rw [← not_le, this, not_le]
    have u1 : u ≠ 0 := fun e => u0 (by simp [e])
    have f1 : f ≠ 0 := fun e => d.1 (by simp [e])
    obtain ⟨t, t0, t1⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_ord_eq b 1
    have h1 := (dv t u t0 u1).1 (a.2.2 t (fun s k => mem_Fx_iff_forall_apply_eq.1 (j.le k) t t.2) ((lt t t0).2 (by omega)))
    have h2 := (lt u u1).1 a.2.1
    have h3 := d.2 _ v (by simp [c]) _ a
    rw [← map_zpow₀] at h3
    replace h3 := h3.trans (congrArg (O b).valuation (map_zpow₀ (algebraMap M X.Ω) u _).symm)
    have h4 := (dv f (u ^ D (curvePointOfPlace U (O b))) f1 (zpow_ne_zero _ u1)).1 h3.le
    have h5 := (dv (u ^ D (curvePointOfPlace U (O b))) f (zpow_ne_zero _ u1) f1).1 h3.ge
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_zpow, show AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b u = 1 by omega] at h4 h5
    omega
  have e := u3_g0 (D := D - (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dv (Qb p) f).mapDomain fun b => curvePointOfPlace U (O b)) fun W v => by
    obtain ⟨b, e⟩ := (pl_iff_exists_place_comap_eq₂ (L := M) W).1 v
    rw [← (ik b W).2 e, Finsupp.sub_apply, od, CompatibilityTheory.Finsupp.mapDomain_apply ij, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.principal_divisor_apply_eq_ord, sub_self]
  rw [map_sub, sub_eq_zero] at e
  rw [e, placeDivisorDegree, linearCombination_mapDomain, ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.deg_principal_divisor_eq_zero₂ (k := Qb p) f, linearCombination_apply]
  refine Finsupp.sum_congr fun b _ => ?_
  simp [place_out_curvePointOfPlace_iff, (pl_iff_exists_place_comap_eq₂ (O b)).2 ⟨b, hO b⟩]
variable (U) {Q : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] Q)
def curveMinusPoint : CurveWithCusps X := ⟨U.J, {W | ∃ s ∈ U.J, s • Q = W}, U.lv, by
  rintro W ⟨s, j, rfl⟩
  exact ⟨Pl_smul_valuationSubring v s, fun s' j' => ⟨_, mul_mem j' j, mul_smul ..⟩⟩, {Q}, Set.finite_singleton Q, by
  rintro W ⟨s, j, rfl⟩
  exact ⟨_, inv_mem j, inv_smul_smul ..⟩⟩
def curveMinusPointDivisorSubgroup (hp : p ≠ 2) : AddSubgroup (curvePoints₂ U →₀ ℤ) := s3N (curveMinusPoint U v) hp
variable (Q) in
def degreeZeroCorrection : (curvePoints₂ U →₀ ℤ) →ₗ[ℤ] (curvePoints₂ U →₀ ℤ) := LinearMap.id - (placeDivisorDegree U).smulRight (single (curvePointOfPlace U Q) 1)
variable {U}
theorem degreeZeroCorrection_eq_sub_smul_single : degreeZeroCorrection U Q D = D - placeDivisorDegree U D • single (curvePointOfPlace U Q) 1 := rfl
theorem degreeZeroCorrection_mapDomain (h : U.NormalisesGroupAndCusps g) (e : normalizerActionOnPoints h (curvePointOfPlace U Q) = curvePointOfPlace U Q) : degreeZeroCorrection U Q (D.mapDomain (normalizerActionOnPoints h)) = (degreeZeroCorrection U Q D).mapDomain (normalizerActionOnPoints h) := by
  rw [degreeZeroCorrection_eq_sub_smul_single, degreeZeroCorrection_eq_sub_smul_single, u3_gm, mapDomain_sub, mapDomain_smul, mapDomain_single, e]
variable (hp : p ≠ 2)
theorem u3_mem : D ∈ curveMinusPointDivisorSubgroup U v hp ↔ ∃ f ∈ s3M U, f ≠ 0 ∧ ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → curvePointOfPlace U Q ≠ curvePointOfPlace U W → s3O U W f (D (curvePointOfPlace U W)) :=
  exists_congr fun _ => and_congr_right' (and_congr_right' (forall₂_congr fun _ _ => imp_congr_left (not_congr s3_k.symm)))
theorem u3_le (c : U.C = ∅) (h : D ∈ s3N U hp) : D ∈ curveMinusPointDivisorSubgroup U v hp :=
  h.elim fun f h => (u3_mem v hp).2 ⟨f, h.1, h.2.1, fun W a _ => h.2.2 W a (by simp [c])⟩
theorem u3_iff (c : U.C = ∅) : D ∈ curveMinusPointDivisorSubgroup U v hp ↔ degreeZeroCorrection U Q D ∈ s3N U hp := by
  have t : ∀ W, curvePointOfPlace U Q ≠ curvePointOfPlace U W → degreeZeroCorrection U Q D (curvePointOfPlace U W) = D (curvePointOfPlace U W) := fun W n => by simp [degreeZeroCorrection_eq_sub_smul_single, n.symm]
  rw [u3_mem]
  refine ⟨fun ⟨f, m, f0, h⟩ => ⟨f, m, f0, fun W a b => ?_⟩, fun ⟨f, m, f0, h⟩ => ⟨f, m, f0, fun W a n => t W n ▸ h W a (by simp [c])⟩⟩
  by_cases n : curvePointOfPlace U Q = curvePointOfPlace U W
  swap
  · exact (t W n).symm ▸ h W a n
  obtain ⟨E, d⟩ := s3_ex hp f0 m
  have e := u3_g0 (D := degreeZeroCorrection U Q D - E - single (curvePointOfPlace U Q) ((degreeZeroCorrection U Q D - E) (curvePointOfPlace U Q))) fun W a => by
    by_cases n : curvePointOfPlace U Q = curvePointOfPlace U W
    · simp [n]
    rw [Finsupp.sub_apply, single_eq_of_ne' n, Finsupp.sub_apply, t W n, order_at_place_unique hp a (h W a n) (d.2 W a (by simp [c])), sub_self, sub_self]
  rw [map_sub, map_sub, u3_g1 v, u3_deg hp c m d, degreeZeroCorrection_eq_sub_smul_single, map_sub, map_smul, u3_g1 v, ← degreeZeroCorrection_eq_sub_smul_single, Finsupp.sub_apply, n] at e
  have : degreeZeroCorrection U Q D (curvePointOfPlace U W) = E (curvePointOfPlace U W) := by simp only [smul_eq_mul] at e; omega
  exact this ▸ d.2 W a b
theorem isDivisibleWithFiniteTorsion_quotient_curveMinusPoint {q : ℕ} (pq : q.Prime) : IsDivisibleWithFiniteTorsion q (_ ⧸ curveMinusPointDivisorSubgroup U v hp) := by
  have ne : (curveMinusPoint U v).C.Nonempty := ⟨Q, 1, one_mem _, one_smul _ _⟩
  refine ⟨s3_div hp eulerRankExistsUnique_holds ne pq, ?_⟩
  by_cases k : (curveMinusPoint U v).K = (curveMinusPoint U v).J
  · refine s3_tor (U := curveMinusPoint U v) hp pq.ne_zero ((Set.finite_singleton 0).subset fun l ⟨_, h2, h3⟩ => funext fun s => ?_)
    obtain ⟨H, o, h⟩ := h3 {0} rfl
    by_cases m : s ∈ (curveMinusPoint U v).J
    exacts [h s (sInf_le (s := {H | (curveMinusPoint U v).IsCoveringGroup H}) o (k.ge m)), h2 s m]
  obtain ⟨ρ, hρ, -⟩ := (eulerRankExistsUnique_holds p X hp _ ne).1 k
  have := s3_tor (U := curveMinusPoint U v) hp (pow_ne_zero 1 pq.ne_zero)
    (Set.finite_of_ncard_ne_zero ((hρ q pq 1 _ (curveWithCusps_le_refl _)).trans_ne (pow_ne_zero _ pq.ne_zero)))
  rw [pow_one] at this
  exact this
variable (p) in
omit hp v in
theorem exists_principalDivisor_degree_eq_prime : ∃ E ∈ PrincipalDivisors₃ p, E.degree = p := by
  have n : (a1_S : Rb p) ≠ 0 := fun e => (sub_algebraMap_mem_pow_one_not_mem_pow_two (p := p) ⟨(0, 0), by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩).2 (by rw [e, map_zero]; exact sub_mem (zero_mem _) (zero_mem _))
  obtain ⟨E, e, h⟩ := a1_fac (Ideal.span {(a1_S : Rb p)}) (by simpa)
  refine ⟨E, AddSubgroup.subset_closure ⟨e, _, h⟩, ?_⟩
  rw [← a1_deg E e, h, a1_df n, a1_d]
  have := Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasis' (artinSchreier_monic_and_natDegree (p := p)).1).basis Polynomial.X
  rw [show a1_S = algebraMap (Polynomial (PrimeFieldAlgClosure p)) (Rb p) Polynomial.X from rfl, this]
  simp [-map_pow, artinSchreier_monic_and_natDegree.2]
end ProPGrothendieck.CurvesOverTowers
