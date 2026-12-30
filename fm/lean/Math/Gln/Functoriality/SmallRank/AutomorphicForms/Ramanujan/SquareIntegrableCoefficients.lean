import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.FormAndRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.Clauses
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Bound
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.Statements.Ramanujan.MatrixCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.CasselmanCriterion
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg RamanujanSelberg.GlobalConverseIntegrability
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {S C : Subgroup H} [S.Normal]
  [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
def IsSquareIntegrableOn (S : Subgroup H) [MeasurableSpace S] (c : H → ℂ) : Prop :=
  ∀ ν : Measure S, ν.IsHaarMeasure → MemLp (fun x => c x.1) 2 ν
theorem niceQ : Nice S (IsSquareIntegrableOn S) where
  zero := fun ν _ => MemLp.zero
  add := fun f f' h h' ν hν => (h ν hν).add (h' ν hν)
  smul := fun c f h ν hν => (h ν hν).const_mul c
  cg := fun f f' e h ν hν => by
    have : (fun x : S => f' x.1) = fun x => f x.1 := funext fun x => (e _ x.2).symm
    rw [this]; exact h ν hν
  left := fun s hs f h ν hν => (h ν hν).comp_measurePreserving (measurePreserving_mul_left ν ⟨s, hs⟩)
  conjugation₂ := fun g f h ν hν => by
    have := (h (ν.map (cjS S g)) ((cjS S g).isHaarMeasure_map ν)).comp_of_map (cjS S g).continuous.aemeasurable
    simpa only [Function.comp_def, conjInSubgroup_val] using this
theorem avQ (Co : IsOpen (C : Set H)) (Cc : IsCompact {x : S | x.1 ∈ C}) : IsStableUnderAverages S C (IsSquareIntegrableOn S) := by
  intro T _ _ _ _ _ τ _ α β a b hb f c h ν hν
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have p0 : (0 : ℝ) < 2 := by norm_num
  have q0 : ENNReal.ofReal 2 ≠ 0 := by simp
  have cF : Continuous fun z : S × T => f (α z.2 * z.1 * β z.2) := by fun_prop
  have h1 := (h ν hν).eLpNorm_lt_top
  rw [e2, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top (h ν hν).aestronglyMeasurable,
    ENNReal.toReal_ofReal p0.le] at h1
  rw [memLp_iff, e2]
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top q0 ENNReal.ofReal_ne_top
    cF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).2 ?_
  rw [ENNReal.toReal_ofReal p0.le]
  have m : Measurable fun x : S => ‖f x.1‖ₑ ^ (2 : ℝ) := (c.comp continuous_subtype_val).measurable.enorm.pow_const 2
  calc _ ≤ ∫⁻ x, ∫⁻ t, ‖f (α t * x * β t)‖ₑ ^ (2 : ℝ) ∂τ ∂ν := lintegral_mono fun x => by
        have ms : AEStronglyMeasurable (fun t => f (α t * x * β t)) τ := Continuous.aestronglyMeasurable (by fun_prop)
        have l := eLpNorm_le_eLpNorm_of_exponent_le (μ := τ) (p := 1) (q := ENNReal.ofReal 2) (by simp)
          (f := fun t => f (α t * x * β t))
        rw [eLpNorm_one_eq_lintegral_enorm ms, eLpNorm_eq_lintegral_rpow_enorm_toReal q0 ENNReal.ofReal_ne_top ms,
          ENNReal.toReal_ofReal p0.le] at l
        have := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans l) p0.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one] at this
    _ = ∫⁻ t, ∫⁻ x, ‖f (α t * x * β t)‖ₑ ^ (2 : ℝ) ∂ν ∂τ :=
        lintegral_lintegral_swap (cF.measurable.enorm.pow_const 2).aemeasurable
    _ = ∫⁻ t, ∫⁻ x, ‖f x.1‖ₑ ^ (2 : ℝ) ∂ν ∂τ := lintegral_congr fun t =>
        ((right_inv Co Cc ν (β t) (hb t)).comp (measurePreserving_mul_left ν (α t))).lintegral_comp m
    _ < ⊤ := by simpa using h1
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem squareIntegrable_specialLinear_properties : Nice (SL n v) L2c ∧ IsStableUnderAverages (SL n v) (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) L2c :=
  ⟨niceQ, avQ (SymplecticTransfer.principalCongruenceSubgroupGL_zero (v := v) (ι := Fin n) ▸ SymplecticTransfer.principalCongruenceSubgroupGL_open 0) CoefficientDecayFromExponents.MatrixCoefficientDecay.ker_compact⟩
open SymplecticTransfer in
theorem exists_unitary_form_squareIntegrable_coeff (sm : StrongMultiplicityOneSatake) (n : ℕ) (ψ : G K n → ℂ) (π : Cusp K (Fin n)) (v : Pl K)
    (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (hn : 0 < n) (h : IsCuspForm ψ) (hs : ∀ᶠ u in cofinite, Sat u ψ (satR π u))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (G K n) _ μ] : ∃ B, IsInvariantInnerProduct₂ (π.loc v) B ∧
    ((L2c fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ) → ∀ y y', L2c fun h => B ((π.loc v).π h y) y') := by
  have ha := (LocalHarmonicAnalysis.locAll.1 K n π v).2.1
  obtain ⟨w, hw, w0, o, hP⟩ := avg (v := v) (μ := μ) hn h
  have r1 : rt (finitePlaceEmbedding v 1) w = w := funext fun g => by simp [rt]
  let x : (sg v w).Y := ⟨w, Submodule.subset_span ⟨1, r1⟩⟩
  have m : ∀ a : (sg v w).Y, a.1 ∈ BoundedCuspidalRelatedSpace ψ v := fun a => W_le hw a.2
  let B : (sg v w).Y →ₗ[ℂ] (sg v w).Y →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun a b => QuotientInnerProduct μ a.1 b.1)
    (fun a a' b => B_add h (m a) (m a') (m b)) (fun c a b => B_smul c a.1 b.1)
    (fun a b b' => by
      rw [B_herm, B_herm a.1, B_herm a.1, ← map_add]; exact congrArg _ (B_add h (m b) (m b') (m a)))
    (fun c a b => by
      rw [B_herm, B_herm a.1, smul_eq_mul, ← map_mul]; exact congrArg _ (B_smul c b.1 a.1))
  have u : IsInvariantInnerProduct₂ (sg v w) B := ⟨fun g a b => B_inv h (m a) (m b) g, fun a b => B_herm _ _,
    fun a a0 => B_pos h (m a) fun e => a0 (Subtype.ext e)⟩
  have c : Cyc (sg v w) x := by
    refine Submodule.map_injective_of_injective (WW v w).subtype_injective ?_
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]; rfl
  have o' : IsOpen {g | (sg v w).π g x = x} :=
    (VectorStabilizer₇ (sg v w) x).isOpen_of_mem_nhds (mem_of_superset o fun k hk => Subtype.ext hk)
  obtain ⟨B', u', hB⟩ := main SL_closed hK (fun J hJ => mem_of_superset (hZ hn J hJ) (by
      rintro g ⟨z, h1, ⟨t, rfl⟩, h2⟩; exact ⟨_, h1, sc_center t, h2⟩)) u (fun e => w0 (congrArg Subtype.val e)) c o'
    (satakeLocalComponentProperties_holds K n π v).1 ha (lam sm hn h π hs hw w0 (smooth c o'))
  exact ⟨B', u', fun p => hB _ squareIntegrable_specialLinear_properties.1 (hP _ squareIntegrable_specialLinear_properties.2 p)⟩
end RamanujanModelJacquetExponents
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelWithLevel
open RamanujanSelberg
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def ct (𝔫 : Ideal (𝓞 F)) (v : Pl F) : ℕ := (Associates.mk v.asIdeal).count (Associates.mk 𝔫).factors
def lv (𝔫 : Ideal (𝓞 F)) (v : Pl F) : ℕ := ct 𝔫 v - 1
def PrimeDivisorFinset (𝔫 : Ideal (𝓞 F)) (h : 𝔫 ≠ ⊥) : Finset (Pl F) := (Ideal.finite_factors h).toFinset
theorem mem_primeDivisorFinset {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) {v : Pl F} : v ∈ PrimeDivisorFinset 𝔫 h ↔ v.asIdeal ∣ 𝔫 := by
  simp [PrimeDivisorFinset]
theorem pow_dvd_iff {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) (v : Pl F) (j : ℕ) : v.asIdeal ^ j ∣ 𝔫 ↔ j ≤ ct 𝔫 v := by
  rw [ct, ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 h)
    (Associates.irreducible_mk.2 v.irreducible), ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd]
theorem one_le_ct_of_dvd {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) {v : Pl F} (hv : v.asIdeal ∣ 𝔫) : 1 ≤ ct 𝔫 v :=
  (pow_dvd_iff h v 1).1 (by simpa using hv)
theorem ex_t {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) (v : Pl F) : ∃ t ∈ 𝔫, v.intValuation t = WithZero.exp (-(ct 𝔫 v : ℤ)) := by
  have h1 : ¬ 𝔫 ≤ v.asIdeal ^ (ct 𝔫 v + 1) := fun e => by
    have := (pow_dvd_iff h v _).1 (Ideal.dvd_iff_le.2 e)
    omega
  obtain ⟨t, ht, hn⟩ := SetLike.not_le_iff_exists.1 h1
  have t0 : t ≠ 0 := fun e => hn (e ▸ zero_mem _)
  refine ⟨t, ht, ?_⟩
  have a1 : v.intValuation t ≤ WithZero.exp (-(ct 𝔫 v : ℤ)) := by
    rw [v.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
    exact Ideal.dvd_iff_le.1 ((pow_dvd_iff h v _).2 le_rfl) ht
  have a2 : ¬ v.intValuation t ≤ WithZero.exp (-((ct 𝔫 v + 1 : ℕ) : ℤ)) := by
    rw [v.intValuation_le_pow_iff_dvd, Ideal.dvd_span_singleton]
    exact hn
  have z : v.intValuation t ≠ 0 := v.intValuation_ne_zero t t0
  obtain ⟨a, e⟩ : ∃ a, v.intValuation t = WithZero.exp a := ⟨_, (WithZero.exp_log z).symm⟩
  rw [e, WithZero.exp_le_exp] at a1 a2
  rw [e]
  congr 1
  push_cast at a2
  omega
theorem absNorm_eq {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) : (Ideal.absNorm 𝔫 : ℝ) = ∏ v ∈ PrimeDivisorFinset 𝔫 h, RamanujanSelberg.q v ^ (lv 𝔫 v + 1) := by
  have e := Ideal.finprod_heightOneSpectrum_factorization h
  rw [finprod_eq_prod_of_mulSupport_subset (s := PrimeDivisorFinset 𝔫 h) _ (fun v hv => ?_)] at e
  · conv_lhs => rw [← e]
    rw [map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    have := one_le_ct_of_dvd h ((mem_primeDivisorFinset h).1 hv)
    rw [HeightOneSpectrum.maxPowDividing, map_pow, Nat.cast_pow, lv, Nat.sub_add_cancel this]
    rfl
  · by_contra c
    have c' : ¬ v.asIdeal ∣ 𝔫 := fun d => c (by simpa [PrimeDivisorFinset] using d)
    have : ct 𝔫 v = 0 := by
      by_contra z
      exact c' (by simpa using (pow_dvd_iff h v 1).2 (by omega))
    exact hv (by
      show v.asIdeal ^ ct 𝔫 v = 1
      rw [this, pow_zero])
theorem mem_map {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) (v : Pl F) (x : v.adicCompletionIntegers F)
    (hx : Valued.v (x : v.adicCompletion F) ≤ WithZero.exp (-(ct 𝔫 v : ℤ))) :
    x ∈ 𝔫.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) := by
  obtain ⟨t, ht, e⟩ := ex_t h v
  have c : ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) t : v.adicCompletionIntegers F) : v.adicCompletion F) =
      algebraMap (𝓞 F) (v.adicCompletion F) t := rfl
  have vt : Valued.v ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) t : v.adicCompletionIntegers F) : v.adicCompletion F) =
      WithZero.exp (-(ct 𝔫 v : ℤ)) := by
    have a := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 F) F t)
    rw [HeightOneSpectrum.valuation_of_algebraMap, e] at a
    exact a
  set T : v.adicCompletion F := ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) t : v.adicCompletionIntegers F) : v.adicCompletion F) with hT
  have T0 : T ≠ 0 := fun z => by
    rw [z, map_zero] at vt
    exact WithZero.exp_ne_zero vt.symm
  have hy : Valued.v ((x : v.adicCompletion F) * T⁻¹) ≤ 1 := by
    rw [map_mul, map_inv₀, vt]
    exact mul_inv_le_one_of_le₀ hx zero_le
  let y : v.adicCompletionIntegers F := ⟨(x : v.adicCompletion F) * T⁻¹, hy⟩
  have : x = algebraMap (𝓞 F) (v.adicCompletionIntegers F) t * y := Subtype.ext (by
    show (x : v.adicCompletion F) = T * ((x : v.adicCompletion F) * T⁻¹)
    field_simp)
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ht)
theorem res_zero {v : Pl F} (y : v.adicCompletionIntegers F) (hy : Valued.v (y : v.adicCompletion F) < 1) :
    IsLocalRing.residue _ y = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro u
  obtain ⟨z, hz⟩ := u.exists_right_inv
  have hz' : (y : v.adicCompletion F) * (z : v.adicCompletion F) = 1 := by
    have := congrArg Subtype.val hz
    simpa using this
  have a : Valued.v (y : v.adicCompletion F) * Valued.v (z : v.adicCompletion F) = 1 := by
    rw [← map_mul, hz', map_one]
  have b : Valued.v (z : v.adicCompletion F) ≤ 1 := z.2
  have : Valued.v (y : v.adicCompletion F) * Valued.v (z : v.adicCompletion F) ≤ Valued.v (y : v.adicCompletion F) * 1 :=
    mul_le_mul_right b _
  rw [a, mul_one] at this
  exact absurd hy (not_lt.2 this)
theorem lvl_fix {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) {φ : G F n → ℂ} (hL : HasLevel 𝔫 φ) {v : Pl F} (hv : v.asIdeal ∣ 𝔫)
    (g : GL (Fin n) (v.adicCompletion F)) (hg : ∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(lv 𝔫 v + 1 : ℤ)))
    (x : G F n) : φ (x * finitePlaceEmbedding v g) = φ x := by
  have m1 := one_le_ct_of_dvd h hv
  have e1 : (-((lv 𝔫 v : ℤ) + 1)) = -(ct 𝔫 v : ℤ) := by
    simp only [lv]
    omega
  rw [e1] at hg
  have le1 : WithZero.exp (-(ct 𝔫 v : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have one : ∀ i j, Valued.v ((1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j) ≤ 1 := fun i j => by
    rcases eq_or_ne i j with rfl | t
    · rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne t, map_zero]
      exact zero_le
  have int : ∀ i j, Valued.v (g.val i j) ≤ 1 := fun i j => by
    have : g.val i j = (g.val - 1) i j + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion F)) i j := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le ((hg i j).trans le1.le) (one i j))
  let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun i j => ⟨g.val i j, int i j⟩
  have co : ∀ i j, (((M - 1) i j : v.adicCompletionIntegers F) : v.adicCompletion F) = (g.val - 1) i j := fun i j => by
    rcases eq_or_ne i j with rfl | t
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_eq]
      rfl
    · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne t, Matrix.one_apply_ne t]
      rfl
  have nu := @res_zero F _ _ v
  have hr : (IsLocalRing.residue (v.adicCompletionIntegers F)).mapMatrix M = 1 := by
    have : (IsLocalRing.residue (v.adicCompletionIntegers F)).mapMatrix (M - 1) = 0 := Matrix.ext fun i j => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      exact nu _ (by rw [co]; exact (hg i j).trans_lt le1)
    rwa [map_sub, map_one, sub_eq_zero] at this
  have hdet : IsUnit M.det := by
    by_contra c
    have r0 : IsLocalRing.residue _ M.det = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 c)
    rw [RingHom.map_det, hr, Matrix.det_one] at r0
    exact one_ne_zero r0
  let k : GL (Fin n) (v.adicCompletionIntegers F) := Matrix.GeneralLinearGroup.mk'' M hdet
  have hk : Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k = g := Units.ext (Matrix.ext fun i j => rfl)
  have := hL v k (fun i j => mem_map h v _ (by
    have := co i j
    rw [show (k.val - 1) i j = (M - 1) i j from rfl, co]
    exact hg i j)) x
  rwa [hk] at this
end
end RamanujanModelWithLevel
end CyclicBaseChange
end
end
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
theorem model : Model := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, s.symm, AutomorphicRepresentationsGL.plE s.symm, hT, fun c => ?_,
    fun v => (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s.symm v)).symm, fun f => ?_⟩
  · have := c
    exact .ofRingEquiv s
  obtain ⟨y, hn, hs, hi, hj, ht⟩ := FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := FormCuspidalModel.rel s.symm y
  refine ⟨x, ⟨r.hn.trans hn, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hx P v (hj P v h),
    fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r ((b3 parU jacB).1 _ x T))⟩⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelWithLevel
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open CompletionIsometryTransport
open FormCuspidalModel
def HasCongruenceFixedVectorSucc {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} (ρ : Rp (GLv (Fin n) v)) (l : ℕ) : Prop := ∃ y, y ≠ 0 ∧
  ∀ g : GLv (Fin n) v, (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ρ.π g y = y
theorem v_le_iff {K : Type} [Field K] [NumberField K] {v : Pl K} (x : Fv K v) (m : ℤ) :
    Valued.v x ≤ WithZero.exp m ↔ ‖x‖ ≤ SymplecticTransfer.qv v ^ m := by
  by_cases x0 : x = 0
  · subst x0
    simp [zpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]
  obtain ⟨a, e⟩ : ∃ a, Valued.v x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff (Valued.v)).2 x0)).symm⟩
  rw [SymplecticTransfer.norm_of_val v e, e, WithZero.exp_le_exp, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)]
theorem v_map {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L}
    {c : Fv K v ≃+* Fv L w} (h : IsNormPreservingLocalIso c) {x : Fv K v} {m : ℤ} (hx : Valued.v x ≤ WithZero.exp m) :
    Valued.v (c x) ≤ WithZero.exp m := by
  rw [v_le_iff] at hx ⊢
  have q : SymplecticTransfer.qv v = SymplecticTransfer.qv w := h.q
  rwa [h.nrm, ← q]
theorem fixedVector_level_of_iso {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {ρ ρ' : Rp (GLv (Fin n) v)} {l : ℕ}
    (e : IsIsomorphicRep ρ ρ') (s : HasCongruenceFixedVectorSucc ρ l) : HasCongruenceFixedVectorSucc ρ' l := by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, y0, hy⟩ := s
  exact ⟨e y, fun z => y0 (e.map_eq_zero_iff.1 z), fun g hg => by rw [← he, hy g hg]⟩
theorem fixedVector_level_pullback {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ} {l : ℕ}
    {c : Fv K v ≃+* Fv L w} (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (s : HasCongruenceFixedVectorSucc ρ l) : HasCongruenceFixedVectorSucc (pull c ρ) l := by
  obtain ⟨y, y0, hy⟩ := s
  refine ⟨y, y0, fun g hg => hy (gm c g) fun i j => ?_⟩
  have e : ((gm c g).val - 1) i j = c ((g.val - 1) i j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, AutomorphicRepresentationsGL.Ld.gm_val]
    congr 1
    rcases eq_or_ne i j with rfl | t
    · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne t, Matrix.one_apply_ne t, map_zero]
  rw [e]
  exact v_map h (hg i j)
theorem open_stab {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {v : Pl K} {l : ℕ}
    (h : ∀ g : GLv (Fin n) v, (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) →
      ∀ x, φ (x * finitePlaceEmbedding v g) = φ x) : IsOpen {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g} := by
  let H : Subgroup (GL (Fin n) (v.adicCompletion K)) :=
    { carrier := {k | ∀ g, φ (g * finitePlaceEmbedding v k) = φ g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * finitePlaceEmbedding v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  have : IsOpen (H : Set (GL (Fin n) (v.adicCompletion K))) := by
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    have ev : ∀ i j, ∀ᶠ g : GL (Fin n) (v.adicCompletion K) in 𝓝 1,
        Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ)) := fun i j => by
      have c : Continuous fun g : GL (Fin n) (v.adicCompletion K) => (g.val - 1) i j :=
        ((Units.continuous_val.sub continuous_const).matrix_elem i j)
      have t : Tendsto (fun g : GL (Fin n) (v.adicCompletion K) => (g.val - 1) i j) (𝓝 1) (𝓝 0) := by
        simpa using c.tendsto 1
      filter_upwards [t (Metric.closedBall_mem_nhds (0 : Fv K v) (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) (-(l + 1 : ℤ))))] with g hg
      rw [v_le_iff]
      simpa using hg
    have := eventually_all.2 fun i => eventually_all.2 (ev i)
    filter_upwards [this] with g hg using h g hg
  exact this
theorem fix_of_link {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {π : Cusp K (Fin n)} {v : Pl K} {l : ℕ}
    (hl : Link φ π) (h : ∀ g : GLv (Fin n) v, (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) →
      ∀ x, φ (x * finitePlaceEmbedding v g) = φ x) : HasCongruenceFixedVectorSucc (π.loc v) l := by
  obtain ⟨y, y0, ha⟩ := hl.1 v (open_stab h)
  exact ⟨y, y0, fun g hg => HeckeCosetSatake.ann_one ha g (h g hg)⟩
theorem exists_transport_exponents_and_level {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) {n : ℕ} (π : Cusp K (Fin n))
    (hn : 0 < n) (hu : π.Unitary) : ∃ (π' : Cusp k (Fin n)) (hu' : π'.Unitary),
    ClauseTransportFieldIso.Rel σ (plE σ) (⟨⟨n, π'⟩, hn, hu'⟩ : UC k) (⟨⟨n, π⟩, hn, hu⟩ : UC K) ∧ (∀ P v, JacquetExponentsSatisfy P (π.loc v) → JacquetExponentsSatisfy P (π'.loc (plE σ v))) ∧
      ∀ l v, HasCongruenceFixedVectorSucc (π.loc v) l → HasCongruenceFixedVectorSucc (π'.loc (plE σ v)) l := by
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  have key : ∀ v, (sph (⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩ : UC k) (plE σ v) ↔ sph (⟨⟨n, π⟩, hn, hu⟩ : UC K) v) ∧
      (sph (⟨⟨n, π⟩, hn, hu⟩ : UC K) v → sat (⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩ : UC k) (plE σ v) = sat (⟨⟨n, π⟩, hn, hu⟩ : UC K) v) ∧
      (AutomorphicRepresentationsGL.SCusp (π'.loc (plE σ v)) ↔ AutomorphicRepresentationsGL.SCusp (π.loc v)) ∧ (CasselmanExponentBound₂ (π'.loc (plE σ v)) ↔ CasselmanExponentBound₂ (π.loc v)) ∧
      (∀ P, JacquetExponentsSatisfy P (π.loc v) → JacquetExponentsSatisfy P (π'.loc (plE σ v))) ∧ ∀ l, HasCongruenceFixedVectorSucc (π.loc v) l → HasCongruenceFixedVectorSucc (π'.loc (plE σ v)) l := fun v => by
    obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
    have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
    have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
    refine ⟨both (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I,
      fun _ => ?_, both (fun _ _ => sc_iso) (fun _ _ => sc_iso) (fun _ => sc_pull tp) (fun _ => sc_pull tp.symm) I,
      both (fun _ _ => casselmanExponentBound_of_iso) (fun _ _ => casselmanExponentBound_of_iso) (fun _ => casselmanExponentBound_pullback tp) (fun _ => casselmanExponentBound_pullback tp.symm) I,
      fun P h => jacquetExponentsSatisfy_of_iso I (jacquetExponentsSatisfy_pullback tp h), fun l h => fixedVector_level_of_iso I (fixedVector_level_pullback tp h)⟩
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext t
    exact propext (exists_congr fun α => and_congr_left' (both (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
      (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))
  exact ⟨π', unit_tr σ hu e, ⟨rfl, fun τ => inf_tr σ e τ, fun v => (key v).1, fun v => (key v).2.1,
    fun v => (key v).2.2.1, fun v => (key v).2.2.2.1⟩, fun P v => (key v).2.2.2.2.1 P, fun l v => (key v).2.2.2.2.2 l⟩
theorem dnF {K : Type} [Field K] [NumberField K] (f : Form K) : ∃ (π : Cusp K (Fin f.n)) (hU : π.Unitary),
    (∀ v a, Sat v f.φ a → sph (⟨⟨f.n, π⟩, f.pos, hU⟩ : UC K) v ∧ sat (⟨⟨f.n, π⟩, f.pos, hU⟩ : UC K) v = a) ∧
    (∀ τ l, HasInfinitesimalCharacter τ f.φ l → inf (⟨⟨f.n, π⟩, f.pos, hU⟩ : UC K) τ = l) ∧
    (∀ P v, JacquetExponentsSatisfy₂ P v f.φ → JacquetExponentsSatisfy P (π.loc v)) ∧ (TpR (⟨⟨f.n, π⟩, f.pos, hU⟩ : UC K) → f.Tempered) ∧ Link f.φ π := by
  have hL := hkL
  have sU := satakeLocalComponentProperties_holds
  have lD := linkedFormLocalComparison_holds
  have jE := jacquetContractingOperatorEigenvalueBound_holds
  have iA := exists_adelicModelComparison
  have iB := isoB
  have sD := sanDom
  have iD := isoD
  have bd := bdd
  have s2 := spec2
  have uH := upH
  have cM := quotientMeasurePeterssonProduct_holds
  have tA := temperedAtOfKFiniteVector_holds
  have l2f := l2F
  have l2g := l2G
  have l2i := l2I
  have eZ := halfIntegralExponentsVanish_holds
  obtain ⟨π, hU, hl⟩ := down K f
  have hd := fun v => lD hL sU K f.n f.φ π v hl
  have hI := hl.2
  have hs : ∀ v a, Sat v f.φ a → (π.loc v).Sph ∧ satR π v = a := fun v a h => (hd v).1 a h
  obtain ⟨e, he⟩ := iA K f.n
  obtain ⟨-, hjF, hjR, hjC, -⟩ := iB K f.n e he
  refine ⟨π, hU, hs, hI, fun P v h => jacquetExponentsSatisfy_local_of_form sU hl h, fun hT => ?_, hl⟩
  have hz := eZ K ⟨⟨f.n, π⟩, f.pos, hU⟩ hT.2.2
  obtain ⟨h1, h2, h3⟩ := hT
  have hB : f.Bounds := by
    unfold Form.Bounds
    refine ⟨fun v a h z hz => ?_, fun v i c hi hi' h => ?_, fun τ l h z hz => ?_⟩
    · obtain ⟨hs', ha⟩ := (hd v).1 a h
      exact (h1 v hs').2 z (by show z ∈ satR π v; rw [ha]; exact hz)
    · exact jE K f.n v _ (sU K f.n π v).1.1 (h2 v) i c hi hi' ((hd v).2.2 i c h)
    · exact h3 τ z (by show z ∈ π.inf τ; rw [hI τ l h]; exact hz)
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_, hB⟩
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs _ (finitePlaceEmbedding v) fun φ' B hS => ?_
    simp only [hjF]
    exact l2g l2f sU K f.n φ' π B v hS (h2 v)
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs ℝ
      (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) fun φ' B hS => ?_
    have e1 : ∀ h, e (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw) h) = jR ⟨w, hw⟩ h := hjR ⟨w, hw⟩
    simp only [e1]
    exact (l2i K f.n φ' π B hS).1 ⟨w, hw⟩ (hz.1 ⟨w, hw⟩)
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs ℂ
      (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) fun φ' B hS => ?_
    have e1 : ∀ h, e (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw) h) = jC ⟨w, hw⟩ h := hjC ⟨w, hw⟩
    simp only [e1]
    exact (l2i K f.n φ' π B hS).2 ⟨w, hw⟩ (hz.2 ⟨w, hw⟩)
theorem modelF : ForallTotallyRealOrCM fun F _ _ => ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k ∧
    (∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) ∧ ∀ f : Form F, ∃ (π : Cusp k (Fin f.n)) (hU : π.Unitary),
      FormModel σ pl f ⟨⟨f.n, π⟩, f.pos, hU⟩ ∧ ∀ (v : RamanujanSelberg.Pl F) (l : ℕ), (∀ g : GLv (Fin f.n) v,
        (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → ∀ x, f.φ (x * finitePlaceEmbedding v g) = f.φ x) →
        HasCongruenceFixedVectorSucc (π.loc (pl v)) l := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, s.symm, AutomorphicRepresentationsGL.plE s.symm, hT, fun v => (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport s.symm v)).symm, fun f => ?_⟩
  obtain ⟨y, hU, hs, hi, hj, ht, hl⟩ := dnF f
  obtain ⟨x, hx, r, hjp, hfx⟩ := exists_transport_exponents_and_level s.symm y f.pos hU
  refine ⟨x, hx, ⟨rfl, fun v a h => ?_, fun τ l h => (r.hinf τ).trans (hi τ l h), fun P v h => hjp P v (hj P v h),
    fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r ((b3 parU jacB).1 _ _ T))⟩, fun v l h => hfx l v (fix_of_link hl h)⟩
  obtain ⟨p, e⟩ := hs v a h
  exact ⟨(r.hsph v).2 p, (r.hsat v p).trans e⟩
end RamanujanModelWithLevel
end CyclicBaseChange
end
end
section
open NumberField MeasureTheory Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace RamanujanModelJacquetExponents
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
theorem model2 : ForallTotallyRealOrCM fun F _ _ => ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k), IsTotallyRealOrCM₂ k ∧
    ∀ f : Form F, ∃ (π₀ : Cusp F (Fin f.n)) (π : UC k), (∀ v a, Sat v f.φ a → satR π₀ v = a) ∧
      (∀ P v, JacquetExponentsSatisfy P (π₀.loc v) → JacquetExponentsSatisfy P (π.1.2.loc (pl v))) ∧ (TotallyRealAndCMFunctoriality.Tempered π → f.Tempered) := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  have hT : TotallyRealFunctoriality.IsTotallyRealOrCM₂ i.fieldRange := by
    rcases hF with c | c
    · have := c
      exact Or.inl (.ofRingEquiv s)
    · have := c
      exact Or.inr (GT.Tr.cm_of s.symm)
  refine ⟨i.fieldRange, n2, AutomorphicRepresentationsGL.plE s.symm, hT, fun f => ?_⟩
  obtain ⟨⟨⟨m, π₀⟩, h0, hu⟩, hn, hs, hi, hj, ht⟩ := FormCuspidalModel.dnG f
  obtain ⟨x, r, hx⟩ := FormCuspidalModel.rel s.symm ⟨⟨m, π₀⟩, h0, hu⟩
  obtain ⟨n, φ, pos, cusp⟩ := f
  simp only at hn
  subst hn
  exact ⟨π₀, x, fun v a h => (hs v a h).2, fun P v h => hx P v h, fun T => ht (ClauseTransportFieldIso.temperedCondition_of_rel r ((b3 parU jacB).1 _ x T))⟩
end RamanujanModelJacquetExponents
open RamanujanModelJacquetExponents
theorem ramanujanTemperedOfSquareIntegrableCoefficient_of_finite (p : TemperedOfCongruentAtFinitePlace) : RamanujanTemperedOfSquareIntegrableCoefficient := by
  rintro F _ _ h f hE ⟨v, μ, _, _, hL⟩
  obtain ⟨k, _, pl, tr, m⟩ := model2 F h
  obtain ⟨π₀, π, hs, hj, ht⟩ := m f
  obtain ⟨B, hB, hc⟩ := exists_unitary_form_squareIntegrable_coeff RamanujanSelberg.strongMultiplicityOneSatake_holds f.n f.φ π₀ v μ f.pos f.cusp (hE.mono fun u ⟨a, h⟩ => (hs u a h).symm ▸ h)
  have g := (RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π₀ v).1
  have ad := (LocalHarmonicAnalysis.locAll.1 F f.n π₀ v).2.1
  exact ht (p k tr π ⟨pl v, jacS k π _ (hj _ v (js g ad hB (hc fun ν hν => hL ν hν)))⟩)
theorem temperedOfTemperedAtOnePlace_of_finite (o : TemperedOfTemperedAtFinitePlace) : TemperedOfTemperedAtOnePlace := by
  rintro F _ _ h f hE ⟨v, ψ, hψ, hP, μ, _, _, hL⟩
  obtain ⟨k, _, pl, tr, m⟩ := model2 F h
  obtain ⟨π₀, π, hs, hj, ht⟩ := m f
  obtain ⟨ad, B, hB, hc, -⟩ := RamanujanSelberg.formCoefficientToAllCoefficients_holds RamanujanSelberg.strongMultiplicityOneSatake_holds F f.n ψ π₀ v μ f.pos hψ (by
    filter_upwards [hE, hP] with u ⟨a, h⟩ h2
    exact (hs u a h).symm ▸ h2 a h) inferInstance inferInstance
  have jb := (RamanujanSelberg.casselmanCriterionConverse_holds F f.n v _ B (RamanujanSelberg.satakeLocalComponentProperties_holds F f.n π₀ v).1 ad hB).1 (hc fun ν hν p hp => hL ν hν p hp)
  have jp : JacquetExponentsSatisfy (· ≤ 1) (π₀.loc v) := ⟨SymplecticTransfer.unif v, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, fun i i0 i1 y c hy he => jb i i0 i1 _ UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif y c hy he⟩
  exact ht (o k tr π ⟨pl v, (jacT k π _ (hj _ v jp)).1⟩)
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace L
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open RamanujanModelWithLevel
theorem one_le_prod (s : Multiset ℂ) : 1 ≤ (s.map fun z => 3 + ‖z‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have : (1 : ℝ) ≤ 3 + ‖a‖ := by
      have := norm_nonneg a
      linarith
    exact one_le_mul_of_one_le_of_one_le this ih
theorem one_le_size {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} (h : 𝔫 ≠ ⊥) (l : (F →+* ℂ) → Multiset ℂ) :
    1 ≤ size 𝔫 l := by
  have a : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have b : (1 : ℝ) ≤ Ideal.absNorm 𝔫 := by
    have : Ideal.absNorm 𝔫 ≠ 0 := fun e => h (Ideal.absNorm_eq_zero_iff.1 e)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have c : (1 : ℝ) ≤ ∏ τ, ((l τ).map fun z => 3 + ‖z‖).prod := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : F →+* ℂ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (fun τ _ => one_le_prod (l τ))
    simpa using this
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) c
theorem mono {F : Type} [Field F] [NumberField F] {c c' : ℝ} {𝔫 : Ideal (𝓞 F)} {l : (F →+* ℂ) → Multiset ℂ}
    {a : RamanujanSelberg.Pl F → Multiset ℂ} (h : 𝔫 ≠ ⊥) (hc : c ≤ c') (z : NoZeroNear c' 𝔫 l a) : NoZeroNear c 𝔫 l a := by
  obtain ⟨L, d, e, n⟩ := z
  refine ⟨L, d, e, fun β hβ => n β ?_⟩
  have : c / Real.log (size 𝔫 l) ≤ c' / Real.log (size 𝔫 l) :=
    div_le_div_of_nonneg_right hc (Real.log_nonneg (one_le_size h l))
  linarith
theorem noSiegel (h : NSk) : CyclicBaseChange.NoSiegel := by
  intro n hn
  obtain ⟨c, c0, H⟩ := h n hn
  refine ⟨c, c0, fun F _ _ hF f 𝔫 l a hfn D ht => ?_⟩
  obtain ⟨k, _, σ, pl, tr, hq, m⟩ := modelF F hF
  obtain ⟨π, hU, M, fx⟩ := m f
  obtain ⟨h0, hL, hsat, hinf, hsum⟩ := D
  let P : CF k := cf π f.pos
  let S : Finset (AutomorphicTensorProduct.Pl k) := (PrimeDivisorFinset 𝔫 h0).map pl.toEmbedding
  let lk : AutomorphicTensorProduct.Pl k → ℕ := fun w => lv 𝔫 (pl.symm w)
  have memS : ∀ v : RamanujanSelberg.Pl F, pl v ∈ S ↔ v.asIdeal ∣ 𝔫 := fun v => by
    simp only [S, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact mem_primeDivisorFinset h0
  have sa : ∀ v : RamanujanSelberg.Pl F, ¬ v.asIdeal ∣ 𝔫 → (π.loc (pl v)).Sph ∧ satI {P} (pl v) = a v := fun v hv => by
    have := M.sat v (a v) (hsat v hv)
    refine ⟨this.1, ?_⟩
    rw [satI, Multiset.singleton_bind]
    exact this.2
  let E : (F →+* ℂ) ≃ (k →+* ℂ) :=
    { toFun := fun τ => τ.comp (σ : k →+* F)
      invFun := fun ρ => ρ.comp (σ.symm : F →+* k)
      left_inv := fun τ => by ext; simp
      right_inv := fun ρ => by ext; simp }
  have hi : ∀ τ, π.inf (E τ) = l τ := fun τ => M.inf τ (l τ) (hinf τ)
  obtain ⟨L, ⟨dL, -, eul⟩, nz⟩ := H k tr S lk P hfn hU
    (fun w hw => by
      obtain ⟨v, rfl⟩ := pl.surjective w
      exact (sa v fun d => hw ((memS v).2 d)).1)
    (fun w hw α hα => by
      obtain ⟨v, rfl⟩ := pl.surjective w
      have hv := fun d => hw ((memS v).2 d)
      rw [(sa v hv).2] at hα
      exact ht v hv α hα)
    (fun w hw => by
      obtain ⟨v, rfl⟩ := pl.surjective w
      have e : lk (pl v) = lv 𝔫 v := by simp [lk]
      rw [e]
      exact fx v _ fun g hg x => lvl_fix h0 hL ((memS v).1 hw) g hg x)
    (by
      have := Fintype.sum_equiv E (fun τ => (l τ).sum) (fun ρ => (π.inf ρ).sum) fun τ => by rw [hi]
      exact this.symm.trans hsum)
  refine ⟨L, dL, fun s hs => ?_, fun β hβ => nz β ?_⟩
  · obtain ⟨L', hp, e⟩ := eul s hs
    rw [e, pow_zero, one_mul]
    let Q : {v : RamanujanSelberg.Pl F // ¬ v.asIdeal ∣ 𝔫} ≃ {w // w ∉ S} := pl.subtypeEquiv fun v => not_congr (memS v).symm
    have hp' := (Equiv.hasProd_iff Q).2 hp
    convert hp' using 2 with v
    show _ = (dF (satI {P} (pl v.1)) ((SymplecticTransfer.qv (pl v.1) : ℂ) ^ (-s)))⁻¹
    rw [(sa v.1 v.2).2, hq]
    rfl
  · have d : discr k = discr F := discr_eq_discr_of_ringEquiv _ σ
    have p1 : (∏ w ∈ S, SymplecticTransfer.qv w ^ (lk w + 1)) = Ideal.absNorm 𝔫 := by
      rw [absNorm_eq h0, Finset.prod_map]
      refine Finset.prod_congr rfl fun v _ => ?_
      show SymplecticTransfer.qv (pl v) ^ (lv 𝔫 (pl.symm (pl v)) + 1) = _
      rw [hq, Equiv.symm_apply_apply]
    have p2 : (∏ ρ, ((π.inf ρ).map fun z => 3 + ‖z‖).prod) = ∏ τ, ((l τ).map fun z => 3 + ‖z‖).prod :=
      (Fintype.prod_equiv E _ _ fun τ => by rw [hi]).symm
    show 1 - c / Real.log (|(discr k : ℝ)| * (∏ w ∈ S, SymplecticTransfer.qv w ^ (lk w + 1)) * ∏ ρ, ((π.inf ρ).map fun z => 3 + ‖z‖).prod) < β
    rw [d, p1, p2]
    exact hβ
theorem noSiegel6 (h : CyclicBaseChange.NoSiegel) (r : CyclicBaseChange.RamanujanRankLeSix) : CyclicBaseChange.NoSiegelZeroRankLeSix := by
  obtain ⟨c2, p2, H2⟩ := h 2 (by norm_num)
  obtain ⟨c3, p3, H3⟩ := h 3 (by norm_num)
  obtain ⟨c4, p4, H4⟩ := h 4 (by norm_num)
  obtain ⟨c5, p5, H5⟩ := h 5 (by norm_num)
  obtain ⟨c6, p6, H6⟩ := h 6 (by norm_num)
  refine ⟨min c2 (min c3 (min c4 (min c5 c6))), by simp [*], fun F _ _ hF f 𝔫 l a h2 h6 D => ?_⟩
  have T : f.Tempered := r F hF f h6
  have U : ∀ v : RamanujanSelberg.Pl F, ¬ v.asIdeal ∣ 𝔫 → ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => T.2.2.2.1 v (a v) (D.2.2.1 v hv)
  have h0 := D.1
  have : f.n = 2 ∨ f.n = 3 ∨ f.n = 4 ∨ f.n = 5 ∨ f.n = 6 := by omega
  rcases this with e | e | e | e | e
  · exact mono h0 (by simp) (H2 F hF f 𝔫 l a e D U)
  · exact mono h0 (by simp) (H3 F hF f 𝔫 l a e D U)
  · exact mono h0 (by simp) (H4 F hF f 𝔫 l a e D U)
  · exact mono h0 (by simp) (H5 F hF f 𝔫 l a e D U)
  · exact mono h0 (by simp) (H6 F hF f 𝔫 l a e D U)
end L
end CyclicBaseChange
end
end
