import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.Statements.CuspForms.FunctionForm
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.InvariantForm
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
def StrongMultiplicityOneSatake : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)), 0 < n →
  (∀ᶠ v in cofinite, satR π v = satR π' v) → ∀ v, IsIsomorphicRep (π.loc v) (π'.loc v) ∧ ((π.loc v).Sph ↔ (π'.loc v).Sph) ∧ satR π v = satR π' v
def Cpt {k : Type} [Field k] [TopologicalSpace k] {n : ℕ} (c : GL (Fin n) k → ℂ) : Prop :=
  HasCompactSupport fun x : (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker => c x.1
def IsInvariantInnerProduct₂ {H : Type} [Group H] (ρ : Rp H) (B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ) : Prop := (∀ g a b, B (ρ.π g a) (ρ.π g b) = B a b) ∧
  (∀ a b, B a b = conj (B b a)) ∧ ∀ a, a ≠ 0 → 0 < (B a a).re
def CasselmanCriterionConverse : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (v : Pl K) (ρ : Rp (GLv (Fin n) v)) B, ρ.Good → SymplecticTransfer.Admis ρ.π →
  IsInvariantInnerProduct₂ ρ B → ((∀ y y', L2e fun h => B (ρ.π h y) y') → CasselmanExponentBound₂ ρ) ∧ ((∀ y y', Cpt fun h => B (ρ.π h y) y') → AutomorphicRepresentationsGL.SCusp ρ)
def FormCoefficientToAllCoefficients : Prop := StrongMultiplicityOneSatake → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ψ : G K n → ℂ) (π : Cusp K (Fin n)) (v : Pl K)
  (μ : Measure (G K n ⧸ RationalTimesCentre K n)), 0 < n → IsCuspForm ψ → (∀ᶠ u in cofinite, Sat u ψ (satR π u)) → IsProbabilityMeasure μ →
  SMulInvariantMeasure (G K n) _ μ → SymplecticTransfer.Admis (π.loc v).π ∧ ∃ B, IsInvariantInnerProduct₂ (π.loc v) B ∧
    ((L2e fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ) → ∀ y y', L2e fun h => B ((π.loc v).π h y) y') ∧
    ((Cpt fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ) → ∀ y y', Cpt fun h => B ((π.loc v).π h y) y')
def JacquetTemperedOfCasselmanBound : Prop := (∀ (k : Fld) [NumberField k] (π : UC k) (v : Pl k), CasselmanExponentBound₂ (π.1.2.loc v) → SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) ∧
  ∀ (K : Type) [Field K] [NumberField K] (π : UC K) (v : Pl K), CasselmanExponentBound₂ (π.1.2.loc v) → sph π v → TpV π v
def FunctionFormSatakeComparison : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : G K n → ℂ),
  (∀ v a, CuspidalFunctoriality.SatakeVec φ v a ↔ Sat v φ a) ∧
  (CuspidalFunctoriality.IsCuspForm φ ↔ 0 < n ∧ IsCuspForm φ ∧ ∀ᶠ v in cofinite, ∃ a, Sat v φ a)
def LocalSLCoefficientComparison : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (ψ : G K n → ℂ), IsCuspForm ψ →
  let T : CuspidalFunctoriality.Place K → Prop := fun p => letI : MeasurableSpace (CuspidalFunctoriality.LocalSLInAdelic n p) := borel _
    ∃ c, CuspidalFunctoriality.IsCoeff ψ c ∧ ∃ ν : Measure (CuspidalFunctoriality.LocalSLInAdelic n p), ν.IsHaarMeasure ∧
      ∀ r : ℝ, 2 < r → MemLp (fun x : CuspidalFunctoriality.LocalSLInAdelic n p => c x) (ENNReal.ofReal r) ν
  (∀ v, HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) ψ ↔ T (.inr v)) ∧ (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) ψ ↔ T (.inl w)) ∧
  (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) ψ ↔ T (.inl w)) ∧
  ∀ v c, CuspidalFunctoriality.IsCoeff ψ c → HasCompactSupport (fun x : CuspidalFunctoriality.LocalSLInAdelic n (.inr v) => c x) →
    ∃ μ : Measure (G K n ⧸ RationalTimesCentre K n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G K n) _ μ ∧
      Cpt fun h => ∫ y, ψ (y.out⁻¹ * finitePlaceEmbedding v h) * star (ψ y.out⁻¹) ∂μ
def AllRepresentationClauses : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], R2 F ∧ R3' F ∧ R4 F ∧ R5 F ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], (∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra K L]
    [IsScalarTower F K L] [IsGalois F L], Group.IsSolvable (L ≃ₐ[F] L) → R3 K) ∧ (IsTotallyReal K ∨ IsCMField K → R1 F K ∧ R6 F K)
def FunctionFormOfClauses : Prop := FunctionFormSatakeComparison → LocalSLCoefficientComparison → StrongMultiplicityOneSatake → CasselmanCriterionConverse → FormCoefficientToAllCoefficients → JacquetTemperedOfCasselmanBound → DnF → Up → IsobaricSumRealization → RkL → Rks → AllRepresentationClauses → CuspidalFunctoriality.TheoremC
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace FiniteInfinitePlaceEmbedding
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ψ : G K n → ℂ}

theorem blockScalarDiagonal_eq_scalar (z : (Ad K)ˣ) : blockScalarDiagonal n z = GeneralLinearGroup.scalar (Fin n) z := Units.ext (by
  show diagonal (fun a : Fin n => if a.val < n then (z : Ad K) else 1) = Matrix.scalar (Fin n) z.1
  rw [Matrix.scalar_apply]
  congr 1
  funext a
  simp [a.2])

theorem blockScalarDiagonal_mul_adelic (z w : (Ad K)ˣ) : (blockScalarDiagonal n (z * w) : G K n) = blockScalarDiagonal n z * blockScalarDiagonal n w := by
  simp only [blockScalarDiagonal_eq_scalar, map_mul]

theorem blockScalarDiagonal_one_adelic : (blockScalarDiagonal n (1 : (Ad K)ˣ) : G K n) = 1 := by
  simp only [blockScalarDiagonal_eq_scalar, map_one]

theorem cen_le (h : IsCuspForm ψ) (z : (Ad K)ˣ) (c : ℂ) (hc : ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) : ‖c‖ ≤ 1 := by
  by_contra hlt
  have hlt : 1 < ‖c‖ := not_le.1 hlt
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 0 := by
    by_contra hn
    exact h.ne (funext fun a => not_not.1 (fun e => hn ⟨a, e⟩))
  obtain ⟨C, hC⟩ := h.bdd
  have hp : ∀ m : ℕ, ψ (blockScalarDiagonal n (z ^ m) * a) = c ^ m * ψ a := fun m => by
    induction m with
    | zero => simp [blockScalarDiagonal_one_adelic]
    | succ m ih =>
      rw [pow_succ', blockScalarDiagonal_mul_adelic, mul_assoc, hc, ih, pow_succ']
      ring
  have hpos : 0 < ‖ψ a‖ := norm_pos_iff.2 ha
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖ψ a‖) hlt
  have := hC (blockScalarDiagonal n (z ^ m) * a)
  rw [hp, norm_mul, norm_pow] at this
  exact absurd ((div_lt_iff₀ hpos).1 hm) (not_lt.2 this)

theorem cen_norm (h : IsCuspForm ψ) (z : (Ad K)ˣ) (c : ℂ) (hc : ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) : ‖c‖ = 1 := by
  obtain ⟨c', hc'⟩ := h.cen z⁻¹
  obtain ⟨a, ha⟩ : ∃ a, ψ a ≠ 0 := by
    by_contra hn
    exact h.ne (funext fun a => not_not.1 (fun e => hn ⟨a, e⟩))
  have e : c' * c = 1 := by
    have e1 : ψ a = c' * c * ψ a := by
      have := hc' (blockScalarDiagonal n z * a)
      rw [← mul_assoc, ← blockScalarDiagonal_mul_adelic, inv_mul_cancel, blockScalarDiagonal_one_adelic, one_mul, hc] at this
      rw [mul_assoc]; exact this
    exact mul_right_cancel₀ ha (by rw [← e1, one_mul])
  have h1 := cen_le h z c hc
  have h2 := cen_le h _ c' hc'
  have e2 : ‖c'‖ * ‖c‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg c, norm_nonneg c']

def Zs (ψ : G K n → ℂ) : Subgroup (G K n) where
  carrier := {z | ∀ a b, ψ (z * a) * star (ψ (z * b)) = ψ a * star (ψ b)}
  one_mem' := fun a b => by simp
  mul_mem' := fun {z w} hz hw a b => by
    rw [mul_assoc, mul_assoc]
    exact (hz _ _).trans (hw _ _)
  inv_mem' := fun {z} hz a b => (hz (z⁻¹ * a) (z⁻¹ * b)).symm.trans (by simp)

theorem ZG_le_Zs_of_isCuspForm (h : IsCuspForm ψ) : RationalTimesCentre K n ≤ Zs ψ := sup_le
  (by rintro _ ⟨γ, rfl⟩ a b; rw [h.inv, h.inv])
  (by
    rintro _ ⟨z, rfl⟩ a b
    obtain ⟨c, hc⟩ := h.cen z
    have e : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, cen_norm h z c hc]
      simp
    rw [← blockScalarDiagonal_eq_scalar, hc, hc, star_mul']
    linear_combination (ψ a * star (ψ b)) * e)

def co (ψ : G K n → ℂ) (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (x : G K n) : ℂ :=
  ∫ y, ψ (y.out⁻¹ * x) * star (ψ y.out⁻¹) ∂μ

theorem f_well (h : IsCuspForm ψ) (x g : G K n) :
    ψ ((QuotientGroup.mk g : G K n ⧸ RationalTimesCentre K n).out⁻¹ * x) * star (ψ (QuotientGroup.mk g : G K n ⧸ RationalTimesCentre K n).out⁻¹) =
      ψ (g⁻¹ * x) * star (ψ g⁻¹) := by
  obtain ⟨z, e⟩ := QuotientGroup.mk_out_eq_mul (RationalTimesCentre K n) g
  rw [e, _root_.mul_inv_rev]
  have := ZG_le_Zs_of_isCuspForm h ((RationalTimesCentre K n).inv_mem z.2) (g⁻¹ * x) g⁻¹
  rw [mul_assoc]
  exact this

theorem map_iff (μ : Measure (G K n ⧸ RationalTimesCentre K n)) : (∀ g : G K n, μ.map (fun y => g • y) = μ) ↔
    SMulInvariantMeasure (G K n) (G K n ⧸ RationalTimesCentre K n) μ := by
  have : BorelSpace (G K n ⧸ RationalTimesCentre K n) := ⟨rfl⟩
  have hm : ∀ g : G K n, Measurable (fun y : G K n ⧸ RationalTimesCentre K n => g • y) := fun g =>
    (continuous_const_smul g).measurable
  constructor
  · intro h
    refine ⟨fun g s hs => ?_⟩
    conv_rhs => rw [← h g]
    rw [Measure.map_apply (hm g) hs]
  · intro h g
    ext s hs
    rw [Measure.map_apply (hm g) hs]
    exact h.measure_preimage_smul g hs

theorem isCoeff_co (h : IsCuspForm ψ) (μ : Measure (G K n ⧸ RationalTimesCentre K n)) (hp : IsProbabilityMeasure μ)
    (hi : SMulInvariantMeasure (G K n) (G K n ⧸ RationalTimesCentre K n) μ) : CuspidalFunctoriality.IsCoeff ψ (co ψ μ) :=
  ⟨μ, hp, (map_iff μ).2 hi, fun x => ⟨fun y => ψ (y.out⁻¹ * x) * star (ψ y.out⁻¹), fun g => f_well h x g, rfl⟩⟩

theorem of_isCoeff {c : G K n → ℂ} (hc : CuspidalFunctoriality.IsCoeff ψ c) : ∃ μ : Measure (G K n ⧸ RationalTimesCentre K n),
    IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G K n) (G K n ⧸ RationalTimesCentre K n) μ ∧ c = co ψ μ := by
  obtain ⟨μ, hp, hi, H⟩ := hc
  refine ⟨μ, hp, (map_iff μ).1 hi, funext fun x => ?_⟩
  obtain ⟨f, hf, e⟩ := H x
  refine e.trans (congrArg (fun F : G K n ⧸ RationalTimesCentre K n → ℂ => ∫ y, F y ∂μ) (funext fun y => ?_))
  have := hf y.out
  rw [QuotientGroup.out_eq'] at this
  exact this
end FiniteInfinitePlaceEmbedding
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace RamanujanSelberg
namespace FiniteInfinitePlaceEmbedding
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ψ : G K n → ℂ}

def AdeleEqAtPlace (w : CuspidalFunctoriality.Place K) (a b : Ad K) : Prop := match w with
  | .inl v => CuspidalFunctoriality.prI v a = CuspidalFunctoriality.prI v b
  | .inr v => CuspidalFunctoriality.prF v a = CuspidalFunctoriality.prF v b

theorem ad_ext {a b : Ad K} (h : ∀ w, AdeleEqAtPlace w a b) : a = b :=
  Prod.ext (funext fun v => h (.inl v)) (RestrictedProduct.ext _ _ fun v => h (.inr v))

section gen
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
theorem ent_gen {x : GL (Fin n) R} (hx : GeneralLinearGroup.map f x = 1) (a b : Fin n) :
    f (x.val a b) = f ((1 : Matrix (Fin n) (Fin n) R) a b) := by
  have e : (GeneralLinearGroup.map f x).val a b = (GeneralLinearGroup.map f (1 : GL (Fin n) R)).val a b := by
    rw [hx, map_one]
  exact e
theorem det_map (x : GL (Fin n) R) : (GeneralLinearGroup.det (GeneralLinearGroup.map f x)).val =
    f (GeneralLinearGroup.det x).val := (RingHom.map_det f x.val).symm
theorem det_gen {x : GL (Fin n) R} (hx : GeneralLinearGroup.map f x = 1) :
    f (GeneralLinearGroup.det x).val = f 1 := by
  rw [← det_map, hx, map_one]
  simp
end gen

theorem triv_ent {w : CuspidalFunctoriality.Place K} {x : G K n} (hx : x ∈ CuspidalFunctoriality.trivAt n w) (a b : Fin n) :
    AdeleEqAtPlace w (x.val a b) ((1 : Matrix (Fin n) (Fin n) (Ad K)) a b) := by
  cases w with
  | inl v => exact ent_gen (CuspidalFunctoriality.prI v) (MonoidHom.mem_ker.1 hx) a b
  | inr v => exact ent_gen (CuspidalFunctoriality.prF v) (MonoidHom.mem_ker.1 hx) a b

theorem triv_det {w : CuspidalFunctoriality.Place K} {x : G K n} (hx : x ∈ CuspidalFunctoriality.trivAt n w) :
    AdeleEqAtPlace w (GeneralLinearGroup.det x).val 1 := by
  cases w with
  | inl v => exact det_gen (CuspidalFunctoriality.prI v) (MonoidHom.mem_ker.1 hx)
  | inr v => exact det_gen (CuspidalFunctoriality.prF v) (MonoidHom.mem_ker.1 hx)

variable {k : Type} [Field k] [TopologicalSpace k] {p : CuspidalFunctoriality.Place K} {j : GL (Fin n) k →* G K n} {ρ : Ad K →+* k}

structure Dat (p : CuspidalFunctoriality.Place K) (j : GL (Fin n) k →* G K n) (ρ : Ad K →+* k) : Prop where
  jc : Continuous j
  ρc : Continuous ρ
  left : ∀ h, GeneralLinearGroup.map ρ (j h) = h
  mem : ∀ h, j h ∈ CuspidalFunctoriality.LocalGLInAdelic n p
  sep : ∀ a b, ρ a = ρ b → AdeleEqAtPlace p a b

theorem eq_one_of_mem_localGroup_of_map_eq_one (D : Dat p j ρ) {x : G K n} (hx : x ∈ CuspidalFunctoriality.LocalGLInAdelic n p) (h1 : GeneralLinearGroup.map ρ x = 1) : x = 1 :=
  Units.ext (Matrix.ext fun a b => ad_ext fun w => by
    by_cases hw : w = p
    · subst hw
      exact D.sep _ _ (ent_gen ρ h1 a b)
    · exact triv_ent (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx w) hw) a b)

theorem j_right (D : Dat p j ρ) {x : G K n} (hx : x ∈ CuspidalFunctoriality.LocalGLInAdelic n p) : j (GeneralLinearGroup.map ρ x) = x := by
  have h : x⁻¹ * j (GeneralLinearGroup.map ρ x) = 1 :=
    eq_one_of_mem_localGroup_of_map_eq_one D (mul_mem (inv_mem hx) (D.mem _)) (by rw [map_mul, D.left, map_inv]; simp)
  exact (inv_mul_eq_one.1 h).symm

theorem det_j (D : Dat p j ρ) {h : GL (Fin n) k} (hh : GeneralLinearGroup.det h = 1) :
    GeneralLinearGroup.det (j h) = 1 :=
  Units.ext (ad_ext fun w => by
    by_cases hw : w = p
    · subst hw
      refine D.sep _ _ ?_
      rw [← det_map, D.left, hh]
      simp
    · exact triv_det (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (D.mem h) w) hw))

theorem det_P {x : G K n} (hx : GeneralLinearGroup.det x = 1) :
    GeneralLinearGroup.det (GeneralLinearGroup.map ρ x) = 1 :=
  Units.ext (by rw [det_map, hx]; simp)

theorem P_cont [IsTopologicalRing k] (D : Dat p j ρ) : Continuous (GeneralLinearGroup.map (n := Fin n) ρ) :=
  Continuous.units_map _ (continuous_id.matrix_map D.ρc)

abbrev DetKernel (k : Type) [Field k] [TopologicalSpace k] (n : ℕ) : Subgroup (GL (Fin n) k) :=
  (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker

def eK [IsTopologicalRing k] (D : Dat p j ρ) : DetKernel k n ≃ₜ* CuspidalFunctoriality.LocalSLInAdelic n p where
  toFun h := ⟨j h.1, Subgroup.mem_inf.2 ⟨D.mem _, MonoidHom.mem_ker.2 (det_j D (MonoidHom.mem_ker.1 h.2))⟩⟩
  invFun x := ⟨GeneralLinearGroup.map ρ x.1, MonoidHom.mem_ker.2 (det_P (MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 x.2).2))⟩
  left_inv h := Subtype.ext (D.left _)
  right_inv x := Subtype.ext (j_right D (Subgroup.mem_inf.1 x.2).1)
  map_mul' a b := Subtype.ext (map_mul j _ _)
  continuous_toFun := (D.jc.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((P_cont D).comp continuous_subtype_val).subtype_mk _

theorem isClosed_detKernel [IsTopologicalRing k] [T2Space k] : IsClosed (DetKernel k n : Set (GL (Fin n) k)) := by
  have : (DetKernel k n : Set (GL (Fin n) k)) = {g | g.val.det = 1} := Set.ext fun g =>
    ⟨fun h => congrArg Units.val (MonoidHom.mem_ker.1 h), fun h => MonoidHom.mem_ker.2 (Units.ext h)⟩
  rw [this]
  exact isClosed_eq (Continuous.matrix_det Units.continuous_val) continuous_const

def Tp (ψ : G K n → ℂ) (p : CuspidalFunctoriality.Place K) : Prop :=
  letI : MeasurableSpace (CuspidalFunctoriality.LocalSLInAdelic n p) := borel _
  ∃ c, CuspidalFunctoriality.IsCoeff ψ c ∧ ∃ ν : Measure (CuspidalFunctoriality.LocalSLInAdelic n p), ν.IsHaarMeasure ∧
    ∀ r : ℝ, 2 < r → MemLp (fun x : CuspidalFunctoriality.LocalSLInAdelic n p => c x) (ENNReal.ofReal r) ν

theorem main [IsTopologicalRing k] [T2Space k] [LocallyCompactSpace k] [SecondCountableTopology k]
    (D : Dat p j ρ) (h : IsCuspForm ψ) : HasAlmostSquareIntegrableCoefficient j ψ ↔ Tp ψ p := by
  unfold Tp
  letI mS : MeasurableSpace (CuspidalFunctoriality.LocalSLInAdelic n p) := borel _
  haveI : BorelSpace (CuspidalFunctoriality.LocalSLInAdelic n p) := ⟨rfl⟩
  letI mK : MeasurableSpace (DetKernel k n) := borel _
  haveI : BorelSpace (DetKernel k n) := ⟨rfl⟩
  haveI : LocallyCompactSpace (DetKernel k n) := SymplecticTransfer.locallyCompactSpace_closed_subgroup isClosed_detKernel
  let e := eK (n := n) D
  have me : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have ms : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  constructor
  · rintro ⟨μ, hp, hi, H⟩
    let ν₀ : Measure (DetKernel k n) := Measure.haar
    refine ⟨co ψ μ, isCoeff_co h μ hp hi, ν₀.map e, e.isHaarMeasure_map ν₀, fun r hr => ?_⟩
    exact me.memLp_map_measure_iff.2 (H ν₀ inferInstance r hr)
  · rintro ⟨c, hc, ν, hν, H⟩
    obtain ⟨μ, hp, hi, rfl⟩ := of_isCoeff hc
    refine ⟨μ, hp, hi, fun ν' hν' r hr => ?_⟩
    let ν₁ : Measure (DetKernel k n) := ν.map e.symm
    haveI : ν₁.IsHaarMeasure := e.symm.isHaarMeasure_map ν
    have e0 : (fun x : DetKernel k n => co ψ μ (j x.1)) ∘ e.symm = fun x : CuspidalFunctoriality.LocalSLInAdelic n p => co ψ μ x :=
      funext fun x => congrArg (co ψ μ) (congrArg Subtype.val (e.apply_symm_apply x))
    have e1 : MemLp (fun x : DetKernel k n => co ψ μ (j x.1)) (ENNReal.ofReal r) ν₁ :=
      ms.memLp_map_measure_iff.2 (e0 ▸ H r hr)
    have e2 := Measure.isMulLeftInvariant_eq_smul ν' ν₁
    rw [e2, ENNReal.smul_def]
    exact e1.smul_measure ENNReal.coe_ne_top

theorem cpt [IsTopologicalRing k] (D : Dat p j ρ) {c : G K n → ℂ} (hc : CuspidalFunctoriality.IsCoeff ψ c)
    (hs : HasCompactSupport fun x : CuspidalFunctoriality.LocalSLInAdelic n p => c x) :
    ∃ μ : Measure (G K n ⧸ RationalTimesCentre K n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G K n) (G K n ⧸ RationalTimesCentre K n) μ ∧
      Cpt fun h => co ψ μ (j h) := by
  obtain ⟨μ, hp, hi, rfl⟩ := of_isCoeff hc
  refine ⟨μ, hp, hi, ?_⟩
  have e : (fun x : DetKernel k n => co ψ μ (j x.1)) = (fun x : CuspidalFunctoriality.LocalSLInAdelic n p => co ψ μ x) ∘ (eK (n := n) D).toHomeomorph := rfl
  unfold Cpt
  rw [e]
  exact hs.comp_isClosedEmbedding (eK (n := n) D).toHomeomorph.isClosedEmbedding
end FiniteInfinitePlaceEmbedding
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
def CuspFormExistsEveryRank : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ f : Form F, f.n = n ∧
  (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a) ∧ ∀ τ, ∃ l, HasInfinitesimalCharacter τ f.φ l
def SatakeInfCharWellDefined : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Form F),
  (∀ v a b, Sat v f.φ a → Sat v f.φ b → a = b) ∧ ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f.φ l' → l = l'
def RankOneCuspFormHeckeCharacter : Prop := ∀ (F : Type) [Field F] [NumberField F] (χ : (Ad F)ˣ →* Circle), Continuous χ →
  (∀ a : Fˣ, χ (Units.map (algebraMap F (Ad F)).toMonoidHom a) = 1) →
  IsCuspForm (fun g : G F 1 => (χ (GeneralLinearGroup.det g) : ℂ)) ∧
  (∀ v ϖ, Unif v ϖ → (∀ k ∈ KO v 1, χ (GeneralLinearGroup.det (finitePlaceEmbedding v k)) = 1) →
    Sat v (fun g : G F 1 => (χ (GeneralLinearGroup.det g) : ℂ)) {(χ (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ : GL (Fin 1) _))) : ℂ)}) ∧
  ∀ n, 1 < n → ¬ IsCuspForm fun g : G F n => (χ (GeneralLinearGroup.det g) : ℂ)
def IsVectorOf₂ {K : Type} [Field K] [NumberField K] (f : Form K) (π : UC K) : Prop := f.n = π.1.1 ∧ ∀ᶠ v in cofinite, Sat v f.φ (sat π v)
def UnitarySupercuspidalSupportIff : Prop := ∀ (k : Fld) [NumberField k] (π : UC k) (v : Pl k),
  (∀ a ∈ SymmetricPowerDeduction.Loc.sup ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v), a.2 = 0) ↔ ∃ f, IsVectorOf₂ f π ∧ HasUnitarySupercuspidalSupport v f.φ
def TemperedIffFormTempered : Prop := FormCoefficientToAllCoefficients → ∀ (k : Fld) [NumberField k] (π : UC k), (∃ f, IsVectorOf₂ f π) ∧
  (TotallyRealAndCMFunctoriality.Tempered π ↔ ∀ f, IsVectorOf₂ f π → f.Tempered) ∧
  ∀ v f, IsVectorOf₂ f π → (SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) ↔ IsTemperedAtPlace (finitePlaceEmbedding v) f.φ)
def RealPlaceConditionIffForm : Prop := ∀ (F : Fld) [NumberField F] [IsTotallyReal F] (π : UC F),
  (∃ w, ∀ a ∈ (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).re w, a.1.isLeft ∧ a.2 = 0) ↔ ∃ f τ l, IsVectorOf₂ f π ∧ HasInfinitesimalCharacter τ f.φ l ∧ ∀ z ∈ l, z.re = 0
end RamanujanSelberg
end
end
section
open Topology Filter
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.GlobalConverseIntegrability
open AutomorphicComparison (Rp)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def VectorStabilizer₇ (σ : Rp H) (x : σ.Y) : Subgroup H where
  carrier := {h | σ.π h x = x}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem mm (σ : Rp H) (a b : H) (x : σ.Y) : σ.π a (σ.π b x) = σ.π (a * b) x := by
  rw [map_mul, Module.End.mul_apply]
def Cyc (σ : Rp H) (w : σ.Y) : Prop := Submodule.span ℂ (Set.range fun g => σ.π g w) = ⊤
theorem Cyc.le {σ : Rp H} {w : σ.Y} (c : Cyc σ w) (U : Submodule ℂ σ.Y) (h : ∀ g, σ.π g w ∈ U) (x : σ.Y) : x ∈ U := by
  have : ⊤ ≤ U := c ▸ Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h g)
  exact this trivial
theorem smooth {σ : Rp H} {w : σ.Y} (c : Cyc σ w) (o : IsOpen {h | σ.π h w = w}) : SymplecticTransfer.Smooth σ.π := fun x => by
  let U : Submodule ℂ σ.Y :=
    { carrier := {x | (VectorStabilizer₇ σ x : Set H) ∈ 𝓝 1}
      add_mem' := fun {a b} ha hb => mem_of_superset (inter_mem ha hb) fun h hh => by
        show σ.π h (a + b) = a + b
        rw [map_add, show σ.π h a = a from hh.1, show σ.π h b = b from hh.2]
      zero_mem' := mem_of_superset univ_mem fun h _ => map_zero _
      smul_mem' := fun c a ha => mem_of_superset ha fun h hh => by
        show σ.π h (c • a) = c • a
        rw [map_smul, show σ.π h a = a from hh] }
  refine (VectorStabilizer₇ σ x).isOpen_of_mem_nhds (c.le U (fun g => ?_) x)
  have : IsOpen {h : H | σ.π (g⁻¹ * h * g) w = w} := o.preimage (f := fun h => g⁻¹ * h * g) (by fun_prop)
  refine mem_of_superset (this.mem_nhds (by simp)) fun h hh => ?_
  show σ.π h (σ.π g w) = σ.π g w
  conv_rhs => rw [← show σ.π (g⁻¹ * h * g) w = w from hh]
  rw [mm, mm, ← mul_assoc, mul_inv_cancel_left]
theorem admis {σ ρ : Rp H} {w : σ.Y} (c : Cyc σ w) (o : IsOpen {h | σ.π h w = w}) (ha : SymplecticTransfer.Admis ρ.π)
    (hl : ∀ x, x ≠ 0 → ∃ l : σ.Y →ₗ[ℂ] ρ.Y, (∀ g y, l (σ.π g y) = ρ.π g (l y)) ∧ l x ≠ 0) : SymplecticTransfer.Admis σ.π := by
  refine ⟨smooth c o, fun J hJ => ?_⟩
  let M : Submodule ℂ (σ.Y →ₗ[ℂ] ρ.Y) :=
    { carrier := {l | ∀ g y, l (σ.π g y) = ρ.π g (l y)}
      add_mem' := fun {a b} ha hb g y => by simp [ha g y, hb g y]
      zero_mem' := fun g y => by simp
      smul_mem' := fun c a ha g y => by simp [ha g y] }
  obtain ⟨W0, f0, h0⟩ := ha.2 (VectorStabilizer₇ σ w) o
  obtain ⟨W1, f1, h1⟩ := ha.2 J hJ
  have : FiniteDimensional ℂ M := by
    refine FiniteDimensional.of_injective (((LinearMap.applyₗ w).domRestrict M).codRestrict W0 fun l =>
      h0 _ fun k hk => ?_) ((injective_iff_map_eq_zero _).2 fun l e => ?_)
    · show ρ.π k (l.1 w) = l.1 w
      rw [← l.2, show σ.π k w = w from hk]
    · have e' : l.1 w = 0 := congrArg Subtype.val e
      refine Subtype.ext (LinearMap.ext fun x => c.le (LinearMap.ker l.1) (fun g => ?_) x)
      rw [LinearMap.mem_ker, l.2, e', map_zero]
  let b := Module.finBasis ℂ M
  let X : Submodule ℂ σ.Y := ⨅ i, W1.comap (b i).1
  refine ⟨X, FiniteDimensional.of_injective (LinearMap.pi fun i => ((b i).1.domRestrict X).codRestrict W1 fun x =>
    (Submodule.mem_iInf _).1 x.2 i) ((injective_iff_map_eq_zero _).2 fun x e => ?_), fun x hx =>
    (Submodule.mem_iInf _).2 fun i => h1 _ fun k hk => by rw [← (b i).2, hx k hk]⟩
  by_contra hne
  obtain ⟨l, hl1, hl2⟩ := hl x.1 fun h => hne (Subtype.ext h)
  have : (LinearMap.applyₗ x.1).domRestrict M = 0 := b.ext fun i => congrArg Subtype.val (congrFun e i)
  exact hl2 congr($this ⟨l, hl1⟩)
theorem pos' {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (a : σ.Y) (h : B a a = 0) : a = 0 := by
  by_contra hne
  have := u.2.2 a hne
  simp [h] at this
theorem mv {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (g : H) (a b : σ.Y) : B a (σ.π g b) = B (σ.π g⁻¹ a) b := by
  rw [← u.1 g (σ.π g⁻¹ a), mm, mul_inv_cancel, map_one, Module.End.one_apply]
theorem proj {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (hs : SymplecticTransfer.Smooth σ.π) {J : Subgroup H} (hJ : IsCompact (J : Set H))
    (W X : Submodule ℂ σ.Y) (hW : ∀ k ∈ J, ∀ x ∈ W, σ.π k x ∈ W) [FiniteDimensional ℂ X]
    (hX : ∀ x ∈ W, (∀ k ∈ J, σ.π k x = x) → x ∈ X) (b : σ.Y) (hb : ∀ k ∈ J, σ.π k b = b) :
    ∃ b' ∈ W, ∀ x ∈ W, B x b' = B x b := by
  let F : Submodule ℂ σ.Y :=
    { carrier := {x | x ∈ W ∧ ∀ k ∈ J, σ.π k x = x}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun k hk => by rw [map_add, ha.2 k hk, hb.2 k hk]⟩
      zero_mem' := ⟨zero_mem _, fun k _ => map_zero _⟩
      smul_mem' := fun c x hx => ⟨W.smul_mem c hx.1, fun k hk => by rw [map_smul, hx.2 k hk]⟩ }
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le (show F ≤ X from fun x hx => hX x hx.1 hx.2)
  obtain ⟨y, hy, hyl⟩ := GT.InvariantFormRiesz.riesz (W := F) B (fun a h e => h (pos' u a e)) (B b)
  refine ⟨y, hy.1, fun x hx => ?_⟩
  let τ : Representation ℂ J W := Representation.subrepresentation (σ.π.comp J.subtype) W fun k x hx => hW k k.2 x hx
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have := GT.InvariantFormRiesz.avg (ρ := τ) (J := ⊤) (fun z => ?_) isCompact_univ ((B y - B b).comp W.subtype)
    (fun k _ z => ?_) (fun z hz => ?_) ⟨x, hx⟩
  · rw [u.2.1 x y, u.2.1 x b]
    exact congrArg conj (sub_eq_zero.1 this)
  · have := (hs z.1).preimage (continuous_subtype_val (p := fun k => k ∈ J))
    convert this using 1
    ext k; exact Subtype.ext_iff
  · show B y (σ.π k z) - B b (σ.π k z) = B y z - B b z
    rw [mv u, mv u, hy.2 _ (inv_mem k.2), hb _ (inv_mem k.2)]
  · show B y z - B b z = 0
    rw [hyl z ⟨z.2, fun k hk => congrArg Subtype.val (hz ⟨k, hk⟩ trivial)⟩, sub_self]
structure Nice (S : Subgroup H) (P : (H → ℂ) → Prop) : Prop where
  zero : P fun _ => 0
  add : ∀ f f', P f → P f' → P fun h => f h + f' h
  smul : ∀ c f, P f → P fun h => c * f h
  cg : ∀ f f', (∀ h ∈ S, f h = f' h) → P f → P f'
  left : ∀ s ∈ S, ∀ f, P f → P fun h => f (s * h)
  conjugation₂ : ∀ g f, P f → P fun h => f (g⁻¹ * h * g)
variable {S : Subgroup H}
theorem matrixCoefficient_property_of_cyclic (hS : IsClosed (S : Set H)) (hK : ∀ U ∈ 𝓝 (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ (J : Set H) ⊆ U)
    (hZ : ∀ J : Subgroup H, IsOpen (J : Set H) → {g | ∃ z ∈ J, z ∈ Subgroup.center H ∧ z⁻¹ * g ∈ J ⊓ S} ∈ 𝓝 (1 : H))
    {σ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (ha : SymplecticTransfer.Admis σ.π) {w : σ.Y} (c : Cyc σ w) {P} (N : Nice S P)
    (h : P fun h => B (σ.π h w) w) (a b : σ.Y) : P fun h => B (σ.π h a) b := by
  have key : ∀ b, P fun h => B (σ.π h w) b := fun b => by
    obtain ⟨J, Jo, Jc, hJ⟩ := hK _ (((ha.1 w).inter (ha.1 b)).mem_nhds (by simp))
    let W := Submodule.span ℂ (Set.range fun s : S => σ.π s w)
    have hW : ∀ k ∈ S, ∀ x ∈ W, σ.π k x ∈ W := fun k hk x hx =>
      (show W ≤ W.comap (σ.π k) from Submodule.span_le.2 (by
        rintro _ ⟨s, rfl⟩; exact Submodule.subset_span ⟨⟨k, hk⟩ * s, (mm ..).symm⟩)) hx
    let J' : Subgroup H := Subgroup.closure {g | ∃ z ∈ J, z ∈ Subgroup.center H ∧ z⁻¹ * g ∈ J ⊓ S}
    obtain ⟨X, fX, hX⟩ := ha.2 J' (J'.isOpen_of_mem_nhds (mem_of_superset (hZ J Jo) Subgroup.subset_closure))
    have hx' : ∀ x : σ.Y, (∀ k ∈ J ⊓ S, σ.π k x = x) → x ∈ X := fun x fx => hX x fun k hk => by
      refine (show J' ≤ VectorStabilizer₇ σ x from (Subgroup.closure_le _).2 ?_) hk
      rintro g ⟨z, hz, zc, hg⟩
      have t : ∀ y, σ.π z y = y := c.le (LinearMap.eqLocus (σ.π z) LinearMap.id) fun g => by
        show σ.π z (σ.π g w) = σ.π g w
        rw [mm, ← Subgroup.mem_center_iff.1 zc, ← mm, show σ.π z w = w from (hJ hz).1]
      show σ.π g x = x
      rw [← mul_inv_cancel_left z g, ← mm, fx _ hg, t]
    obtain ⟨b', hb', e⟩ := proj u ha.1 (J := J ⊓ S) (Jc.inter_right hS) W X (fun k hk => hW k hk.2)
      (fun x _ => hx' x) b fun k hk => (hJ hk.1).2
    · refine N.cg _ _ (fun h hh => e _ (Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩)) ?_
      clear e
      induction hb' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        simpa only [mv u, mm] using N.left _ (inv_mem s.2) _ h
      | zero => simpa using N.zero
      | add x y _ _ hx hy => simpa using N.add _ _ hx hy
      | smul t x _ hx => simpa using N.smul (conj t) _ hx
  let U : Submodule ℂ σ.Y :=
    { carrier := {a | P fun h => B (σ.π h a) b}
      add_mem' := fun {x y} hx hy => by simpa using N.add _ _ hx hy
      zero_mem' := by simpa using N.zero
      smul_mem' := fun t x hx => by simpa using N.smul t _ hx }
  refine c.le U (fun g => ?_) a
  show P fun h => B (σ.π h (σ.π g w)) b
  have := N.conjugation₂ g _ (key (σ.π g⁻¹ b))
  simpa only [mv u, mm, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using this
theorem emb (hK : ∀ U ∈ 𝓝 (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ (J : Set H) ⊆ U)
    {σ ρ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) (ha : SymplecticTransfer.Admis σ.π) (hg : ρ.Good) (l : σ.Y →ₗ[ℂ] ρ.Y)
    (hl : ∀ g y, l (σ.π g y) = ρ.π g (l y)) {w : σ.Y} (h0 : l w ≠ 0) :
    ∃ j : ρ.Y →ₗ[ℂ] σ.Y, (∀ g y, j (ρ.π g y) = σ.π g (j y)) ∧ ∀ y, l (j y) = y := by
  obtain ⟨J, Jo, Jc, hJ⟩ := hK _ ((ha.1 w).mem_nhds (by simp))
  obtain ⟨X, fX, hX⟩ := ha.2 J Jo
  have ki : ∀ k, ∀ x ∈ LinearMap.ker l, σ.π k x ∈ LinearMap.ker l := fun k x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [hl, hx, map_zero]
  obtain ⟨b, hb, e⟩ := proj u ha.1 Jc (LinearMap.ker l) X (fun k _ => ki k) (fun x _ => hX x) w fun k hk => hJ hk
  let O : Submodule ℂ σ.Y := ⨅ x : LinearMap.ker l, LinearMap.ker (B.flip x.1)
  have mO : ∀ y, y ∈ O ↔ ∀ x ∈ LinearMap.ker l, B y x = 0 := fun y => by simp [O]
  have Oi : ∀ g, ∀ y ∈ O, σ.π g y ∈ O := fun g y hy => (mO _).2 fun x hx => by
    have := mv u g⁻¹ y x
    rw [inv_inv] at this
    rw [← this]; exact (mO _).1 hy _ (ki _ _ hx)
  have inj : ∀ y ∈ O, l y = 0 → y = 0 := fun y hy h => pos' u y ((mO _).1 hy y h)
  have sur : O.map l = ⊤ := by
    refine (hg.2.2 _ ?_).resolve_left fun h => h0 ?_
    · rintro g _ ⟨y, hy, rfl⟩
      exact ⟨_, Oi g y hy, hl g y⟩
    · have : l (w - b) ∈ O.map l := ⟨_, (mO _).2 fun x hx => by rw [u.2.1, map_sub, e x hx]; simp, rfl⟩
      rw [h, map_sub, show l b = 0 from hb, sub_zero] at this
      exact this
  let E := LinearEquiv.ofBijective (l.domRestrict O)
    ⟨(injective_iff_map_eq_zero _).2 fun y h => Subtype.ext (inj y y.2 h), fun y => by
      obtain ⟨x, hx, rfl⟩ : y ∈ O.map l := sur ▸ trivial
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  have r : ∀ y, l (E.symm y).1 = y := fun y => E.apply_symm_apply y
  refine ⟨O.subtype.comp E.symm.toLinearMap, fun g y => sub_eq_zero.1 (inj _ (sub_mem (E.symm _).2 (Oi g _ (E.symm _).2)) ?_), r⟩
  show l ((E.symm _).1 - σ.π g (E.symm y).1) = 0
  rw [map_sub, hl, r, r, sub_self]
theorem main (hS : IsClosed (S : Set H)) (hK : ∀ U ∈ 𝓝 (1 : H), ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ (J : Set H) ⊆ U)
    (hZ : ∀ J : Subgroup H, IsOpen (J : Set H) → {g | ∃ z ∈ J, z ∈ Subgroup.center H ∧ z⁻¹ * g ∈ J ⊓ S} ∈ 𝓝 (1 : H))
    {σ ρ : Rp H} {B} (u : IsInvariantInnerProduct₂ σ B) {w : σ.Y} (w0 : w ≠ 0) (c : Cyc σ w) (o : IsOpen {h | σ.π h w = w}) (hg : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π)
    (hl : ∀ x, x ≠ 0 → ∃ l : σ.Y →ₗ[ℂ] ρ.Y, (∀ g y, l (σ.π g y) = ρ.π g (l y)) ∧ l x ≠ 0) :
    ∃ B', IsInvariantInnerProduct₂ ρ B' ∧ ∀ P, Nice S P → (P fun h => B (σ.π h w) w) → ∀ y y', P fun h => B' (ρ.π h y) y' := by
  have hσ := admis c o ha hl
  obtain ⟨l, l1, l2⟩ := hl w w0
  obtain ⟨j, j1, j2⟩ := emb hK u hσ hg l l1 l2
  let B' : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ := ((B.comp j).flip.comp j).flip
  have hB : ∀ a b, B' a b = B (j a) (j b) := fun _ _ => rfl
  refine ⟨B', ⟨fun g a b => by rw [hB, hB, j1, j1, u.1], fun a b => u.2.1 _ _, fun a a0 => u.2.2 _ fun h => a0 ?_⟩,
    fun P N h y y' => ?_⟩
  · rw [← j2 a, h, map_zero]
  · simpa only [hB, j1] using matrixCoefficient_property_of_cyclic hS hK hZ u hσ c N h (j y) (j y')
end RamanujanSelberg.GlobalConverseIntegrability
end
end
