import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ClosedFormGerms
section
namespace LocallySymmetricDeRham
def ClassToCuspFormTransfer : Prop := CuspFormOfCohomologyClass → UnitaryTraceFormula.GaloisAlgebraicCharacter → UnitaryTraceFormula.LocalOrbitalIntegralBasics → UnitaryTraceFormula.HeckePreservesSpherical → UnitaryTraceFormula.LocalTraceProperties → DerivedPatching.A2o
def CohomologyStatementOfInputs : Prop := CuspFormToClass → UnitaryTraceFormula.LocalOrbitalIntegralBasics → UnitaryTraceFormula.HeckePreservesSpherical → UnitaryTraceFormula.LocalTraceProperties → DerivedPatching.A2i
end LocallySymmetricDeRham
end
section
open scoped Classical
open TameTaylorWilesSystems
noncomputable section
namespace LocallySymmetricDeRham.HeckeIwahoriComparison
section gen
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {a : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem heckeOperator_apply_eq_finsum (ρ : Representation ℂ (Gv v a) M) (U V : Subgroup (Gv v a)) (g : Gv v a) [Finite (U ⧸ cap U V g)] (y : M) :
    hkR ρ U V 1 g y = ∑ᶠ c : U ⧸ cap U V g, ρ ((c.out : U) * g) y := by
  have := Fintype.ofFinite (U ⧸ cap U V g)
  simp [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem cap_unit (U V : Subgroup (Gv v a)) (g k : Gv v a) (hk : k ∈ V) : cap U V (g * k) = cap U V g := by
  unfold cap
  congr 1
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨k * z * k⁻¹, V.mul_mem (V.mul_mem hk hz) (V.inv_mem hk), by group⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨k⁻¹ * z * k, V.mul_mem (V.mul_mem (V.inv_mem hk) hz) hk, by group⟩

theorem heckeOperator_mul_of_fixed (ρ : Representation ℂ (Gv v a) M) (U V : Subgroup (Gv v a)) (g k : Gv v a) (hk : k ∈ V) {y : M}
    [Finite (U ⧸ cap U V g)] (hy : ρ k y = y) : hkR ρ U V 1 (g * k) y = hkR ρ U V 1 g y := by
  unfold hkR
  rw [cap_unit U V g k hk]
  have := Fintype.ofFinite (U ⧸ cap U V g)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, map_mul, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply, hy]

def doubleCosetMap (J : Subgroup (Gv v a)) (t : Gv v a) (x : J ⧸ cap J J t) : Gv v a ⧸ J := (((x.out : J) * t : Gv v a) : Gv v a ⧸ J)

theorem doubleCosetMap_injective (J : Subgroup (Gv v a)) (t : Gv v a) : Function.Injective (doubleCosetMap J t) := fun x x' e => by
  have e' := QuotientGroup.eq.1 e
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' x']
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
  refine ⟨_, e', ?_⟩
  simp [mul_assoc]

theorem range_doubleCosetMap (J : Subgroup (Gv v a)) (t : Gv v a) : Set.range (doubleCosetMap J t) = UnitaryTraceComparison.dc J t := by
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (x.out : J).2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((⟨u, hu⟩ : J) : J ⧸ cap J J t), ?_⟩
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (cap J J t) (⟨u, hu⟩ : J)
    obtain ⟨j, hj, e2⟩ := Subgroup.mem_subgroupOf.1 h.2
    refine QuotientGroup.eq.2 ?_
    rw [e]
    have e3 : (((⟨u, hu⟩ : J) * (h : J) : J) : Gv v a) = u * (t * j * t⁻¹) := by
      rw [Subgroup.coe_mul, ← e2]; rfl
    rw [e3]
    have : (u * (t * j * t⁻¹) * t)⁻¹ * (u * t) = j⁻¹ := by group
    rw [this]
    exact J.inv_mem hj

theorem heckeOperator_eq_hk_of_fixed (ρ : AutomorphicComparison.Rp (Gv v a)) (J : Subgroup (Gv v a)) (t : Gv v a) [Finite (J ⧸ cap J J t)] {y : ρ.Y}
    (hy : ∀ k ∈ J, ρ.π k y = y) : hkR ρ.π J J 1 t y = UnitaryBaseChange.hk ρ J t y := by
  rw [heckeOperator_apply_eq_finsum]
  unfold UnitaryBaseChange.hk
  rw [← range_doubleCosetMap, finsum_mem_range (doubleCosetMap_injective J t)]
  refine finsum_congr fun x => ?_
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul J ((x.out : J) * t : Gv v a)
  have e' : Quotient.out (doubleCosetMap J t x) = (x.out : J) * t * h := e
  rw [e', map_mul ρ.π _ (h : Gv v a), Module.End.mul_apply, hy _ h.2]

section alg
variable {S : Type} [CommRing S]
def localHeckeElement₂ (J : Subgroup (Gv v a)) (ψ : Gv v a → S) (δ : Gv v a) : MonoidAlgebra S (Gv v a) :=
  ∑ᶠ x : J ⧸ cap J J δ, MonoidAlgebra.single ((x.out : J) * δ) (ψ (x.out : J)⁻¹.val)
end alg

theorem asAlgebraHom_zL_eq_heckeOperator (ρ : Representation ℂ (Gv v a) M) (J : Subgroup (Gv v a)) (δ : Gv v a) [Finite (J ⧸ cap J J δ)] (y : M) :
    ρ.asAlgebraHom (localHeckeElement₂ J 1 δ) y = hkR ρ J J 1 δ y := by
  have := Fintype.ofFinite (J ⧸ cap J J δ)
  rw [heckeOperator_apply_eq_finsum, localHeckeElement₂, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Representation.asAlgebraHom_single]
end gen

theorem mapDomain_finset_sum₂ {G H ι S : Type} [CommRing S] [Monoid G] (f : G → H) (s : Finset ι) (g : ι → MonoidAlgebra S G) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem heckeElement_eq_mapDomain {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] (w : AdelicSymplecticBasics.Pl F) (J : Subgroup (TameTaylorWilesSystems.Gv w 2)) (ψ : TameTaylorWilesSystems.Gv w 2 → S) (δ : TameTaylorWilesSystems.Gv w 2)
    [Finite (J ⧸ cap J J δ)] : DerivedPatching.hkE w J ψ δ = MonoidAlgebra.mapDomain (ArithmeticGroupCohomology.localToAdelicPGL w) (localHeckeElement₂ J ψ δ) := by
  have := Fintype.ofFinite (J ⧸ cap J J δ)
  rw [DerivedPatching.hkE, localHeckeElement₂, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [mapDomain_finset_sum₂]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapDomain_single]
end LocallySymmetricDeRham.HeckeIwahoriComparison
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (PGa PGq rationalToAdelicPGL localToAdelicPGL prodSubgroupPGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E)
def PlacewiseHarmonic (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : Prop := ∀ (w : AutomorphicRepresentationsGL.CP E) x,
  ∑ i with u.pl i = w, eps ℂ i *ᵥ dRight u.S (u.S.Y i) c x = 0 ∧ ∑ i with u.pl i = w, (eps ℂ i)ᵀ *ᵥ dRight u.S (u.S.Y i) c x = 0
def AnnihilatesConstantTerm (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (τ : MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) : Prop :=
  ∀ c, Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → PlacewiseHarmonic u c → ∀ P, SymplecticTransfer.Cuspidal u.d.g.Γ u.d.g.𝒩 fun x => heckeAction₂ τ c (u.d.g.e x) P
def constantTermForm {U : Subgroup u.d.g.H} (ν : Measure U) (F : Set U) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι :=
  fun x => ∫ w in F, c (u.d.g.e w.1 * x) ∂ν
end
open GLTwoDatum in
def ArchimedeanTorusAlgebraicCharacters : Prop := ForAllCuspData fun E _ _ _ _ u C => ∃ (n : ℕ) (m m' : Fin n → AutomorphicRepresentationsGL.CP E → ℤ), ∀ (L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E))
  (z : Fin n → AutomorphicRepresentationsGL.CP E → ℂˣ) c, Form u.S (RationalBorelAdelicUnipotent u C) L c → u.z.Bas c → PlacewiseHarmonic u c →
  (List.ofFn fun j => formLeftTranslation (aH E ((1, z j), 1)) - algebraMap ℂ _ (chI (m j) (m' j) (z j))).prod c = 0
open GLTwoDatum in
def CtF : Prop := Calc → ForAllCuspData fun E _ _ _ _ u C => ∀ J, IsLev J → ∀ U ∈ u.d.g.𝒩, ∀ ν F, SymplecticTransfer.IsQ u.d.g.Γ U ν F → ∀ c,
  Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → PlacewiseHarmonic u c → Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) (constantTermForm u ν F c) ∧ u.z.Bas (constantTermForm u ν F c) ∧
    PlacewiseHarmonic u (constantTermForm u ν F c) ∧ ∀ τ x P, ∫ w in F, heckeAction₂ τ c (u.d.g.e (w.1 * x)) P ∂ν = heckeAction₂ τ (constantTermForm u ν F c) (u.d.g.e x) P
def EisensteinAlgebraicHeckeCharacters : Prop := AllTwo fun E _ _ _ _ u => ∀ J, IsLev J → ∃ (n : ℕ) (χ : Fin n → AutomorphicRepresentationsGL.Hecke E),
  (∀ j, IsAlgebraicHeckeChar (χ j) ∧ ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt (χ j) v) ∧ ∀ v : Fin n → Pl E, (∀ j, J (v j) = SymplecticTransfer.IntegralGLSubgroup (v j) (Fin 2)) →
  AnnihilatesConstantTerm u J (List.ofFn fun j => heckeT (v j) - algebraMap ℂ _ (eisEv (χ j) (v j))).prod
def Eis3Of : Prop := Calc → ArchimedeanTorusAlgebraicCharacters → CtF → GLTwoDatum.TorusHeckeOnInvariantForms → GLTwoDatum.FiniteAlgebraicHeckeCharacters → CuspsExistGLTwo → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → EisensteinAlgebraicHeckeCharacters
def HarmonicStatementGL2 : Prop := DeRhamInputs₂ → LevelAveragingGLTwo → AllTwo fun E _ _ _ _ u =>
  ∀ h, HarmonicRepresentative (S := u.S) u.d.g u.i h → ∀ J, IsLev J → ∀ (X : Type) (t : X → MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (θ : X → ℂ)
    (x₀ : X) k c c', (∀ x, t x ∈ (levelWithCentre J).hecke) → θ x₀ ≠ 0 → AnnihilatesConstantTerm u J (t x₀) →
    Form u.S u.Γ (levelWithCentre J) c → u.z.Bas c → HasDegree₂ k c → dExt u.S c = 0 → HasCompactSupportMod u.Γ c →
    Form u.S u.Γ (compactLevel J) c' → HasDegree₂ k c' → HasCompactSupportMod u.Γ c' → dCod u.S c' = 0 → formInnerProduct₂ u.d.g c c' ≠ 0 →
    (∀ x, ∃ b, Form u.S u.Γ (levelWithCentre J) b ∧ HasCompactSupportMod u.Γ b ∧ heckeAction₂ (t x) c - θ x • c = dExt u.S b) →
    ∃ y, y ≠ 0 ∧ IsIsotypicVector (levelWithCentre J) u.M y ∧ HasDegree₂ k (h y) ∧ u.z.Bas (h y) ∧ ∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y
def A2outP : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ J, IsLev J → ∀ (T : Type) [CommRing T] [Algebra ℂ T]
  (a : (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).Act T) (θ : T →ₐ[ℂ] ℂ) (k : ℕ) (x : ArithmeticGroupCohomology.coh a ℂ (rationalToAdelicPGL E) k), x ≠ 0 →
  (∀ t, t • x = algebraMap ℂ T (θ t) • x) →
  (∀ χ, IsAlgebraicHeckeChar χ → (∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → UnrAt χ v) → ∃ v t, SphTwo a v t ∧ θ t ≠ eisEv χ v) →
  (Fintype.card (AutomorphicRepresentationsGL.CP E) ≤ k ∧ k ≤ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) ∧ ∃ Pi : Cusp E (Fin 2), ModularityOverCMFields.W0 Pi ∧ ∀ w, ∃ y : (Pi.loc w).Y,
    y ≠ 0 ∧ (∀ z ∈ J w, (Pi.loc w).π z y = y) ∧ ∀ t z, a.op t - MonoidAlgebra.mapDomain (localToAdelicPGL w) z ∈
      (ArithmeticGroupCohomology.Level.triv ℂ (prodSubgroupPGL J)).ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y
def A2outPOf : Prop := InTwo → EisensteinAlgebraicHeckeCharacters → HarmonicStatementGL2 → A2outP
end LocallySymmetricDeRham
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing IsDedekindDomain MvPolynomial DerivedPatching in
def LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb))
  (D : Finset (TameTaylorWilesSystems.Pl F)) ϖ (Y : PGL2IwahoriSystem ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (ρb : Rep 2 (kl l)) (u : HeckePolynomialComparisonPlaces l F B U → Ol l) (j : ℕ),
  ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → IsHom (Gal F) ρb → LocalLiftingRing.Sm (Gal F) ρb →
  Irr (Gal F ⊓ Gal (cyc l)) ρb → (∀ g ∈ Gal F, ModularityOverCMFields.eb l g * (ρb g).val.det = 1) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → residue _ (u w) = (ρb φ⁻¹).val.trace) →
  Y.Eig (fun w => ι (u w)) j →
  (Module.finrank ℚ (PolarisedDeformation.kp F) ≤ j ∧ j ≤ 2 * Module.finrank ℚ (PolarisedDeformation.kp F)) ∧
    ∃ π, ModularityOverCMFields.Lev U π ∧ Hke D π fun w => ι (u w)
def LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedOfInputs : Prop := LocallySymmetricDeRham.A2outP → UnitaryTraceFormula.GaloisAlgebraicCharacter → UnitaryTraceFormula.LocalOrbitalIntegralBasics → UnitaryTraceFormula.HeckePreservesSpherical → UnitaryTraceFormula.LocalTraceProperties → LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermBasicForms
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E)
variable {u}
theorem dRight_smul_add {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (h : IsSmoothForm₂ u.S c) (h' : IsSmoothForm₂ u.S c') (s : ℂ) (Z) (x) :
    dRight u.S Z (s • c + c') x = s • dRight u.S Z c x + dRight u.S Z c' x :=
  (((h x.2).hR Z x.1).const_smul s |>.add ((h' x.2).hR Z x.1)).deriv
theorem bas_comb {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (s : ℂ) (h : u.z.Bas c) (h' : u.z.Bas c') : u.z.Bas (s • c + c') := fun j x => by
  refine ⟨?_, fun t => ?_⟩
  · simp [Matrix.mulVec_add, Matrix.mulVec_smul, (h j x).1, (h' j x).1]
  · simp [(h j x).2 t, (h' j x).2 t]
theorem placewiseHarmonic_smul_add {c c' : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hs : IsSmoothForm₂ u.S c) (hs' : IsSmoothForm₂ u.S c') (s : ℂ) (h : PlacewiseHarmonic u c) (h' : PlacewiseHarmonic u c') :
    PlacewiseHarmonic u (s • c + c') := fun w x => by
  simp only [dRight_smul_add hs hs', Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    (h w x).1, (h w x).2, (h' w x).1, (h' w x).2, smul_zero, add_zero, and_self]
theorem placewiseHarmonic_zero : PlacewiseHarmonic u 0 := fun w x => by
  have : ∀ Z, dRight u.S Z (0 : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) x = 0 := fun Z => by simp [dRight]
  simp [this]
theorem bas_zero : u.z.Bas (0 : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) := fun j x => by simp
theorem dRight_leftTranslate (g : ArchimedeanTimesFiniteGL2 E) (c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (Z) (x) : dRight u.S Z (formLeftTranslation g c) x = dRight u.S Z c (g * x) := by
  simp only [dRight, formLeftTranslation, LinearMap.funLeft_apply]
  refine congrArg (fun f : ℝ → _ => deriv f 0) (funext fun t => congrArg c (Prod.ext (mul_assoc _ _ _).symm rfl))
theorem basic_leftTranslate (g : ArchimedeanTimesFiniteGL2 E) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (h : u.z.Bas c) : u.z.Bas (formLeftTranslation g c) := fun j x => by
  refine ⟨(h j _).1, fun t => ?_⟩
  simp only [formLeftTranslation, LinearMap.funLeft_apply]
  rw [← (h j (g * x)).2 t]
  exact congrArg c (Prod.ext (mul_assoc _ _ _).symm rfl)
theorem placewiseHarmonic_leftTransl (g : ArchimedeanTimesFiniteGL2 E) {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (h : PlacewiseHarmonic u c) : PlacewiseHarmonic u (formLeftTranslation g c) := fun w x => by
  simp only [dRight_leftTranslate]
  exact h w _
variable (u) in
def WW (C : Cusps u.S u.Γ (KfTwo E) 1) (J : ∀ w : Pl E, Subgroup (GLv (Fin 2) w)) (H : Lin u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J)) :
    Submodule ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :=
  formSubmoduleOfPred (fun c => Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c ∧ u.z.Bas c ∧ PlacewiseHarmonic u c) ⟨form_zero, bas_zero, placewiseHarmonic_zero⟩
    fun c c' s h h' => ⟨(H c c' s h.1 h'.1).1, bas_comb s h.2.1 h'.2.1, placewiseHarmonic_smul_add h.1.2 h'.1.2 s h.2.2 h'.2.2⟩
set_option maxHeartbeats 1000000 in
theorem eis3Of_holds₂ : Eis3Of := by
  intro cal hA hCt hK hG c2 d1 d2 E _ _ _ _ u J hJ
  obtain ⟨C, hu⟩ := c2 d1 d2 E u
  obtain ⟨n, m, m', ha⟩ := hA E u C hu
  obtain ⟨pres, sgI, ⟨U, hUo, hU, hUv⟩, hT⟩ := hK E u C hu J hJ
  have ca := cal _ _ _ _ _ u.S u.glTwoFiniteAdelicGroupProperty
  have lin : ∀ Γ, Lin u.S Γ (levelWithCentre J) := fun Γ c c' s h h' => ⟨((ca Γ _).1 c c' s h h').1, ((ca Γ _).1 c c' s h h').2.1⟩
  let l : AutomorphicRepresentationsGL.IdeleGroup₃ E →* Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) :=
    { toFun := fun s => formLeftTranslation (aH E s)
      map_one' := LinearMap.ext fun c => funext fun x => by simp [formLeftTranslation]
      map_mul' := fun s t => LinearMap.ext fun c => funext fun x => by
        show c (aH E (s * t) * x) = c (aH E t * (aH E s * x))
        rw [mul_comm s t, map_mul, mul_assoc] }
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_inducesOnQuotient (Z := WW u C J (lin (RationalBorelAdelicUnipotent u C))) (B := ⊥) l
    (fun s c hc => ⟨pres s c hc.1, basic_leftTranslate _ hc.2.1, placewiseHarmonic_leftTransl _ hc.2.2⟩)
    (fun s c hc => by rw [(Submodule.mem_bot _).1 hc, map_zero]; exact Submodule.zero_mem _)
  obtain ⟨k, χ, hχ, hz⟩ := hG E _ ρ U n m m' hUo
    (fun t => (hρ _).uniq (inducesOnQuotient_one.congr fun c hc => funext fun x => hc.1.1.inv _ (sgI t) x))
    (fun s hs => (hρ _).uniq (inducesOnQuotient_one.congr fun c hc => hU s hs c hc.1))
    (fun z => (inducesOnQuotient_prod fun j => (hρ ((1, z j), 1)).sub (inducesOnQuotient_algebraMap _)).zero_iff.2 fun c hc =>
      (Submodule.mem_bot _).2 (ha _ z c hc.1 hc.2.1 hc.2.2))
  refine ⟨k, χ, fun j => ⟨(hχ j).1, fun v hv x hx => ?_⟩, fun v hv β hβ hb hp P U' hU' ν F q g => ?_⟩
  · rw [(hχ j).2.2]; exact (hχ j).2.1 _ (hUv v hv x hx)
  set τ := (List.ofFn fun j => heckeT (v j) - algebraMap ℂ (MonoidAlgebra ℂ (GLTwoFiniteAdelic E)) (eisEv (χ j) (v j))).prod with hτ
  have kill : ∀ c ∈ WW u C J (lin (RationalBorelAdelicUnipotent u C)), heckeAction₂ τ c = 0 := by
    have r := inducesOnQuotient_prod (Z := WW u C J (lin (RationalBorelAdelicUnipotent u C))) (B := ⊥) (T := fun j => hkM (G := GiTwo E) (ι := u.ι) (heckeT (v j) - algebraMap ℂ _ (eisEv (χ j) (v j)))) fun j =>
      ((((hρ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j)))).smul (SymplecticTransfer.qv (v j) : ℂ)).add (hρ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j)))⁻¹)).sub
        (inducesOnQuotient_algebraMap (((χ j).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j))) : ℂ) + (SymplecticTransfer.qv (v j) : ℂ) / (χ j).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (v j) (SymplecticTransfer.unif (v j)))))).congr
        fun c hc => by
          rw [heckeActionHom_apply, hecke_sub_algebraMap, (hT _ (hv j)).2 c hc.1, eisEv, (hχ j).2.2]; rfl
    intro c hc
    have := (Submodule.mem_bot _).1 (r.zero_iff.1 (hz _ _) c hc)
    rw [hτ, ← heckeActionHom_apply, map_list_prod, List.map_ofFn]
    exact this
  obtain ⟨f1, f2, f3, f4⟩ := hCt cal E u C hu J hJ U' hU' ν F q β hβ hb hp
  refine (f4 τ g P).trans ?_
  rw [kill _ ⟨f1, f2, f3⟩]
  rfl
end ConstantTermBasicForms
end LocallySymmetricDeRham
end
end
