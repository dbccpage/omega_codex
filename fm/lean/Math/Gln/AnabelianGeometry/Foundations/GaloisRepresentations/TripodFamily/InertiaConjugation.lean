import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Multiplicativity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.LiftFixingRoots

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums RationalSubfieldSection SecGcInstI0.P HR.RatFuncPlaceTransport

def InertiaLiftConjIsInner : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b : ℕ) (y : HE.Cl K),
  Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → l ^ b ∣ p ^ a - 1 →
  ∀ D : FourCuspKummerTowerData l Y, IsFourCuspKummerTower l Y y (l ^ b) D → (∀ w, Gd Y.F Y.S w → FourCuspLineGoodReduction l D w) →
  ∀ w, Gd Y.F Y.S w → ∀ i : Y.G, HE.InertAt i.1 w →
    ∃ τ : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S), τ D.α = D.α ∧ τ D.β = D.β ∧
      ∀ d d', twIsConj (D.s i) d d' → d' = τ * d * τ⁻¹

theorem lift_algebraMap_eq_coefficientGaloisAction {K : Type} [Field K] (l : ℕ) [Fact l.Prime] {Y : Cv K} {y : HE.Cl K} {N : ℕ}
    {D : FourCuspKummerTowerData l Y} (hD : IsFourCuspKummerTower l Y y N D) (g : Y.G) (x : Lr K) :
    D.s g (algebraMap (Lr K) (R1T l D.S) x) = algebraMap (Lr K) (R1T l D.S) (coefficientGaloisAction g.1 x) := by
  have h : (D.s g).toRingHom.comp (algebraMap (Lr K) (R1T l D.S)) =
      (algebraMap (Lr K) (R1T l D.S)).comp (coefficientGaloisAction g.1).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (HE.Cl K)))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [coefficientGaloisAction_C]
      exact hD.2.1 g c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show coefficientGaloisAction g.1 RatFunc.X = RatFunc.X from tT_X _]
      exact hD.2.2.1 g
  exact congrArg (fun f => f x) h

theorem exists_tower_conj {K : Type} [Field K] (l : ℕ) [Fact l.Prime] {Y : Cv K} {y : HE.Cl K} {N : ℕ}
    {D : FourCuspKummerTowerData l Y} (hD : IsFourCuspKummerTower l Y y N D) (g : Y.G) (d' : towerGaloisGroup₂ (HE.Cl K) (Lr K) (RationalFunctionFieldClosure K) l (Set.range D.S)) :
    ∃ d, twIsConj (D.s g) d d' := by
  have hs := lift_algebraMap_eq_coefficientGaloisAction l hD g
  let f : R1T l D.S ≃+* R1T l D.S := ((D.s g).trans d'.toRingEquiv).trans (D.s g).symm
  have hf : ∀ x : Lr K, f (algebraMap (Lr K) (R1T l D.S) x) = algebraMap (Lr K) (R1T l D.S) x := by
    intro x
    show (D.s g).symm (d' (D.s g _)) = _
    rw [hs, AlgEquiv.commutes, RingEquiv.symm_apply_eq, hs]
  refine ⟨AlgEquiv.ofRingEquiv (f := f) hf, fun x => ?_⟩
  show d' x = D.s g ((D.s g).symm (d' (D.s g ((D.s g).symm x))))
  simp

theorem inertiaTrivialModTorsion_of_inertiaLiftConjIsInner (hC : InertiaLiftConjIsInner) : InertiaTrivialOnCohomologyModTorsion := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK Y a b x₁ x₂ y θ hY hUy hθ hdiv hx1 hx2 D ρ hD hRd O _ _ _ _ _ ι χ A e κ hH
    w hw i hi v
  obtain ⟨τ, hτα, hτβ, hconj⟩ := hC p l hpl ka K hK Y a b y hY hUy hdiv D hD hRd w hw i hi
  obtain ⟨hι, hχ, -, -, hA, -, -⟩ := hH
  have hχτ : χ τ = 1 := by
    have h := hχ τ 1 1 (by rw [hτα]; simp [R1c]) (by rw [hτβ]; simp [R1c])
    simp only [map_one, one_pow, mul_one] at h
    apply Units.ext
    apply hι
    rw [h, Units.val_one, map_one]
  have hdu : ∀ g (f : Module.Dual O O), CurveTraceFormula.dualRep (CharacterRankOneRepresentation χ) g f = ((χ g⁻¹ : Oˣ) : O) • f := by
    intro g f
    ext
    simp [CurveTraceFormula.dualRep, CharacterRankOneRepresentation]
    have := f.map_smul (((χ g)⁻¹ : Oˣ) : O) 1
    simpa using this
  have hχτ' : ((χ τ⁻¹ : Oˣ) : O) = 1 := by rw [map_inv, hχτ, inv_one, Units.val_one]
  have hχτ2 : ((χ τ⁻¹⁻¹ : Oˣ) : O) = 1 := by rw [inv_inv, hχτ, Units.val_one]
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨z', hz'A, hz'⟩ := hA i z
  have hcoc : ∀ g h, z.1 (g * h) = z.1 g + CurveTraceFormula.dualRep (CharacterRankOneRepresentation χ) g (z.1 h) := z.2.1
  have hz1 : z.1 1 = 0 := by
    have h := hcoc 1 1
    rw [mul_one, hdu, inv_one, map_one, Units.val_one, one_smul] at h
    simpa using h
  have hzi : z.1 τ⁻¹ = - z.1 τ := by
    have h := hcoc τ⁻¹ τ
    rw [inv_mul_cancel, hz1, hdu, hχτ2, one_smul] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
  have hmem : z' - z ∈ ContinuousOneCoboundaries l (CharacterRankOneRepresentation χ) := by
    refine Submodule.subset_span ⟨z.1 τ, fun d' => ?_⟩
    obtain ⟨d0, hd0⟩ := exists_tower_conj l hD i d'
    have hd0' : d0 = τ⁻¹ * (d' * τ) := by
      rw [hconj d0 d' hd0]; group
    have h1 := hz' d0 d' hd0
    rw [hd0', hcoc, hdu, hχτ2, one_smul, hcoc, hzi] at h1
    show z'.1 d' - z.1 d' = _
    rw [h1]
    abel
  rw [hz'A, (Submodule.Quotient.eq _).2 hmem]

end AffineCurveCorrespondences
end G
end PadicSections
