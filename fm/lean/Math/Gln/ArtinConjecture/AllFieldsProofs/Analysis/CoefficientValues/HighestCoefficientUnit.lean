import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UnitMeasures
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.OverconvergentInverse
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.HighestCoefficientDominance
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.BoundaryVector.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} [HasQuad K]
  [Algebra (NormalClosureIntegers K)[X] Λ] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] [IsAddTorsionFree Λ] {P : Par N}

variable (C F S) in
theorem exists_isUnit_tn_hiIn (hι : IsPointWithWeightVariable K ι) (nil : IsNilpotent (algebraMap (NormalClosureIntegers K)[X] Λ .X)) :
    ∀ᶠ y in farOn C 𝔈 S P.s P.big, ∃ γ, IsUnit (tn F P.s (ι ∘ P.hiIn Λ) y.1 γ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  let : Algebra (NormalClosureIntegers K)[X] (NormalClosureIntegers K) := (Polynomial.evalRingHom (0 : NormalClosureIntegers K)).toAlgebra
  have : IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] (NormalClosureIntegers K) := .of_algebraMap_eq fun z => by
    simp [RingHom.algebraMap_toAlgebra, Polynomial.algebraMap_apply]
  have x0 : algebraMap (NormalClosureIntegers K)[X] (NormalClosureIntegers K) .X = 0 := by simp [RingHom.algebraMap_toAlgebra]
  let ι₀ : NormalClosureIntegers K →+* C := (algebraMap ℂ_[p] C).comp (algebraMap (NormalClosureIntegers K) ℂ_[p])
  have ok₀ (a : NormalClosureIntegers K) : ι₀ (algebraMap (NormalClosureIntegers K)[X] (NormalClosureIntegers K) (Polynomial.C a)) = algebraMap ℂ_[p] C (a : PadicAlgCl p) := by
    simp [ι₀, RingHom.algebraMap_toAlgebra]; rfl
  have pt : IsPoint ι₀ := (BoundaryVector.isPoint K).imp fun M ⟨ρ, r0, r1, h⟩ => ⟨ρ, r0, r1, fun k a m => by
    simpa [ι₀] using h k a m⟩
  have hι₀ : IsPt p ι₀ := ⟨pt, fun z => rfl⟩
  obtain ⟨l, c, sc⟩ := exists_isScal_reference F P.s (NormalClosureIntegers K) C C S (b := P.big) P.strictAnti_wts P.one_le_wts_add_big
  have sc := (P.isScal_iff x0 hι₀ le_rfl).2 (sc ι₀ hι₀)
  obtain ⟨γ, hγ⟩ := exists_unit_hi (Λ := NormalClosureIntegers K) F S (P := P) P.s
  obtain ⟨r, o⟩ := sc.isOver
  have u := sc.unit.mul hγ
  have oi := isOver_inv (o γ).isOver u
  have alg : ∀ᶠ y in farOn C 𝔈 S P.s P.big, IsAlg y.1.χ :=
    (S.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ k => k.isAlg⟩)).filter_mono inf_le_left
  filter_upwards [sc.value, alg, mem_inf_of_right (mem_principal_self _),
    ((E.val_mul pt (o γ).isOver oi).and (E.val_one pt)) |> fun h => (S.of_near h).filter_mono inf_le_left] with y ⟨hc, v⟩ alg pos ⟨e, one⟩
  refine ⟨γ, ?_⟩
  have u₀ : IsUnit (tn F P.s (ι₀ ∘ P.hiIn (NormalClosureIntegers K)) y.1 γ) := by
    rw [v γ]
    refine hc.mul ?_
    rw [IsUnit.mul_val_inv, one] at e
    exact .of_mul_eq_one _ e.symm
  have okι (a : NormalClosureIntegers K) : ι (algebraMap _ Λ (Polynomial.C a)) = algebraMap C A (ι₀ (algebraMap (NormalClosureIntegers K)[X] (NormalClosureIntegers K) (Polynomial.C a))) := by
    rw [hι.ok, ok₀, ← IsScalarTower.algebraMap_apply]
  obtain ⟨h, c', U⟩ := DominantUnitDifference.hi_dom P ι hι.point.bdd (fun a => hι.ok a) alg pos.2
  obtain ⟨h', c'', U₀⟩ := DominantUnitDifference.hi_dom P ι₀ pt.bdd ok₀ alg pos.2
  obtain ⟨k, hk⟩ := nil.map ι
  have m := DominantUnitDifference.tt_sub_mem (I := Ideal.span {ι (algebraMap (NormalClosureIntegers K)[X] Λ .X)}) F U U₀ (fun x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (DominantUnitDifference.hi_sub_mem P ι ι₀ hι.point.bdd pt.bdd okι x0 x))
    (scalePole (-(2 * (y.1.n / 2 : ℕ))) γ)
  have nz : IsNilpotent (tn F P.s (ι ∘ P.hiIn Λ) y.1 γ - algebraMap C A (tn F P.s (ι₀ ∘ P.hiIn (NormalClosureIntegers K)) y.1 γ)) :=
    ⟨k, DominantUnitDifference.eq_zero_of_closure (fun b hb => by
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hb
      rw [mul_pow, hk, zero_mul]) m⟩
  simpa using nz.isUnit_add_left_of_commute (u₀.map (algebraMap C A)) (.all _ _)

end ArtinAllFieldsProofs.AnalyticCoefficientValues
