import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ExponentialChart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.DerivativeSmoothness
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Matrix
namespace ArtinGaloisProofs.FiniteLiftChart
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison ArtinGaloisProofs.drd
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def finLift (f : FiniteAdelicGL₁₁ D) : RamanujanSelberg.G D.K D.N where
  val := pm D 1 f.val
  inv := pm D 1 (f⁻¹).val
  val_inv := by rw [prodMatrix_mul₃, one_mul, Units.mul_inv, pm_one]
  inv_val := by rw [prodMatrix_mul₃, one_mul, Units.inv_mul, pm_one]

theorem finitePart_finLift (f : FiniteAdelicGL₁₁ D) : adelicFinitePart D (finLift D f) = f :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem rg_finLift_eq_one (f : FiniteAdelicGL₁₁ D) (ι : D.K →+* ℂ) : rg D ι (finLift D f) = 1 := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show ext D ι (((1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) a b) (InfinitePlace.mk ι)) = _
  by_cases h : a = b
  · subst h
    rw [Matrix.one_apply_eq, Units.val_one, Matrix.one_apply_eq]
    exact map_one _
  · rw [Matrix.one_apply_ne h, Units.val_one, Matrix.one_apply_ne h]
    exact map_zero _

theorem twistedCoord_finLift (f : FiniteAdelicGL₁₁ D) (ι : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι (finLift D f) = 1 := by
  rw [ArtinGaloisProofs.drd.twistedCoord_eq_ite_embeddingCoord, rg_finLift_eq_one]
  split_ifs <;> simp

theorem finitePart_lift_eq_one (g : InfinitePlace D.K → GL (Fin D.N) ℂ) : adelicFinitePart D (lift D g) = 1 :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem one_eq (ι : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι 1 = 1 := by
  rw [ArtinGaloisProofs.drd.twistedCoord_eq_ite_embeddingCoord]; split_ifs <;> simp

theorem chart_inj (x y : RamanujanSelberg.G D.K D.N) (hf : adelicFinitePart D x = adelicFinitePart D y)
    (h : ∀ ι, Phi D j ι → twistedInfiniteCoordinate D j ι x = twistedInfiniteCoordinate D j ι y) : x = y := by
  have key : ∀ u : RamanujanSelberg.G D.K D.N, adelicFinitePart D u = 1 → FinOne D u := fun u hu => (finOne_iff D u).mpr
    (fun a b => by
      have := congrArg (fun v : FiniteAdelicGL₁₁ D => v.val a b) hu
      simp only [Units.val_one, Matrix.one_apply] at this
      exact this)
  have e : x⁻¹ * y = 1 := by
    refine eq_of_twistedCoord_eq_on_cmType D j (key _ ?_) (key _ (map_one _)) fun ι hι => ?_
    · rw [map_mul, map_inv, hf, inv_mul_cancel]
    · have e1 : twistedInfiniteCoordinate D j ι x⁻¹ * twistedInfiniteCoordinate D j ι x = 1 := by
        rw [← twistedCoord_mul_eq, inv_mul_cancel, one_eq]
      rw [twistedCoord_mul_eq, ← h ι hι, e1, one_eq]
  exact inv_mul_eq_one.mp e

theorem chart_surj (f : FiniteAdelicGL₁₁ D) (g : EmbeddingsInPhi D j → GL (Fin D.N) ℂ) :
    ∃ h, adelicFinitePart D h = f ∧ ∀ ι : EmbeddingsInPhi D j, twistedInfiniteCoordinate D j ι.1 h = g ι := by
  let T : (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι => if hp : Phi D j ι then g ⟨ι, hp⟩
    else inverseTransposeHom₄ (cG D (g ⟨cj D ι, by by_contra hc; exact hp ((phi_xor D j ι).mpr hc)⟩))
  have hT : ∀ ι, Phi D j ι → T (cj D ι) = inverseTransposeHom₄ (cG D (T ι)) := fun ι hι => by
    have hn := (phi_xor D j ι).mp hι
    simp only [T, dif_pos hι, dif_neg hn]
    congr 3
    exact Subtype.ext (conjEmbedding_conj_self D ι)
  refine ⟨finLift D f * lift D (gT D j T), ?_, fun ι => ?_⟩
  · rw [map_mul, finitePart_finLift, finitePart_lift_eq_one, mul_one]
  · rw [twistedCoord_mul_eq, twistedCoord_finLift, one_mul, twistedCoord_lift D j T hT]
    simp only [T, dif_pos (show Phi D j ι.1 from ι.2)]

end ArtinGaloisProofs.FiniteLiftChart

theorem ArtinGalois.HarmonicFormComparison.chartP_holds : ArtinGalois.HarmonicFormComparison.ChartP := by
  unfold ArtinGalois.HarmonicFormComparison.ChartP
  intro B D j
  refine ⟨fun ι => ArtinGaloisProofs.drd.phi_xor D j ι, fun x ι hι => ?_, ArtinGaloisProofs.FiniteLiftChart.chart_inj D j,
    ArtinGaloisProofs.FiniteLiftChart.chart_surj D j, fun Y => ArtinGaloisProofs.drd.ex_spec D j Y⟩
  have := ArtinGaloisProofs.drd.twistedCoord_eq_conj_conjEmbedding D j (ArtinGalois.HarmonicFormComparison.cj D ι) (by rw [ArtinGaloisProofs.drd.conjEmbedding_conj_self]; exact hι) x
  rwa [ArtinGaloisProofs.drd.conjEmbedding_conj_self] at this
