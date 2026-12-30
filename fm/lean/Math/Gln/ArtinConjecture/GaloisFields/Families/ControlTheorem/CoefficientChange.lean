import Gln.ArtinConjecture.GaloisFields.Families.ControlTheorem.TwistByPadicPart
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ControlPPartTwist
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

theorem off_p (w : RamanujanSelberg.Pl D.K) (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 : Set (RamanujanSelberg.Pl D.F)) w) : (B.p : NumberField.RingOfIntegers D.K) ∉ w.asIdeal := by
  intro h
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
  have := hP
  refine hw ⟨(ArtinGaloisProofs.DescentsExistUnique.plU D.F P), D.hS0 _ ?_, P, hP, hPw, ((ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := D.F) P).2)⟩
  have h' : (B.p : DworkFamily.St.Zb) ∈ P := by
    rw [← hPw] at h
    simpa [Ideal.under, Ideal.mem_comap] using h
  rw [← (ArtinGaloisProofs.DescentsExistUnique.lies_place_under (K := D.F) P).2]
  simpa [Ideal.under, Ideal.mem_comap] using h'

theorem pPart_loc {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 : Set (RamanujanSelberg.Pl D.F)) w) {j : ℕ}
    {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (ht : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w j ϖ t) : pPart D t = 1 := by
  funext wp
  have hne : wp.1 ≠ w := fun e => off_p w hw (e ▸ wp.2)
  show atW D wp.1 t = 1
  apply Units.ext
  ext a b
  have := ht a b wp.1
  rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq] at this
  rw [this]
  by_cases hab : a = b
  · subst hab
    simp [hne]
  · simp [hab]

theorem locAt {w : RamanujanSelberg.Pl D.K} {j : ℕ} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (ht : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w j ϖ t) :
    IsLocAt D w (Matrix.diagonal fun i : Fin D.N => if i.val < j then (ϖ : w.adicCompletion D.K) else 1) t := by
  refine ⟨?_, fun w' hw' => ?_⟩
  · ext a b
    have := ht a b w
    rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq] at this
    rw [this, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hj : a.val < j
      · simp [hj]
      · simp [hj]
    · simp [hab]
  · apply Units.ext
    ext a b
    have := ht a b w'
    rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq] at this
    rw [this]
    by_cases hab : a = b
    · subst hab
      simp [hw']
    · simp [hab]
end ArtinGaloisProofs.ControlPPartTwist

open ArtinGaloisProofs.ControlPPartTwist in
theorem ArtinGalois.Fam.integralFormComparisonOfWeight_holds : ArtinGalois.Fam.IntegralFormComparisonOfWeight := by
  unfold ArtinGalois.Fam.IntegralFormComparisonOfWeight ArtinGalois.Fam.IntegralFormModuleComparison
  intro hW B D c lam W Lt U' Uw hF hL hA
  obtain ⟨wt, V, iA, iM, σ, e, hwt, hbij, heq⟩ := hW B D lam W
  have hT := tw_of c U' hF hA
  refine ⟨wt, V, iA, iM, σ, PureTensorSpan₂ W, inferInstance, inferInstance, rhoOf D (aS W) hT.one hT.mul, e, hwt, hbij,
    fun γ v => heq γ v _ rfl, fun i => ⟨hI hT i, hI_inj hT i, ?_⟩⟩
  intro w j T hTop ϖ hϖ t ht φp hφ x
  have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 : Set (RamanujanSelberg.Pl D.F)) w.1 := fun ⟨v, hv, ho⟩ => w.2 ⟨v, Or.inl hv, ho⟩
  have hat : aS W t = LinearMap.id := LinearMap.ext fun v => Subtype.ext (by
    rw [aS_apply, pPart_loc hw ht, map_one]; rfl)
  exact hI_comm hT i T φp (hecke hT t hat (ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL t) T (hTop _ hϖ t (locAt ht)) φp hφ) x
