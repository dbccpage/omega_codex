import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelCases
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryComparison.CommutingProjectors
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem _root_.ArtinGaloisProofs.OrdinaryProjectorComparison.concl_of_ord {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}
    {cc : ℕ} {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K} (o : OperatorChoiceAtLevel W0 f0 cc πU)
    (hfd : FiniteDimensional (Ql B.p) (TwistedCohomologyAtPoint W0 f0 cc D.β)) (hfi : Finite (InvertibleOperatorIndex D 0)) (hfk : Finite (NilpotentOperatorIndex D 0))
    (hcomm : ∀ x y : InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0, Commute (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β) x)
      (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β) y))
    (hT : ∀ (w : PlaceOutsideLevel D 0) (j : Fin D.N) (x : InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0),
      Commute (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β) x) (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j))))
    (h : OrdinaryComparisonConclusion o) : LevelZeroComparisonConclusion o := by
  unfold OrdinaryComparisonConclusion at h
  unfold LevelZeroComparisonConclusion
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, hint, hlev, g0, hinj, hhk⟩ := h
  have : Fintype (InvertibleOperatorIndex D 0 ⊕ NilpotentOperatorIndex D 0) := Fintype.ofFinite _
  obtain ⟨ε, hε, hr, hc⟩ := ArtinGaloisProofs.cmp0c.exists_proj_fam (K := Ql B.p) (Sum.elim (InvertibleOperatorFamilyAtLevel o D.β) (TopNilpotentOperatorFamily o D.β))
    (Sum.elim (fun _ a => ‖a‖ = 1) (fun _ a => ‖a‖ < 1)) hcomm Finset.univ
  have hr' : LinearMap.range ε = P3o o := by
    rw [hr]
    simp only [Finset.mem_univ, iInf_true]
    rw [iInf_sum]
    rfl
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, hint, hlev, g0 ∘ₗ ε, ?_, ?_⟩
  · intro x hx hg
    have hx' : x ∈ LinearMap.range ε := by rw [hr']; exact hx
    have hεx : ε x = x := (LinearMap.IsIdempotentElem.mem_range_iff hε).mp hx'
    apply hinj x hx
    rw [LinearMap.comp_apply, hεx] at hg
    exact hg
  · intro w j ϖ hϖ t ht φp hφ x
    have hxm : ε x ∈ P3o o := by rw [← hr']; exact LinearMap.mem_range_self ε x
    have hce : Commute ε (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j))) := hc _ fun i _ => hT w j i
    have hsw : ε (twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j)) x) = twistedCohomologyEnd D.β (cochainMapOfHom D (o.T w j)) (ε x) :=
      congrArg (fun F : Module.End (Ql B.p) (TwistedCohomologyAtPoint W0 f0 cc D.β) => F x) hce.eq
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hsw]
    exact hhk w j ϖ hϖ t ht φp hφ (ε x) hxm

set_option maxHeartbeats 800000 in
theorem comparisonFinOrderOfControl_holds : ArtinGalois.Fam.ComparisonFinOrderOfControl := by
  unfold ArtinGalois.Fam.ComparisonFinOrderOfControl
  intro hE hComm hOrd hO hG hF hOF B D c W0 C hOK hS χ f0 hδ hμ hEv hn hu I hI hfin hcpl πU hπ c0
  have hP : LevelZeroPointHypotheses W0 C χ f0 := ⟨hO, hG, hF, hOF, hOK, hS, hδ, Or.inl hμ, hEv, hn, hu, I, hI, hfin, hcpl⟩
  obtain ⟨c1, h1⟩ := hE B D c W0 C χ f0 πU hP hπ
  obtain ⟨c2, h2⟩ := hComm B D c W0 C χ f0 πU hP hπ
  obtain ⟨c3, h3⟩ := hOrd B D c W0 C χ f0 πU hP hμ hπ
  obtain ⟨cc, hcc, k1, k2, k3⟩ : ∃ cc, c0 ≤ cc ∧ c1 ≤ cc ∧ c2 ≤ cc ∧ c3 ≤ cc :=
    ⟨c0 + c1 + c2 + c3, by omega, by omega, by omega, by omega⟩
  obtain ⟨o⟩ := h1 cc k1
  obtain ⟨hfd, hfi, hfk, hcomm, hT⟩ := h2 cc k2 o
  exact ⟨cc, hcc, o, ArtinGaloisProofs.OrdinaryProjectorComparison.concl_of_ord o hfd hfi hfk hcomm hT (h3 cc k3 o)⟩

end ArtinGalois.Fam
