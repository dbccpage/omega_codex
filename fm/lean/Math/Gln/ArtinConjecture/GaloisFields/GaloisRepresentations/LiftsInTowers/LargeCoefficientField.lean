import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.SpanUnderExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem lifts_incl {d9 : I9 d8} {E E' : LocalLiftingRing.Cf p} (h : E ≤ E') (fd' : FiniteDimensional ℚ_[p] E')
    {r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)} (hL : Lifts d9 E r₀ r₁) :
    Lifts d9 E' (LocalLiftingRing.push (incl h) r₀) (LocalLiftingRing.push (incl h) r₁) := by
  have e : LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E') ∘ LocalLiftingRing.push (incl h) = LocalLiftingRing.push (ArtinGalois.Lift.toPadicAlgClosure E) (n := p) := by
    funext r; rw [Function.comp_apply, push_push, toQl_comp_incl]
  refine ⟨fd', isLift_push _ (incl_jac h) hL.l0, isLift_push _ (incl_jac h) hL.l1, ?_, ?_,
    spansE_incl h hL.s0, spansE_incl h hL.s1⟩
  · have := hL.i0; rwa [← congrFun e r₀] at this
  · obtain ⟨hh, hi⟩ := hL.i1; exact ⟨hh, by rwa [← congrFun e r₁] at hi⟩

theorem large_ex (k : Fld) (hk : FiniteDimensional ℚ k) (E : LocalLiftingRing.Cf p) (fd : FiniteDimensional ℚ_[p] E) :
    ∃ E' : LocalLiftingRing.Cf p, E ≤ E' ∧ FiniteDimensional ℚ_[p] E' ∧ ∀ P, LocalLiftingRing.Large E' k P := by
  haveI : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := hk }
  obtain ⟨E1, fd1, h1⟩ := AutomorphicRepresentationsGL.LB.large (l := p) k
  refine ⟨E ⊔ E1, le_sup_left, IntermediateField.finiteDimensional_sup E E1, fun P j _ a ha => ?_⟩
  have := h1 (j.comp (algebraMap k Qb)) ⟨a, ha⟩
  exact le_sup_right (a := E) this

end ArtinGaloisProofs.B3pre2
