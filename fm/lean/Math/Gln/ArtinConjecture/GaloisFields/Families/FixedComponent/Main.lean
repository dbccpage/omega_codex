import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import Gln.ArtinConjecture.GaloisFields.Families.FixedComponent.LocalQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

theorem ArtinGalois.Fam.simplePointUniqueComponentImplication_holds : ArtinGalois.Fam.SimplePointUniqueComponentImplication := by
  unfold ArtinGalois.Fam.SimplePointUniqueComponentImplication
  intro _ _ h63
  unfold ArtinGalois.Fam.SimplePointUniqueComponent
  intro B D c H C hC b L _ _ y hS Q hQ hQy hinj
  have := ArtinGaloisProofs.f6_64.familyBase_isNormalCompleteNoetherianLocal b
  have hfin : Module.Finite b.A (b.X C) := ArtinGaloisProofs.f6_64.x_finite b C hC
  have : IsNoetherianRing (b.X C) := .of_finite b.A _
  obtain ⟨g, hg, het, -⟩ := h63 B D c H C hC b L y hS (.inr ⟨Q, hQ, hQy, hinj⟩)
  have hP : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  have hQp : Q.IsPrime := hQ.1.1
  have hQf : Module.Finite b.A (b.X C ⧸ Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ b.A Q).toLinearMap Ideal.Quotient.mk_surjective
  refine ⟨fun Q' hQ' hQ'y => ArtinGaloisProofs.f6_64.unique_away (A := b.A) (g := g) (P := RingHom.ker y) hg hQ' hQ hQ'y hQy,
    ?_, hQf, ?_⟩
  · exact ArtinGaloisProofs.EtaleComponentOfUnibranch.quot_local (A := b.A) Q
  · intro a _ ha hinv t t' ht
    rw [ArtinGaloisProofs.EtaleComponentOfUnibranch.eq_levelwiseGaloisAction_of_actRel ha ht]
    obtain ⟨u, hu, hu0⟩ := ArtinGaloisProofs.EtaleComponentOfUnibranch.fix_of_unram (A := b.A) g y hg (ArtinGaloisProofs.EtaleComponentOfUnibranch.σX hC ha)
      (ArtinGaloisProofs.EtaleComponentOfUnibranch.y_fix hC ha y hinv) (Ideal.Quotient.mk _ (b.incl t))
    have hmem : ArtinGaloisProofs.EtaleComponentOfUnibranch.σX hC ha (Ideal.Quotient.mk _ (b.incl t)) - Ideal.Quotient.mk _ (b.incl t) ∈ Q :=
      (hQp.mem_or_mem (by rw [hu0]; exact Q.zero_mem)).resolve_left fun h => hu (hQy h)
    rw [ArtinGaloisProofs.EtaleComponentOfUnibranch.σX_mk, ArtinGaloisProofs.EtaleComponentOfUnibranch.σT_incl] at hmem
    exact Ideal.Quotient.eq.2 hmem
