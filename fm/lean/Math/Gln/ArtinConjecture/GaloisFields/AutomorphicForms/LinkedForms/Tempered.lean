import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main

set_option autoImplicit false

theorem ArtinGalois.BNodes.linkedTempered_holds : ArtinGalois.BNodes.LinkedTempered := by
  unfold ArtinGalois.BNodes.LinkedTempered
  intro p _ d1 d2 d3 d4
  have := d4.cm
  obtain ⟨τ⟩ : Nonempty (d2.k →+* ℂ) := inferInstance
  obtain ⟨l, hl, -, hz⟩ := d4.linked.pol.2.1 τ
  refine CyclicBaseChange.ramAlg _ (Or.inr d4.cm) d4.f ⟨τ, l, hl, fun a ha b hb => ?_⟩
  obtain ⟨m, rfl⟩ := hz a ha
  obtain ⟨m', rfl⟩ := hz b hb
  exact ⟨m - m', by simp⟩
