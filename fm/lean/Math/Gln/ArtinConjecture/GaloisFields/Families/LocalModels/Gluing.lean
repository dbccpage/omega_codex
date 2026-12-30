import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.UniquenessAndRelations
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.limitModelOfUniqueBounded_holds : ArtinGalois.Fam.LimitModelOfUniqueBounded := by
  unfold ArtinGalois.Fam.LimitModelOfUniqueBounded
  intro hU hB hR hL
  unfold ArtinGalois.Fam.LimitModelOfCompleteness
  intro hOps hGal hc hFin hCc
  unfold ArtinGalois.Fam.LimitOfLocalMinimalModels
  intro B D c W0 hN hS πU hπ hloc
  choose P t ht hP using fun n (𝔞 : ArtinGalois.Fam.OpenIwasawaIdeal D c n) => hloc n 𝔞.1 𝔞.2
  obtain ⟨m, hm⟩ := hB hOps hGal hFin hCc B D c W0 hN hS πU hπ
  exact hL hc hFin B D c W0 hN hS πU hπ P t ht hP
    (fun n 𝔞' 𝔞 h => hU hOps hGal hFin hCc B D c W0 hN hS πU hπ n _ _ h 𝔞'.2 𝔞.2 _ _ _ (hP n 𝔞') _ _ _ (hP n 𝔞))
    ⟨m, fun n 𝔞 hne => hm n 𝔞.1 𝔞.2 hne _ _ _ (hP n 𝔞)⟩
    (fun n 𝔞 => hR hOps hGal hFin hCc B D c W0 hN hS πU hπ n 𝔞.1 𝔞.2 _ _ _ (hP n 𝔞))
