import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.FundamentalChain
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical

theorem ArtinGalois.FundamentalChainPullback.pullFund_holds : ArtinGalois.FundamentalChainPullback.PullFund := by
  unfold ArtinGalois.FundamentalChainPullback.PullFund
  intro K _ _ N X Y o p c ch L hΦ hpo hXs _ hP hVU
  obtain ⟨-, -, hF, -, -⟩ := hP
  have key := ArtinGaloisProofs.z4pull.core (X := X) (Y := Y) o c ch hXs hF hVU
  obtain ⟨pX, Φ, tX, kX, aX, crX, dX, ξX, hwX, UX, oX, cpX, nX, qX, q'X, b0X, b2X⟩ := X
  obtain ⟨pY, Φ', tY, kY, aY, crY, dY, ξY, hwY, UY, oY, cpY, nY, qY, q'Y, b0Y, b2Y⟩ := Y
  dsimp only at hΦ
  subst hΦ
  obtain rfl := eq_of_heq hpo
  have e : ArtinGalois.FundamentalChainPullback.pullbackChain ⟨pX, Φ', tX, kX, aX, crX, dX, ξX, hwX, UX, oX, cpX, nX, qX, q'X, b0X, b2X⟩
      ⟨pY, Φ', tY, kY, aY, crY, dY, ξY, hwY, UY, oY, cpY, nY, qY, q'Y, b0Y, b2Y⟩ ch =
      ArtinGaloisProofs.z4pull.pb ⟨pX, Φ', tX, kX, aX, crX, dX, ξX, hwX, UX, oX, cpX, nX, qX, q'X, b0X, b2X⟩
      ⟨pY, Φ', tY, kY, aY, crY, dY, ξY, hwY, UY, oY, cpY, nY, qY, q'Y, b0Y, b2Y⟩ ch := by
    unfold ArtinGalois.FundamentalChainPullback.pullbackChain ArtinGaloisProofs.z4pull.pb
    congr 1
    funext σ n
    rw [finsum_eq_sum_of_support_subset _ (s := ArtinGaloisProofs.z4pull.fib _ _ _) ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_pos ((ArtinGaloisProofs.z4pull.levelProjection_eq_iff hVU x _).1 ((ArtinGaloisProofs.z4pull.mem_fib hVU _ x).1 hx))]
      congr 1
      funext i
      refine Prod.ext ?_ rfl
      funext s a b
      simp [ArtinGalois.FundamentalChainPullback.lift, ArtinGaloisProofs.z4pull.lift', ArtinGalois.FundamentalChainPullback.phi, ArtinGalois.FundamentalChainPullback.ec, ArtinGalois.FundamentalChainPullback.tau]
    · exact Function.support_subset_iff'.2 fun x hx => if_neg fun h =>
        hx ((ArtinGaloisProofs.z4pull.mem_fib hVU _ x).2 ((ArtinGaloisProofs.z4pull.levelProjection_eq_iff hVU x _).2 h))
  rw [e]
  exact key
