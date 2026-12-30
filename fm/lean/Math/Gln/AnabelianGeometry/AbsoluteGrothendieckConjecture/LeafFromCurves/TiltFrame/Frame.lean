import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TiltFrame.FrobeniusIntegrality

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1 AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

theorem tiltFrameExistence_holds (p : ℕ) [Fact p.Prime] : TiltFrameExistence p := by
  intro hF K _ _ _ _ _ E _ _ _ _ _ T h LL G Gi hN
  exact hF E h T.mu (inc p E (∑ i ∈ Finset.range p, WittVector.teichmuller p (T.eps 0) ^ i)) G Gi
    (fun j n => ac_mu_coeff_le T j n)
    (fun j => by rw [ac_mu_coeff0]; exact sub_ne_zero.2 (ac_eps_ne_one T j))
    (ac_mu_tendsto T) (ac_xi_sub_p T) (ac_mu_frob T) hN.1 hN.2.1
    (fun i j hij => ⟨intM_inv_mul_of_le T LL hN i j hij, intM_mu_smul_inv_mul T LL hN i j⟩)
    (fun j => ⟨intM_inv_mul_frobenius_succ T LL hN j, intM_xi_smul_frobenius_inv_succ_mul T LL hN j⟩)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
