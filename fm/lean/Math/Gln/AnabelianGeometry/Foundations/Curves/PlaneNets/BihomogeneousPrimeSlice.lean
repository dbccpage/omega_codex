import Gln.AnabelianGeometry.Foundations.Curves.Nets.ReducedPairDiscriminant
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime

namespace PadicSections

theorem no_prime_bihomog_on_reduced_pairs_dual {k : Type} [Field k] (hL : G.BihomogFormFactsDual k) (hS : G.HomogeneousEvalSmul k) (N : VectorNetData k)
    (Si : (Fin 3 → k) → (Fin 3 → k) → Prop) (hdiag : ∀ s, s ≠ 0 → ¬ Si s s)
    (ha : ∀ x, G.IsBihomogClosedIn (fun s s' => N.RedX x s ∧ N.RedX x s') Si)
    (hb : ∀ x, G.IsBihomogClosedIn (fun s s' => N.RedX x s ∧ N.Red s') Si)
    (hb' : ∀ x, G.IsBihomogClosedIn (fun s s' => N.Red s ∧ N.RedX x s') Si)
    (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : G.IsBihomogeneousForm H) (hirr : Irreducible H)
    (hnd : ¬ H ∣ MvPolynomial.rename Sum.inl N.De * MvPolynomial.rename Sum.inr N.De) :
    ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval (Sum.elim s s') H = 0 → Si s s' := by
  intro hall
  obtain ⟨s, s', r, r', z, nsi⟩ := G.exists_reduced_pair_vanishing_not_rel_discr hL (G.projectiveNet hS N)
    (fun s s' => Si s.rep s'.rep) (fun s => hdiag s.rep s.rep_nonzero)
    (fun x => by
      obtain ⟨T, hT, hTS⟩ := ha x
      exact ⟨T, hT, fun s s' hP => hTS s.rep s'.rep ⟨hP.2.2.1, hP.2.2.2⟩⟩)
    (fun x => by
      obtain ⟨T, hT, hTS⟩ := hb x
      exact ⟨T, hT, fun s s' hP => hTS s.rep s'.rep ⟨hP.2.1, hP.2.2⟩⟩)
    (fun x => by
      obtain ⟨T, hT, hTS⟩ := hb' x
      exact ⟨T, hT, fun s s' hP => hTS s.rep s'.rep ⟨hP.1, hP.2.2⟩⟩)
    H hH hirr
    (fun hA => hnd (hA.dvd.trans (dvd_mul_right _ _)))
    (fun hA => hnd (hA.dvd.trans (dvd_mul_left _ _)))
  exact nsi (hall s.rep s'.rep r r' z)

end PadicSections
