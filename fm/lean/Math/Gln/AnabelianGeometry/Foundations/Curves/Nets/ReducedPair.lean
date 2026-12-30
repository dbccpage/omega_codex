import Gln.AnabelianGeometry.Foundations.Curves.Nets.BihomogeneousZeros

namespace PadicSections
namespace G

variable {k : Type} [Field k]

theorem exists_reduced_pair_vanishing_not_rel (hL : BihomogFormFacts k) (N : DivisorNet k) (Si : NetPlanePoint k → NetPlanePoint k → Prop)
    (hdiag : ∀ s, ¬ Si s s) (ha : NetClosedOnPencilSquare N Si) (hb : NetClosedOnPencilTimesNet N Si) (hb' : NetClosedOnNetTimesPencil N Si)
    (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : IsBihomogeneousForm H) (hirr : Irreducible H)
    (h1 : ¬ Associated H (MvPolynomial.rename Sum.inl N.De))
    (h2 : ¬ Associated H (MvPolynomial.rename Sum.inr N.De)) :
    ∃ s s', N.Red s ∧ N.Red s' ∧ ProductFormVanishesAt H s s' ∧ ¬ Si s s' := by
  by_contra hcon
  push_neg at hcon
  have G1 : ∀ s, N.Red s → ¬ ProductFormVanishesAt H s s := fun s hs hz => hdiag s (hcon s s hs hs hz)
  have nonDe : ∀ s, ¬ N.Red s → TernaryFormVanishesAt N.De s := by
    intro s hs
    obtain ⟨x, rfl⟩ := N.nonred s hs
    exact N.Form_vanishes_at_point x
  have redOf : ∀ s, ¬ TernaryFormVanishesAt N.De s → N.Red s := fun s h => by_contra fun h' => h (nonDe s h')
  have DeH : ∃ d, N.De.IsHomogeneous d := by
    obtain ⟨d, _, hd⟩ := N.Form_homogeneous_degree
    exact ⟨d, hd⟩
  have hDinf := hL.diag H hH hirr.not_isUnit
  have assoc : ∀ F : MvPolynomial (Fin 3) k, (∃ d, F.IsHomogeneous d) → Irreducible F →
      (∀ s, ProductFormVanishesAt H s s ↔ TernaryFormVanishesAt F s) → Associated N.De F := by
    intro F hFh hFi hFz
    apply Irreducible.associated_of_dvd N.Form_irreducible hFi
    apply N.Form_divisibility F hFh
    intro hfin
    apply hDinf
    apply (hfin.image N.sx).subset
    intro s hs
    have hs' : ProductFormVanishesAt H s s := hs
    have hR : ¬ N.Red s := fun h => G1 s h hs'
    obtain ⟨x, rfl⟩ := N.nonred s hR
    exact ⟨x, (hFz _).1 hs', rfl⟩
  have S1 : {s : NetPlanePoint k | ∀ s', ProductFormVanishesAt H s s'}.Finite := by
    by_contra hinf
    obtain ⟨F, hFh, hFi, hFa, hFz⟩ := hL.slice H hH hirr hinf
    exact h1 (hFa.trans ((assoc F hFh hFi (fun s => hFz s s)).symm.map (MvPolynomial.rename Sum.inl)))
  have S2 : {s' : NetPlanePoint k | ∀ s, ProductFormVanishesAt H s s'}.Finite := by
    by_contra hinf
    obtain ⟨F, hFh, hFi, hFa, hFz⟩ := hL.slice' H hH hirr hinf
    exact h2 (hFa.trans ((assoc F hFh hFi (fun s => hFz s s)).symm.map (MvPolynomial.rename Sum.inr)))
  have S3 : (N.sx '' {x | ¬ N.RedX x (N.sx x)}).Finite := N.finite_exceptional_points.image _
  obtain ⟨p, hpD, hpn⟩ := (hDinf.diff (S1.union (S2.union S3))).nonempty
  simp only [Set.mem_union, not_or] at hpn
  obtain ⟨hp1, hp2, hp3⟩ := hpn
  have hpD' : ProductFormVanishesAt H p p := hpD
  have hpR : ¬ N.Red p := fun h => G1 p h hpD'
  obtain ⟨x, rfl⟩ := N.nonred p hpR
  have hq1 : ∃ s', ¬ ProductFormVanishesAt H (N.sx x) s' := by
    by_contra hh
    push_neg at hh
    exact hp1 hh
  have hq2 : ∃ s, ¬ ProductFormVanishesAt H s (N.sx x) := by
    by_contra hh
    push_neg at hh
    exact hp2 hh
  have hRX : N.RedX x (N.sx x) := by
    by_contra hh
    exact hp3 ⟨x, hh, rfl⟩
  set l := N.l x with hl
  set BadL : Set (NetPlanePoint k) := {s | PlanePointOnLine l s ∧ TernaryFormVanishesAt N.De s} with hBadL
  have hBad : BadL.Finite := hL.line l N.De (N.l_ne x) N.Form_irreducible N.Form_homogeneous_degree
  have redOn : ∀ s, PlanePointOnLine l s → s ∉ BadL → N.Red s :=
    fun s hs hb0 => redOf s (fun hz => hb0 ⟨hs, hz⟩)
  obtain ⟨s0, hs0, hs0b⟩ := ((hL.lineInf l (N.l_ne x)).diff hBad).nonempty
  have Hnz : ∃ s s', PlanePointOnLine l s ∧ PlanePointOnLine l s' ∧ ¬ ProductFormVanishesAt H s s' :=
    ⟨s0, s0, hs0, hs0, G1 s0 (redOn s0 hs0 hs0b)⟩
  obtain ⟨Ta, hTa, hTaS⟩ := ha x
  have hA := hL.caseA l H Ta BadL (N.sx x) (N.l_ne x) hH hTa hBad Hnz (N.point_on_line x) hpD' (by
    intro s s' hs hs' hsb hsb' hz
    have r1 := redOn s hs hsb
    have r2 := redOn s' hs' hsb'
    exact (hTaS s s' ⟨hs, hs', N.redX_of_red x s hs r1, N.redX_of_red x s' hs' r2⟩).1
      (hcon s s' r1 r2 hz))
  rcases hA with hA | hA | hA
  · exact hdiag _ ((hTaS _ _ ⟨N.point_on_line x, N.point_on_line x, hRX, hRX⟩).2 hA)
  · obtain ⟨Tb, hTb, hTbS⟩ := hb x
    have hB := hL.caseB l H Tb BadL N.De (N.sx x) (N.l_ne x) hH hTb hBad DeH hBad (N.point_on_line x)
      Hnz hq1 hA (by
        intro s s' hs hsb hD hz
        have r1 := redOn s hs hsb
        have r2 := redOf s' hD
        exact (hTbS s s' ⟨hs, N.redX_of_red x s hs r1, r2⟩).1 (hcon s s' r1 r2 hz))
    have key : ∀ h ∈ Ta, ∀ s', PlanePointOnLine l s' → s' ∉ BadL → ProductFormVanishesAt h (N.sx x) s' := by
      intro h hh s' hs' hsb
      have r2 := redOn s' hs' hsb
      have hSi : Si (N.sx x) s' :=
        (hTbS _ _ ⟨N.point_on_line x, hRX, r2⟩).2 (fun h' hh' => hB h' hh' s' hs')
      exact (hTaS _ _ ⟨N.point_on_line x, hs', hRX, N.redX_of_red x s' hs' r2⟩).1 hSi h hh
    apply hdiag (N.sx x)
    refine (hTaS _ _ ⟨N.point_on_line x, N.point_on_line x, hRX, hRX⟩).2 ?_
    intro h hh
    refine hL.lineAll l h (N.sx x) (N.l_ne x) (hTa h hh) (hBad.subset ?_) _ (N.point_on_line x)
    rintro s' ⟨hs', hn⟩
    by_contra hb0
    exact hn (key h hh s' hs' hb0)
  · obtain ⟨Tc, hTc, hTcS⟩ := hb' x
    have hC := hL.caseB' l H Tc BadL N.De (N.sx x) (N.l_ne x) hH hTc hBad DeH hBad (N.point_on_line x)
      Hnz hq2 hA (by
        intro s s' hs' hsb hD hz
        have r1 := redOf s hD
        have r2 := redOn s' hs' hsb
        exact (hTcS s s' ⟨r1, hs', N.redX_of_red x s' hs' r2⟩).1 (hcon s s' r1 r2 hz))
    have key : ∀ h ∈ Ta, ∀ s, PlanePointOnLine l s → s ∉ BadL → ProductFormVanishesAt h s (N.sx x) := by
      intro h hh s hs hsb
      have r1 := redOn s hs hsb
      have hSi : Si s (N.sx x) :=
        (hTcS _ _ ⟨r1, N.point_on_line x, hRX⟩).2 (fun h' hh' => hC h' hh' s hs)
      exact (hTaS _ _ ⟨hs, N.point_on_line x, N.redX_of_red x s hs r1, hRX⟩).1 hSi h hh
    apply hdiag (N.sx x)
    refine (hTaS _ _ ⟨N.point_on_line x, N.point_on_line x, hRX, hRX⟩).2 ?_
    intro h hh
    refine hL.lineAll' l h (N.sx x) (N.l_ne x) (hTa h hh) (hBad.subset ?_) _ (N.point_on_line x)
    rintro s ⟨hs, hn⟩
    by_contra hb0
    exact hn (key h hh s hs hb0)

end G
end PadicSections
