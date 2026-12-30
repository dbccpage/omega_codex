import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

theorem carriesFunctionsAlong_inverse {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {τ : ℂ ≃+* ℂ} {t : Y ≃ Y'} {A : Set C(Y, ℂ)} {A' : Set C(Y', ℂ)}
    (h : CarriesFunctionsAlong τ t A A') : CarriesFunctionsAlong τ.symm t.symm A' A := by
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf, e⟩ := h.2 f' hf'
    refine ⟨f, hf, fun y' => ?_⟩
    have := e (t.symm y')
    rw [Equiv.apply_symm_apply] at this
    rw [this, RingEquiv.symm_apply_apply]
  · obtain ⟨f', hf', e⟩ := h.1 f hf
    refine ⟨f', hf', fun y' => ?_⟩
    have := e (t.symm y')
    rw [Equiv.apply_symm_apply] at this
    rw [this, RingEquiv.symm_apply_apply]

theorem Cj_symm₂ {τ : ℂ ≃+* ℂ} {t : X ≃ X'} {O : Subalgebra ℂ C(X, ℂ)}
    {O' : Subalgebra ℂ C(X', ℂ)} (h : ConjugateVarietyPair τ t O O') : ConjugateVarietyPair τ.symm t.symm O' O :=
  ⟨h.r, h.l, carriesFunctionsAlong_inverse h.tw⟩

theorem conjugateCover_of_symm {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {τ : ℂ ≃+* ℂ}
    {t : X ≃ X'} {O : Subalgebra ℂ C(X, ℂ)} {O' : Subalgebra ℂ C(X', ℂ)} {p : C(Y, X)}
    {p' : C(Y', X')} {ψ : Y' ≃ Y} (h : CjC τ.symm t.symm O' O p' p ψ) :
    CjC τ t O O' p p' ψ.symm := by
  refine ⟨h.r, h.l, fun y => ?_, ?_⟩
  · have := h.projComm (ψ.symm y)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.apply_symm_apply]
  · have := carriesFunctionsAlong_inverse h.tw
    exact this

theorem pathRel_symm (c1 : C1) {τ : ℂ ≃+* ℂ} {t : X ≃ X'} {O : Subalgebra ℂ C(X, ℂ)}
    {O' : Subalgebra ℂ C(X', ℂ)} {x y : X} {g : G X} {g' : G X'}
    (hr : Rel τ t O O' x y g g') (hg : g ∈ P x y) (x' y' : X') (hx : x' = t x) (hy : y' = t y) :
    Rel τ.symm t.symm O' O x' y' g' g := by
  subst hx hy
  refine ⟨?_, ?_⟩
  · simpa using hg
  intro Y' Y _ _ p' p ψ hc r' s' hr' hs' hm
  have hc' := conjugateCover_of_symm hc
  have hpr : p (ψ r') = x := by
    have := hc.projComm r'
    rw [this, hr', Equiv.symm_apply_apply]
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := c1 X Y p hc'.l (ψ r') y g (by rw [hpr]; exact hg)
  have h2 := hr.2 Y Y' p p' ψ.symm hc' (ψ r') s hpr hs1 hs2
  rw [Equiv.symm_apply_apply] at h2
  have hps : p' (ψ.symm s) = t y := by rw [hc'.projComm, hs1]
  have hg' : g' ∈ P (p' r') (t y) := by rw [hr']; exact hr.1
  obtain ⟨u, -, hu⟩ := c1 X' Y' p' hc.l r' (t y) g' hg'
  have e1 := hu s' ⟨hs', hm⟩
  have e2 := hu (ψ.symm s) ⟨hps, h2⟩
  rw [e1, ← e2, Equiv.apply_symm_apply]
  exact hs2

end

theorem galoisFourthImplication_holds : galoisTopologyStatement6 := by
  intro c1 g1 X X' _ _ τ t O O' E hcj hE x y
  have hcs := Cj_symm₂ hcj
  refine ⟨fun g hg => (hE x y g hg).1, fun g1' hg1 g2' hg2 he => ?_, fun g' hg' => ?_⟩
  · have hg' : E g1' ∈ P (t x) (t y) := (hE x y g1' hg1).1
    obtain ⟨u, -, hu⟩ := g1 X' X τ.symm t.symm O' O hcs (t x) (t y) (E g1') hg'
    have e1 := hu g1' (pathRel_symm c1 (hE x y g1' hg1) hg1 _ _ rfl rfl)
    have e2 := hu g2' (by rw [he]; exact pathRel_symm c1 (hE x y g2' hg2) hg2 _ _ rfl rfl)
    rw [e1, e2]
  · obtain ⟨g, hg, -⟩ := g1 X' X τ.symm t.symm O' O hcs (t x) (t y) g' hg'
    have hgP : g ∈ P x y := by simpa using hg.1
    have hb : Rel τ t O O' x y g g' :=
      pathRel_symm (τ := τ.symm) (t := t.symm) c1 hg hg' x y
        (t.symm_apply_apply x).symm (t.symm_apply_apply y).symm
    obtain ⟨u, -, hu⟩ := g1 X X' τ t O O' hcj x y g hgP
    refine ⟨g, hgP, ?_⟩
    rw [hu (E g) (hE x y g hgP), ← hu g' hb]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
