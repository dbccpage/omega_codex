import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology

private theorem lx_lt_iff_lex (z w : ℂ) : lx z < lx w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im) := by
  unfold lx
  rw [Prod.Lex.toLex_lt_toLex]

theorem braid_segment_of (braidFirstLemma : BraidGroupFact2) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) (hRk : BraidGroupFact1) (hHol : Hol) :
    BrS := by
  intro I n e a b γ h
  haveI : Finite I := Finite.of_equiv _ e.symm
  have hP := (hPos n).1.2
  have h1 : pos n 1 = 1 := by
    have := hP 1 1 (fun i j _ k => k)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have hc : ∀ i, Continuous fun s => ((γ s).1 i).re := fun i =>
    Complex.continuous_re.comp ((continuous_apply i).comp (continuous_subtype_val.comp γ.continuous))
  have hp : Prim (braidOfConfPair e) γ (fun s => braidOfConfPair e a (γ s)) := by
    intro t
    have ev : ∀ᶠ s in 𝓝 t, ∀ i j, ((γ t).1 i).re < ((γ t).1 j).re →
        ((γ s).1 i).re < ((γ s).1 j).re := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases l : ((γ t).1 i).re < ((γ t).1 j).re
      · exact ((hc i).continuousAt.eventually_lt (hc j).continuousAt l).mono fun s k _ => k
      · exact Eventually.of_forall fun s k => (l k).elim
    refine ev.mono fun s hs => ?_
    have hm : mo e a (γ s) = mo e (γ t) (γ s) * mo e a (γ t) := by
      ext i; simp [mo]
    unfold braidOfConfPair
    show pos n (mo e a (γ s)) = _
    rw [hm]
    refine hP _ _ fun i j l k => ?_
    obtain ⟨i, rfl⟩ := (rk e a).surjective i
    obtain ⟨j, rfl⟩ := (rk e a).surjective j
    simp only [mo, Equiv.trans_apply, Equiv.symm_apply_apply] at k ⊢
    have l' := ((hRk I _ e a).1 i j).1 l
    have k' := ((hRk I _ e (γ t)).1 j i).1 k
    refine ((hRk I _ e (γ s)).1 j i).2 ((lx_lt_iff_lex _ _).2 (Or.inl (hs _ _ ?_)))
    rcases (lx_lt_iff_lex _ _).1 k' with r | ⟨r, r'⟩
    · exact r
    · exact absurd (h t i j l' r.symm) (lt_asymm r')
  have := (hHol _ _ (braidOfConfPair e) (braidFirstLemma I n e).1 a b γ).2 _ hp
  have h0 : braidOfConfPair e a a = 1 := by
    unfold braidOfConfPair
    rw [← h1]
    congr 1
    ext i; simp [mo]
  simpa only [br, γ.source, γ.target, h0, inv_one, mul_one] using this

end PadicSections.GrothendieckTeichmullerTheory.T
