import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology

private theorem lx_lt_lx_iff (z w : ℂ) : lx z < lx w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im) := by
  unfold lx
  rw [Prod.Lex.toLex_lt_toLex]

private theorem eventually_lt_of_configuration_lt {I : Type} [Finite I] (f : ℂ → ℝ) (hf : Continuous f) (p : PlaneConfiguration I) :
    ∀ᶠ q in 𝓝 p, ∀ i j, f (p.1 i) < f (p.1 j) → f (q.1 i) < f (q.1 j) := by
  have hc : ∀ i, Continuous fun s : PlaneConfiguration I => f (s.1 i) := fun i =>
    hf.comp ((continuous_apply i).comp continuous_subtype_val)
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases l : f (p.1 i) < f (p.1 j)
  · exact ((hc i).continuousAt.eventually_lt (hc j).continuousAt l).mono fun s k _ => k
  · exact Eventually.of_forall fun s k => (l k).elim

private theorem mo_eq_mo_mul_mo {I : Type} {n : ℕ} (e : I ≃ Fin (n + 1)) (p q r : PlaneConfiguration I) :
    mo e p r = mo e q r * mo e p q := by
  ext i; simp [mo]

theorem braid_cocycle_of (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) (hRk : BraidGroupFact1) (hHol : Hol) :
    BraidGroupFact2 := by
  intro I n e
  haveI : Finite I := Finite.of_equiv _ e.symm
  have hC : Coc (braidOfConfPair e) := by
    intro p
    filter_upwards [eventually_lt_of_configuration_lt _ Complex.continuous_re p, eventually_lt_of_configuration_lt _ Complex.continuous_im p]
      with q hre him
    filter_upwards [eventually_lt_of_configuration_lt _ Complex.continuous_re q] with r hr
    unfold braidOfConfPair
    rw [mo_eq_mo_mul_mo e p q r]
    refine (hPos n).1.2 _ _ fun i j l k => ?_
    obtain ⟨i, rfl⟩ := (rk e p).surjective i
    obtain ⟨j, rfl⟩ := (rk e p).surjective j
    simp only [mo, Equiv.trans_apply, Equiv.symm_apply_apply] at k ⊢
    have l' := ((hRk I _ e p).1 i j).1 l
    have k' := ((hRk I _ e q).1 j i).1 k
    refine ((hRk I _ e r).1 j i).2 ((lx_lt_lx_iff _ _).2 (Or.inl (hr _ _ ?_)))
    rcases (lx_lt_lx_iff _ _).1 k' with s | ⟨s, s'⟩
    · exact s
    · rcases (lx_lt_lx_iff _ _).1 l' with t | ⟨_, t⟩
      · exact absurd s.symm (hre _ _ t).ne
      · exact absurd (him _ _ t) (lt_asymm s')
  refine ⟨hC, ?_⟩
  rintro a b _ ⟨γ, rfl⟩
  obtain ⟨⟨ψ, hψ⟩, hv⟩ := hHol _ _ _ hC a b γ
  have hlc : IsLocallyConstant fun s => (mo e a (γ s))⁻¹ * braidPermutation n (ψ s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => (hψ t).mono fun s hs => ?_
    rw [hs, map_mul, braidOfConfPair, (hPos _).2, mo_eq_mo_mul_mo e a (γ t) (γ s)]
    group
  have h := hlc.apply_eq_of_preconnectedSpace 1 0
  have h0 : mo e a a = 1 := by ext i; simp [mo]
  simp only [γ.source, γ.target, h0, inv_one, one_mul] at h
  rw [br, hv ψ hψ, map_mul, map_inv, ← h]
  group

end PadicSections.GrothendieckTeichmullerTheory.T
