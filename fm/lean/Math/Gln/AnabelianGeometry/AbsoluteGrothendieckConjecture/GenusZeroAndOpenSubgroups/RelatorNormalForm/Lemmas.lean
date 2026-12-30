import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Free
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.RelatorValue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Hypotheses

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V]

def a3_theta (l l' T : V → ZMod p) (hl : ∀ a b, l (a * b) = l a + l b)
    (hl' : ∀ a b, l' (a * b) = l' a + l' b) (hT : ∀ a b, T (a * b) = T a + T b + l a * l' b) :
    V →* AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p :=
  MonoidHom.mk' (fun v => ⟨l v, l' v, T v⟩) (fun a b => by
    rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_mul, hl, hl', hT])

theorem a3_theta_apply (l l' T : V → ZMod p) (hl : ∀ a b, l (a * b) = l a + l b)
    (hl' : ∀ a b, l' (a * b) = l' a + l' b) (hT : ∀ a b, T (a * b) = T a + T b + l a * l' b)
    (v : V) : a3_theta p l l' T hl hl' hT v = ⟨l v, l' v, T v⟩ := rfl

theorem a3_theta_lc [TopologicalSpace V] (l l' T : V → ZMod p) (hl : ∀ a b, l (a * b) = l a + l b)
    (hl' : ∀ a b, l' (a * b) = l' a + l' b) (hT : ∀ a b, T (a * b) = T a + T b + l a * l' b)
    (h1 : IsLocallyConstant l) (h2 : IsLocallyConstant l') (h3 : IsLocallyConstant T) :
    IsLocallyConstant (a3_theta p l l' T hl hl' hT) := by
  have : IsLocallyConstant fun v => (l v, l' v, T v) := h1.prodMk (h2.prodMk h3)
  exact this.comp (fun q : ZMod p × ZMod p × ZMod p => (⟨q.1, q.2.1, q.2.2⟩ : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p))

theorem a3_real {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → V) (l : ι → V → ZMod p)
    (hl : ∀ i a b, l i (a * b) = l i a + l i b) (hlx : ∀ i j, l i (x j) = if i = j then 1 else 0)
    (ξ : ι → ZMod p) : ∃ v, ∀ i, l i v = ξ i := by
  have key : ∀ s : Finset ι, ∃ v, ∀ i, l i v = if i ∈ s then ξ i else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun i => by simp [a3_add_one (l i) (hl i)]⟩
    | insert j s hj ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨x j ^ (ξ j).val * v, fun i => ?_⟩
      rw [hl, a3_add_pow (l i) (hl i), hv, hlx]
      by_cases hij : i = j
      · subst hij
        simp [hj]
      · simp [hij]
  obtain ⟨v, hv⟩ := key Finset.univ
  exact ⟨v, fun i => by rw [hv, if_pos (Finset.mem_univ _)]⟩
end

section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] {ι : Type} [Fintype ι] (x : ι → V) (hx : a3_Free p x)
    (w : V) (hw : ∀ l, IsHom p (⊤ : Subgroup V) l → l w = 0) (hAb : a3_AbP p)
include hx hw hAb

theorem a3_ab_H (l : V → ZMod p) (hl : l ∈ locallyConstantHomsZMod p V) : l w = 0 := by
  have := hAb V ι x hx w hw (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod_prime₂ p)
    (MonoidHom.mk' (fun v => Multiplicative.ofAdd (l v)) (fun a b => by rw [hl.2, ofAdd_add]))
    (hl.1.comp Multiplicative.ofAdd)
  exact Multiplicative.ofAdd.injective this

theorem a3_ab_comm {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t : V →* P)
    (ht : IsLocallyConstant t) (hc : ∀ i j, t (x i) * t (x j) = t (x j) * t (x i)) : t w = 1 := by
  set S : Set P := Set.range fun i => t (x i) with hS
  have hcomm : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hc i j
  letI : CommGroup (Subgroup.closure S) := Subgroup.closureCommGroupOfComm (fun a_ ha_ b_ hb_ _ => (hcomm) a_ ha_ b_ hb_)
  obtain ⟨t0, ⟨h0, h1⟩, -⟩ := hx (Subgroup.closure S) (hP.to_subgroup _)
    (fun i => ⟨t (x i), Subgroup.subset_closure ⟨i, rfl⟩⟩)
  have e := a3_uniq p x hx hP t ((Subgroup.closure S).subtype.comp t0) ht
    (h0.comp (Subgroup.closure S).subtype) (fun i => by
      show t (x i) = ((t0 (x i) : Subgroup.closure S) : P)
      rw [h1])
  have h2 := hAb V ι x hx w hw (Subgroup.closure S) (hP.to_subgroup _) t0 h0
  rw [e]
  show ((t0 w : Subgroup.closure S) : P) = 1
  rw [h2]
  rfl
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
