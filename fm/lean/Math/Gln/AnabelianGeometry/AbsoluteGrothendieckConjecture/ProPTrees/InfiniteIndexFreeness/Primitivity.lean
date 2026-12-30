import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.ProcyclicVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.FrattiniDescent
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem fr_iter {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b) :
    ∀ m j (y : F), y ∈ fr_W p F j → (∃ l, isLocallyConstantHomZMod p (fr_W p F j) l ∧ l y ≠ 0) →
      y ^ (p ^ m) ∈ fr_W p F (j + m) ∧
        ∃ l, isLocallyConstantHomZMod p (fr_W p F (j + m)) l ∧ l (y ^ (p ^ m)) ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro j y hy hl
    rw [pow_zero, pow_one, Nat.add_zero]
    exact ⟨hy, hl⟩
  | succ m ih =>
    intro j y hy hl
    obtain ⟨hy', l, hl, hly⟩ := ih j y hy hl
    obtain ⟨g', a', b', hS'⟩ := fr_surf p hP hS _ (fr_W_on p hP hS (j + m)).1
    have hd := fr_desc p hS' hy' hl hly
    have e : (y ^ p ^ m) ^ p = y ^ p ^ (m + 1) := by rw [← pow_mul, pow_succ]
    rw [e] at hd
    rw [show j + (m + 1) = (j + m) + 1 by omega, fr_W_succ]
    exact hd
end

theorem fr_prim_main : AbsoluteGrothendieck.ProPTreeDecomposition.PrimitivityStatement p := by
  intro F _ _ _ _ _ _ g a b k c hP hS hc
  classical
  have hex : ∀ s, ∃ j, c s ∉ fr_W p F j := fun s => fr_exit p hP (hc s)
  let j1 : Fin k → ℕ := fun s => Nat.find (hex s)
  have hj1 : ∀ s, c s ∉ fr_W p F (j1 s) := fun s => Nat.find_spec (hex s)
  have hj1pos : ∀ s, j1 s ≠ 0 := by
    intro s h0
    have h := hj1 s
    rw [h0] at h
    exact h (Subgroup.mem_top _)
  have hj1min : ∀ s, c s ∈ fr_W p F (j1 s - 1) := by
    intro s
    have h := Nat.find_min (hex s) (show j1 s - 1 < j1 s by have := hj1pos s; omega)
    exact not_not.1 h
  let J := Finset.univ.sup j1
  refine ⟨fr_W p F J, (fr_W_on p hP hS J).2, (fr_W_on p hP hS J).1, fun s y hy => ?_⟩
  obtain ⟨t, ht⟩ := hy
  have hN0 := (fr_W_on p hP hS (j1 s - 1)).2
  have hN1 := (fr_W_on p hP hS (j1 s)).2
  have hdW : t * c s * t⁻¹ ∈ fr_W p F (j1 s - 1) := hN0.conj_mem _ (hj1min s) t
  have hdn : t * c s * t⁻¹ ∉ fr_W p F (j1 s) := fun h => hj1 s (by
    have h' := hN1.conj_mem _ h t⁻¹
    have e : t⁻¹ * (t * c s * t⁻¹) * t⁻¹⁻¹ = c s := by group
    rw [e] at h'
    exact h')
  have hl0 : ∃ l, isLocallyConstantHomZMod p (fr_W p F (j1 s - 1)) l ∧ l (t * c s * t⁻¹) ≠ 0 := by
    rw [show j1 s = (j1 s - 1) + 1 by have := hj1pos s; omega, fr_W_succ] at hdn
    by_contra h
    push Not at h
    exact hdn ⟨hdW, fun l hl => h l hl⟩
  obtain ⟨hz, l, hl, hlz⟩ := fr_iter p hP hS (J - (j1 s - 1)) (j1 s - 1) _ hdW hl0
  have hJ : j1 s - 1 + (J - (j1 s - 1)) = J := by
    have : j1 s ≤ J := Finset.le_sup (f := j1) (Finset.mem_univ s)
    omega
  rw [hJ] at hz hl
  have hzC : (t * c s * t⁻¹) ^ p ^ (J - (j1 s - 1)) ∈ Cyc y := by
    rw [ht]
    exact Subgroup.mem_inf.2 ⟨Subgroup.le_topologicalClosure _
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _), hz⟩
  have hyG : Cyc y ≤ fr_W p F J := by
    rw [ht]
    exact inf_le_right
  exact ⟨l, hl, fun h0 => hlz (fr_dens p hl hyG h0 _ hzC)⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
