import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.LinearAlgebra
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N] (T : Module.End K N)

theorem fallingFactorial_succ_eq_sub_one (m : ℕ) (f : N) : PP T (m + 1) f = PP (T - 1) m (T f) := by
  induction m with
  | zero => simp [PP]
  | succ m ih =>
    rw [fallingFactorial_succ, ih, fallingFactorial_succ, LinearMap.sub_apply, Module.End.one_apply]
    push_cast
    module

theorem fallingFactorial_intertwine (D : Module.End K N) (T' : Module.End K N) (S : Submodule K N) (hS : ∀ f ∈ S, T f ∈ S)
    (h : ∀ f ∈ S, D (T f) = T' (D f)) (m : ℕ) : ∀ f ∈ S, D (PP T m f) = PP T' m (D f) := by
  intro f hf
  induction m with
  | zero => rfl
  | succ m ih => rw [fallingFactorial_succ, fallingFactorial_succ, map_sub, map_smul, h _ (fallingFactorial_mem T S hS m f hf), ih]

theorem top_neg_one [CharZero K] (n : ℕ) (y : N) (h : T y + y = 0) (h0 : PP T n y = 0) : y = 0 := by
  have e : T y = (-1 : K) • y := by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h
  rw [fallingFactorial_apply_eigenvector T n _ y e] at h0
  refine (smul_eq_zero.1 h0).resolve_left (Finset.prod_ne_zero_iff.2 fun k _ h1 => ?_)
  have : ((k + 1 : ℕ) : K) = 0 := by push_cast; linear_combination -h1
  exact Nat.succ_ne_zero k (Nat.cast_eq_zero.1 this)
end

theorem filtration_from_first_two_steps : FiltrationFromFirstTwoSteps := by
  intro K N ι _ _ _ _ T D G h0 hT hD hc h1 h2 b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  match b, ih with
  | 0, _ => intro f hf; rw [h0] at hf; rw [(Submodule.mem_bot K).1 hf, map_zero]
  | 1, _ => exact h1
  | 2, _ => exact h2
  | b + 3, ih =>
    intro f hf
    have hT1 : ∀ a, ∀ g ∈ G a, (T - 1) g ∈ G a := fun a g hg => (G a).sub_mem (hT a g hg) hg
    have hT2 : ∀ a, ∀ g ∈ G a, (T - 1 - 1) g ∈ G a := fun a g hg => (G a).sub_mem (hT1 a g hg) hg
    have hDm : ∀ a, ∀ g ∈ G (a + 1), ∀ i, D i g ∈ G a := fun a g hg => (hD a _ g hg).1 hg
    have hin : ∀ a i, ∀ g ∈ G a, D i ((T - 1) g) = T (D i g) := fun a i g hg => by
      rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, hc a g hg i, add_sub_cancel_right]
    set h := PP (T - 1) (b + 3) f with hh
    have hhG : h ∈ G (b + 3) := fallingFactorial_mem _ _ (hT1 _) _ f hf
    have hh1 : h ∈ G 1 := (hD 0 _ h hhG).2 fun i => by
      rw [hh, fallingFactorial_intertwine (T - 1) (D i) T (G (b + 3)) (hT1 _) (hin _ i) _ f hf,
        ih (b + 2) (by omega) _ (hDm _ f hf i)]
      exact Submodule.zero_mem _
    have hP2 : T (T h) - T h = 0 := by
      have := h1 h hh1
      simpa [fallingFactorial_succ, PP] using this
    set u := PP (T - 1 - 1) (b + 2) f with hu
    have huG : u ∈ G (b + 3) := fallingFactorial_mem _ _ (hT2 _) _ f hf
    have hhu : h = T u - u := by
      rw [hh, fallingFactorial_succ_eq_sub_one, hu]
      exact (fallingFactorial_intertwine (T - 1 - 1) (T - 1) (T - 1 - 1) ⊤ (fun _ _ => trivial)
        (fun g _ => by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; abel) _ f trivial).symm
    set f1 := T u with hf1
    have hf1G : f1 ∈ G (b + 3) := hT _ _ huG
    have hy : T h = T f1 - f1 := by rw [hhu, map_sub]
    have hq : (T - 1) ((T - 1) f1) = 0 := by
      rw [← hP2, hy]; simp only [LinearMap.sub_apply, Module.End.one_apply]
    have hz : ∀ i i', D i' (D i f1) = 0 := by
      intro i i'
      have a1 : T (T (D i f1)) = 0 := by
        rw [← hin _ i f1 hf1G, ← hin _ i _ (hT1 _ _ hf1G), hq, map_zero]
      have g1 := hDm _ f1 hf1G i
      have g2 := hDm _ _ g1 i'
      have a2 := congrArg (D i') a1
      rw [hc _ _ (hT _ _ g1) i', hc _ _ g1 i', map_zero] at a2
      have k1 := ih (b + 1) (by omega)
      have a3 := top_neg_one T _ _ a2 (k1 _ ((G (b + 1)).add_mem (hT _ _ g2) g2))
      exact top_neg_one T _ _ a3 (k1 _ g2)
    have hf2 : f1 ∈ G 2 := (hD 1 _ f1 hf1G).2 fun i => (hD 0 _ _ (hDm _ f1 hf1G i)).2 fun i' => by
      rw [hz]; exact Submodule.zero_mem _
    have h3 := h2 f1 hf2
    have hTy : T (T h) = T h := sub_eq_zero.1 hP2
    have e3 : PP T 3 f1 = - T h := by
      have : PP T 2 f1 = T (T h) := by
        rw [hy]; simp [fallingFactorial_succ, PP]
      rw [fallingFactorial_succ, this, hTy, hTy]; push_cast; module
    rw [fallingFactorial_succ_eq_sub_one, fallingFactorial_intertwine (T - 1) T (T - 1) ⊤ (fun _ _ => trivial)
      (fun g _ => by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]) _ f trivial |>.symm, ← hh]
    exact neg_eq_zero.1 (e3 ▸ h3)
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top
