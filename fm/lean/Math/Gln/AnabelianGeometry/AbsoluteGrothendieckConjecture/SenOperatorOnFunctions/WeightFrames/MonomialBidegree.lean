import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.WeightHomomorphisms
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open Pointwise

theorem bdeg_add₂ {R : ℕ} (w : Fin R → ℕ) (s t : Fin R →₀ ℕ) :
    exponentBidegree w (s + t) = exponentBidegree w s + exponentBidegree w t := by
  simp only [exponentBidegree, Finsupp.add_apply, Prod.mk_add_mk, ← Finset.sum_add_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem bdeg_zero₂ {R : ℕ} (w : Fin R → ℕ) : exponentBidegree w 0 = (0, 0) := by simp [exponentBidegree]

theorem bdeg_single₂ {R : ℕ} (w : Fin R → ℕ) (i : Fin R) :
    exponentBidegree w (Finsupp.single i 1) = if w i = 0 then (1, 0) else (0, 1) := by
  unfold exponentBidegree
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
  all_goals first
    | (intro j _ hj; simp [Finsupp.single_apply, Ne.symm hj])
    | (simp; done)
    | skip
  split_ifs with h <;> simp [h]

theorem frame_prod_flatMap {α M : Type} [Monoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).prod = (L.map fun a => (f a).prod).prod := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

def frame_e (k n : ℕ) : ℕ × ℕ := if k = 0 then (n, 0) else (0, n)

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem frame_list {V : Subgroup F} {R : ℕ} (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ) (k : ℕ)
    (hHw : ∀ φ ∈ HomsOfWeight₂ p ρ V (k : ℤ), ∃ a : Fin R → ℂ_[p], (∀ i, w i ≠ k → a i = 0) ∧ φ = ∑ i, a i • x i)
    (l : List (V → ℂ_[p])) (hl : ∀ φ ∈ l, φ ∈ HomsOfWeight₂ p ρ V (k : ℤ)) : ∃ Φ : MvPolynomial (Fin R) ℂ_[p],
      (∀ s ∈ Φ.support, exponentBidegree w s = frame_e k l.length) ∧
      ∀ v, l.prod v = MvPolynomial.eval (fun i => x i v) Φ := by
  classical
  induction l with
  | nil =>
    refine ⟨1, fun s hs => ?_, fun v => by simp⟩
    have h1 := MvPolynomial.mem_support_iff.mp hs
    rw [MvPolynomial.coeff_one] at h1
    split_ifs at h1 with h
    · subst h; simp [bdeg_zero₂, frame_e]
    · exact absurd rfl h1
  | cons φ l ih =>
    obtain ⟨Φ, hΦs, hΦe⟩ := ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨a, ha0, rfl⟩ := hHw φ (hl φ List.mem_cons_self)
    refine ⟨(∑ i, MvPolynomial.monomial (Finsupp.single i 1) (a i)) * Φ, fun s hs => ?_, fun v => ?_⟩
    · obtain ⟨s0, hs0, s1, hs1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
      rw [bdeg_add₂, hΦs s1 hs1]
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs0)
      rw [MvPolynomial.support_monomial] at hi
      split_ifs at hi with hai
      · simp at hi
      · rw [Finset.mem_singleton.mp hi, bdeg_single₂]
        have hwi : w i = k := by by_contra hne; exact hai (ha0 i hne)
        rw [hwi, List.length_cons]
        unfold frame_e
        split_ifs <;> ext <;> simp <;> omega
    · rw [List.prod_cons, Pi.mul_apply, hΦe v, MvPolynomial.eval_mul]
      congr 1
      simp [MvPolynomial.eval_monomial, Finset.sum_apply]

theorem frame_mon {V : Subgroup F} {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} (x : Fin R → V → ℂ_[p])
    (w : Fin R → ℕ) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0)
    (hx : ∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i)) (s : Fin R →₀ ℕ) :
    (fun v : V => ∏ i, x i v ^ s i) ∈ Mon p ρ V (exponentBidegree w s) := by
  have hp0 : ((List.finRange R).flatMap fun i => if w i = 0 then List.replicate (s i) (x i) else []).prod =
      ∏ i, if w i = 0 then x i ^ s i else 1 := by
    rw [frame_prod_flatMap, Fin.prod_univ_def]; congr 1; apply List.map_congr_left; intro i _
    split_ifs <;> simp [List.prod_replicate]
  have hp1 : ((List.finRange R).flatMap fun i => if w i = 0 then [] else List.replicate (s i) (x i)).prod =
      ∏ i, if w i = 0 then 1 else x i ^ s i := by
    rw [frame_prod_flatMap, Fin.prod_univ_def]; congr 1; apply List.map_congr_left; intro i _
    split_ifs <;> simp [List.prod_replicate]
  refine ⟨(List.finRange R).flatMap fun i => if w i = 0 then List.replicate (s i) (x i) else [],
    (List.finRange R).flatMap fun i => if w i = 0 then [] else List.replicate (s i) (x i), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_flatMap, exponentBidegree]; rw [Fin.sum_univ_def]; congr 1
    apply List.map_congr_left; intro i _; split_ifs <;> simp
  · simp only [List.length_flatMap, exponentBidegree]; rw [Fin.sum_univ_def]; congr 1
    apply List.map_congr_left; intro i _; split_ifs <;> simp
  · intro φ hφ
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hφ
    split_ifs at hi with hw
    · rw [List.eq_of_mem_replicate hi]; exact ⟨H, hHo, hH0, by simpa [hw] using (hx i).2⟩
    · simp at hi
  · intro ψ hψ
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hψ
    split_ifs at hi with hw
    · simp at hi
    · have h1 : w i = 1 := by have := (hx i).1; omega
      rw [List.eq_of_mem_replicate hi]; exact ⟨H, hHo, hH0, by simpa [h1] using (hx i).2⟩
  · rw [hp0, hp1, ← Finset.prod_mul_distrib]
    funext v; rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
