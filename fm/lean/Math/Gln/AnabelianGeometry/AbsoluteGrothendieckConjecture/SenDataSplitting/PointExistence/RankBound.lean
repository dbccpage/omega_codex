import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.IndependentHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rel_eq_one_of_prod_eq_one {P : Type} [CommGroup P] {g n : ℕ} (a b : Fin g → P) (ξ : Fin n → P)
    (h : ∏ c, ξ c = 1) : rel a b ξ = 1 := by
  simp only [rel, List.prod_ofFn, h, mul_one]
  exact Finset.prod_eq_one fun i _ => by rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm]

theorem exists_independent_homs_zmod {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {g n : ℕ}
    (α β : Fin g → G) (x : Fin n → G) (h : MarkSys p α β x) :
    ∃ (t1 t2 : G →* Multiplicative (ZMod p)) (z1 z2 : G), IsLocallyConstant t1 ∧ IsLocallyConstant t2 ∧
      t1 z1 = Multiplicative.ofAdd 1 ∧ t1 z2 = 1 ∧ t2 z2 = Multiplicative.ofAdd 1 := by
  have hP := isPGroup_multiplicative_zmod₄ p
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have hn : 3 ≤ n := by have := h.2.1; omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    have hs : ∀ j : Fin n, ∏ c, Multiplicative.ofAdd ((Pi.single j 1 - Pi.single i2 1 : Fin n → ZMod p) c) = 1 := by
      intro j
      rw [← ofAdd_sum, ofAdd_eq_one]
      simp [Finset.sum_sub_distrib]
    obtain ⟨t1, ⟨l1, -, -, x1⟩, -⟩ := h.2.2.2 _ hP Fin.elim0 Fin.elim0
      (fun c => Multiplicative.ofAdd ((Pi.single i0 1 - Pi.single i2 1 : Fin n → ZMod p) c)) (rel_eq_one_of_prod_eq_one _ _ _ (hs i0))
    obtain ⟨t2, ⟨l2, -, -, x2⟩, -⟩ := h.2.2.2 _ hP Fin.elim0 Fin.elim0
      (fun c => Multiplicative.ofAdd ((Pi.single i1 1 - Pi.single i2 1 : Fin n → ZMod p) c)) (rel_eq_one_of_prod_eq_one _ _ _ (hs i1))
    refine ⟨t1, t2, x i0, x i1, l1, l2, ?_, ?_, ?_⟩
    · rw [x1]; simp [h02]
    · rw [x1]; simp [h01.symm, h12]
    · rw [x2]; simp [h12]
  · let j0 : Fin g := ⟨0, hg⟩
    let a1 : Fin g → Multiplicative (ZMod p) := fun i => if i = j0 then Multiplicative.ofAdd 1 else 1
    have h1 : ∏ c : Fin n, (1 : Fin n → Multiplicative (ZMod p)) c = 1 := Finset.prod_eq_one fun _ _ => rfl
    obtain ⟨t1, ⟨l1, a1e, b1e, -⟩, -⟩ := h.2.2.2 _ hP a1 1 1 (rel_eq_one_of_prod_eq_one _ _ _ h1)
    obtain ⟨t2, ⟨l2, -, b2e, -⟩, -⟩ := h.2.2.2 _ hP 1 a1 1 (rel_eq_one_of_prod_eq_one _ _ _ h1)
    refine ⟨t1, t2, α j0, β j0, l1, l2, ?_, ?_, ?_⟩
    · rw [a1e]; simp [a1]
    · rw [b1e]; rfl
    · rw [b2e]; simp [a1]

theorem rank_bound_holds : Rk_Cut p := by
  intro X M
  obtain ⟨g', m, α', β', y, hMS, -, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x
    X.hyp.1.2.2.1 X.hyp.2.1 M.V M.ex.1 ⟨0, X.hyp.2.1.1⟩
  obtain ⟨t1, t2, z1, z2, l1, l2, e1, e2, e3⟩ := exists_independent_homs_zmod p α' β' y hMS
  exact two_le_rank_of_independent_homs p M.V M.R M.b M.ex.2.1 t1 t2 z1 z2 l1 l2 e1 e2 e3

end
end AbsoluteGrothendieck.W71.Ex
