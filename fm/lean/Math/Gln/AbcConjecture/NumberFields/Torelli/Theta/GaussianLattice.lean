import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

private def gaussianCoords (g : ℕ) : AddSubgroup (Euc g) where
  carrier := {x | ∀ j, ∃ a b : ℤ, x j = a + b * I}
  zero_mem' := fun _ => ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y hx hy j
    obtain ⟨a, b, ha⟩ := hx j
    obtain ⟨c, d, hc⟩ := hy j
    exact ⟨a + c, b + d, by simp only [PiLp.add_apply, ha, hc]; push_cast; ring⟩
  neg_mem' := by
    rintro x hx j
    obtain ⟨a, b, ha⟩ := hx j
    exact ⟨-a, -b, by simp only [PiLp.neg_apply, ha]; push_cast; ring⟩

private lemma gauss_le_gaussianCoords (g : ℕ) : gauss g ≤ gaussianCoords g := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) k
  · refine ⟨if k = j then 1 else 0, 0, ?_⟩
    split_ifs with h <;> simp [h]
  · refine ⟨0, if k = j then 1 else 0, ?_⟩
    split_ifs with h <;> simp [h]

private lemma mem_gauss_of_coords {g : ℕ} (x : Euc g) (p q : Fin g → ℤ) (h : ∀ j, x j = q j + p j * I) :
    x ∈ gauss g := by
  have hx : x = ∑ j, ((q j) • EuclideanSpace.single j (1 : ℂ) + (p j) • EuclideanSpace.single j I) := by
    ext k
    simp [h, Finset.sum_add_distrib, Pi.single_apply]
  rw [hx]
  refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.add_mem _ ?_ ?_
  · exact zsmul_mem (show EuclideanSpace.single j (1 : ℂ) ∈ gauss g from
      AddSubgroup.subset_closure (Or.inl ⟨j, rfl⟩)) _
  · exact zsmul_mem (show EuclideanSpace.single j I ∈ gauss g from
      AddSubgroup.subset_closure (Or.inr ⟨j, rfl⟩)) _

private lemma mem_gauss_iff {g : ℕ} (x : Euc g) :
    x ∈ gauss g ↔ ∃ p q : Fin g → ℤ, ∀ j, x j = q j + p j * I := by
  refine ⟨fun hx => ?_, fun ⟨p, q, h⟩ => mem_gauss_of_coords x p q h⟩
  have hc := fun j => gauss_le_gaussianCoords g hx j
  choose a b hab using hc
  exact ⟨b, a, hab⟩

private lemma symplectic_eq_sum {g : ℕ} (x y : Euc g) : sy x y = ∑ j, (conj (x j) * y j).im := by
  simp [sy, PiLp.inner_apply, Complex.im_sum, mul_comm]

private lemma symplectic_single_right {g : ℕ} (x : Euc g) (j : Fin g) (c : ℂ) :
    sy x (EuclideanSpace.single j c) = (conj (x j) * c).im := by
  rw [symplectic_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private lemma symplectic_int_of_mem_gauss {g : ℕ} {x y : Euc g} (hx : x ∈ gauss g) (hy : y ∈ gauss g) :
    ∃ n : ℤ, sy x y = n := by
  obtain ⟨p, q, hpq⟩ := (mem_gauss_iff x).1 hx
  obtain ⟨p', q', hpq'⟩ := (mem_gauss_iff y).1 hy
  refine ⟨∑ j, (q j * p' j - p j * q' j), ?_⟩
  rw [symplectic_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpq, hpq']
  simp [sub_eq_add_neg]

private lemma mem_gauss_of_symplectic_int {g : ℕ} {x : Euc g} (h : ∀ y ∈ gauss g, ∃ n : ℤ, sy x y = n) :
    x ∈ gauss g := by
  have h1 : ∀ j, ∃ n : ℤ, sy x (EuclideanSpace.single j (1 : ℂ)) = n := fun j =>
    h _ (AddSubgroup.subset_closure (Or.inl ⟨j, rfl⟩))
  have hI : ∀ j, ∃ n : ℤ, sy x (EuclideanSpace.single j I) = n := fun j =>
    h _ (AddSubgroup.subset_closure (Or.inr ⟨j, rfl⟩))
  choose a ha using h1
  choose b hb using hI
  refine (mem_gauss_iff x).2 ⟨fun j => -a j, b, fun j => ?_⟩
  have e1 := ha j
  have e2 := hb j
  rw [symplectic_single_right] at e1 e2
  simp at e1 e2
  apply Complex.ext <;> simp [← e1, e2]

private lemma one_le_norm_of_mem_gauss {g : ℕ} {x : Euc g} (hx : x ∈ gauss g) (h0 : x ≠ 0) :
    1 ≤ ‖x‖ := by
  obtain ⟨p, q, hpq⟩ := (mem_gauss_iff x).1 hx
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hc
    exact h0 (by ext j; simp [hc j])
  have hle : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
  refine le_trans ?_ hle
  rw [hpq] at hj ⊢
  have hsq : (1 : ℝ) ≤ ‖(q j : ℂ) + p j * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, mul_one, sub_self, add_zero,
      add_im, mul_im, zero_add]
    have : q j ≠ 0 ∨ p j ≠ 0 := by
      by_contra! hc
      exact hj (by simp [hc.1, hc.2])
    have key : (1 : ℤ) ≤ q j * q j + p j * p j := by
      rcases this with hq | hp <;> nlinarith [mul_self_pos.2 ‹_›, mul_self_nonneg (q j), mul_self_nonneg (p j)]
    exact_mod_cast key
  nlinarith [norm_nonneg ((q j : ℂ) + p j * I)]

private lemma discreteTopology_gauss (g : ℕ) : DiscreteTopology (gauss g) := by
  refine DiscreteTopology.of_forall_le_dist one_pos fun x y hxy => ?_
  show 1 ≤ dist x y
  rw [Subtype.dist_eq, dist_eq_norm]
  exact one_le_norm_of_mem_gauss (sub_mem x.2 y.2) (sub_ne_zero.2 fun h => hxy (Subtype.ext h))

theorem Theta.gaussLaws_proof [UptoEnergy] : GaussLaws := fun g =>
  ⟨⟨discreteTopology_gauss g, fun _ => ⟨fun hx _ hy => symplectic_int_of_mem_gauss hx hy, mem_gauss_of_symplectic_int⟩⟩,
    mem_gauss_iff⟩

end AbcNumberFields.Torelli
