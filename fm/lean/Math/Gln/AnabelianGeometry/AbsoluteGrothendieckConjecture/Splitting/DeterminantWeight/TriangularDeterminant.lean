import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.SpanDimension
namespace AbsoluteGrothendieck.WeightTowerSplitting.Det3
open Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (neg)

theorem exists_subfamily_span_eq_linearIndependent_cons {K : Type} [Field K] {m r : ℕ} (v : Fin m → Fin (r + 1) → K) (u : Fin (r + 1) → K)
    (hu : u ∉ Submodule.span K (Set.range v))
    (hs : ∀ x, ∃ t : K, x - t • u ∈ Submodule.span K (Set.range v)) :
    ∃ ι : Fin r → Fin m, Function.Injective ι ∧
      Submodule.span K (Set.range (v ∘ ι)) = Submodule.span K (Set.range v) ∧
      LinearIndependent K (Fin.cons u (v ∘ ι) : Fin (r + 1) → Fin (r + 1) → K) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K v
  haveI : Finite κ := Finite.of_injective a ha
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hsp' : Submodule.span K (Set.range (v ∘ (a ∘ e.symm))) = Submodule.span K (Set.range v) := by
    rw [← hsp, ← Function.comp_assoc, e.symm.surjective.range_comp]
  have hli' : LinearIndependent K (Fin.cons u (v ∘ (a ∘ e.symm)) : Fin (n + 1) → Fin (r + 1) → K) :=
    linearIndependent_finCons.2 ⟨hli.comp _ e.symm.injective, by rw [hsp']; exact hu⟩
  have htop : ⊤ ≤ Submodule.span K (Set.range (Fin.cons u (v ∘ (a ∘ e.symm)) : Fin (n + 1) → Fin (r + 1) → K)) := by
    intro x _
    obtain ⟨t, ht⟩ := hs x
    rw [Fin.range_cons, Submodule.mem_span_insert, hsp']
    exact ⟨t, _, ht, by abel⟩
  have hn : n = r := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hli' htop)
    simp at this
    omega
  subst hn
  exact ⟨a ∘ e.symm, ha.comp e.symm.injective, hsp', hli'⟩

theorem det_eq_mul_prod_mul_det {K : Type} [Field K] {r : ℕ} (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (hX : X.det ≠ 0)
    (e : Fin r → K) (hY : ∀ i j, Y i j.succ = e j * X i j.succ) (c : Fin (r + 1) → K) (t χ : K) (ht : t ≠ 0)
    (h0 : (c ᵥ* X) 0 = t) (h1 : ∀ j : Fin r, (c ᵥ* X) j.succ = 0) (hc : (c ᵥ* Y) 0 = χ * t) :
    Y.det = χ * (∏ j, e j) * X.det := by
  have hu : IsUnit X.det := hX.isUnit
  set L := X⁻¹ * Y with hL
  have hXL : X * L = Y := by rw [hL, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  have hs : ∀ i (j : Fin r), L i j.succ = if i = j.succ then e j else 0 := fun i j => by
    have e1 : L i j.succ = e j * (X⁻¹ * X) i j.succ := by
      simp only [hL, mul_apply, hY, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, nonsing_inv_mul _ hu, one_apply]
    split_ifs <;> simp
  have h00 : L 0 0 = χ := by
    rw [← hXL, ← vecMul_vecMul, vecMul, dotProduct, Fin.sum_univ_succ] at hc
    simp only [h0, h1, zero_mul, Finset.sum_const_zero, add_zero] at hc
    exact mul_left_cancel₀ ht (by rw [mul_comm t χ]; exact hc)
  have hd : L.det = χ * ∏ j, e j := by
    rw [det_of_lowerTriangular L, Fin.prod_univ_succ, h00]
    · simp [hs]
    · intro i j hij
      have hij' : i < j := hij
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij')
      rw [hs, if_neg hij'.ne]
  rw [← hXL, det_mul, hd, mul_comm]

theorem sum_weights_le_neg {m : ℕ} (k : Fin m → ℤ) (s : ℤ → ℕ) (hs : ∀ w, s w = s (1 - w))
    (hk : ∀ w : ℤ, (Finset.univ.filter fun i => k i = w).card = s w) (ι : Fin (2 * neg s) → Fin m)
    (hι : Function.Injective ι) (h0 : ∀ i, (∀ j, ι j ≠ i) → 0 ≤ k i) : ∑ j, k (ι j) ≤ neg s := by
  obtain ⟨e, he⟩ := Det2.exists_perm_weight_eq_one_sub k s hs hk
  have h1 : (neg s : ℤ) = ∑ i, if k i < 0 then 1 else 0 := by
    rw [Det2.neg_card k s hk, Finset.card_filter]; push_cast; rfl
  have h2 : (neg s : ℤ) = ∑ i, if 1 - k i < 0 then 1 else 0 := by
    rw [h1, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by rw [he]
  let F : ℤ → ℤ := fun w => if w = 0 then 0 else w - 1
  have h3 : ∑ i, F (k i) = ∑ i, F (1 - k i) := by
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by rw [he]
  have h4 : ∑ i, F (k i) + ∑ i, F (1 - k i) + ((∑ i, if k i < 0 then 1 else 0) +
      ∑ i, if 1 - k i < 0 then (1 : ℤ) else 0) = 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [F]
    split_ifs <;> omega
  have h5 : ∑ j, (k (ι j) - 1) ≤ ∑ j, F (k (ι j)) := Finset.sum_le_sum fun j _ => by
    simp only [F]; split_ifs <;> omega
  have h6 : ∑ j, F (k (ι j)) ≤ ∑ i, F (k i) := by
    rw [← Finset.sum_image (s := Finset.univ) (g := ι) (f := fun i => F (k i)) hι.injOn]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ hi => ?_
    have := h0 i fun j e => hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, e⟩)
    simp only [F]; split_ifs <;> omega
  rw [Finset.sum_sub_distrib] at h5
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h5
  push_cast at h5
  omega

end AbsoluteGrothendieck.WeightTowerSplitting.Det3
