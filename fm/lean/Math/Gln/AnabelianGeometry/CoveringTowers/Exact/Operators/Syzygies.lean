import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

variable {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] {π : R} {x : ι → R} {y : κ → R}
  {u : κ → ι → R}

variable (π x) in
structure IsUniformizerModulo : Prop where
  cancel : ∀ c v, v ⬝ᵥ x = π * c → ∃ d, d ⬝ᵥ x = c
  residue : ∀ a, ∃ (n : ℕ) (c : R) (d : ι → R), a = n + π * c + d ⬝ᵥ x

private theorem exists_of_mem_span {a : R} (h : a ∈ Ideal.span (insert π (Set.range y))) :
    ∃ (c₀ : R) (c : κ → R), a = π * c₀ + ∑ j, y j * c j := by
  obtain ⟨c₀, z, hz, rfl⟩ := Ideal.mem_span_insert.1 h
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hz
  exact ⟨c₀, c, by simp only [mul_comm]⟩

namespace IsUniformizerModulo

variable (h : IsUniformizerModulo π x) (hu : ∀ j, u j ⬝ᵥ x = y j)

include h hu

theorem exists_syzygy {w : ι → R} (hw : w ⬝ᵥ x ∈ Ideal.span (insert π (Set.range y))) :
    ∃ (n : κ → ℕ) (w' e : ι → R), w' ⬝ᵥ x = 0 ∧ (∀ i, e i ∈ Ideal.span (insert π (Set.range y))) ∧
      w = w' + ∑ j, n j • u j + e := by
  obtain ⟨c₀, c, hc⟩ := exists_of_mem_span hw
  choose n e d hd using fun j => h.residue (c j)
  have key : (w - ∑ j, n j • u j - ∑ j, y j • d j) ⬝ᵥ x = π * (c₀ + ∑ j, y j * e j) := by
    simp only [sub_dotProduct, sum_dotProduct, smul_dotProduct, hu, hc, mul_add π, Finset.mul_sum,
      add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 2 with j
    rw [hd j, smul_eq_mul]
    ring
  obtain ⟨d₀, hd₀⟩ := h.cancel _ _ key
  refine ⟨n, w - ∑ j, n j • u j - ∑ j, y j • d j - π • d₀, π • d₀ + ∑ j, y j • d j, ?_, fun i => ?_, by abel⟩
  · rw [sub_dotProduct, key, smul_dotProduct, hd₀, smul_eq_mul, sub_self]
  · rw [Pi.add_apply, Finset.sum_apply]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (.inl rfl)))
      (sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (.inr ⟨j, rfl⟩)))

theorem syzygy_mem (hy : IsRegularFamily R fun o : Option κ => o.elim π y) (h₂ : IsUnit (2 : R))
    {N : AddSubgroup (ι → R)} (hJ : ∀ a ∈ insert π (Set.range y), ∀ v, v ⬝ᵥ x = 0 → a • v ∈ N)
    (hN : ∀ i j, y j • u i - y i • u j ∈ N) {v : ι → R} (hv : v ⬝ᵥ x = 0)
    (hvJ : ∀ i, v i ∈ Ideal.span (insert π (Set.range y))) : v ∈ N := by
  have hπN := hJ π (.inl rfl)
  have hyN (j) := hJ (y j) (.inr ⟨j, rfl⟩)
  have hsmul (a : R) (i j) : a • (y j • u i - y i • u j) ∈ N := by
    obtain ⟨n, c, d, rfl⟩ := h.residue a
    have hd (i j) := hyN j ((d ⬝ᵥ x) • u i - y i • d) (by simp [hu, mul_comm])
    convert add_mem (add_mem (nsmul_mem (hN i j) n)
      (hπN (c • (y j • u i - y i • u j)) (by simp [hu, mul_comm]))) (sub_mem (hd i j) (hd j i)) using 1
    module
  obtain ⟨w₀, w, rfl⟩ : ∃ (w₀ : ι → R) (w : κ → ι → R), v = π • w₀ + ∑ j, y j • w j := by
    choose w₀ w hw using fun i => exists_of_mem_span (hvJ i)
    exact ⟨w₀, fun j i => w i j, funext fun i => by simpa using hw i⟩
  obtain ⟨b, hb, hw⟩ := Koszul.chain_one hy (a := fun o => o.elim w₀ w ⬝ᵥ x)
    (by simpa [sum_dotProduct] using hv)
  have hw₀ : w₀ ⬝ᵥ x = ∑ j, y j * b (some j) none := by simpa [hb.diag] using hw none
  have hwj (j) : (∑ i, b (some i) (some j) • u i - w j) ⬝ᵥ x = π * b (some j) none := by
    have := hw (some j)
    simp only [Option.elim_some, Fintype.sum_option] at this
    simp [sum_dotProduct, this, hu, hb.swap none, mul_comm]
  choose d hd using fun j => h.cancel _ _ (hwj j)
  have hsum : ∑ j, y j • ∑ i, b (some i) (some j) • u i ∈ N := by
    obtain ⟨c, hc⟩ := h₂.exists_left_inv
    convert sum_mem fun j (_ : j ∈ Finset.univ) => sum_mem fun i (_ : i ∈ Finset.univ) =>
      hsmul (c * b (some i) (some j)) i j using 1
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hb.swap (some j)]
    linear_combination (norm := module) -(hc • y j • b (some i) (some j) • u i)
  convert add_mem (add_mem (hπN (w₀ - ∑ j, y j • d j) (by simp [sum_dotProduct, hw₀, hd]))
    (sum_mem fun j (_ : j ∈ Finset.univ) => hyN j (π • d j - (∑ i, b (some i) (some j) • u i - w j))
      (by rw [sub_dotProduct, hwj]; simp [hd]))) hsum using 1
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm π]
  abel

end IsUniformizerModulo

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
