import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.DenseArithmeticForms

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem gh_D_sum {CC : Type} [Field CC] (K : Subfield CC) (D : CC → CC)
    (hadd : ∀ a ∈ K, ∀ b ∈ K, D (a + b) = D a + D b) {n : ℕ} (f : Fin n → CC) (hf : ∀ m, f m ∈ K) :
    D (∑ m, f m) = ∑ m, D (f m) := by
  classical
  have h0 : D 0 = 0 := by
    have := hadd 0 (zero_mem K) 0 (zero_mem K)
    rw [add_zero] at this
    exact (left_eq_add.1 this)
  have key : ∀ s : Finset (Fin n), D (∑ m ∈ s, f m) = ∑ m ∈ s, D (f m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ (hf a) _ (sum_mem fun m _ => hf m), ih]
  exact key Finset.univ

variable {g' : ℕ} (G' : GaussField₂ p g')

theorem gh_D_lin {L : Subfield G'.CC} {x : G'.CC} {F : Polynomial G'.CC} (hL : GaussFieldAbelConverse.GenOver G'.FF L x F)
    (D : Fin g' → G'.CC → G'.CC) (hD : isLogDerivations (G'.ext hL) D) (c : Fin g' → ℂ_[p]) (l : Fin g') :
    D l (∑ m, G'.θ m * G'.io (c m)) = G'.θ l * G'.io (c l) := by
  have hFL : ∀ a ∈ G'.FF, a ∈ L := fun a ha => by
    rw [hL.2.2.2.2]; exact Subfield.subset_closure (Or.inl ha)
  obtain ⟨-, hadd, hmul, hC, hy, -⟩ := hD l
  have hθL : ∀ m, G'.θ m ∈ L := fun m => hFL _ (theta_mem_FF₂ G' m)
  have hcC : ∀ m, G'.io (c m) ∈ G'.C' := fun m => (G'.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
  have hcL : ∀ m, G'.io (c m) ∈ L := fun m => hFL _ (mem_FF_of_mem_constants₃ G' _ (hcC m))
  rw [gh_D_sum L (D l) hadd _ (fun m => L.mul_mem (hθL m) (hcL m))]
  have hterm : ∀ m, D l (G'.θ m * G'.io (c m)) = if l = m then G'.θ l * G'.io (c l) else 0 := by
    intro m
    rw [hmul _ (hθL m) _ (hcL m), hC _ (hcC m)]
    have hym : D l (G'.θ m) = if l = m then G'.θ m else 0 := hy m
    rw [hym]
    split_ifs with h
    · subst h; ring
    · ring
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem gh_θ_norm (k : Fin g') : ‖G'.θ k‖ = 1 := by
  have := G'.gauss (MvPolynomial.X k)
  rw [MvPolynomial.eval₂_X] at this
  rw [this, mvPolynomialGaussNorm, MvPolynomial.support_X]
  simp [MvPolynomial.coeff_X]

theorem gh_θ_ne (k : Fin g') : G'.θ k ≠ 0 := by
  intro h; have := gh_θ_norm G' k; rw [h, norm_zero] at this; exact zero_ne_one this

theorem map_mem_FF_of_isometry {g : ℕ} (G : GaussField₂ p g) (φ : G.CC →+* G'.CC) (hn : ∀ a, ‖φ a‖ = ‖a‖)
    (hio : ∀ b, ∃ b', φ (G.io b) = G'.io b') (hθ : ∀ k, φ (G.θ k) ∈ G'.FF) :
    ∀ a ∈ G.FF, φ a ∈ G'.FF := by
  intro a ha
  have hc : Continuous φ := (AddMonoidHomClass.isometry_of_norm φ hn).continuous
  have h1 : Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ) ≤ G'.FF.comap φ := by
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | ⟨k, rfl⟩)
    · obtain ⟨b, rfl⟩ := (G.memIffMemRangeEmbedding y).mp hy
      obtain ⟨b', hb'⟩ := hio b
      change φ (G.io b) ∈ G'.FF
      rw [hb']; exact mem_FF_of_mem_constants₃ G' _ ((G'.memIffMemRangeEmbedding _).2 ⟨b', rfl⟩)
    · exact hθ k
  have h2 : (G.FF : Set G.CC) ⊆ φ ⁻¹' (G'.FF : Set G'.CC) := by
    rw [G.FF_eq]
    exact closure_minimal h1 ((isClosed_FF₃ G').preimage hc)
  exact h2 ha

end AbsoluteGrothendieck.W71.GaussFamilies
