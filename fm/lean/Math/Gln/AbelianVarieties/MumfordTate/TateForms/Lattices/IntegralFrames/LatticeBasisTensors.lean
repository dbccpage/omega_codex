import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.IntegralFrames.SymplecticBasis

open Matrix

namespace MumfordTateTateForms

variable {n : ℕ}

theorem exists_lattice_basis_matrix_factorization (A : Mat ℤ n) {e : ℤ} (he : e ≠ 0) :
    ∃ B P Q X Y : Mat ℤ n, A = B * P ∧ e • (1 : Mat ℤ n) = B * Q ∧ B = A * X + e • Y := by
  classical
  let f : Fin n ⊕ Fin n → (Fin n → ℤ) :=
    Sum.elim (fun j i => A i j) (fun j => e • Pi.single j 1)
  let L : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Set.range f)
  have hf : ∀ k, f k ∈ L := fun k => Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨m, b0⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
  have hm : m = n := by
    apply le_antisymm
    · simpa using Module.Basis.card_le_card_of_submodule L (Pi.basisFun ℤ (Fin n)) b0
    · let v : Fin n → L := fun j => ⟨f (Sum.inr j), hf _⟩
      have hv : LinearIndependent ℤ v := by
        apply LinearIndependent.of_comp L.subtype
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hci := congrFun hc i
        simp [v, f, Pi.single_apply, Finset.sum_apply] at hci
        rcases hci with h | h
        · exact h
        · exact absurd h he
      simpa using b0.card_le_card_of_linearIndependent hv
  let b := b0.reindex (finCongr hm)
  have hrep : ∀ x : L, ∀ i, (x : Fin n → ℤ) i = ∑ k, b.repr x k * (b k : Fin n → ℤ) i := by
    intro x i
    have h1 := congrArg (fun y : L => (y : Fin n → ℤ) i) (b.sum_repr x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    exact h1.symm
  have hmem : ∀ j, ∃ c : Fin n ⊕ Fin n → ℤ, ∑ k, c k • f k = (b j : Fin n → ℤ) := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (b j).2
  choose c hc using hmem
  let B : Mat ℤ n := Matrix.of fun i j => (b j : Fin n → ℤ) i
  let P : Mat ℤ n := Matrix.of fun k j => b.repr ⟨f (Sum.inl j), hf _⟩ k
  let Q : Mat ℤ n := Matrix.of fun k j => b.repr ⟨f (Sum.inr j), hf _⟩ k
  let X : Mat ℤ n := Matrix.of fun k j => c j (Sum.inl k)
  let Y : Mat ℤ n := Matrix.of fun k j => c j (Sum.inr k)
  refine ⟨B, P, Q, X, Y, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    have h2 := hrep ⟨f (Sum.inl j), hf _⟩ i
    simp only [f, Sum.elim_inl] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · ext i j
    rw [Matrix.mul_apply]
    have h2 := hrep ⟨f (Sum.inr j), hf _⟩ i
    simp only [B, Q, Matrix.of_apply]
    have h4 : ((⟨f (Sum.inr j), hf _⟩ : L) : Fin n → ℤ) i = (e • (1 : Mat ℤ n)) i j := by
      simp [f, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [← h4, h2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · ext i j
    have h3 := congrFun (hc j) i
    simp only [B, Matrix.of_apply]
    rw [← h3]
    simp [X, Y, f, Fintype.sum_sum_type, Matrix.mul_apply, Pi.single_apply, Finset.sum_apply,
      Matrix.add_apply, Matrix.smul_apply, mul_comm]

theorem intToRatMatrix_mul₂ (A B : Mat ℤ n) : zq (A * B) = zq A * zq B := by
  ext i j
  simp [zq, Matrix.mul_apply]

theorem intToRatMatrix_transpose (A : Mat ℤ n) : zq Aᵀ = (zq A)ᵀ := by
  ext i j
  simp [zq]

theorem intToRatMatrix_smul (c : ℤ) (A : Mat ℤ n) : zq (c • A) = (c : ℚ) • zq A := by
  ext i j
  simp only [zq, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem intToRatMatrix_injective {A B : Mat ℤ n} (h : zq A = zq B) : A = B := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [zq] using this

theorem intToRatMatrix_symplecticForm (g : ℕ) : zq (StandardAlternatingMatrix₂ ℤ g) = StandardAlternatingMatrix₂ ℚ g := by
  have := symplecticForm_map (g := g) (Int.castRingHom ℚ)
  simpa [zq] using this

section
variable {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]

theorem ev_const_mul_tensor (c : S) (w : Ten S J n) (T : Mat S n) :
    ev (fun i => c * w i) T = fun I => c * ev w T I := by
  funext I
  simp only [ev, Finset.mul_sum, mul_assoc]

theorem ev_linear_combination_tensor (a b : S) (x y : Ten S J n) (T : Mat S n) :
    ev (fun i => a * x i + b * y i) T = fun I => a * ev x T I + b * ev y T I := by
  funext I
  simp only [ev, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem ev_smul_matrix (w : Ten S J n) (t : S) (T : Mat S n) :
    ev w (t • T) = fun I => t ^ Fintype.card J * ev w T I := by
  funext I
  simp only [ev, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

theorem cast_ev_int_tensor {J : Type} [Fintype J] [DecidableEq J] (t : Ten ℤ J n) (T : Mat ℤ n) :
    (fun I => ((ev t T I : ℤ) : ℚ)) = ev (fun i => (t i : ℚ)) (zq T) := by
  funext I
  simp [ev, zq]

end MumfordTateTateForms
