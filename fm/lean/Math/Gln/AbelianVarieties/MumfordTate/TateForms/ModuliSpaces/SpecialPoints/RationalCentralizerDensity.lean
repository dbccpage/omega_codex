import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Matrix Polynomial

namespace MumfordTateTateForms

variable {g : ℕ}

def symplecticCentralizerEquations (x : Mat ℚ (g + g)) :
    (Fin (g + g) × Fin (g + g)) ⊕ (Fin (g + g) × Fin (g + g)) → Fin (g + g) × Fin (g + g) → ℚ :=
  Sum.elim
    (fun ij p => (if p.2 = ij.1 then StandardAlternatingMatrix₂ ℚ g p.1 ij.2 else 0) + (if p.2 = ij.2 then StandardAlternatingMatrix₂ ℚ g ij.1 p.1 else 0))
    (fun ij p => (if p.1 = ij.1 then x p.2 ij.2 else 0) - (if p.2 = ij.2 then x ij.1 p.1 else 0))

theorem sum_prod_ite_fst_eq_sum_row {F : Type} [AddCommMonoid F] {N : ℕ} (f : Fin N → Fin N → F) (i : Fin N) :
    ∑ p : Fin N × Fin N, (if p.1 = i then f p.1 p.2 else 0) = ∑ l, f i l := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_prod_ite_snd_eq_sum_col {F : Type} [AddCommMonoid F] {N : ℕ} (f : Fin N → Fin N → F) (j : Fin N) :
    ∑ p : Fin N × Fin N, (if p.2 = j then f p.1 p.2 else 0) = ∑ l, f l j := by
  rw [Fintype.sum_prod_type]
  simp

theorem symplecticCentralizerEquations_iff {F : Type} [Field F] [CharZero F] (x : Mat ℚ (g + g)) (Y : Mat F (g + g)) :
    (∀ t, ∑ p, ((symplecticCentralizerEquations x t p : ℚ) : F) * Y p.1 p.2 = 0) ↔
      (IsInSymplecticLieAlgebra Y ∧ Y * x.map (Rat.castHom F) = x.map (Rat.castHom F) * Y) := by
  have h1 : ∀ i j, ∑ p, ((symplecticCentralizerEquations x (Sum.inl (i, j)) p : ℚ) : F) * Y p.1 p.2 =
      (Yᵀ * StandardAlternatingMatrix₂ F g + StandardAlternatingMatrix₂ F g * Y) i j := by
    intro i j
    rw [← symplecticForm_map (Rat.castHom F)]
    have e : ∀ p : Fin (g + g) × Fin (g + g), ((symplecticCentralizerEquations x (Sum.inl (i, j)) p : ℚ) : F) * Y p.1 p.2 =
        (if p.2 = i then ((StandardAlternatingMatrix₂ ℚ g p.1 j : ℚ) : F) * Y p.1 p.2 else 0) +
          (if p.2 = j then ((StandardAlternatingMatrix₂ ℚ g i p.1 : ℚ) : F) * Y p.1 p.2 else 0) := by
      intro p
      simp only [symplecticCentralizerEquations, Sum.elim_inl]
      split_ifs <;> simp [add_mul]
    simp only [e, Finset.sum_add_distrib]
    rw [sum_prod_ite_snd_eq_sum_col (fun a b => ((StandardAlternatingMatrix₂ ℚ g a j : ℚ) : F) * Y a b) i,
      sum_prod_ite_snd_eq_sum_col (fun a b => ((StandardAlternatingMatrix₂ ℚ g i a : ℚ) : F) * Y a b) j]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Rat.coe_castHom]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∀ i j, ∑ p, ((symplecticCentralizerEquations x (Sum.inr (i, j)) p : ℚ) : F) * Y p.1 p.2 =
      (Y * x.map (Rat.castHom F) - x.map (Rat.castHom F) * Y) i j := by
    intro i j
    have e : ∀ p : Fin (g + g) × Fin (g + g), ((symplecticCentralizerEquations x (Sum.inr (i, j)) p : ℚ) : F) * Y p.1 p.2 =
        (if p.1 = i then ((x p.2 j : ℚ) : F) * Y p.1 p.2 else 0) -
          (if p.2 = j then ((x i p.1 : ℚ) : F) * Y p.1 p.2 else 0) := by
      intro p
      simp only [symplecticCentralizerEquations, Sum.elim_inr]
      split_ifs <;> simp [sub_mul]
    simp only [e, Finset.sum_sub_distrib]
    rw [sum_prod_ite_fst_eq_sum_row (fun a b => ((x b j : ℚ) : F) * Y a b) i,
      sum_prod_ite_snd_eq_sum_col (fun a b => ((x i a : ℚ) : F) * Y a b) j]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Rat.coe_castHom]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      rw [← h1, h]
      rfl
    · rw [← sub_eq_zero]
      ext i j
      rw [← h2, h]
      rfl
  · rintro ⟨hY, hc⟩ (⟨i, j⟩ | ⟨i, j⟩)
    · rw [h1]
      have : Yᵀ * StandardAlternatingMatrix₂ F g + StandardAlternatingMatrix₂ F g * Y = 0 := hY
      rw [this]
      rfl
    · rw [h2, hc, sub_self]
      rfl

theorem charpoly_separable_iff_resultant_ne_zero {K : Type} [Field K] [CharZero K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) :
    A.charpoly.Separable ↔ resultant A.charpoly (derivative A.charpoly) N (N - 1) ≠ 0 := by
  have h1 : A.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
  have h2 : (derivative A.charpoly).natDegree = N - 1 := by rw [natDegree_derivative, h1]
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have e : resultant A.charpoly (derivative A.charpoly) N (N - 1) =
      resultant A.charpoly (derivative A.charpoly) := by
    rw [h1, h2]
  rw [e, Polynomial.separable_def, Ne, resultant_eq_zero_iff]
  simp [hne]

theorem exists_rat_symplectic_centralizer_separable (x : Mat ℚ (g + g)) {β : Mat ℝ (g + g)} (hβ : IsInSymplecticLieAlgebra β)
    (hc : β * qr x = qr x * β) (hs : β.charpoly.Separable) :
    ∃ α : Mat ℚ (g + g), IsInSymplecticLieAlgebra α ∧ α * x = x * α ∧ α.charpoly.Separable := by
  classical
  have hsol := (symplecticCentralizerEquations_iff x β).2 ⟨hβ, hc⟩
  have hspan := mem_span_rat (F := ℝ) (symplecticCentralizerEquations x) (x := fun p => β p.1 p.2) hsol
  obtain ⟨m, c, v, hv⟩ := Submodule.mem_span_set'.1 hspan
  have hv' : ∀ i, ∃ y : Fin (g + g) × Fin (g + g) → ℚ,
      (∀ t, ∑ p, symplecticCentralizerEquations x t p * y p = 0) ∧ (fun p => (y p : ℝ)) = (v i : Fin (g + g) × Fin (g + g) → ℝ) :=
    fun i => by
      obtain ⟨y, hy, he⟩ := (v i).2
      exact ⟨y, hy, he⟩
  choose y hy hyv using hv'
  let b : Fin m → Mat ℚ (g + g) := fun i => Matrix.of fun r s => y i (r, s)
  let Mg : Matrix (Fin (g + g)) (Fin (g + g)) (MvPolynomial (Fin m) ℚ) :=
    ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) • (b i).map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin m) ℚ)
  let P : MvPolynomial (Fin m) ℚ := resultant Mg.charpoly (derivative Mg.charpoly) (g + g) (g + g - 1)
  have hev : ∀ {K : Type} [Field K] [CharZero K] (ψ : ℚ →+* K) (t : Fin m → K),
      MvPolynomial.eval₂Hom ψ t P ≠ 0 ↔ (∑ i, t i • (b i).map ψ).charpoly.Separable := by
    intro K _ _ ψ t
    have hmap : Mg.map (MvPolynomial.eval₂Hom ψ t) = ∑ i, t i • (b i).map ψ := by
      ext r s
      simp [Mg, Matrix.sum_apply, Matrix.map_apply]
    rw [charpoly_separable_iff_resultant_ne_zero, ← hmap, Matrix.charpoly_map, derivative_map, resultant_map_map]
  have hβeq : ∑ i, c i • (b i).map (Rat.castHom ℝ) = β := by
    ext r s
    have := congrFun hv (r, s)
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, ← hyv i]
    simp [b]
  have hP : P ≠ 0 := by
    intro h0
    have := (hev (Rat.castHom ℝ) c).2 (by rw [hβeq]; exact hs)
    rw [h0, map_zero] at this
    exact this rfl
  obtain ⟨t, ht⟩ : ∃ t : Fin m → ℚ, MvPolynomial.eval t P ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hP (MvPolynomial.funext fun t => by rw [hcon t, map_zero])
  have hsep := (hev (RingHom.id ℚ) t).1 ht
  have hid : ∀ i, (b i).map (RingHom.id ℚ) = b i := fun i => by ext; simp
  simp only [hid] at hsep
  have hα := (symplecticCentralizerEquations_iff (F := ℚ) x (∑ i, t i • b i)).1 (fun t' => by
    simp only [Rat.cast_id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, b, Matrix.of_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc ∑ p, symplecticCentralizerEquations x t' p * (t i * y i (p.1, p.2))
        = t i * ∑ p, symplecticCentralizerEquations x t' p * y i p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Prod.mk.eta]; ring
      _ = 0 := by rw [hy i t', mul_zero])
  have hxid : x.map (Rat.castHom ℚ) = x := by ext; simp
  rw [hxid] at hα
  exact ⟨_, hα.1, hα.2, hsep⟩

end MumfordTateTateForms
