import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem rat_matrix_clear_denominators (v : Mat ℚ n) : ∃ (D : ℕ) (α : Mat ℤ n), D ≠ 0 ∧ zq α = (D : ℚ) • v := by
  classical
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℕ, D ≠ 0 ∧ ∀ i j, (v i j).den ∣ D :=
    ⟨∏ i, ∏ j, (v i j).den,
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => (v i j).den_nz,
      fun i j => (Finset.dvd_prod_of_mem (fun j => (v i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (v i j).den) (Finset.mem_univ i))⟩
  refine ⟨D, fun i j => (v i j).num * ((D / (v i j).den : ℕ) : ℤ), hD0, ?_⟩
  ext i j
  have hd0 : ((v i j).den : ℚ) ≠ 0 := by exact_mod_cast (v i j).den_nz
  show (((v i j).num * ((D / (v i j).den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * v i j
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hD i j) hd0,
    show (D : ℚ) * v i j = D * ((v i j).num / (v i j).den) by rw [Rat.num_div_den]]
  ring

theorem complex_scalar_mulVec_eq_smul (t : ℂ) (w : Fin n → ℂ) : scalar (Fin n) t *ᵥ w = t • w := by
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem cayley_transform_charpoly_separable {y M B A : Mat ℚ n} {c : ℚ} {D : ℕ} (hsep : y.charpoly.Separable)
    (hcr : y.charpoly.eval c ≠ 0) (hc0 : c ≠ 0) (hD0 : D ≠ 0)
    (hA : A = scalar (Fin n) c + y) (hB : B = scalar (Fin n) c - y)
    (hMB : M * B = (D : ℚ) • A) : M.charpoly.Separable := by
  classical
  set f : ℚ →+* ℂ := Rat.castHom ℂ with hf
  rw [← Polynomial.separable_map f, ← Matrix.charpoly_map]
  set Mc := M.map f with hMc
  set Yc := y.map f with hYc
  have hDistinctLegsLocus : Yc.charpoly.Separable := by
    rw [Matrix.charpoly_map]; exact (Polynomial.separable_map f).mpr hsep
  have hcc : ∀ l ∈ Yc.charpoly.roots, (c : ℂ) - l ≠ 0 := by
    intro l hl h0
    have hl' : Yc.charpoly.eval l = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hl
    rw [← sub_eq_zero.mp h0, Matrix.charpoly_map, Polynomial.eval_map,
      show (c : ℂ) = f c from rfl, Polynomial.eval₂_at_apply] at hl'
    exact hcr ((map_eq_zero f).mp hl')
  have hroot : ∀ l ∈ Yc.charpoly.roots,
      Mc.charpoly.IsRoot ((D : ℂ) * ((c : ℂ) + l) / ((c : ℂ) - l)) := by
    intro l hl
    have hl' : Yc.charpoly.eval l = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hl
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hl'
    obtain ⟨w, hw0, hw⟩ := hl'
    have hYw : Yc *ᵥ w = l • w := by
      rw [Matrix.sub_mulVec, complex_scalar_mulVec_eq_smul, sub_eq_zero] at hw
      exact hw.symm
    have hBc : B.map f = scalar (Fin n) (c : ℂ) - Yc := by
      ext i j; by_cases hij : i = j <;> simp [hB, hij, hYc, hf]
    have hAc : A.map f = scalar (Fin n) (c : ℂ) + Yc := by
      ext i j; by_cases hij : i = j <;> simp [hA, hij, hYc, hf]
    have hMBc : Mc * B.map f = (D : ℂ) • A.map f := by
      rw [hMc, ← Matrix.map_mul, hMB]; ext i j; simp [hf]
    have hBw : B.map f *ᵥ w = ((c : ℂ) - l) • w := by
      rw [hBc, Matrix.sub_mulVec, complex_scalar_mulVec_eq_smul, hYw, sub_smul]
    have hAw : A.map f *ᵥ w = ((c : ℂ) + l) • w := by
      rw [hAc, Matrix.add_mulVec, complex_scalar_mulVec_eq_smul, hYw, add_smul]
    have hne := hcc l hl
    have h1 : ((c : ℂ) - l) • (Mc *ᵥ w) = ((D : ℂ) * ((c : ℂ) + l)) • w := by
      rw [← Matrix.mulVec_smul, ← hBw, Matrix.mulVec_mulVec, hMBc, Matrix.smul_mulVec, hAw,
        smul_smul]
    have hMw : Mc *ᵥ w = ((D : ℂ) * ((c : ℂ) + l) / ((c : ℂ) - l)) • w := by
      calc Mc *ᵥ w = ((c : ℂ) - l)⁻¹ • (((c : ℂ) - l) • (Mc *ᵥ w)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = _ := by rw [h1, smul_smul]; congr 1; ring
    show Mc.charpoly.eval _ = 0
    rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨w, hw0, by rw [Matrix.sub_mulVec, complex_scalar_mulVec_eq_smul, hMw, sub_self]⟩
  have hnd : Yc.charpoly.roots.Nodup := Polynomial.nodup_roots hDistinctLegsLocus
  have hdeg : ∀ P : Mat ℂ n, P.charpoly.natDegree = n := fun P => by simp
  have hcardY : Multiset.card Yc.charpoly.roots = n := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), hdeg]
  set F : ℂ → ℂ := fun l => (D : ℂ) * ((c : ℂ) + l) / ((c : ℂ) - l) with hF
  have hinj : Set.InjOn F (Yc.charpoly.roots.toFinset : Set ℂ) := by
    intro a ha b hb hab
    have ha' := hcc a (Multiset.mem_toFinset.mp ha)
    have hb' := hcc b (Multiset.mem_toFinset.mp hb)
    simp only [hF] at hab
    rw [div_eq_div_iff ha' hb'] at hab
    have h2 : (2 * (D : ℂ) * (c : ℂ)) * (a - b) = 0 := by linear_combination hab
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD0
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
    have hne : (2 * (D : ℂ) * (c : ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD') hc'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne)
  have hsub : Yc.charpoly.roots.toFinset.image F ⊆ Mc.charpoly.roots.toFinset := by
    intro z hz
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
      (hroot l (Multiset.mem_toFinset.mp hl)))
  have h1 : n ≤ Mc.charpoly.roots.toFinset.card := by
    calc n = Multiset.card Yc.charpoly.roots := hcardY.symm
      _ = Yc.charpoly.roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
      _ = (Yc.charpoly.roots.toFinset.image F).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have h2 : Multiset.card Mc.charpoly.roots ≤ n := (Polynomial.card_roots' _).trans (hdeg _).le
  have hndM : Mc.charpoly.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm (Multiset.toFinset_card_le _) (h2.trans h1))
  exact (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
    (IsAlgClosed.splits _)).mp hndM

theorem Special.exists_unitary {k : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k) (h : Special k) :
    ∃ (v : Mat ℚ (g + g)) (D : ℕ) (α : Mat ℤ (g + g)), IsSymplecticMatrix v ∧ D ≠ 0 ∧ zq α = (D : ℚ) • v ∧
      (zq α).charpoly.Separable ∧ qr v * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr v := by
  classical
  obtain ⟨y, hy, hsep, hcomm⟩ := h
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : ℚ) y.charpoly.roots.toFinset)
  have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0]; exact Finset.mem_insert_self 0 _)
  have hcr : y.charpoly.eval c ≠ 0 := fun h0 => hc (Finset.mem_insert_of_mem
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Matrix.charpoly_monic y).ne_zero).mpr h0)))
  obtain ⟨A, hA⟩ : ∃ A : Mat ℚ (g + g), A = scalar (Fin (g + g)) c + y := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Mat ℚ (g + g), B = scalar (Fin (g + g)) c - y := ⟨_, rfl⟩
  have hBdet : B.det ≠ 0 := by rw [hB, ← Matrix.eval_charpoly]; exact hcr
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  have hBtu : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hBu
  have hyE : yᵀ * StandardAlternatingMatrix₂ ℚ g = -(StandardAlternatingMatrix₂ ℚ g * y) := eq_neg_of_add_eq_zero_left hy
  have hsT : (scalar (Fin (g + g)) c)ᵀ = scalar (Fin (g + g)) c := by
    rw [Matrix.scalar_apply, Matrix.diagonal_transpose]
  have hsE : scalar (Fin (g + g)) c * StandardAlternatingMatrix₂ ℚ g = StandardAlternatingMatrix₂ ℚ g * scalar (Fin (g + g)) c :=
    (Matrix.scalar_commute c (fun _ => Commute.all _ _) _).eq
  have hBE : Bᵀ * StandardAlternatingMatrix₂ ℚ g = StandardAlternatingMatrix₂ ℚ g * A := by
    rw [hA, hB, Matrix.transpose_sub, hsT, Matrix.sub_mul, hyE, sub_neg_eq_add, Matrix.mul_add, hsE]
  have hAE : Aᵀ * StandardAlternatingMatrix₂ ℚ g = StandardAlternatingMatrix₂ ℚ g * B := by
    rw [hA, hB, Matrix.transpose_add, hsT, Matrix.add_mul, hyE, Matrix.mul_sub, hsE,
      sub_eq_add_neg]
  have hAB : A * B = B * A := by
    have hs : ∀ M : Mat ℚ (g + g), Commute (scalar (Fin (g + g)) c) M :=
      fun M => Matrix.scalar_commute c (fun _ => Commute.all _ _) M
    rw [hA, hB]
    exact ((hs _).add_left ((hs y).symm.sub_right (Commute.refl y))).eq
  have hvB : A * B⁻¹ * B = A := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.mul_one]
  have hSp : IsSymplecticMatrix (A * B⁻¹) := by
    show (A * B⁻¹)ᵀ * StandardAlternatingMatrix₂ ℚ g * (A * B⁻¹) = StandardAlternatingMatrix₂ ℚ g
    have e1 : (A * B⁻¹)ᵀ * StandardAlternatingMatrix₂ ℚ g * (A * B⁻¹) = Bᵀ⁻¹ * (Aᵀ * StandardAlternatingMatrix₂ ℚ g) * A * B⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
    have e2 : Bᵀ⁻¹ * (StandardAlternatingMatrix₂ ℚ g * B) * A * B⁻¹ = Bᵀ⁻¹ * StandardAlternatingMatrix₂ ℚ g * (B * A) * B⁻¹ := by
      simp only [Matrix.mul_assoc]
    have e3 : Bᵀ⁻¹ * StandardAlternatingMatrix₂ ℚ g * (A * B) * B⁻¹ = Bᵀ⁻¹ * (StandardAlternatingMatrix₂ ℚ g * A) * (B * B⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [e1, hAE, e2, ← hAB, e3, Matrix.mul_nonsing_inv _ hBu, Matrix.mul_one, ← hBE,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBtu, Matrix.one_mul]
  have hJ : qr (A * B⁻¹) * FrameComplexStructure₅ k = FrameComplexStructure₅ k * qr (A * B⁻¹) := by
    have hqs : qr (scalar (Fin (g + g)) c) = scalar (Fin (g + g)) (c : ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [qr, hij]
    have hsJ : Commute (scalar (Fin (g + g)) (c : ℝ)) (FrameComplexStructure₅ k) :=
      Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
    have hyJ : Commute (qr y) (FrameComplexStructure₅ k) := hcomm
    have hqA : Commute (qr A) (FrameComplexStructure₅ k) := by
      rw [hA, show qr (scalar (Fin (g + g)) c + y) = qr (scalar (Fin (g + g)) c) + qr y from
        Matrix.map_add _ (fun a b => Rat.cast_add a b) _ _, hqs]
      exact hsJ.add_left hyJ
    have hqB : Commute (qr B) (FrameComplexStructure₅ k) := by
      rw [hB, show qr (scalar (Fin (g + g)) c - y) = qr (scalar (Fin (g + g)) c) - qr y from
        Matrix.map_sub _ (fun a b => Rat.cast_sub a b) _ _, hqs]
      exact hsJ.sub_left hyJ
    have hQ : IsUnit (qr B).det := by
      have : (qr B).det = ((B.det : ℚ) : ℝ) := ((Rat.castHom ℝ).map_det B).symm
      rw [this]
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hBdet)
    have hQi : (qr B)⁻¹ * FrameComplexStructure₅ k = FrameComplexStructure₅ k * (qr B)⁻¹ := by
      calc (qr B)⁻¹ * FrameComplexStructure₅ k = (qr B)⁻¹ * FrameComplexStructure₅ k * (qr B * (qr B)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one]
        _ = (qr B)⁻¹ * (FrameComplexStructure₅ k * qr B) * (qr B)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (qr B)⁻¹ * qr B * FrameComplexStructure₅ k * (qr B)⁻¹ := by rw [← hqB.eq]; simp only [Matrix.mul_assoc]
        _ = FrameComplexStructure₅ k * (qr B)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
    rw [qr_mul, qr_inv]
    exact (hqA.mul_left (hQi : Commute (qr B)⁻¹ (FrameComplexStructure₅ k))).eq
  obtain ⟨D, α, hD0, hα⟩ := rat_matrix_clear_denominators (A * B⁻¹)
  refine ⟨A * B⁻¹, D, α, hSp, hD0, hα, ?_, hJ⟩
  rw [hα]
  exact cayley_transform_charpoly_separable hsep hcr hc0 hD0 hA hB (by rw [Matrix.smul_mul, hvB])

end MumfordTateTateForms
