import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem frobeniusInner_comm (A B : Mat ℝ n) : ip A B = ip B A := by
  rw [ip, ip, ← trace_transpose, transpose_mul, transpose_transpose]

theorem frobeniusInner_eq_sum (A B : Mat ℝ n) : ip A B = ∑ i, ∑ j, A j i * B j i := by
  simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

theorem eq_zero_of_frobeniusInner_self {A : Mat ℝ n} (h : ip A A = 0) : A = 0 := by
  rw [frobeniusInner_eq_sum] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    Finset.sum_nonneg (fun y _ => mul_self_nonneg (A y x)))).1 h j (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_self_nonneg (A y j))).1 h1 i
    (Finset.mem_univ _)
  simpa using mul_self_eq_zero.1 h2

noncomputable def centralPartBilinForm : LinearMap.BilinForm ℝ (Mat ℝ n) :=
  LinearMap.mk₂ ℝ ip (fun A B C => by simp [ip, transpose_add, add_mul, trace_add])
    (fun c A B => by simp [ip, transpose_smul, Matrix.smul_mul, trace_smul])
    (fun A B C => by simp [ip, mul_add, trace_add])
    (fun c A B => by simp [ip, Matrix.mul_smul, trace_smul])

theorem exists_orthogonalProjection_matrix (V : Submodule ℝ (Mat ℝ n)) (Z : Mat ℝ n) :
    ∃ Y ∈ V, ∀ A ∈ V, ip A (Z - Y) = 0 := by
  have hr : (centralPartBilinForm (n := n)).IsRefl := fun A B h => by
    have h' : ip A B = 0 := h
    show ip B A = 0
    rwa [frobeniusInner_comm]
  have hc : IsCompl V ((centralPartBilinForm (n := n)).orthogonal V) := by
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr, Submodule.disjoint_def]
    intro x hx hx'
    have h0 : ip x x = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hx') x hx
    exact eq_zero_of_frobeniusInner_self h0
  have hZ : Z ∈ V ⊔ (centralPartBilinForm (n := n)).orthogonal V := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hZ
  refine ⟨y, hy, fun A hA => ?_⟩
  have h0 : ip A w = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hw) A hA
  simpa using h0

theorem exists_orthogonal_centralizing_part_of_normalizes {L : Submodule ℝ (Mat ℝ n)} (hl : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (ht : ∀ X ∈ L, Xᵀ ∈ L) {Z : Mat ℝ n} (h : Nrm L Z) :
    ∃ Y ∈ L, (∀ A ∈ L, ip A (Z - Y) = 0) ∧ ∀ X ∈ L, (Z - Y) * X = X * (Z - Y) := by
  obtain ⟨Y, hY, ho⟩ := exists_orthogonalProjection_matrix L Z
  refine ⟨Y, hY, ho, fun X hX => ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Z - Y := ⟨_, rfl⟩
  rw [← hW] at ho ⊢
  have hWX : W * X - X * W ∈ L := by
    have e : W * X - X * W = (Z * X - X * Z) - (Y * X - X * Y) := by
      rw [hW]; noncomm_ring
    rw [e]; exact L.sub_mem (h X hX) (hl Y hY X hX)
  have key : ∀ A : Mat ℝ n, ip A (W * X - X * W) = ip (A * Xᵀ - Xᵀ * A) W := by
    intro A
    simp only [ip, transpose_sub, transpose_mul, transpose_transpose, mul_sub, sub_mul, trace_sub,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᵀ W X, trace_mul_comm (Aᵀ * W) X]
  have h0 : ip (W * X - X * W) (W * X - X * W) = 0 := by
    rw [key]; exact ho _ (hl _ hWX _ (ht X hX))
  exact sub_eq_zero.1 (eq_zero_of_frobeniusInner_self h0)

theorem matrix_eq_neg_of_add_eq_zero {A B : Mat ℝ n} (h : A + B = 0) : B = -A := by
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h

theorem symmetricPart_transpose (X : Mat ℝ n) : (sym X)ᵀ = sym X := by
  rw [sym, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem symmetricPart_add_self (X : Mat ℝ n) : sym X + sym X = X + Xᵀ := by
  rw [sym, ← add_smul]; norm_num

theorem transpose_eq_two_symmetricPart_sub (D : Mat ℝ n) : Dᵀ = sym D + sym D - D := by
  rw [symmetricPart_add_self]; abel

theorem symplecticLie_transpose_relation {X : Mat ℝ (g + g)} (h : IsInSymplecticLieAlgebra X) : StandardAlternatingMatrix₂ ℝ g * Xᵀ + X * StandardAlternatingMatrix₂ ℝ g = 0 := by
  have hEE : StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g = -1 := symplecticForm_mul_self
  have h0 : Xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * X = 0 := h
  have e : StandardAlternatingMatrix₂ ℝ g * Xᵀ + X * StandardAlternatingMatrix₂ ℝ g = -(StandardAlternatingMatrix₂ ℝ g * (Xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * X) * StandardAlternatingMatrix₂ ℝ g) := by
    have a1 : StandardAlternatingMatrix₂ ℝ g * (Xᵀ * StandardAlternatingMatrix₂ ℝ g) * StandardAlternatingMatrix₂ ℝ g = -(StandardAlternatingMatrix₂ ℝ g * Xᵀ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hEE]; simp
    have a2 : StandardAlternatingMatrix₂ ℝ g * (StandardAlternatingMatrix₂ ℝ g * X) * StandardAlternatingMatrix₂ ℝ g = -(X * StandardAlternatingMatrix₂ ℝ g) := by
      rw [← Matrix.mul_assoc, hEE]; simp
    rw [mul_add, add_mul, a1, a2]; abel
  rw [e, h0]; simp

theorem symmetricPart_anticommute_standardSymplectic {X : Mat ℝ (g + g)} (h : IsInSymplecticLieAlgebra X) : StandardAlternatingMatrix₂ ℝ g * sym X = -(sym X * StandardAlternatingMatrix₂ ℝ g) := by
  have h0 : Xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * X = 0 := h
  have h2 := symplecticLie_transpose_relation h
  have e : StandardAlternatingMatrix₂ ℝ g * sym X + sym X * StandardAlternatingMatrix₂ ℝ g =
      (1 / 2 : ℝ) • ((Xᵀ * StandardAlternatingMatrix₂ ℝ g + StandardAlternatingMatrix₂ ℝ g * X) + (StandardAlternatingMatrix₂ ℝ g * Xᵀ + X * StandardAlternatingMatrix₂ ℝ g)) := by
    rw [sym, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, mul_add, add_mul]; congr 1; abel
  rw [h0, h2, add_zero, smul_zero] at e
  rw [← sub_eq_zero, sub_neg_eq_add]; exact e

theorem transpose_mem_of_normalizes_symmetricPart {L : Submodule ℝ (Mat ℝ (g + g))} (h : SubAlg L)
    (k : ∀ X ∈ L, Nrm L (sym X) ∧ Nrm L (StandardAlternatingMatrix₂ ℝ g * sym X)) {X : Mat ℝ (g + g)} (hX : X ∈ L) :
    Xᵀ ∈ L := by
  have hbr := h.2
  have hEE : StandardAlternatingMatrix₂ ℝ g * StandardAlternatingMatrix₂ ℝ g = -1 := symplecticForm_mul_self
  have hET : (StandardAlternatingMatrix₂ ℝ g)ᵀ = -StandardAlternatingMatrix₂ ℝ g := symplecticForm_transpose
  let q : Submodule ℝ (Mat ℝ (g + g)) :=
    { carrier := {A | A ∈ L ∧ Aᵀ ∈ L}
      add_mem' := fun {a b} ha hb =>
        ⟨L.add_mem ha.1 hb.1, by rw [transpose_add]; exact L.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨L.zero_mem, by rw [transpose_zero]; exact L.zero_mem⟩
      smul_mem' := fun c A ha => ⟨L.smul_mem c ha.1, by rw [transpose_smul]; exact L.smul_mem c ha.2⟩ }
  have hq : ∀ A, A ∈ q ↔ A ∈ L ∧ Aᵀ ∈ L := fun A => Iff.rfl
  obtain ⟨X₁, hX₁, ho⟩ := exists_orthogonalProjection_matrix q X
  obtain ⟨D, hD⟩ : ∃ D, D = X - X₁ := ⟨_, rfl⟩
  rw [← hD] at ho
  have hDL : D ∈ L := hD ▸ L.sub_mem hX ((hq X₁).1 hX₁).1
  have F1 : ∀ W ∈ q, (D * W).trace = 0 := by
    intro W hW
    have hW' := (hq W).1 hW
    have := ho Wᵀ ((hq _).2 ⟨hW'.2, by rw [transpose_transpose]; exact hW'.1⟩)
    simp only [ip, transpose_transpose] at this
    rwa [trace_mul_comm] at this
  obtain ⟨S, hS⟩ : ∃ S, S = sym D := ⟨_, rfl⟩
  have hSN : Nrm L S := hS ▸ (k D hDL).1
  have hESN : Nrm L (StandardAlternatingMatrix₂ ℝ g * S) := hS ▸ (k D hDL).2
  have hST : Sᵀ = S := by rw [hS]; exact symmetricPart_transpose D
  have hDT : Dᵀ = S + S - D := by rw [hS]; exact transpose_eq_two_symmetricPart_sub D
  have hanti : StandardAlternatingMatrix₂ ℝ g * S = -(S * StandardAlternatingMatrix₂ ℝ g) := hS ▸ symmetricPart_anticommute_standardSymplectic (h.1 D hDL)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = D * Dᵀ - Dᵀ * D := ⟨_, rfl⟩
  have hZL : Z ∈ L := by
    have e : D * Dᵀ - Dᵀ * D = -((S * D - D * S) + (S * D - D * S)) := by rw [hDT]; noncomm_ring
    rw [hZ, e]; exact L.neg_mem (L.add_mem (hSN D hDL) (hSN D hDL))
  have hZT : Zᵀ = Z := by
    rw [hZ, transpose_sub, transpose_mul, transpose_mul, transpose_transpose]
  have hWq : Dᵀ * Z - Z * Dᵀ ∈ q := by
    refine (hq _).2 ⟨?_, ?_⟩
    · have e : Dᵀ * Z - Z * Dᵀ = (S * Z - Z * S) + (S * Z - Z * S) - (D * Z - Z * D) := by
        rw [hDT]; noncomm_ring
      rw [e]; exact L.sub_mem (L.add_mem (hSN Z hZL) (hSN Z hZL)) (hbr D hDL Z hZL)
    · have e : (Dᵀ * Z - Z * Dᵀ)ᵀ = Z * D - D * Z := by
        rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hZT]
      rw [e]; exact hbr Z hZL D hDL
  have hZZ : (Z * Z).trace = 0 := by
    have e : (Z * Z).trace = (D * (Dᵀ * Z - Z * Dᵀ)).trace := by
      calc (Z * Z).trace = ((D * Dᵀ - Dᵀ * D) * Z).trace := by rw [← hZ]
      _ = (D * (Dᵀ * Z - Z * Dᵀ)).trace := by
        simp only [sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
        rw [trace_mul_comm Dᵀ (D * Z), Matrix.mul_assoc]
    rw [e]; exact F1 _ hWq
  have hZ0 : Z = 0 := eq_zero_of_frobeniusInner_self (by show (Zᵀ * Z).trace = 0; rw [hZT]; exact hZZ)
  have hDS : D * S = S * D := by
    have e : D * Dᵀ - Dᵀ * D = (2 : ℝ) • (D * S - S * D) := by rw [hDT, two_smul]; noncomm_ring
    rw [← hZ, hZ0] at e
    exact sub_eq_zero.1 ((smul_eq_zero.1 e.symm).resolve_left two_ne_zero)
  have hDE : D * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * D - StandardAlternatingMatrix₂ ℝ g * S - StandardAlternatingMatrix₂ ℝ g * S := by
    have h2 := symplecticLie_transpose_relation (h.1 D hDL)
    rw [hDT] at h2
    rw [matrix_eq_neg_of_add_eq_zero h2]; noncomm_ring
  obtain ⟨Zp, hZp⟩ : ∃ Zp, Zp = StandardAlternatingMatrix₂ ℝ g * S * D - D * (StandardAlternatingMatrix₂ ℝ g * S) := ⟨_, rfl⟩
  have hZpL : Zp ∈ L := hZp ▸ hESN D hDL
  have hZpP : Zp = StandardAlternatingMatrix₂ ℝ g * S * S + StandardAlternatingMatrix₂ ℝ g * S * S := by
    rw [hZp, ← Matrix.mul_assoc D, hDE, sub_mul, sub_mul, Matrix.mul_assoc (StandardAlternatingMatrix₂ ℝ g) D S, hDS]
    noncomm_ring
  have hESS : StandardAlternatingMatrix₂ ℝ g * S * S = S * S * StandardAlternatingMatrix₂ ℝ g := by
    calc StandardAlternatingMatrix₂ ℝ g * S * S = -(S * StandardAlternatingMatrix₂ ℝ g) * S := by rw [hanti]
    _ = -(S * (StandardAlternatingMatrix₂ ℝ g * S)) := by rw [neg_mul, Matrix.mul_assoc]
    _ = S * (S * StandardAlternatingMatrix₂ ℝ g) := by rw [hanti, mul_neg, neg_neg]
    _ = S * S * StandardAlternatingMatrix₂ ℝ g := by rw [Matrix.mul_assoc]
  have hPT : (StandardAlternatingMatrix₂ ℝ g * S * S)ᵀ = -(StandardAlternatingMatrix₂ ℝ g * S * S) := by
    rw [transpose_mul, transpose_mul, hST, hET, hESS]; noncomm_ring
  have hZpT : Zpᵀ = -Zp := by rw [hZpP, transpose_add, hPT, neg_add]
  have estimateOfInputs₂ : (StandardAlternatingMatrix₂ ℝ g * S)ᵀ = StandardAlternatingMatrix₂ ℝ g * S := by
    rw [transpose_mul, hST, hET, mul_neg, ← hanti]
  have hW2q : Zp * (StandardAlternatingMatrix₂ ℝ g * S) - StandardAlternatingMatrix₂ ℝ g * S * Zp ∈ q := by
    refine (hq _).2 ⟨?_, ?_⟩
    · rw [← neg_sub]; exact L.neg_mem (hESN Zp hZpL)
    · have e : (Zp * (StandardAlternatingMatrix₂ ℝ g * S) - StandardAlternatingMatrix₂ ℝ g * S * Zp)ᵀ = Zp * (StandardAlternatingMatrix₂ ℝ g * S) - StandardAlternatingMatrix₂ ℝ g * S * Zp := by
        rw [transpose_sub, transpose_mul Zp (StandardAlternatingMatrix₂ ℝ g * S), transpose_mul (StandardAlternatingMatrix₂ ℝ g * S) Zp, estimateOfInputs₂, hZpT]
        noncomm_ring
      rw [e, ← neg_sub]; exact L.neg_mem (hESN Zp hZpL)
  have hZpZp : (Zp * Zp).trace = 0 := by
    have e : (Zp * Zp).trace = (D * (Zp * (StandardAlternatingMatrix₂ ℝ g * S) - StandardAlternatingMatrix₂ ℝ g * S * Zp)).trace := by
      calc (Zp * Zp).trace = ((StandardAlternatingMatrix₂ ℝ g * S * D - D * (StandardAlternatingMatrix₂ ℝ g * S)) * Zp).trace := by rw [← hZp]
      _ = (D * (Zp * (StandardAlternatingMatrix₂ ℝ g * S) - StandardAlternatingMatrix₂ ℝ g * S * Zp)).trace := by
        simp only [sub_mul, mul_sub, trace_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (StandardAlternatingMatrix₂ ℝ g) S (D * Zp), trace_mul_comm (StandardAlternatingMatrix₂ ℝ g * S) (D * Zp),
          Matrix.mul_assoc D Zp]
    rw [e]; exact F1 _ hW2q
  have hZp0 : Zp = 0 := eq_zero_of_frobeniusInner_self (by
    show (Zpᵀ * Zp).trace = 0
    rw [hZpT, neg_mul, trace_neg, hZpZp, neg_zero])
  have hP0 : StandardAlternatingMatrix₂ ℝ g * S * S = 0 := by
    have e : Zp = (2 : ℝ) • (StandardAlternatingMatrix₂ ℝ g * S * S) := by rw [hZpP, two_smul]
    rw [hZp0] at e
    exact (smul_eq_zero.1 e.symm).resolve_left two_ne_zero
  have hSS : S * S = 0 := by
    have e : S * S = -(StandardAlternatingMatrix₂ ℝ g * (StandardAlternatingMatrix₂ ℝ g * S * S)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE]; noncomm_ring
    rw [e, hP0]; simp
  have hS0 : S = 0 := eq_zero_of_frobeniusInner_self (by show (Sᵀ * S).trace = 0; rw [hST, hSS, trace_zero])
  have hDq : D ∈ q := (hq D).2 ⟨hDL, by rw [hDT, hS0]; simpa using L.neg_mem hDL⟩
  have hD0 : D = 0 := eq_zero_of_frobeniusInner_self (ho D hDq)
  rw [hD0] at hD
  have hXX : X = X₁ := (sub_eq_zero.1 hD.symm)
  rw [hXX]; exact ((hq X₁).1 hX₁).2

theorem normalises_of_parts {L : Submodule ℝ (Mat ℝ (g + g))} (h : SubAlg L)
    (k : ∀ X ∈ L, Nrm L (sym X) ∧ Nrm L (StandardAlternatingMatrix₂ ℝ g * sym X)) :
    (∀ X ∈ L, Xᵀ ∈ L) ∧ Nrm L (StandardAlternatingMatrix₂ ℝ g) := by
  have hT : ∀ X ∈ L, Xᵀ ∈ L := fun X hX => transpose_mem_of_normalizes_symmetricPart h k hX
  refine ⟨hT, fun X hX => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = sym X := ⟨_, rfl⟩
  have hSL : S ∈ L := by
    rw [hS, sym]; exact L.smul_mem _ (L.add_mem hX (hT X hX))
  have hST : Sᵀ = S := by rw [hS]; exact symmetricPart_transpose X
  have hanti : StandardAlternatingMatrix₂ ℝ g * S = -(S * StandardAlternatingMatrix₂ ℝ g) := hS ▸ symmetricPart_anticommute_standardSymplectic (h.1 X hX)
  have hESN : Nrm L (StandardAlternatingMatrix₂ ℝ g * S) := hS ▸ (k X hX).2
  obtain ⟨Y, hY, ho, hc⟩ := exists_orthogonal_centralizing_part_of_normalizes h.2 hT hESN
  obtain ⟨c, hcd⟩ : ∃ c, c = StandardAlternatingMatrix₂ ℝ g * S - Y := ⟨_, rfl⟩
  rw [← hcd] at ho hc
  have hcS : S * cᵀ = cᵀ * S := by
    have := congrArg transpose (hc S hSL)
    rwa [transpose_mul, transpose_mul, hST] at this
  have htr : (cᵀ * (StandardAlternatingMatrix₂ ℝ g * S)).trace = 0 := by
    have e : (cᵀ * (StandardAlternatingMatrix₂ ℝ g * S)).trace = -(cᵀ * (StandardAlternatingMatrix₂ ℝ g * S)).trace := by
      calc (cᵀ * (StandardAlternatingMatrix₂ ℝ g * S)).trace = (S * (cᵀ * StandardAlternatingMatrix₂ ℝ g)).trace := by
            rw [← Matrix.mul_assoc, trace_mul_comm]
      _ = (cᵀ * (S * StandardAlternatingMatrix₂ ℝ g)).trace := by rw [← Matrix.mul_assoc, hcS, Matrix.mul_assoc]
      _ = -(cᵀ * (StandardAlternatingMatrix₂ ℝ g * S)).trace := by rw [hanti, mul_neg, trace_neg, neg_neg]
    linarith
  have hcc : ip c c = 0 := by
    calc ip c c = ip c (StandardAlternatingMatrix₂ ℝ g * S - Y) := by rw [← hcd]
    _ = (cᵀ * (StandardAlternatingMatrix₂ ℝ g * S)).trace - ip Y c := by
        rw [frobeniusInner_comm Y c]; simp only [ip, mul_sub, trace_sub]
    _ = 0 := by rw [htr, ho Y hY, sub_zero]
  have hc0 : c = 0 := eq_zero_of_frobeniusInner_self hcc
  rw [hc0] at hcd
  have hESL : StandardAlternatingMatrix₂ ℝ g * S ∈ L := by rw [sub_eq_zero.1 hcd.symm]; exact hY
  have e : StandardAlternatingMatrix₂ ℝ g * X - X * StandardAlternatingMatrix₂ ℝ g = StandardAlternatingMatrix₂ ℝ g * S + StandardAlternatingMatrix₂ ℝ g * S := by
    have h2 := symplecticLie_transpose_relation (h.1 X hX)
    rw [← mul_add, hS, symmetricPart_add_self, mul_add, matrix_eq_neg_of_add_eq_zero h2, sub_neg_eq_add]
  rw [e]; exact L.add_mem hESL hESL

theorem exists_central_part {L : Submodule ℝ (Mat ℝ n)} (hl : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (ht : ∀ X ∈ L, Xᵀ ∈ L) {Z : Mat ℝ n} (h : Nrm L Z) :
    ∃ Y ∈ L, ∀ X ∈ L, (Z - Y) * X = X * (Z - Y) := by
  obtain ⟨Y, hY, -, hc⟩ := exists_orthogonal_centralizing_part_of_normalizes hl ht h
  exact ⟨Y, hY, hc⟩

end MumfordTateTateForms
