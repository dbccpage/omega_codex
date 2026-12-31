import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GaloisActionOnPeriods.FixedIdempotents
set_option autoImplicit false
open scoped Matrix Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.PeriodGaloisAction
open ArtinSoluble.L Polynomial
variable {p : ℕ} [Fact p.Prime]

section gen
variable {T : Type} [CommRing T]

theorem det_idem {n : ℕ} (x₀ x₁ : T) (h0 : x₀ * x₀ = x₀) (hs : x₀ + x₁ = 1) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) T) :
    (x₀ • M + x₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) T)).det = x₀ * M.det + x₁ := by
  have h01 : x₀ * x₁ = 0 := by
    have : x₁ = 1 - x₀ := by rw [← hs]; ring
    rw [this]; linear_combination -h0
  have h11 : x₁ * x₁ = x₁ := by
    have : x₁ = 1 - x₀ := by rw [← hs]; ring
    rw [this]; linear_combination h0
  have hp0 : ∀ k : ℕ, x₀ ^ (k + 1) = x₀ := fun k => by
    induction k with
    | zero => ring
    | succ k ih => rw [pow_succ, ih, h0]
  have hp1 : ∀ k : ℕ, x₁ ^ (k + 1) = x₁ := fun k => by
    induction k with
    | zero => ring
    | succ k ih => rw [pow_succ, ih, h11]
  set A := x₀ • M + x₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) T)
  have e0 : x₀ • A = x₀ • M := by
    simp only [A, smul_add, smul_smul, h0, h01, zero_smul, add_zero]
  have e1 : x₁ • A = x₁ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) T) := by
    simp only [A, smul_add, smul_smul, h11, mul_comm x₁ x₀, h01, zero_smul, zero_add]
  have d0 := congrArg Matrix.det e0
  have d1 := congrArg Matrix.det e1
  simp only [Matrix.det_smul, Fintype.card_fin, hp0, hp1, Matrix.det_one, mul_one] at d0 d1
  linear_combination d0 + d1 - A.det * hs

theorem det_idempotentDiagonalPowerMatrix {N : ℕ} (x₀ x₁ y : T) (l₀ l₁ : Fin N → ℕ) :
    (IdempotentDiagonalPowerMatrix x₀ x₁ y l₀ l₁).det = ∏ i, (x₀ * y ^ l₀ i + x₁ * y ^ l₁ i) := by
  rw [Dl_eq_diagonal, Matrix.det_diagonal]

theorem det_mixedCompanionMatrix {n : ℕ} (x₀ x₁ y : T) (h0 : x₀ * x₀ = x₀) (hs : x₀ + x₁ = 1) (a : Fin (n + 1) → T)
    (l₀ l₁ : Fin (n + 1) → ℕ) :
    (MixedCompanionMatrix x₀ x₁ y a l₀ l₁).det = (x₀ * (FirstRowCompanionMatrix a).det + x₁) * ∏ i, (x₀ * y ^ l₀ i + x₁ * y ^ l₁ i) := by
  rw [MixedCompanionMatrix, Matrix.det_mul, det_idem x₀ x₁ h0 hs, det_idempotentDiagonalPowerMatrix]

theorem idem_unit (x₀ x₁ u v : T) (h0 : x₀ * x₀ = x₀) (hs : x₀ + x₁ = 1) (hu : IsUnit u) (hv : IsUnit v) :
    IsUnit (x₀ * u + x₁ * v) := by
  have h01 : x₀ * x₁ = 0 := by
    have : x₁ = 1 - x₀ := by rw [← hs]; ring
    rw [this]; linear_combination -h0
  have h11 : x₁ * x₁ = x₁ := by
    have : x₁ = 1 - x₀ := by rw [← hs]; ring
    rw [this]; linear_combination h0
  refine IsUnit.of_mul_eq_one (x₀ * ↑hu.unit⁻¹ + x₁ * ↑hv.unit⁻¹) ?_
  have a1 : u * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
  have a2 : v * ↑hv.unit⁻¹ = 1 := hv.mul_val_inv
  linear_combination (u * ↑hu.unit⁻¹) * h0 + (u * ↑hv.unit⁻¹ + v * ↑hu.unit⁻¹) * h01 + (v * ↑hv.unit⁻¹) * h11 +
    x₀ * a1 + x₁ * a2 + hs

theorem det_Cm {n : ℕ} (a : Fin (n + 1) → T) : (FirstRowCompanionMatrix a).det = (-1) ^ n * a (Fin.last n) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  have hz : ∀ j : Fin n, ((FirstRowCompanionMatrix a).submatrix Fin.succ (Fin.castSucc j).succAbove).det = 0 := fun j => by
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro k
    simp only [Matrix.submatrix_apply, FirstRowCompanionMatrix, Matrix.of_apply, Fin.val_succ]
    rw [if_neg (by omega), if_neg]
    intro e
    exact Fin.succAbove_ne (Fin.castSucc j) k (Fin.ext (by simp only [Fin.val_castSucc]; omega))
  have hl : (FirstRowCompanionMatrix a).submatrix Fin.succ (Fin.last n).succAbove = 1 := by
    ext i k
    simp only [Matrix.submatrix_apply, FirstRowCompanionMatrix, Matrix.of_apply, Fin.val_succ, Fin.succAbove_last, Fin.val_castSucc,
      Matrix.one_apply]
    rw [if_neg (by omega)]
    by_cases e : i = k
    · subst e; simp
    · rw [if_neg (fun h' => e (Fin.ext (by omega))), if_neg e]
  rw [Finset.sum_eq_zero (fun j _ => by rw [hz j, mul_zero]), zero_add, hl, Matrix.det_one, mul_one]
  simp [FirstRowCompanionMatrix]
end gen

theorem det_isUnit_or_eq_zero {n : ℕ} (h : Fin (n + 1) → ℤ) (w : ℕ) (hn : 1 ≤ n)
    (hh : ∀ i j : Fin (n + 1), j.val = i.val + 1 → h j + 2 ≤ h i) {E : PField p} (hE : IsTotallyRamifiedCoefficientField E)
    (a : Fin (n + 1) → PadicHodge.OE E) (hpar : IsDistinguishedParameter E (fun i => (a i : PadicAlgCl p))) {e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)}
    (he : AreEmbeddingIdempotents E e₀ e₁) (ι : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BdRPlusWithCoefficients p (PadicHodge.OE E)) (hι : ⇑ι = PadicHodge.iota p _) (k : ℕ)
    (u' : PadicAlgCl p) :
    IsUnit ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u')))).det ∨
      ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι (PadicHodge.jD p _ (PadicHodge.G.fD p u')))).det = 0 := by
  classical
  have e00 : e₀ * e₀ = e₀ := he.1
  have es : e₀ + e₁ = 1 := he.2.1
  have es' : e₁ + e₀ = 1 := by rw [add_comm]; exact es
  have e11 : e₁ * e₁ = e₁ := by
    have : e₁ = 1 - e₀ := by rw [← es]; ring
    rw [this]; linear_combination e00
  have haN : IsUnit (PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.aR p (PadicHodge.OE E) (a (Fin.last n)))) := by
    have hne : a (Fin.last n) ≠ 0 := by
      intro h0; have h2 := hpar.2.2; simp only [h0] at h2; simp at h2
    obtain ⟨k₁, b, e⟩ := PadicHodge.G.exists_OE_coe_eq_pow_mul (p := p) (E := E) (⟨(a (Fin.last n) : PadicAlgCl p), (a (Fin.last n)).2.1⟩ : E)⁻¹
    have e2 : b * a (Fin.last n) = (p : PadicHodge.OE E) ^ k₁ := Subtype.ext (by
      have hx' : (a (Fin.last n) : PadicAlgCl p) ≠ 0 := fun h0 => hne (Subtype.ext h0)
      simp only [MulMemClass.coe_mul, e, SubmonoidClass.coe_pow, IntermediateField.coe_inv]
      simp [hx'])
    have e3 := congrArg (fun z => PadicHodge.rB p (PadicHodge.OE E) (PadicHodge.aR p (PadicHodge.OE E) z)) e2
    simp only [map_mul, map_pow, map_natCast] at e3
    exact isUnit_of_mul_isUnit_right (e3 ▸ (PadicHodge.isUnit_p_bmaxPlus (A := PadicHodge.OE E) (p := p)).pow k₁)
  have hAB : IsUnit (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).det := by
    rw [CompanionDiagonalPeriodMatrix, det_mixedCompanionMatrix _ _ _ (by rw [← map_mul, e11]) (by rw [← map_add, es', map_one]), det_Cm]
    refine IsUnit.mul ?_ ?_
    · have := idem_unit (PadicHodge.rB p _ e₁) (PadicHodge.rB p _ e₀) ((-1) ^ n * PadicHodge.rB p _ (PadicHodge.aR p _ (a (Fin.last n)))) 1
        (by rw [← map_mul, e11]) (by rw [← map_add, es', map_one]) ((isUnit_neg_one.pow n).mul haN) isUnit_one
      simpa using this
    · exact Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one (fun i _ =>
        idem_unit _ _ _ _ (by rw [← map_mul, e11]) (by rw [← map_add, es', map_one])
          ((PadicHodge.isUnit_p_bmaxPlus (A := PadicHodge.OE E) (p := p)).pow _) ((PadicHodge.isUnit_p_bmaxPlus (A := PadicHodge.OE E) (p := p)).pow _))
  have hL2 : IsUnit ((List.map (fun j => (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map
      (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))) (List.range k)).prod).det := by
    rw [← Matrix.coe_detMonoidHom, map_list_prod, List.map_map]
    apply List.prod_isUnit
    intro m hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hm
    simp only [Function.comp, Matrix.coe_detMonoidHom]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hAB.map _
  set x := PadicHodge.jD p (PadicHodge.OE E) (PadicHodge.G.fD p u') with hx
  set ψ := Polynomial.eval₂RingHom ι x with hψ
  have hfac : ∀ j : ℕ, (IsUnit (ψ (((MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map (frobeniusIteratePolynomial E (j + 1))).det)) ∨
      ψ (((MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map (frobeniusIteratePolynomial E (j + 1))).det) = 0) := by
    intro j
    let Φ : (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X] →+* (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X] :=
      (Polynomial.expand (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) (p ^ (j + 1))).toRingHom.comp
        (Polynomial.mapRingHom ((PadicHodge.mφ p (PadicHodge.OE E)).B ^ (j + 1)))
    let θ := ψ.comp Φ
    have hM : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))[X], M.map (frobeniusIteratePolynomial E (j + 1)) = Φ.mapMatrix M :=
      fun M => rfl
    rw [hM, ← RingHom.map_det, ← RingHom.comp_apply, RingHom.map_det, RingHom.mapMatrix_apply, mixedCompanionMatrix_map,
      det_mixedCompanionMatrix _ _ _ (by rw [← map_mul, ← C_mul, ← map_mul, e00]) (by rw [← map_add, ← C_add, ← map_add, es, map_one, C_1, map_one]),
      det_Cm]
    have hq : θ (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X) = PadicHodge.jD p (PadicHodge.OE E) (PadicHodge.G.fD p ((p : PadicAlgCl p) - u' ^ (p ^ (j + 1)))) := by
      simp [θ, Φ, ψ, x, map_sub, map_pow, map_natCast]
    have hf0 : θ (C (PadicHodge.rB p _ e₀)) * θ (C (PadicHodge.rB p _ e₀)) = θ (C (PadicHodge.rB p _ e₀)) := by
      rw [← map_mul, ← C_mul, ← map_mul, e00]
    have hfs : θ (C (PadicHodge.rB p _ e₀)) + θ (C (PadicHodge.rB p _ e₁)) = 1 := by
      rw [← map_add, ← C_add, ← map_add, es, map_one, C_1, map_one]
    have hu : IsUnit ((-1) ^ n * θ (C (PadicHodge.rB p _ (PadicHodge.aR p _ (a (Fin.last n)))))) :=
      (isUnit_neg_one.pow n).mul ((haN.map C).map θ)
    by_cases hc : (p : PadicAlgCl p) - u' ^ (p ^ (j + 1)) = 0
    · right
      rw [hq, hc, map_zero, map_zero]
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (i := ⟨1, by omega⟩) (Finset.mem_univ _)
      have h1 : h ⟨1, by omega⟩ + 2 ≤ h 0 := hh 0 ⟨1, by omega⟩ rfl
      have l0 : shiftedWeightDifference h w ⟨1, by omega⟩ ≠ 0 := by
        simp only [shiftedWeightDifference]; omega
      have l1 : shiftedWeightGap h w ⟨1, by omega⟩ ≠ 0 := by
        simp only [shiftedWeightGap]; omega
      rw [zero_pow l0, zero_pow l1, mul_zero, mul_zero, add_zero]
    · left
      have hqu : IsUnit (θ (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)) := by
        rw [hq]; exact ((isUnit_iff_ne_zero.2 hc).map (PadicHodge.G.fD p)).map _
      refine IsUnit.mul ?_ ?_
      · have := idem_unit _ _ _ 1 hf0 hfs hu isUnit_one
        rw [mul_one] at this; exact this
      · exact Finset.prod_induction _ IsUnit (fun _ _ h1 h2 => h1.mul h2) isUnit_one (fun i _ =>
          idem_unit _ _ _ _ hf0 hfs (hqu.pow _) (hqu.pow _))
  have hG : ((XnT E e₀ e₁ h w a k).map (Polynomial.eval₂ ι x)).det = ψ (XnT E e₀ e₁ h w a k).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hψ, Polynomial.coe_eval₂RingHom]
  rw [hG, XnT, Matrix.det_mul, map_mul]
  have h2 : IsUnit (ψ ((((List.map (fun j => (CompanionDiagonalPeriodMatrix E e₀ e₁ h w a).map
      (⇑(((PadicHodge.mφ p (PadicHodge.OE E)).B ^ j : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E) →+* PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E))))) (List.range k)).prod)⁻¹).map C).det) := by
    rw [← RingHom.mapMatrix_apply (f := C), ← RingHom.map_det, Matrix.det_nonsing_inv]
    obtain ⟨u, hu⟩ := hL2
    rw [← hu, Ring.inverse_unit]
    exact ((u⁻¹).isUnit.map C).map ψ
  rw [← Matrix.coe_detMonoidHom, map_list_prod, map_list_prod, List.map_map, List.map_map]
  by_cases hall : ∀ j ∈ List.range k, IsUnit (ψ (((MixedCompanionMatrix (C (PadicHodge.rB p _ e₀)) (C (PadicHodge.rB p _ e₁)) (C (p : PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E)) - X)
      (fun i => C (PadicHodge.rB p _ (PadicHodge.aR p _ (a i)))) (shiftedWeightDifference h w) (shiftedWeightGap h w)).map (frobeniusIteratePolynomial E (j + 1))).det))
  · left
    refine IsUnit.mul (List.prod_isUnit fun m hm => ?_) h2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    exact hall j hj
  · right
    push_neg at hall
    obtain ⟨j, hj, hnu⟩ := hall
    rw [List.prod_eq_zero (List.mem_map.2 ⟨j, hj, (hfac j).resolve_left hnu⟩), zero_mul]

end ArtinAllFieldsProofs.PeriodGaloisAction
