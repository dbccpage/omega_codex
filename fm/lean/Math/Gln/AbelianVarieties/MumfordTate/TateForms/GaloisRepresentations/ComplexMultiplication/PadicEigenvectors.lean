import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.HodgeFormCriterion
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Eigenbasis
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

section
variable {p : ℕ} [Fact p.Prime]

theorem norm_eigenvalue_le_of_entries_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ_[p]) (x : Fin n → ℚ_[p])
    (hx : x ≠ 0) (μ : ℚ_[p]) (h : M *ᵥ x = μ • x) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ k l, ‖M k l‖ ≤ C) : ‖μ‖ ≤ C := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact absurd (Subsingleton.elim x 0) hx
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => ‖x k‖
  have hxk : x k ≠ 0 := by
    intro h0; apply hx; funext l
    have := hk l; rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have e : μ * x k = ∑ l, M k l * x l := by
    have := congrFun h k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hle : ‖∑ l, M k l * x l‖ ≤ C * ‖x k‖ := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC0 (norm_nonneg _))
    intro l _
    rw [norm_mul]
    exact mul_le_mul (hC k l) (hk l) (norm_nonneg _) hC0
  rw [← e, norm_mul] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.2 hxk)

theorem toZModPow_eq_iff_norm_sub_le₄ (ν : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow ν x = PadicInt.toZModPow ν y ↔
      ‖(x : ℚ_[p]) - y‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def, PadicInt.coe_sub]

theorem matrix_ext_toZModPow {n : ℕ} {R R' : Matrix (Fin n) (Fin n) ℤ_[p]}
    (h : ∀ ν, R.map (PadicInt.toZModPow ν) = R'.map (PadicInt.toZModPow ν)) : R = R' := by
  ext k l
  exact PadicInt.ext_of_toZModPow.1 fun ν => by
    have := congrFun (congrFun (h ν) k) l
    simpa only [Matrix.map_apply] using this

theorem matrix_map_coe_padicInt_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ_[p]) :
    (A * B).map ((↑) : ℤ_[p] → ℚ_[p]) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := PadicInt.Coe.ringHom)

theorem mulVec_col_of_mul_eq_mul_diagonal {K : Type*} [CommRing K] {n : ℕ} (M V : Matrix (Fin n) (Fin n) K)
    (d : Fin n → K) (h : M * V = V * diagonal d) (i : Fin n) :
    M *ᵥ (fun r => V r i) = d i • fun r => V r i := by
  funext r
  have := congrFun (congrFun h r) i
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this, mul_comm]

theorem col_ne_zero_of_det_ne_zero {K : Type*} [Field K] {n : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (hV : V.det ≠ 0) (i : Fin n) : (fun r => V r i) ≠ 0 := by
  intro h0
  exact hV (Matrix.det_eq_zero_of_column_eq_zero i fun r => congrFun h0 r)

theorem mul_eq_mul_diagonal_of_commute {K : Type*} [Field K] {n : ℕ} (A Rm V : Matrix (Fin n) (Fin n) K)
    (lam : Fin n → K) (hinj : Function.Injective lam) (hV : V.det ≠ 0)
    (hAV : A * V = V * diagonal lam) (hc : Rm * A = A * Rm) :
    Rm * V = V * diagonal (fun i => (V⁻¹ * Rm * V) i i) := by
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 hV
  have hVV : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hu
  obtain ⟨D, hD⟩ : ∃ D, D = V⁻¹ * Rm * V := ⟨_, rfl⟩
  rw [← hD]
  have hL : diagonal lam = V⁻¹ * A * V := by
    rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have e1 : diagonal lam * D = V⁻¹ * (A * Rm) * V := by
    rw [hL, hD]
    calc V⁻¹ * A * V * (V⁻¹ * Rm * V) = V⁻¹ * A * (V * V⁻¹) * Rm * V := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : D * diagonal lam = V⁻¹ * (Rm * A) * V := by
    rw [hL, hD]
    calc V⁻¹ * Rm * V * (V⁻¹ * A * V) = V⁻¹ * Rm * (V * V⁻¹) * A * V := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDc : diagonal lam * D = D * diagonal lam := by rw [e1, e2, hc]
  have hoff : ∀ r s, r ≠ s → D r s = 0 := by
    intro r s hrs
    have := congrFun (congrFun hDc r) s
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    have h2 : (lam r - lam s) * D r s = 0 := by rw [sub_mul, this]; ring
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hinj.ne hrs))
  have hDd : D = diagonal fun i => D i i := by
    ext r s
    by_cases h : r = s
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h, hoff r s h]
  rw [← hDd, hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul]

theorem diagonal_eq_of_mul_diagonal_eq {K : Type*} [Field K] {n : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (hV : V.det ≠ 0) {d d' : Fin n → K} (h : V * diagonal d = V * diagonal d') : d = d' := by
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 hV
  have := congrArg (V⁻¹ * ·) h
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at this
  exact Matrix.diagonal_injective this

theorem symplecticForm_map_ringHom₂ {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (g : ℕ) :
    (StandardAlternatingMatrix₂ S g).map f = StandardAlternatingMatrix₂ T g := by
  unfold StandardAlternatingMatrix₂
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
  rw [Matrix.map_neg _ (map_neg f), Matrix.map_one _ (map_zero f) (map_one f)]
  simp

theorem symplecticForm_sq_eq_neg_one (S : Type) [CommRing S] (g : ℕ) : StandardAlternatingMatrix₂ S g * StandardAlternatingMatrix₂ S g = -1 := by
  unfold StandardAlternatingMatrix₂
  rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul]
  rw [neg_zero, ← neg_zero, ← Matrix.fromBlocks_neg, Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.one_apply]

theorem ev_bilinear_eq_transpose_mul {S : Type} [CommRing S] {n : ℕ} (B v : Matrix (Fin n) (Fin n) S)
    (I : Fin 2 → Fin n) :
    ev (fun i : Fin 2 → Fin n => B (i 0) (i 1)) v I = (vᵀ * B * v) (I 0) (I 1) := by
  simp only [ev, Fin.prod_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [piFinTwoEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Fin.cons_zero, Fin.cons_one]
  ring

theorem eq_one_of_fixes_eigenvectors_zmod_pow {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ_[p]) (α : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℚ_[p]) (hx : x ≠ 0) (ρ : ℤ_[p]) (L : ℚ_[p])
    (hR : R.map (↑) *ᵥ x = (ρ : ℚ_[p]) • x) (hA : α.map (Int.cast : ℤ → ℚ_[p]) *ᵥ x = L • x)
    (hloc : ∀ ν : ℕ, 1 ≤ ν → ∀ m : ℕ, ‖(m : ℚ_[p]) - L‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ∀ w : Fin n → ZMod (p ^ ν), α.map (↑) *ᵥ w = m • w →
        R.map (PadicInt.toZModPow ν) *ᵥ w = w) : ρ = 1 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact absurd (Subsingleton.elim x 0) hx
  obtain ⟨k, hk⟩ := Finite.exists_max fun k => ‖x k‖
  have hxk : x k ≠ 0 := by
    intro h0; apply hx; funext l
    have := hk l; rw [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℚ_[p], y = (x k)⁻¹ • x := ⟨_, rfl⟩
  have hy1 : ∀ l, ‖y l‖ ≤ 1 := by
    intro l
    rw [hy, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 hxk), mul_one]
    exact hk l
  have hyk : y k = 1 := by rw [hy, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxk]
  have hRy : R.map (↑) *ᵥ y = (ρ : ℚ_[p]) • y := by
    rw [hy, Matrix.mulVec_smul, hR, smul_comm]
  have hAy : α.map (Int.cast : ℤ → ℚ_[p]) *ᵥ y = L • y := by
    rw [hy, Matrix.mulVec_smul, hA, smul_comm]
  have hL : ‖L‖ ≤ 1 := by
    have e := congrFun hAy k
    rw [Pi.smul_apply, hyk, smul_eq_mul, mul_one] at e
    rw [← e]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro l _
    rw [norm_mul]
    exact mul_le_one₀ (Padic.norm_int_le_one _) (norm_nonneg _) (hy1 l)
  let yz : Fin n → ℤ_[p] := fun l => ⟨y l, hy1 l⟩
  let Lz : ℤ_[p] := ⟨L, hL⟩
  have hcy : (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) ∘ yz = y := rfl
  have hAz : α.map (Int.cast : ℤ → ℤ_[p]) *ᵥ yz = Lz • yz := by
    funext l
    apply PadicInt.ext
    have e := RingHom.map_mulVec (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
      (α.map (Int.cast : ℤ → ℤ_[p])) yz l
    have hm : (α.map (Int.cast : ℤ → ℤ_[p])).map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
        = α.map (Int.cast) := by ext a b; simp
    rw [hm, hcy, hAy] at e
    exact e
  have hRz : R *ᵥ yz = ρ • yz := by
    funext l
    apply PadicInt.ext
    have e := RingHom.map_mulVec (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) R yz l
    rw [hcy] at e
    have e2 : R.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) *ᵥ y = (ρ : ℚ_[p]) • y := hRy
    rw [e2] at e
    exact e
  have hyzk : yz k = 1 := PadicInt.ext (by simp [yz, hyk])
  apply PadicInt.ext_of_toZModPow.1
  intro ν
  rcases Nat.eq_zero_or_pos ν with h0 | hν
  · subst h0
    rw [toZModPow_eq_iff_norm_sub_le₄]
    have : ‖((ρ - 1 : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    simpa using this
  · haveI : NeZero (p ^ ν) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (PadicInt.toZModPow ν Lz).val := ⟨_, rfl⟩
    have hmz : ((m : ℕ) : ZMod (p ^ ν)) = PadicInt.toZModPow ν Lz := by
      rw [hm, ZMod.natCast_zmod_val]
    have hmL : ‖(m : ℚ_[p]) - L‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
      have := (toZModPow_eq_iff_norm_sub_le₄ ν (m : ℤ_[p]) Lz).1 (by rw [map_natCast, hmz])
      exact this
    have hαw : α.map (↑) *ᵥ ((PadicInt.toZModPow ν : ℤ_[p] →+* ZMod (p ^ ν)) ∘ yz)
        = m • ((PadicInt.toZModPow ν : ℤ_[p] →+* ZMod (p ^ ν)) ∘ yz) := by
      funext l
      have e := RingHom.map_mulVec (PadicInt.toZModPow ν) (α.map (Int.cast : ℤ → ℤ_[p])) yz l
      have hm' : (α.map (Int.cast : ℤ → ℤ_[p])).map (PadicInt.toZModPow ν) = α.map (Int.cast) := by
        ext a b; simp
      rw [hm', hAz] at e
      rw [← e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, nsmul_eq_mul, hmz]
      rfl
    have hfix := hloc ν hν m hmL _ hαw
    have e := RingHom.map_mulVec (PadicInt.toZModPow ν) R yz k
    rw [hRz, hfix] at e
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Function.comp_apply, hyzk, map_one,
      mul_one] at e
    rw [e, map_one]

end

end MumfordTateTateForms
