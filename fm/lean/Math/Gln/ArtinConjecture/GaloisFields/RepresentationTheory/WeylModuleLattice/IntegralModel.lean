import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.Intertwiner
set_option autoImplicit false
open scoped Matrix
open WeilDeligneTheory (Mat)
open UnitaryBaseChange.UClH UnitaryTraceComparison.Wt MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.B3weyl
variable {n d : ℕ}

theorem mat_ext {m k : ℕ} {M M' : Matrix (Fin m) (Fin k) ℂ} (H : ∀ w, M *ᵥ w = M' *ᵥ w) : M = M' := by
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem mulVec_mem_span {ι : Type} [Fintype ι] {m : ℕ} (M : Matrix ι (Fin m) ℂ) (v : Fin m → ℂ) :
    M *ᵥ v ∈ Submodule.span ℂ (Set.range fun j β => M β j) := by
  have : M *ᵥ v = ∑ j, v j • fun β => M β j := by
    ext β; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem construct {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ (N D : ℕ) (X : GL (Fin d) ℂ) (Cz : Matrix (Fin d) (BoundedExponents₂ n D) ℤ) (Bz : Matrix (BoundedExponents₂ n D) (Fin d) ℤ),
      (∀ g : GL (Fin n) ℂ, X.val * ξ g * X⁻¹.val =
        (g.val.det ^ N)⁻¹ • (Cz.map (Int.castRingHom ℂ) * Tm D g.val * Bz.map (Int.castRingHom ℂ))) ∧
      (∀ β j, Bz β j ≠ 0 → ∃ y : Fin d → ℂ, y ≠ 0 ∧ IsWeightVector ξ (fun r => (kap β r : ℤ) - N) y) := by
  obtain ⟨A, Ai, N, Q, hAAi, hAiA, hQ⟩ := exists_rational_polynomial_model h
  have hd : 0 < d := h.2.1.1
  let r0 : Fin d := ⟨0, hd⟩
  obtain ⟨D, hD⟩ := supp_bound (Q r0)
  let Φc : Matrix (BoundedExponents₂ n D) (Fin d) ℂ := fun β j => ((coeff (toF β) (Q r0 j) : ℚ) : ℂ)
  have hcoef : ∀ w, (fun β : BoundedExponents₂ n D => coeff (toF β) (RowPolynomial (Q r0) w)) = Φc *ᵥ w := fun w => by
    ext β; rw [coeff_Fw_eq_sum]; simp only [Matrix.mulVec, dotProduct, Φc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : Matrix (BoundedExponents₂ n D) (Fin d) ℂ, Φ = Φc * A := ⟨_, rfl⟩
  have hint : ∀ g : GL (Fin n) ℂ, ∀ w, g.val.det ^ N • (Φ *ᵥ (ξ g *ᵥ w)) = Tm D g.val *ᵥ (Φ *ᵥ w) :=
    fun g w => by
      have := det_pow_smul_coeff_eq_mulVec hAiA hQ r0 hD g (A *ᵥ w)
      rw [hcoef, hcoef] at this
      have e : (A * ξ g * Ai) *ᵥ (A *ᵥ w) = A *ᵥ (ξ g *ᵥ w) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAiA, Matrix.mul_one]
      rw [e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
      simpa only [hΦd, Matrix.mulVec_mulVec] using this
  have hinj : ∀ w, Φ *ᵥ w = 0 → w = 0 := by
    let V : Submodule ℂ (Fin d → ℂ) := LinearMap.ker Φ.mulVecLin
    have hV : ∀ g, ∀ v ∈ V, ξ g *ᵥ v ∈ V := fun g v hv => by
      have hv' : Φ *ᵥ v = 0 := hv
      have := hint g v
      rw [hv', Matrix.mulVec_zero, smul_eq_zero] at this
      exact this.resolve_left (pow_ne_zero _ (DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne g))
    rcases h.2.1.2 V hV with hb | ht
    · intro w hw
      have : w ∈ V := hw
      rw [hb] at this; exact this
    · exfalso
      have hw : Ai *ᵥ Pi.single r0 1 ∈ V := by rw [ht]; trivial
      have h0 : Φ *ᵥ (Ai *ᵥ Pi.single r0 1) = 0 := hw
      rw [hΦd, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAAi, Matrix.mul_one, ← hcoef] at h0
      have hF : RowPolynomial (Q r0) (Pi.single r0 1) = 0 := by
        rw [expand (D := D) (RowPolynomial (Q r0) (Pi.single r0 1)) (exponent_le_of_mem_support_Fw (Q r0) hD _)]
        refine Finset.sum_eq_zero fun β _ => ?_
        rw [congrFun h0 β, Pi.zero_apply, map_zero, zero_mul]
      have := eval_Fw_eq_mulVec_mul_det_pow hQ r0 (Pi.single r0 1) 1
      rw [hF, map_zero] at this
      simp [hAAi] at this
  obtain ⟨r, b, Cm, hCB, hbu, hub⟩ := lattice (fun j (β : BoundedExponents₂ n D) => coeff (toF β) (Q r0 j))
  let Bc : Matrix (BoundedExponents₂ n D) (Fin r) ℂ := fun β k => (b k β : ℂ)
  let Cc : Matrix (Fin r) (BoundedExponents₂ n D) ℂ := fun k β => (Cm k β : ℂ)
  have hCBc : Cc * Bc = 1 := by
    ext k l
    show ∑ i, (Cm k i : ℂ) * (b l i : ℂ) = (1 : Matrix (Fin r) (Fin r) ℂ) k l
    rw [Matrix.one_apply]
    have := hCB k l
    split_ifs at this ⊢ <;> exact_mod_cast this
  let colU : Fin d → BoundedExponents₂ n D → ℂ := fun j β => Φc β j
  let colB : Fin r → BoundedExponents₂ n D → ℂ := fun k β => Bc β k
  have R1 : Submodule.span ℂ (Set.range colB) ≤ Submodule.span ℂ (Set.range colU) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have := cast_span _ _ (hbu k)
    rw [← Set.range_comp] at this
    have e : colB k = fun i => (((intCastVectorLinearMap (BoundedExponents₂ n D) (b k)) i : ℚ) : ℂ) := by ext β; simp [colB, Bc, intCastVectorLinearMap]
    rw [e]; exact this
  have R2 : Submodule.span ℂ (Set.range colU) ≤ Submodule.span ℂ (Set.range colB) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := cast_span _ _ (hub j)
    rw [← Set.range_comp] at this
    have e : ((fun y : BoundedExponents₂ n D → ℚ => fun i => (y i : ℂ)) ∘ fun k => intCastVectorLinearMap (BoundedExponents₂ n D) (b k)) = colB := by
      ext k β; simp [colB, Bc, intCastVectorLinearMap]
    rw [e] at this; exact this
  have hP : ∀ x ∈ Submodule.span ℂ (Set.range colB), Bc *ᵥ (Cc *ᵥ x) = x := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have : colB k = Bc *ᵥ Pi.single k 1 := by ext β; simp [colB, Matrix.mulVec_single_one]
      rw [this, Matrix.mulVec_mulVec (M := Cc) (N := Bc), hCBc, Matrix.one_mulVec]
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
    | smul c x _ hx => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx]
  have hΦU : ∀ w, Φ *ᵥ w ∈ Submodule.span ℂ (Set.range colU) := fun w => by
    rw [hΦd, ← Matrix.mulVec_mulVec]; exact mulVec_mem_span Φc _
  have hΦ : ∀ w, Bc *ᵥ (Cc *ᵥ (Φ *ᵥ w)) = Φ *ᵥ w := fun w => hP _ (R2 (hΦU w))
  have hUΦ : Submodule.span ℂ (Set.range colU) ≤ LinearMap.range Φ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Ai *ᵥ Pi.single j 1, ?_⟩
    show Φ *ᵥ (Ai *ᵥ Pi.single j 1) = colU j
    rw [hΦd, Matrix.mulVec_mulVec, Matrix.mul_assoc, hAAi, Matrix.mul_one, Matrix.mulVec_single_one]
    rfl
  obtain ⟨Y, hYd⟩ : ∃ Y : Matrix (Fin r) (Fin d) ℂ, Y = Cc * Φ := ⟨_, rfl⟩
  have hYinj : Function.Injective Y.mulVecLin := fun w w' e => by
    have e' : Y *ᵥ (w - w') = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 e
    have : Φ *ᵥ (w - w') = 0 := by
      rw [← hΦ (w - w'), Matrix.mulVec_mulVec (M := Cc) (N := Φ), ← hYd, e', Matrix.mulVec_zero]
    exact sub_eq_zero.1 (hinj _ this)
  have hYsurj : Function.Surjective Y.mulVecLin := fun c => by
    have h1 : Bc *ᵥ c ∈ LinearMap.range Φ.mulVecLin :=
      hUΦ (R1 (by simpa [colB] using mulVec_mem_span Bc c))
    obtain ⟨w, hw⟩ := h1
    refine ⟨w, ?_⟩
    show Y *ᵥ w = c
    rw [hYd, ← Matrix.mulVec_mulVec, show Φ *ᵥ w = Bc *ᵥ c from hw, Matrix.mulVec_mulVec, hCBc, Matrix.one_mulVec]
  have hrd : r = d := by
    have := LinearEquiv.finrank_eq (LinearEquiv.ofBijective Y.mulVecLin ⟨hYinj, hYsurj⟩)
    simpa using this.symm
  subst hrd
  have hYu : IsUnit Y := Matrix.mulVec_injective_iff_isUnit.1 hYinj
  refine ⟨N, D, hYu.unit, fun k β => Cm k β, fun β k => b k β, fun g => ?_, fun β j hβ => ?_⟩
  · have hX : (hYu.unit : Matrix (Fin r) (Fin r) ℂ) = Y := rfl
    have key : Y * ξ g = (g.val.det ^ N)⁻¹ • (Cc * Tm D g.val * Bc) * Y := mat_ext fun w => by
      have h1 := hint g w
      have hdet : g.val.det ^ N ≠ 0 := pow_ne_zero _ (DefiniteUnitaryGroup.HighestWeightExistence₂.det_ne g)
      have h2 : Φ *ᵥ (ξ g *ᵥ w) = (g.val.det ^ N)⁻¹ • (Tm D g.val *ᵥ (Φ *ᵥ w)) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      calc (Y * ξ g) *ᵥ w = Cc *ᵥ (Φ *ᵥ (ξ g *ᵥ w)) := by
            rw [hYd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = Cc *ᵥ ((g.val.det ^ N)⁻¹ • (Tm D g.val *ᵥ (Bc *ᵥ (Cc *ᵥ (Φ *ᵥ w))))) := by rw [h2, hΦ w]
        _ = ((g.val.det ^ N)⁻¹ • (Cc * Tm D g.val * Bc) * Y) *ᵥ w := by
            rw [hYd]
            simp only [Matrix.mulVec_smul, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [hX, key, Matrix.mul_assoc, show Y * (hYu.unit⁻¹ : (Matrix (Fin r) (Fin r) ℂ)ˣ).val = 1 from
      hYu.unit.mul_inv, Matrix.mul_one]
    rfl
  ·
    have hβ' : (b j β : ℂ) ≠ 0 := by exact_mod_cast hβ
    have hcol : colB j ∈ LinearMap.range Φ.mulVecLin := hUΦ (R1 (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨w, hw⟩ := hcol
    obtain ⟨s, -, hs⟩ := (show Alg ξ from h.1).exists_weight_decomposition
    obtain ⟨u, hu, hu'⟩ := hs w
    have hwβ : (Φ *ᵥ w) β ≠ 0 := by
      have : (Φ *ᵥ w) β = colB j β := congrFun hw β
      rw [this]; exact hβ'
    rw [hu, Matrix.mulVec_sum, Finset.sum_apply] at hwβ
    obtain ⟨ν, hνs, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwβ
    refine ⟨u ν, fun e => hν (by rw [e, Matrix.mulVec_zero]; rfl), ?_⟩
    have hch : ch (ν + fun _ => (N : ℤ)) = ch (fun r => (kap β r : ℤ)) := MonoidHom.ext fun t => by
      have h1 := congrFun (hint (dg t) (u ν)) β
      rw [hu' ν hνs t, Matrix.mulVec_smul, diagonalGL_val₃, monomialMatrix_diagonal, Matrix.mulVec_diagonal] at h1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.det_diagonal] at h1
      have h2 : (∏ i, (t i : ℂ)) ^ N * ch ν t = ∏ j, (t j : ℂ) ^ kap β j :=
        mul_right_cancel₀ hν (by rw [← h1]; ring)
      have h3 : ch (fun _ => (N : ℤ)) t = (∏ i, (t i : ℂ)) ^ N := by
        rw [torusCharacter_apply]; simp [zpow_natCast, Finset.prod_pow]
      have h4 : ch (fun r => (kap β r : ℤ)) t = ∏ j, (t j : ℂ) ^ kap β j := by
        rw [torusCharacter_apply]; simp [zpow_natCast]
      rw [torusCharacter_add, h3, h4, ← h2, mul_comm]
    have := torusCharacter_injective₂ hch
    have hν' : ν = fun r => (kap β r : ℤ) - N := by
      funext r; have := congrFun this r; simp only [Pi.add_apply] at this; omega
    rw [← hν']; exact hu' ν hνs

end ArtinGaloisProofs.B3weyl
