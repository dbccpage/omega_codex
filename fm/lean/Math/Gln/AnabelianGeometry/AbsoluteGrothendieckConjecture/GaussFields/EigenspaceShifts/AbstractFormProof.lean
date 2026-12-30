import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.EigenspaceShifts.AlgebraicLemmas

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.R1

open Matrix AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.ScalarCommutators

theorem abstractEigenspaceShift_thm : abstractEigenspaceShift := by
  intro p _ CC _ _ _ _ _ S ε h k m d0 ψ β xt P N _ _ na act ev C V U L _ _ _ _ π hε hβi hβF
    hxt hact hactna hactev hC hCV hVq hVV hU hUev hm hLF hπs hπc hker hfix
  have hq : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have hPadd : ∀ σ τ : isometricAutFixing S.FF, (fun i => P i (σ * τ)) = (fun i => P i σ) + (fun i => P i τ) := by
    intro σ τ
    apply hβi
    rw [map_add, ← hxt, ← hxt, ← hxt]
    have h1 : σ.1 (τ.1 xt - xt) = τ.1 xt - xt := isometricAutFixing_fix σ (by rw [hxt]; exact hβF _)
    have h2 : (σ * τ).1 xt = σ.1 (τ.1 xt) := rfl
    rw [map_sub] at h1
    linear_combination h2 + h1
  let b : isometricAutFixing S.FF → Fin h → ZMod (p ^ k) := fun σ i => PadicInt.toZModPow k (P i σ)
  have hbadd : ∀ σ τ, b (σ * τ) = b σ + b τ := by
    intro σ τ
    funext i
    simp only [b, Pi.add_apply]
    rw [show P i (σ * τ) = P i σ + P i τ from congrFun (hPadd σ τ) i, map_add]
  have hb1 : b 1 = 0 := by
    have := hbadd 1 1
    rw [mul_one] at this
    have h2 := congrArg (fun x => x - b 1) this
    simp only [add_sub_cancel_right, sub_self] at h2
    exact h2.symm
  have hbker : ∀ σ, π σ = 1 → b σ = 0 := fun σ hσ => funext fun i => hker σ hσ i
  let fC : S.FF →+* CC := S.FF.subtype
  let ι : L →+* CC := algebraMap L CC
  let fL : S.FF →+* L := algebraMap S.FF L
  let Vc : Fin h → Matrix (Fin d0) (Fin d0) CC := fun i => (V i).map fC
  let VL : Fin h → Matrix (Fin d0) (Fin d0) L := fun i => (V i).map fL
  have hιfL : ∀ A : Matrix (Fin d0) (Fin d0) S.FF, (A.map fL).map ι = A.map fC := by
    intro A
    rw [Matrix.map_map]
    congr 1
    funext a
    exact hLF a
  let Y := evalEigenspace na ev
  have hYU : ∀ a : Fin h → ℤ_[p], Y (xt + β ((p ^ k : ℕ) • a)) ≤ Y xt := by
    intro a
    have := evalEigenspace_le_U na ev (U (-a)).toLinearMap (β ((p ^ k : ℕ) • -a)) (hU (-a)) (hUev (-a))
      (xt + β ((p ^ k : ℕ) • a))
    rwa [add_assoc, ← map_add, smul_neg, add_neg_cancel, map_zero, add_zero] at this
  have hTY : ∀ (σ : isometricAutFixing S.FF) (y : Fin d0 → CC), y ∈ Y xt →
      orderedMonomial Vc (b σ) *ᵥ (fun j => σ.1 (y j)) ∈ Y xt := by
    intro σ y hy
    have h1 := evalEigenspace_act na ev (σ.1 : CC →+* CC) (act σ) (hact σ) (fun v => hactna σ v)
      (hactev σ) xt hy
    have hQ : ∀ i, shiftsEvalEigenspaces na ev (Vc i ^ (b σ i).val)
        (β (Pi.single i (((b σ i).val : ℕ) : ℤ_[p]))) := by
      intro i
      have h0 := shiftsEvalEigenspaces_pow na ev (shiftsEvalEigenspaces_of na ev (C i).toLinearMap (Vc i)
        (β (Pi.single i 1)) (hC i) (hCV i)) (b σ i).val
      rwa [← map_nsmul, ← Pi.single_smul, nsmul_eq_mul, mul_one] at h0
    have h2 := shiftsEvalEigenspaces_prod na ev h (fun i => Vc i ^ (b σ i).val) _ hQ _ _ h1
    obtain ⟨a, ha⟩ : ∃ a : Fin h → ℤ_[p], (fun i => P i σ) -
        (fun i => (((b σ i).val : ℕ) : ℤ_[p])) = (p ^ k : ℕ) • a := by
      choose c hc using fun i => exists_sub_toZModPow_val_eq_pow_mul k (P i σ)
      refine ⟨c, funext fun i => ?_⟩
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      exact hc i
    have hlam : σ.1 xt - ∑ i, β (Pi.single i (((b σ i).val : ℕ) : ℤ_[p])) =
        xt + β ((p ^ k : ℕ) • a) := by
      rw [← map_sum, Finset.univ_sum_single, ← ha, map_sub, ← hxt]
      ring
    rw [show ((σ.1 : CC →+* CC) xt) = σ.1 xt from rfl, hlam] at h2
    exact hYU a h2
  let H := π.ker
  let ρ : H →* (CC ≃+* CC) := (isometricAutFixing S.FF).subtype.comp H.subtype
  have hDesc := Desc_thm d0 L CC H ρ
    (fun g x => by
      change g.1.1 (ι x) = ι x
      rw [hπc, MonoidHom.mem_ker.mp g.2, AlgEquiv.one_apply])
    (fun z hz => hfix z fun σ hσ => hz ⟨σ, hσ⟩)
    (Y xt)
    (fun g v hv => by
      have := hTY g.1 v hv
      rwa [hbker g.1 (MonoidHom.mem_ker.mp g.2), orderedMonomial_zero, Matrix.one_mulVec] at this)
  let M := rationalSubspace (L := L) d0 (Y xt)
  have hfin : Module.finrank L M = m := by rw [hDesc.2]; exact hm
  have hVmap : ∀ a : Fin h → ZMod (p ^ k), (orderedMonomial VL a).map ι = orderedMonomial Vc a := by
    intro a
    rw [orderedMonomial_matrix_map]
    congr 1
    funext i
    exact hιfL (V i)
  have hVLF : ∀ a : Fin h → ZMod (p ^ k), orderedMonomial VL a = (orderedMonomial V a).map fL := by
    intro a
    rw [orderedMonomial_matrix_map]
  let Tf : isometricAutFixing S.FF → (Fin d0 → L) → (Fin d0 → L) :=
    fun σ u => orderedMonomial VL (b σ) *ᵥ (fun j => π σ (u j))
  have hTfι : ∀ σ u, (fun j => ι (Tf σ u j)) =
      orderedMonomial Vc (b σ) *ᵥ (fun j => σ.1 (ι (u j))) := by
    intro σ u
    have hv : (ι ∘ fun j => π σ (u j)) = fun j => σ.1 (ι (u j)) :=
      funext fun j' => (hπc σ (u j')).symm
    funext j
    show ι ((orderedMonomial VL (b σ) *ᵥ (fun j => π σ (u j))) j) = _
    rw [RingHom.map_mulVec, hVmap, hv]
  have hTfM : ∀ σ u, u ∈ M → Tf σ u ∈ M := by
    intro σ u hu
    change (fun j => ι (u j)) ∈ Y xt at hu
    change (fun j => ι (Tf σ u j)) ∈ Y xt
    rw [hTfι]
    exact hTY σ _ hu
  have hTfadd : ∀ σ u v, Tf σ (u + v) = Tf σ u + Tf σ v := by
    intro σ u v
    show orderedMonomial VL (b σ) *ᵥ _ = orderedMonomial VL (b σ) *ᵥ _ + orderedMonomial VL (b σ) *ᵥ _
    rw [← Matrix.mulVec_add]
    congr 1
    funext j
    simp [map_add]
  have hTfsmul : ∀ σ (a : L) u, Tf σ (a • u) = π σ a • Tf σ u := by
    intro σ a u
    show orderedMonomial VL (b σ) *ᵥ _ = π σ a • (orderedMonomial VL (b σ) *ᵥ _)
    rw [← Matrix.mulVec_smul]
    congr 1
    funext j
    simp [map_mul]
  let T : isometricAutFixing S.FF → M →+ M := fun σ =>
    AddMonoidHom.mk' (fun u => ⟨Tf σ u, hTfM σ u u.2⟩)
      (fun u v => Subtype.ext (hTfadd σ u v))
  let w0 : S.FF := ⟨ε k, constants_mem_FF S _ (eps_mem_C' S hε k)⟩
  let wL : L := fL w0
  have hιw : ι wL = ε k := hLF w0
  let c : isometricAutFixing S.FF → isometricAutFixing S.FF → L := fun σ τ => wL ^ (cupCochainModPow S k ψ P σ τ).val
  have hεne : ε k ≠ 0 := by
    intro h0
    have := isCompatibleRootsOfUnity_pow_eq_one hε k
    rw [h0, zero_pow hq.ne'] at this
    exact zero_ne_one this
  have hwne : wL ≠ 0 := by
    intro h0
    apply hεne
    rw [← hιw, h0, map_zero]
  have hcne : ∀ σ τ, c σ τ ≠ 0 := fun σ τ => pow_ne_zero _ hwne
  have hπfix : ∀ σ (a : S.FF), π σ (fL a) = fL a := fun σ a => (π σ).commutes a
  have hcfix : ∀ σ τ ρ', π σ (c τ ρ')⁻¹ = (c τ ρ')⁻¹ := by
    intro σ τ ρ'
    show π σ (fL w0 ^ _)⁻¹ = (fL w0 ^ _)⁻¹
    rw [← map_pow, ← map_inv₀, hπfix]
  have hπV : ∀ σ (a : Fin h → ZMod (p ^ k)) (v : Fin d0 → L),
      (fun j => π σ ((orderedMonomial VL a *ᵥ v) j)) = orderedMonomial VL a *ᵥ (fun j => π σ (v j)) := by
    intro σ a v
    funext j
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hVLF, Matrix.map_apply, hπfix]
  have hwLq : wL ^ (p ^ k) = 1 := by
    apply ι.injective
    rw [map_pow, hιw, isCompatibleRootsOfUnity_pow_eq_one hε k, map_one]
  have hwq : Matrix.scalar (Fin d0) wL ^ (p ^ k) = 1 := by
    rw [← map_pow, hwLq, map_one]
  have hwc : ∀ x : Matrix (Fin d0) (Fin d0) L, Matrix.scalar (Fin d0) wL * x = x * Matrix.scalar (Fin d0) wL :=
    fun x => (Matrix.scalar_commute wL (fun r' => Commute.all _ _) x).eq
  have hVLq : ∀ i, VL i ^ (p ^ k) = 1 := by
    intro i
    show (V i).map fL ^ _ = 1
    rw [← RingHom.mapMatrix_apply, ← map_pow, hVq, map_one]
  have hrelL : ∀ i l, l < i → VL i * VL l =
      Matrix.scalar (Fin d0) wL ^ (PadicInt.toZModPow k (ψ i l)).val * (VL l * VL i) := by
    intro i l hli
    rw [← map_pow, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
    ext a' b'
    apply ι.injective
    have := congrFun (congrFun (hVV i l hli) a') b'
    show ι (((V i).map fL * (V l).map fL) a' b') =
      ι ((wL ^ (PadicInt.toZModPow k (ψ i l)).val • ((V l).map fL * (V i).map fL)) a' b')
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
      smul_eq_mul, map_mul, map_pow, hιw, hLF, hLF]
    simpa [Matrix.smul_apply] using this
  have hrelf : ∀ σ τ u, Tf σ (Tf τ u) = c σ τ • Tf (σ * τ) u := by
    intro σ τ u
    show orderedMonomial VL (b σ) *ᵥ (fun j => π σ ((orderedMonomial VL (b τ) *ᵥ (fun j => π τ (u j))) j)) =
      c σ τ • (orderedMonomial VL (b (σ * τ)) *ᵥ (fun j => π (σ * τ) (u j)))
    rw [hπV, Matrix.mulVec_mulVec, orderedMonomialMulFormula_holds h (p ^ k) _ VL (Matrix.scalar (Fin d0) wL)
      (fun i l => PadicInt.toZModPow k (ψ i l)) hq hwq hwc hVLq hrelL, ← hbadd]
    rw [← map_pow, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_mulVec]
    have hπm : (fun j => π σ (π τ (u j))) = fun j => π (σ * τ) (u j) :=
      funext fun j => by rw [map_mul, AlgEquiv.mul_apply]
    rw [hπm]
    rfl
  have hTπ : ∀ σ τ, π σ = π τ → ∀ x : M, T σ x = T τ x := by
    intro σ τ hst x
    apply Subtype.ext
    have hb : b σ = b τ := by
      have h1 : π (σ⁻¹ * τ) = 1 := by rw [map_mul, map_inv, hst, inv_mul_cancel]
      have := hbadd σ (σ⁻¹ * τ)
      rw [mul_inv_cancel_left, hbker _ h1, add_zero] at this
      exact this.symm
    show orderedMonomial VL (b σ) *ᵥ _ = orderedMonomial VL (b τ) *ᵥ _
    rw [hb, hst]
  have hT1 : ∀ x : M, T 1 x = x := by
    intro x
    apply Subtype.ext
    show orderedMonomial VL (b 1) *ᵥ (fun j => π 1 ((x : Fin d0 → L) j)) = x
    rw [hb1, orderedMonomial_zero, Matrix.one_mulVec, map_one]
    rfl
  have hsemiM : ∀ σ (a : L) (x : M), T σ (a • x) = π σ a • T σ x :=
    fun σ a x => Subtype.ext (hTfsmul σ a x)
  have hrelM : ∀ σ τ (x : M), T σ (T τ x) = c σ τ • T (σ * τ) x :=
    fun σ τ x => Subtype.ext (hrelf σ τ x)
  have hbij : ∀ σ, Function.Bijective (T σ) :=
    bijective_of_twisted_cocycle T c (fun σ => π σ) hsemiM hrelM hT1 hcne hcfix
  have hcω : ∀ σ τ, ι (c σ τ) = ε k ^ (cupCochainModPow S k ψ P σ τ).val := by
    intro σ τ
    show ι (wL ^ _) = _
    rw [map_pow, hιw]
  exact cupCoboundaryOfFiniteExtension_thm p CC S ε h k m P ψ L M π T c hε hLF hπs hπc hfin hbij hTπ hsemiM hrelM hcω

end AbsoluteGrothendieck.GaussFields.R1

end
