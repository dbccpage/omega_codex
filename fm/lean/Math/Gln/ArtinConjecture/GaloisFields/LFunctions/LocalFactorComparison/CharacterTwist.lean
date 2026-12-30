import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.DualIsomorphism
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open LocalCorrespondence
open scoped Matrix

variable {x : LF} {n : ℕ}

def TwIso (V U : WD x n) (f : x.W → ℂ) : Prop :=
  ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧ ∀ w, U.ρ w * X.val = X.val * (f w • V.ρ w)

lemma mem_inv_iff_of (V U : WD x n) (X : GL (Fin n) ℂ) (f : x.W → ℂ) (hf : ∀ w, LF.deg w = 0 → f w = 1)
    (hρ : ∀ w, U.ρ w * X.val = X.val * (f w • V.ρ w)) :
    U.inv = V.inv.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
  ext a
  rw [mem_map_eX, mem_inv, mem_inv]
  refine forall_congr' fun w => imp_congr_right fun h => ?_
  have := hρ w
  rw [hf w h, one_smul] at this
  exact fix_map X _ _ this a

lemma monodromyInvariants_eq_map_of_twist_intertwiner (V U : WD x n) (X : GL (Fin n) ℂ) (f : x.W → ℂ) (hf : ∀ w, LF.deg w = 0 → f w = 1)
    (hN : U.N * X.val = X.val * V.N) (hρ : ∀ w, U.ρ w * X.val = X.val * (f w • V.ρ w)) :
    U.inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy.map (eX X : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := by
  ext a
  rw [mem_map_eX]
  unfold WD.inertiaInvariantsKerMonodromy
  rw [Submodule.mem_inf, Submodule.mem_inf, mem_inv_iff_of V U X f hf hρ, mem_map_eX, LinearMap.mem_ker,
    LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, conj_inv_apply X V.N U.N hN]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, Matrix.mulVec_zero]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, mulVec_inj X (by rw [h2, Matrix.mulVec_zero])⟩

lemma inverse_lFactor_shift_of_unramified_twist (V U : WD x n) (z : ℂ) (h : TwIso V U (LF.nrm (-z))) (Φ : x.W) (s : ℂ) :
    U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ (s + z * LF.deg Φ) := by
  obtain ⟨X, hN, hρ⟩ := h
  have hf : ∀ w : x.W, LF.deg w = 0 → LF.nrm (-z) w = 1 := fun w h => nrm_deg0 _ w h
  unfold WD.WeilDeligneLFactorInv
  rw [monodromyInvariants_eq_map_of_twist_intertwiner V U X _ hf hN hρ]
  have e1 : (1 : Mat n) - (x.q : ℂ) ^ (-s) • U.ρ Φ = (1 : ℂ) • (1 : Mat n) + (-(x.q : ℂ) ^ (-s)) • U.ρ Φ := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  have e2 : (1 : Mat n) - (x.q : ℂ) ^ (-(s + z * LF.deg Φ)) • V.ρ Φ =
      (1 : ℂ) • (1 : Mat n) + (-(x.q : ℂ) ^ (-s)) • (LF.nrm (-z) Φ • V.ρ Φ) := by
    rw [one_smul, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]
    congr 3
    unfold LF.nrm
    rw [← Complex.cpow_add _ _ (q_ne_zero x)]
    ring_nf
  rw [e1, e2]
  exact detOn_conj X _ _ (conj_affine X _ _ (hρ Φ) _ _) _

lemma trace_of_twistIso (V U : WD x n) (f : x.W → ℂ) (h : TwIso V U f) : U.tr = f * V.tr := by
  obtain ⟨X, -, hρ⟩ := h
  funext w
  have : U.ρ w = X.val * (f w • V.ρ w) * (X⁻¹).val := by
    rw [← hρ w, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
  simp only [WD.tr, Pi.mul_apply, this, Matrix.trace_mul_cycle, inv_val_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul]

lemma epsilon_of_twistIso_norm (ε : EpsilonFactorFunction) (V U : WD x n) (z : ℂ) (h : TwIso V U (LF.nrm (-z))) (Φ : x.W) (hΦ : LF.deg Φ = -1)
    (ψ : AddChar x.K Circle) (s : ℂ) : U.eps ε Φ ψ s = V.eps ε Φ ψ (s - z) := by
  have htr := trace_of_twistIso V U _ h
  obtain ⟨X, hN, hρ⟩ := h
  have hf : ∀ w : x.W, LF.deg w = 0 → LF.nrm (-z) w = 1 := fun w h => nrm_deg0 _ w h
  have ht : U.tr * LF.nrm s = V.tr * LF.nrm (s - z) := by
    rw [htr]; funext w
    simp only [Pi.mul_apply]
    rw [mul_comm (LF.nrm (-z) w), mul_assoc, nrm_mul]; ring_nf
  unfold WD.eps
  rw [ht, mem_inv_iff_of V U X _ hf hρ, monodromyInvariants_eq_map_of_twist_intertwiner V U X _ hf hN hρ]
  have e : ∀ (c : ℂ) (A : Mat n), c • A = (0 : ℂ) • (1 : Mat n) + c • A := by
    intro c A; rw [zero_smul, zero_add]
  have e2 : -(x.q : ℂ) ^ (-(s - z)) • V.ρ Φ = -(x.q : ℂ) ^ (-s) • (LF.nrm (-z) Φ • V.ρ Φ) := by
    rw [smul_smul]; congr 1
    unfold LF.nrm
    rw [hΦ, neg_mul, ← Complex.cpow_add _ _ (q_ne_zero x)]
    push_cast; ring_nf
  rw [e2, e (-(x.q : ℂ) ^ (-s)) (U.ρ Φ), e (-(x.q : ℂ) ^ (-s)) (_ • V.ρ Φ),
    detOn_conj X _ _ (conj_affine X _ _ (hρ Φ) _ _), detOn_conj X _ _ (conj_affine X _ _ (hρ Φ) _ _)]

lemma twistIso_dual {V V' U U2 : WD x n} (f : x.W → ℂ) (hf : ∀ w, f w ≠ 0) (hV : TwIso V U f)
    (hd : V.IsDual V') (hd2 : U.IsDual U2) : TwIso V' U2 (fun w => (f w)⁻¹) := by
  obtain ⟨X, hXN, hXρ⟩ := hV
  obtain ⟨B, hBN, hBρ⟩ := hd
  obtain ⟨B2, hB2N, hB2ρ⟩ := hd2
  refine ⟨B2⁻¹ * transposeInverse₂ X * B, ?_, fun w => ?_⟩
  · have hN2 : U2.N = -((B2⁻¹).val * U.Nᵀ * B2.val) := by
      rw [Matrix.mul_assoc, hB2N, Matrix.mul_neg, ← Matrix.mul_assoc, inv_val_mul, Matrix.one_mul, neg_neg]
    have hxi : (X⁻¹).val * U.N = V.N * (X⁻¹).val := inv_conj X hXN
    simp only [Units.val_mul, transposeInverse₂]
    rw [hN2]
    have : U.Nᵀ * (X⁻¹).valᵀ = (X⁻¹).valᵀ * V.Nᵀ := by
      rw [← Matrix.transpose_mul, hxi, Matrix.transpose_mul]
    calc -((B2⁻¹).val * U.Nᵀ * B2.val) * ((B2⁻¹).val * (X⁻¹).valᵀ * B.val)
        = -((B2⁻¹).val * (U.Nᵀ * (X⁻¹).valᵀ) * B.val) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc B2.val, val_mul_inv, Matrix.one_mul]
      _ = (B2⁻¹).val * (X⁻¹).valᵀ * B.val * V'.N := by
          rw [this]; simp only [Matrix.mul_assoc]; rw [hBN, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
  · have hxi : (X⁻¹).val * U.ρ w = (f w • V.ρ w) * (X⁻¹).val := inv_conj X (hXρ w)
    simp only [Units.val_mul, transposeInverse₂]
    refine cancel_left (P := (U.ρ w)ᵀ * B2.val) (Q := (B2⁻¹).val * (U.ρ w⁻¹)ᵀ) ?_ ?_
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U.ρ w⁻¹)ᵀ, rho_inv, Matrix.one_mul, inv_val_mul]
    · have e1 : (U.ρ w)ᵀ * B2.val * (U2.ρ w * ((B2⁻¹).val * (X⁻¹).valᵀ * B.val)) = (X⁻¹).valᵀ * B.val := by
        rw [← Matrix.mul_assoc, hB2ρ w, ← Matrix.mul_assoc, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
      have e2 : (U.ρ w)ᵀ * B2.val * ((B2⁻¹).val * (X⁻¹).valᵀ * B.val * ((f w)⁻¹ • V'.ρ w)) =
          (X⁻¹).valᵀ * B.val := by
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (U.ρ w)ᵀ B2.val, val_mul_inv, Matrix.mul_one, ← Matrix.transpose_mul, hxi,
          Matrix.transpose_mul]
        simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hf w),
          one_smul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (V.ρ w)ᵀ, hBρ w]
      rw [e1, e2]

lemma twistIso_of_iso_of_twistIso {V V2 U : WD x n} (f : x.W → ℂ) (h1 : V.Iso V2) (h2 : TwIso V2 U f) : TwIso V U f := by
  obtain ⟨X0, hN0, hρ0⟩ := h1
  obtain ⟨X, hN, hρ⟩ := h2
  refine ⟨X * X0, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hN, Matrix.mul_assoc, hN0, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hρ, Matrix.mul_assoc, Matrix.smul_mul, hρ0, Matrix.mul_smul,
      Matrix.mul_assoc]
    simp only [Matrix.mul_smul]

lemma iso_of_twistIso_of_twistIso {V U U' : WD x n} (f : x.W → ℂ) (h1 : TwIso V U f) (h2 : TwIso V U' f) : U.Iso U' := by
  obtain ⟨X, hN, hρ⟩ := h1
  obtain ⟨X', hN', hρ'⟩ := h2
  refine ⟨X' * X⁻¹, ?_, fun w => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hN', Matrix.mul_assoc, ← inv_conj X hN, ← Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hρ', Matrix.mul_assoc, ← inv_conj X (hρ w), ← Matrix.mul_assoc]

lemma nil_one (W : WD x 1) : W.N = 0 := by
  obtain ⟨k, hk⟩ := W.nil
  have hpow : ∀ j : ℕ, (W.N ^ j) 0 0 = (W.N 0 0) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  have h0 : W.N 0 0 = 0 := by
    have := hpow k
    rw [hk, Matrix.zero_apply] at this
    by_contra hne
    exact pow_ne_zero k hne this.symm
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, h0, Matrix.zero_apply]

lemma twistIso_of_tensor_character {l : ℕ} (V : WD x n) (W : WD x 1) (U : WD x l) (g : x.W → ℂ) (hW : ∀ w, W.ρ w = g w • 1)
    (hT : V.IsTensorProductWD W U) (hl : l = n) : TwIso V (hl ▸ U) g := by
  subst l
  obtain ⟨-, t, hspan, ht⟩ := hT
  let e : Fin 1 → ℂ := fun _ => 1
  let j : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := t.flip e
  have hj : ∀ a, j a = t a e := fun a => rfl
  have hb : ∀ b : Fin 1 → ℂ, b = b 0 • e := fun b => by ext i; rw [Subsingleton.elim i 0]; simp [e]
  have htj : ∀ a b, t a b = b 0 • j a := fun a b => by rw [hj, ← map_smul, ← hb]
  have hsurj : Function.Surjective j := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, rfl⟩
    rw [htj]
    exact Submodule.smul_mem _ _ (LinearMap.mem_range_self j a)
  have hinj : Function.Injective j := LinearMap.injective_iff_surjective.2 hsurj
  let J : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective j ⟨hinj, hsurj⟩
  let X : GL (Fin n) ℂ := ⟨LinearMap.toMatrix' (J : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    LinearMap.toMatrix' (J.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩
  have hX : ∀ a, X.val *ᵥ a = j a := fun a => by
    simp only [X, LinearMap.toMatrix'_mulVec, J, LinearEquiv.coe_coe]
    rfl
  have hWN := nil_one W
  have key : ∀ A B : Mat n, (∀ a, A *ᵥ a = B *ᵥ a) → A = B := fun A B h => by
    exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa [Matrix.toLin'_apply] using h a)
  refine ⟨X, key _ _ fun a => ?_, fun w => key _ _ fun a => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, hX, hj, (ht a e).1, hWN, Matrix.zero_mulVec,
      map_zero, add_zero]
    rfl
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, hX, hj, (ht a e).2 w, hW w, Matrix.smul_mulVec,
      Matrix.one_mulVec, htj, Matrix.smul_mulVec, hj]
    simp [e]
    rfl

end ArtinGaloisProofs.LocalFactorComparisonTwist
