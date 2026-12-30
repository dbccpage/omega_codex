import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CasimirIdentity
open Matrix
open LanglandsGroupTheory.Forms (tensorPower)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace GeneralLinearForms.Cuspidal.CasimirHermitianTopEigenspace
open GeneralLinearForms.LanglandsGroupStatements
variable {n : ℕ} {𝔤 : Submodule ℂ (Mat n)} {p : Mat n →ₗ[ℂ] Mat n} {c : ℂ}

def q (p : Mat n →ₗ[ℂ] Mat n) (a b : Fin n → ℂ) : Mat n := p (vecMulVec a (star b))
theorem q_star (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) (a b) : (q p a b)ᴴ = q p b a := by
  rw [q, ← hp.star h, conjTranspose_vecMulVec, star_star, q]
theorem q_tr (hp : IsProj 𝔤 p) {X} (hX : X ∈ 𝔤) (a b) : (X * q p a b).trace = star b ⬝ᵥ X *ᵥ a := by
  rw [q, hp.tr _ _ hX, trace_mul_vecMulVec₂]
theorem q_id (hc : Ident p c) (v w u) : q p v w *ᵥ u + q p u w *ᵥ v = c • ((star w ⬝ᵥ v) • u + (star w ⬝ᵥ u) • v) := hc v _ u
theorem q_self (hc : Ident p c) (v) : q p v v *ᵥ v = (c * (star v ⬝ᵥ v)) • v := by
  have := q_id hc v v v
  refine smul_right_injective _ (two_ne_zero (α := ℂ)) ?_
  beta_reduce
  rw [two_smul, two_smul, this, smul_add, smul_smul]
theorem adj (X : Mat n) (a b) : star a ⬝ᵥ X *ᵥ b = star (Xᴴ *ᵥ a) ⬝ᵥ b := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem zero_of_form {M : Mat n} (h : ∀ w, star w ⬝ᵥ M *ᵥ w = 0) : M = 0 := by
  ext i j
  have a := h (Pi.single i 1)
  have b := h (Pi.single j 1)
  have c := h (Pi.single i 1 + Pi.single j 1)
  have d := h (Pi.single i 1 + Complex.I • Pi.single j 1)
  simp [mulVec_add, mulVec_smul] at a b c d
  rw [a, b] at c d
  refine mul_left_cancel₀ Complex.I_ne_zero ?_
  simp only [Matrix.zero_apply]
  linear_combination 2⁻¹ * d + 2⁻¹ * Complex.I * c

theorem not_scalar (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) (hc : Ident p c) (cr : star c = c) {v} (hv : star v ⬝ᵥ v = 1) : q p v v ≠ c • 1 := fun e => by
  have t1 : ∀ w, (q p w w).trace = star w ⬝ᵥ w := fun w => by simpa using q_tr hp h.one w w
  have cn : c * n = 1 := by simpa [e, hv] using t1 v
  have hw : ∀ w, q p w w = (c * (star w ⬝ᵥ w)) • 1 := fun w => by
    have r : star (star w ⬝ᵥ w) = star w ⬝ᵥ w := by rw [← star_dotProduct_star, star_star, dotProduct_comm]
    have t2 := q_tr hp (hp.mem (vecMulVec w (star w))) w w
    rw [← q, q_self hc, dotProduct_smul, smul_eq_mul] at t2
    rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_sub, q_star hp h, conjTranspose_smul, star_mul', cr, r, conjTranspose_one]
    simp only [mul_sub, sub_mul, trace_sub, t2, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_smul, t1, trace_one, Fintype.card_fin, smul_eq_mul]
    linear_combination c * (star w ⬝ᵥ w) ^ 2 * cn
  obtain ⟨X, hX, ns⟩ := h.big
  refine ns ⟨c * X.trace, sub_eq_zero.1 (zero_of_form fun w => ?_)⟩
  rw [sub_mulVec, dotProduct_sub, ← q_tr hp hX, hw]
  simp [smul_mulVec]; ring

theorem top (hp : IsProj 𝔤 p) (h : IsLieAlg 𝔤) (hc : Ident p c) {v} (hv : star v ⬝ᵥ v = 1) : ∃ H ∈ 𝔤, H.IsHermitian ∧ H *ᵥ v = 0 ∧
    ∀ u, u ≠ 0 → star v ⬝ᵥ u = 0 → (star u ⬝ᵥ H *ᵥ u).re < 0 := by
  have qm : ∀ a b, q p a b ∈ 𝔤 := fun a b => hp.mem _
  have Hv : q p v v *ᵥ v = c • v := by rw [q_self hc, hv, mul_one]
  have cr : star c = c := by
    have := adj (q p v v) v v
    simpa [q_star hp h, Hv, hv] using this.symm
  set K := q p v v - c • 1 with hK
  have Kh : Kᴴ = K := by rw [hK, conjTranspose_sub, q_star hp h, conjTranspose_smul, cr, conjTranspose_one]
  have Kx : ∀ x, K *ᵥ x = q p v v *ᵥ x - c • x := fun x => by rw [hK, sub_mulVec, smul_mulVec, one_mulVec]
  have Kv : K *ᵥ v = 0 := by rw [Kx, Hv, sub_self]
  have C : ∀ x, star v ⬝ᵥ x = 0 → q p x v *ᵥ v = -(K *ᵥ x) := fun x hx => by
    have := q_id hc v v x
    rw [hv, hx, one_smul, zero_smul, add_zero] at this
    rw [Kx, ← this]; abel
  refine ⟨K, 𝔤.sub_mem (qm _ _) (𝔤.smul_mem _ h.one), Kh, Kv, fun u u0 vu => ?_⟩
  have e1 : star u ⬝ᵥ K *ᵥ u = -(q p u v * (q p u v)ᴴ).trace := by
    rw [q_star hp h, q_tr hp (qm _ _), C u vu, dotProduct_neg, neg_neg]
  have nn : 0 ≤ (q p u v * (q p u v)ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg
  rw [e1, Complex.neg_re, neg_lt_zero]
  refine (Complex.lt_def.1 (lt_of_le_of_ne nn fun z => ?_)).1
  have z0 : q p u v = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 z.symm
  have z1 : q p v u = 0 := by rw [← q_star hp h, z0, conjTranspose_zero]
  have Ku : K *ᵥ u = 0 := by rw [← neg_eq_zero, ← C u vu, z0, zero_mulVec]
  have Hu : q p v v *ᵥ u = c • u := by rw [← sub_eq_zero, ← Kx, Ku]
  set N := star u ⬝ᵥ u with hN
  have N0 : 0 < N := dotProduct_star_self_pos_iff.2 u0
  have Nr : star N = N := by rw [hN, ← star_dotProduct_star, star_star, dotProduct_comm]
  have eH : q p u u = N • q p v v := by
    rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_sub, q_star hp h, conjTranspose_smul, Nr, q_star hp h]
    simp only [mul_sub, sub_mul, trace_sub, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, trace_mul_comm (q p u u) (q p v v)]
    simp only [q_tr hp (qm _ _), Hu, q_self hc, dotProduct_smul, hv, ← hN, smul_eq_mul]
    ring
  have kill : ∀ x, star v ⬝ᵥ x = 0 → star u ⬝ᵥ x = 0 → K *ᵥ x = 0 := fun x xv xu => by
    have C' : q p x u *ᵥ u = -(N • K *ᵥ x) := by
      have := q_id hc u u x
      rw [xu, zero_smul, add_zero, eH, smul_mulVec, ← hN, smul_comm] at this
      rw [Kx, smul_sub, ← this]; abel
    have D : q p v x *ᵥ u = -(q p u x *ᵥ v) := by
      have := q_id hc v x u
      rw [star_dotProduct x v, star_dotProduct x u, xv, xu] at this
      simpa [add_eq_zero_iff_eq_neg] using this
    have E := q_tr hp (h.lie _ (qm u x) _ (qm x v)) v u
    rw [z1, mul_zero, trace_zero, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, adj, adj (q p x v) u, q_star hp h, q_star hp h, C', D, C x xv] at E
    simp only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg, star_smul, Nr, smul_dotProduct, smul_eq_mul, sub_neg_eq_add] at E
    have := (add_eq_zero_iff_of_nonneg (mul_nonneg N0.le (dotProduct_star_self_nonneg _)) (dotProduct_star_self_nonneg _)).1 E.symm
    exact dotProduct_star_self_eq_zero.1 ((mul_eq_zero.1 this.1).resolve_left N0.ne')
  refine not_scalar hp h hc cr hv (sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 (zero_of_form fun y => ?_)))
  rw [← hK, Kh, ← mulVec_mulVec, kill _ (by rw [adj, Kh, Kv]; simp) (by rw [adj, Kh, Ku]; simp), dotProduct_zero]
end CasimirHermitianTopEigenspace

theorem s_casimir (_c : St_char) (t : St_tensor) : St_casimir := fun _ _ _ _ _ hn hi _ h hs _ hv =>
  let ⟨_, hp⟩ := CasimirHermitianTopEigenspace.exists_proj h
  let ⟨_, hc⟩ := CasimirHermitianTopEigenspace.ident t hn hp h hs hi
  CasimirHermitianTopEigenspace.top hp h hc hv
end GeneralLinearForms.Cuspidal
