import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.PositiveDefiniteForm
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

def tr : Equiv.Perm X.ι := Equiv.prodCongrRight fun _ => Equiv.prodComm (Fin N) (Fin N)

theorem sign_comm (n : ℕ) : Equiv.Perm.sign (Equiv.prodComm (Fin n) (Fin n) : Equiv.Perm (Fin n × Fin n)) =
    (-1) ^ (n * (n - 1) / 2) := by
  have h2 : (Equiv.prodComm (Fin n) (Fin n) : Equiv.Perm (Fin n × Fin n)) ^ 2 = 1 := by
    ext p <;> simp [sq]
  rw [Equiv.Perm.sign_of_pow_two_eq_one h2]
  have hc : Fintype.card (Function.fixedPoints (Equiv.prodComm (Fin n) (Fin n) : Equiv.Perm (Fin n × Fin n))) = n := by
    have e : Function.fixedPoints (Equiv.prodComm (Fin n) (Fin n) : Equiv.Perm (Fin n × Fin n)) ≃ Fin n :=
      { toFun := fun p => p.1.1
        invFun := fun a => ⟨(a, a), rfl⟩
        left_inv := fun p => by
          obtain ⟨⟨a, b⟩, hp⟩ := p
          have : b = a := congrArg Prod.fst hp
          subst this; rfl
        right_inv := fun a => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hc, Fintype.card_prod, Fintype.card_fin, Nat.mul_sub_one]

theorem det_tr (M : Matrix X.ι X.ι ℂ) :
    (M.submatrix id (tr X)).det = (-1) ^ (X.Φ.card * (N * (N - 1) / 2)) * M.det := by
  rw [Matrix.det_permute', tr, Equiv.Perm.sign_prodCongrRight, Finset.prod_const, sign_comm,
    Finset.card_univ, Fintype.card_coe]
  push_cast
  rw [← pow_mul, mul_comm (N * (N - 1) / 2)]

theorem phi_ne : X.Φ.Nonempty := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  by_cases h : σ ∈ X.Φ
  · exact ⟨σ, h⟩
  · refine ⟨(starRingEnd ℂ).comp σ, (X.typ _).mpr ?_⟩
    have e : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by ext; simp
    rw [e]; exact h

theorem emb_inj : Function.Injective (emb X) := by
  obtain ⟨σ, hσ⟩ := phi_ne X
  intro k k' h
  ext a b
  exact σ.injective (congrFun h (⟨σ, hσ⟩, a, b))

theorem sing_det (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (k : Matrix (Fin N) (Fin N) K)
    (hk : k.det = 0) (w : X.ι → X.H × X.H) :
    (Matrix.of fun i => Matrix.of (X.formDerivative x x' (w i)) *ᵥ star (emb X k)).det = 0 := by
  obtain ⟨σ, hσ⟩ := phi_ne X
  set s : X.Φ := ⟨σ, hσ⟩
  have hM : ((k.map s.1)ᴴ).det = 0 := by
    have : (k.map s.1).det = σ k.det := by rw [RingHom.map_det]; rfl
    rw [Matrix.det_conjTranspose, this, hk, map_zero, star_zero]
  obtain ⟨q, hq0, hq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  obtain ⟨p, hp0, hp⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hM
  have hu : IsUnit (hm (x s)).det := (hx s).isUnit.map Matrix.detMonoidHom
  have hu' : IsUnit (hm (x' s)).det := (hx' s).isUnit.map Matrix.detMonoidHom
  have hh : (hm (x s))⁻¹ * hm (x s) = 1 := Matrix.nonsing_inv_mul _ hu
  have hh'1 : (hm (x' s))⁻¹ * hm (x' s) = 1 := Matrix.nonsing_inv_mul _ hu'
  have hl : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (hm (x' s))⁻¹ * (hm (x' s) * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hh'1, Matrix.one_mul]
  set c := hm (x s) *ᵥ q
  set r := p ᵥ* (hm (x' s))⁻¹
  have hc0 : c ≠ 0 := fun e => hq0 (by
    have : (hm (x s))⁻¹ *ᵥ c = q := by simp only [c, Matrix.mulVec_mulVec, hh, Matrix.one_mulVec]
    rw [← this, e, Matrix.mulVec_zero])
  have hr0 : r ≠ 0 := fun e => hp0 (by
    have : r ᵥ* hm (x' s) = p := by simp only [r, Matrix.vecMul_vecMul, hh'1, Matrix.vecMul_one]
    rw [← this, e, Matrix.zero_vecMul])
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hr0
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hc0
  set g : X.ι → ℂ := fun j => if j.1 = s then r j.2.2 * c j.2.1 else 0
  have hg0 : g ≠ 0 := fun e => by
    have := congrFun e (s, a, b)
    simp only [g, if_true, Pi.zero_apply] at this
    exact mul_ne_zero hb ha this
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨g, hg0, funext fun i => ?_⟩
  set T := duM X x x' k (w i) s
  have key : r ⬝ᵥ (T *ᵥ c) = 0 := by
    have eT : (hm (x' s))⁻¹ * T * hm (x s) = (hm (x' s))⁻¹ * hm ((w i).2 s) * (k.map s.1)ᴴ -
        (k.map s.1)ᴴ * ((hm (x s))⁻¹ * hm ((w i).1 s)) := by
      simp only [T, duM, uM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hh, Matrix.mul_one, hl]
    have : r ⬝ᵥ (T *ᵥ c) = p ⬝ᵥ (((hm (x' s))⁻¹ * T * hm (x s)) *ᵥ q) := by
      simp only [r, c, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    rw [this, eT, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_zero,
      dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hp, zero_dotProduct,
      sub_zero]
  rw [Pi.zero_apply, ← key]
  show (Matrix.of (X.formDerivative x x' (w i)) *ᵥ star (emb X k)) ⬝ᵥ g = _
  simp only [dotProduct, Fintype.sum_prod_type, g, mul_ite, mul_zero]
  rw [Fintype.sum_eq_single s (fun j hj => by simp [hj])]
  simp only [if_true, dform_vec]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun a' _ => by ring
end ArtinGaloisProofs.z6pull
