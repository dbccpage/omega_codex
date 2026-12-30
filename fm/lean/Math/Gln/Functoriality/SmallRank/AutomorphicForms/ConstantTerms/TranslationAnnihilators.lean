import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeActionStatement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Polynomial CellEstimates.ExpPolynomialsAndLatticeHeights

section
variable {r : ℕ} {B : Type} [AddCommGroup B] [Module ℂ B]

def tr {Z : Type} [AddCommGroup Z] (B : Type) [AddCommGroup B] [Module ℂ B] :
    Multiplicative Z →* Module.End ℂ (Z → B) where
  toFun t := LinearMap.funLeft ℂ B (· + t.toAdd)
  map_one' := by ext; simp
  map_mul' s t := by ext H z; simp [add_assoc, add_comm t.toAdd]

def stp (ℓ : Fin r → ℝ) : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ℝ) where
  toFun k := .ofAdd fun i => k.toAdd i * ℓ i
  map_one' := by ext; simp
  map_mul' s t := by ext; simp [add_mul]

noncomputable def translationActionAlgHom (ℓ : Fin r → ℝ) (B : Type) [AddCommGroup B] [Module ℂ B] :
    AddMonoidAlgebra ℂ (Fin r → ℤ) →ₐ[ℂ] Module.End ℂ ((Fin r → ℝ) → B) :=
  AddMonoidAlgebra.lift ℂ _ _ ((tr B).comp (stp ℓ))

lemma translationActionAlgHom_apply (ℓ : Fin r → ℝ) (φ) (H : (Fin r → ℝ) → B) : translationActionAlgHom ℓ B φ H = act ℓ φ H := by
  ext z
  simp [translationActionAlgHom, act, AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    Finset.sum_apply, tr, stp]
end

theorem heckeAnnihilatingPolynomial_holds : HeckeAnnihilatingPolynomial := by
  intro r 𝒟 i
  let _ := 𝒟.cp; let _ := 𝒟.cL
  obtain ⟨n, x, c, hn, hc, hx⟩ := 𝒟.central i
  obtain ⟨P, hP, hPx⟩ := 𝒟.fin.to_isIntegral x
  have h0 : (P.map 𝒟.lam).comp (C c * X ^ n) ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (h | ⟨-, h⟩)
    · exact (hP.map _).ne_zero h
    · have := congrArg natDegree h
      rw [natDegree_C_mul_X_pow _ _ hc, natDegree_C] at this; omega
  obtain ⟨Q, hQ, hQ0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ h0 0
  refine ⟨Q, fun h => hQ0 (dvd_iff_isRoot.mpr h), fun ℓ B _ _ H hH z => ?_⟩
  set τ := ((tr B).comp (stp ℓ)) (.ofAdd (Pi.single i 1)) with hτ
  have hτk : ∀ k : ℕ, τ ^ k = ((tr B).comp (stp ℓ)) (.ofAdd (Pi.single i (k : ℤ))) := fun k => by
    rw [hτ, ← map_pow, ← ofAdd_nsmul, ← Pi.single_smul]; simp
  have h1 : translationActionAlgHom ℓ B (𝒟.θ x) = c • τ ^ n := by
    rw [hx, translationActionAlgHom, AddMonoidAlgebra.lift_single, hτk]
  have h2 : ∀ p : 𝒟.Hp[X], translationActionAlgHom ℓ B (𝒟.θ (p.eval₂ 𝒟.S x)) H =
      aeval τ ((p.map 𝒟.lam).comp (C c * X ^ n)) H := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval₂_add, map_add, Polynomial.map_add, add_comp,
        LinearMap.add_apply, hp, hq]
    | monomial k a =>
      rw [eval₂_monomial, mul_comm, map_mul, map_mul, Module.End.mul_apply, translationActionAlgHom_apply ℓ (𝒟.θ (𝒟.S a)),
        hH a, map_pow, map_pow, h1, map_monomial, monomial_comp]
      simp [Algebra.algebraMap_eq_smul_one]
  have h3 := h2 P
  rw [hPx, map_zero, map_zero, hQ, map_mul, LinearMap.zero_apply, C_0, sub_zero, map_pow, aeval_X,
    Module.End.mul_apply, hτk] at h3
  have h4 : aeval τ Q H = 0 :=
    (Module.End.isUnit_iff _).mp ((Group.isUnit _).map _) |>.1 (by rw [← h3, map_zero])
  ext y
  have h5 := congrFun h4 (Function.update z i y)
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum, LinearMap.sum_apply, Finset.sum_apply] at h5
  rw [polyShift, Pi.zero_apply, ← show _ = (0 : B) from h5]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hτk, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply]
  congr 1
  simp only [tr, stp, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.funLeft_apply]
  congr 1; ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem thetaRing : ThetaRing := by
  intro r HL _ 𝒜 _ χ
  refine ⟨(DirectSum.toSemiring (fun k => (AddMonoidAlgebra.singleAddHom k).comp
    (χ.toAddMonoidHom.comp (𝒜 k).subtype)) ?_ ?_).comp
      (DirectSum.decomposeRingEquiv 𝒜).toRingHom, fun k x hx => ?_,
    fun x hx => (hx.map χ).ne_zero⟩
  · simp [AddMonoidAlgebra.one_def]
  · intro i j a b; simp [AddMonoidAlgebra.single_mul_single]
  · simp [DirectSum.decomposeRingEquiv, DirectSum.decompose_of_mem 𝒜 hx]

theorem logIrr : LogIrr := by
  intro p p' a b hp hp' hne ha hb ⟨t, ht⟩
  have l1 : 0 < Real.log (p ^ a : ℕ) :=
    Real.log_pos (by exact_mod_cast Nat.one_lt_pow ha.ne' hp.one_lt)
  have l2 : 0 < Real.log (p' ^ b : ℕ) :=
    Real.log_pos (by exact_mod_cast Nat.one_lt_pow hb.ne' hp'.one_lt)
  have t0 : 0 < t := by exact_mod_cast ht ▸ div_pos l1 l2
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr t0).le
  have e : Real.log ((p ^ a) ^ t.den : ℕ) = Real.log ((p' ^ b) ^ m : ℕ) := by
    rw [Nat.cast_pow _ t.den, Nat.cast_pow _ m, Real.log_pow, Real.log_pow]
    rw [Rat.cast_def, hm, div_eq_div_iff (by exact_mod_cast t.den_ne_zero) l2.ne'] at ht
    push_cast at ht ⊢; linarith
  have e' : (p ^ a) ^ t.den = (p' ^ b) ^ m := by
    have := Real.log_injOn_pos (by simp [hp.pos]) (by simp [hp'.pos]) e
    exact_mod_cast this
  have : p ∣ (p' ^ b) ^ m := e' ▸ dvd_pow (dvd_pow_self p ha.ne') t.den_ne_zero
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow this)))

end CellEstimates.MirabolicSeriesAndConstantTerms
