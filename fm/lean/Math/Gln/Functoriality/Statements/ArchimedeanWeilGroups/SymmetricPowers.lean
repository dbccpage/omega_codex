import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
open MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup
namespace BinaryFormSymmetricPower
abbrev Pol : Type := MvPolynomial (Fin 2) ℂ
variable {k : ℕ}
def mon (k : ℕ) (j : Fin (k + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (k - j.val) + Finsupp.single 1 j.val
theorem mon_one (j : Fin (k + 1)) : mon k j 1 = j.val := by simp [mon]
theorem mon_deg (j : Fin (k + 1)) : (mon k j).degree = k := by
  have := j.2
  simp only [mon, map_add, Finsupp.degree_single]
  omega
theorem mon_inj {i j : Fin (k + 1)} (h : mon k i = mon k j) : i = j :=
  Fin.ext (by have := DFunLike.congr_fun h 1; simpa [mon_one] using this)
theorem mon_surj (m : Fin 2 →₀ ℕ) (h : m.degree = k) : ∃ j, mon k j = m := by
  have e : m 0 + m 1 = k := by
    rw [← h, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  refine ⟨⟨m 1, by omega⟩, ?_⟩
  ext i
  fin_cases i
  · simp [mon]; omega
  · simp [mon]
def toP (k : ℕ) : (Fin (k + 1) → ℂ) →ₗ[ℂ] Pol := ∑ j, (monomial (mon k j)).comp (LinearMap.proj j)
theorem toP_eq_sum_monomial (c : Fin (k + 1) → ℂ) : toP k c = ∑ j, monomial (mon k j) (c j) := by
  simp [toP, LinearMap.sum_apply]
def ofP (k : ℕ) : Pol →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun f j := coeff (mon k j) f
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp
theorem ofP_eq_coeff (f : Pol) (j : Fin (k + 1)) : ofP k f j = coeff (mon k j) f := rfl
theorem ofP_toP (c : Fin (k + 1) → ℂ) : ofP k (toP k c) = c := by
  funext j
  rw [ofP_eq_coeff, toP_eq_sum_monomial, CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg fun e => h (mon_inj e)]
  · simp
theorem toP_ofP_of_isHomogeneous {f : Pol} (hf : f.IsHomogeneous k) : toP k (ofP k f) = f := by
  ext m
  rw [toP_eq_sum_monomial, CompatibilityTheory.MvPolynomial.coeff_sum]
  by_cases h : m.degree = k
  · obtain ⟨j, rfl⟩ := mon_surj m h
    rw [Finset.sum_eq_single j]
    · simp [ofP_eq_coeff]
    · intro i _ h
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg fun e => h (mon_inj e)]
    · simp
  · refine Eq.trans ?_ (hf.coeff_eq_zero h).symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg fun (e : mon k i = m) => h (e ▸ mon_deg i)]
theorem isHomogeneous_toP (c : Fin (k + 1) → ℂ) : (toP k c).IsHomogeneous k := by
  rw [toP_eq_sum_monomial]
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_monomial _ (mon_deg j)
def lin : (Fin 2 → ℂ) →ₗ[ℂ] Pol where
  toFun v := ∑ i, v i • X i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [mul_smul]
theorem lin_apply (v : Fin 2 → ℂ) : lin v = ∑ i, v i • (X i : Pol) := rfl
theorem lin_single (i : Fin 2) : lin (Pi.single i 1) = X i := by
  rw [lin_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp
theorem lin_hom (v : Fin 2 → ℂ) : (lin v).IsHomogeneous 1 := by
  rw [lin_apply]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isHomogeneous_C _ (v j)).mul (isHomogeneous_X ℂ j)
section
variable {G : Type} [Group G] (ρ : Representation ℂ G (Fin 2 → ℂ))
def sub (g : G) : Pol →ₐ[ℂ] Pol := aeval fun i => lin (ρ g (Pi.single i 1))
theorem sub_lin (g : G) (v : Fin 2 → ℂ) : sub ρ g (lin v) = lin (ρ g v) := by
  have : (sub ρ g).toLinearMap ∘ₗ lin = lin ∘ₗ ρ g := by
    ext i
    simp [lin_single, sub]
  exact LinearMap.congr_fun this v
theorem sub_one : sub ρ 1 = AlgHom.id ℂ Pol := by
  refine algHom_ext fun i => ?_
  simp [sub, lin_single]
theorem sub_X (g : G) (i : Fin 2) : sub ρ g (X i) = lin (ρ g (Pi.single i 1)) := aeval_X _ _
theorem sub_mul (g h : G) : sub ρ (g * h) = (sub ρ g).comp (sub ρ h) := by
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, sub_X, sub_X, sub_lin, map_mul]
  rfl
theorem sub_hom (g : G) {f : Pol} {m : ℕ} (hf : f.IsHomogeneous m) : (sub ρ g f).IsHomogeneous m := by
  have := hf.aeval (fun i => lin (ρ g (Pi.single i 1))) fun i => lin_hom (ρ g (Pi.single i 1))
  rw [one_mul] at this
  exact this
def symPowerCoeffRep (k : ℕ) : Representation ℂ G (Fin (k + 1) → ℂ) where
  toFun g := ofP k ∘ₗ (sub ρ g).toLinearMap ∘ₗ toP k
  map_one' := LinearMap.ext fun c => by simp [sub_one, ofP_toP]
  map_mul' g h := LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Module.End.mul_apply, sub_mul]
    rw [toP_ofP_of_isHomogeneous (sub_hom ρ h (isHomogeneous_toP c)), AlgHom.comp_apply]
theorem symPowerCoeffRep_apply (g : G) (c : Fin (k + 1) → ℂ) : symPowerCoeffRep ρ k g c = ofP k (sub ρ g (toP k c)) := rfl
end
def linearFormProductCoeff (k : ℕ) : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ) :=
  (ofP k).compMultilinearMap ((MultilinearMap.mkPiAlgebra ℂ (Fin k) Pol).compLinearMap fun _ => lin)
theorem linearFormProductCoeff_apply (v : Fin k → Fin 2 → ℂ) : linearFormProductCoeff k v = ofP k (∏ i, lin (v i)) := by
  simp [linearFormProductCoeff]
theorem prod_hom (v : Fin k → Fin 2 → ℂ) : (∏ i, lin (v i)).IsHomogeneous k := by
  simpa using IsHomogeneous.prod Finset.univ (fun i => lin (v i)) (fun _ => 1) fun i _ => lin_hom (v i)
theorem prod_ex (k a : ℕ) (h : a ≤ k) : ∃ v : Fin k → Fin 2 → ℂ, ∏ i, lin (v i) = (X 0 : Pol) ^ (k - a) * X 1 ^ a := by
  induction k generalizing a with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    by_cases c : a ≤ k
    · obtain ⟨v, hv⟩ := ih a c
      refine ⟨Fin.cons (Pi.single 0 1) v, ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, lin_single, hv]
      rw [Nat.succ_sub c, pow_succ]
      ring
    · obtain rfl : a = k + 1 := by omega
      obtain ⟨v, hv⟩ := ih k le_rfl
      refine ⟨Fin.cons (Pi.single 1 1) v, ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, lin_single, hv]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_succ]
      ring
theorem exists_linearFormProductCoeff_eq_single (j : Fin (k + 1)) : ∃ v, linearFormProductCoeff k v = Pi.single j 1 := by
  obtain ⟨v, hv⟩ := prod_ex k j.val (Nat.lt_succ_iff.1 j.2)
  refine ⟨v, ?_⟩
  have e : (X 0 : Pol) ^ (k - j.val) * X 1 ^ j.val = toP k (Pi.single j 1) := by
    rw [toP_eq_sum_monomial, Finset.sum_eq_single j]
    · simp [mon, X_pow_eq_monomial, monomial_mul]
    · intro i _ h; simp [h]
    · simp
  rw [linearFormProductCoeff_apply, hv, e, ofP_toP]
end BinaryFormSymmetricPower
open BinaryFormSymmetricPower in
theorem w6a : W6a := fun Γ ρ k => ⟨symPowerCoeffRep ρ k, linearFormProductCoeff k, fun σ v => by
    rw [linearFormProductCoeff_apply, linearFormProductCoeff_apply]
    exact congrArg _ (Equiv.prod_comp σ fun i => lin (v i)), fun x v => by
    rw [linearFormProductCoeff_apply, linearFormProductCoeff_apply, symPowerCoeffRep_apply, toP_ofP_of_isHomogeneous (prod_hom v), map_prod]
    simp only [sub_lin], by
    rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin (k + 1))).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := exists_linearFormProductCoeff_eq_single j
    exact ⟨v, by rw [hv, Pi.basisFun_apply]⟩, by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    simp [show 2 + k - 1 = k + 1 by omega]⟩
end ArchimedeanWeilGroup
end
