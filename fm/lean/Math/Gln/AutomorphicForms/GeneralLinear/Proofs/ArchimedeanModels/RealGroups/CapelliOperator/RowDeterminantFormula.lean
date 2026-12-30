import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.DeterminantFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliRowDeterminantFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.CapelliDeterminantFormula

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (hp : PartialDerivativeRulesOnGroup) (hc : DetCharacterShiftsDiagonalOperators)

theorem rowDet_apply_eq_sum_perm (A : Fin n → Fin n → AddMonoid.End (SS hp 𝕜 n)) (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) :
    (rdt A f).1 g = ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
      ((List.finRange n).foldr (fun a h => A a (σ a) h) f).1 g := by
  rw [← ev_apply, rdt, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, ev_apply, prod_apply, zsmul_eq_mul]

theorem B_val (x : CharacterEntry) (a b : Fin n) (f : SS hp 𝕜 n) :
    (((↑(mU hp hc x : (AddMonoid.End (SS hp 𝕜 n))ˣ)⁻¹ : AddMonoid.End (SS hp 𝕜 n)) * PolarisationOperator (X hp) (PartialDerivativeEnd hp) a b * (↑(mU hp hc x : (AddMonoid.End (SS hp 𝕜 n))ˣ) : AddMonoid.End (SS hp 𝕜 n)) +
      if a = b then ((a.val : ℕ) : AddMonoid.End (SS hp 𝕜 n)) else 0 : AddMonoid.End (SS hp 𝕜 n)) f).1 =
    fun g => elementaryLieDerivative (MonoidHom.id _) a b f.1 g +
      if b = a then (rA 𝕜 x + ((n : ℂ) - 1) / 2 - ((n : ℂ) - 1) / 2 + a.val) * f.1 g else 0 := by
  funext g
  rw [← ev_apply, map_add, ev_apply, conj_val, polarisationOperator_val, (hc 𝕜 n x).2 f.1 f.2,
    inv_mul_cancel_left₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _)]
  by_cases hab : a = b
  · have e : ev hp f g ((a.val : ℕ) : AddMonoid.End (SS hp 𝕜 n)) = ((a.val : ℕ) : ℂ) * f.1 g := by
      rw [ev_apply, AddMonoid.End.natCast_apply]
      simp
    rw [if_pos hab, if_pos hab, if_pos hab.symm, e]; ring
  · rw [if_neg hab, if_neg hab, if_neg (Ne.symm hab), map_zero, add_zero]

theorem main : PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators → CapelliIdentityColumns → CapelliIdentityRows → WeylRelationsUnderConjugation → TwistedCapelliIdentityOnGroup → CapelliOperatorRowDeterminant := by
  intro hp hc _ hl hT hA 𝕜 _ n f u g hf
  set x : CharacterEntry := (0, u - ((n : ℂ) - 1) / 2) with hx
  have hu : rA 𝕜 x + ((n : ℂ) - 1) / 2 = u := by simp [rA, hx]
  have hT' := hT _ n (X hp (𝕜 := 𝕜) (n := n)) (PartialDerivativeEnd hp) (mU hp hc x) (weylOperator₃ hp) fun i j =>
    AddMonoidHom.ext fun f => Subtype.ext (funext fun g => mul_left_comm _ _ _)
  have h := hl _ n _ _ hT'.1
  have h2 := congrArg (fun A => (A ⟨f, hf⟩ : SS hp 𝕜 n).1 g) h
  simp only [hT'.2, columnDet_units_conj] at h2
  rw [rowDet_apply_eq_sum_perm] at h2
  have h3 : ∀ B C : AddMonoid.End (SS hp 𝕜 n), ((B * C) ⟨f, hf⟩).1 g = (B (C ⟨f, hf⟩)).1 g := fun _ _ => rfl
  rw [h3, columnDet_coordinate_apply, conj_val, columnDet_partialDeriv_apply] at h2
  have h5 := hA 𝕜 n f x g hf
  have h4 : capelli (MonoidHom.id _) u f g =
      cc g.val.det * ((ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g))⁻¹ * partialDerivDet (fun y => ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt y) * f y) g) := by
    rw [hu] at h5
    rw [← mul_left_comm, ← h5, mul_comm, mul_assoc, mul_inv_cancel₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _), mul_one]
  rw [h4, ← h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [foldr_val hp _ (fun a f y => elementaryLieDerivative (MonoidHom.id _) a (σ a) f y +
      if σ a = a then (rA 𝕜 x + ((n : ℂ) - 1) / 2 - ((n : ℂ) - 1) / 2 + a.val) * f y else 0)
      (fun a f => B_val hp hc x a (σ a) f), hu]

end GeneralLinearForms.Proofs₂.CapelliRowDeterminantFormula
