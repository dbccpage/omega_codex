import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.SmoothFunctionOperators

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliDeterminantFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ccH : 𝕜 →+* ℂ where
  toFun := cc
  map_one' := (RealOrComplexCharacters.main 𝕜).2.1
  map_mul' := fun x y => ((RealOrComplexCharacters.main 𝕜).1 x y).2.1
  map_add' := fun x y => ((RealOrComplexCharacters.main 𝕜).1 x y).1
  map_zero' := by simp [cc]

theorem cc_det (M : Matrix (Fin n) (Fin n) 𝕜) : cc M.det = ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
    ((List.finRange n).map fun b => cc (M (σ b) b)).prod := by
  show ccH M.det = _
  rw [Matrix.det_apply', map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, map_prod, Fin.prod_univ_def]
  rfl

theorem foldr_mul {ι G : Type} (a : ι → G → ℂ) (l : List ι) (f : G → ℂ) (g : G) :
    l.foldr (fun b h g => a b g * h g) f g = (l.map fun b => a b g).prod * f g := by
  induction l with
  | nil => simp
  | cons b l ih => rw [List.foldr_cons, List.map_cons, List.prod_cons, mul_assoc, ← ih]

variable (hp : PartialDerivativeRulesOnGroup) (hc : DetCharacterShiftsDiagonalOperators)

theorem columnDet_coordinate_apply (h : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) : (columnDeterminant (X hp) h).1 g = cc g.val.det * h.1 g := by
  rw [columnDet_apply_eq_sum_perm, cc_det, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [foldr_val hp _ (fun b h g => cc (g.val (σ b) b) * h g) (fun _ _ => rfl), foldr_mul, mul_assoc]

theorem columnDet_partialDeriv_apply (h : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) : (columnDeterminant (PartialDerivativeEnd hp) h).1 g = partialDerivDet h.1 g := by
  rw [columnDet_apply_eq_sum_perm, partialDerivDet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [foldr_val hp _ (fun b h => pd (σ b) b h) (fun _ _ => rfl)]

theorem polarisationOperator_val (a b : Fin n) (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) :
    (PolarisationOperator (X hp) (PartialDerivativeEnd hp) a b f).1 g = elementaryLieDerivative (MonoidHom.id _) a b f.1 g := by
  rw [(hp 𝕜 n f.1 f.2).2.2.2.2.1 a b g, ← ev_apply, PolarisationOperator, map_sum]
  rfl

def mU (x : CharacterEntry) : (AddMonoid.End (SS hp 𝕜 n))ˣ where
  val := MultiplicationOperator hp (fun g => ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g)) (hc 𝕜 n x).1
  inv := MultiplicationOperator hp (fun g => ArchimedeanWhittaker.ch (-x) (ArchimedeanWhittaker.dt g)) (hc 𝕜 n (-x)).1
  val_inv := AddMonoidHom.ext fun f => Subtype.ext (funext fun g => by
    show ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g) * (ArchimedeanWhittaker.ch (-x) (ArchimedeanWhittaker.dt g) * f.1 g) = f.1 g
    rw [ArchimedeanCharacterProperties.quasiChar_neg RealOrComplexCharacters.main, mul_inv_cancel_left₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _)])
  inv_val := AddMonoidHom.ext fun f => Subtype.ext (funext fun g => by
    show ArchimedeanWhittaker.ch (-x) (ArchimedeanWhittaker.dt g) * (ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g) * f.1 g) = f.1 g
    rw [ArchimedeanCharacterProperties.quasiChar_neg RealOrComplexCharacters.main, inv_mul_cancel_left₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _)])

theorem conj_val (x : CharacterEntry) (A : AddMonoid.End (SS hp 𝕜 n)) (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) :
    (((↑(mU hp hc x : (AddMonoid.End (SS hp 𝕜 n))ˣ)⁻¹ : AddMonoid.End (SS hp 𝕜 n)) * A * (↑(mU hp hc x : (AddMonoid.End (SS hp 𝕜 n))ˣ) : AddMonoid.End (SS hp 𝕜 n))) f).1 g =
      (ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g))⁻¹ * (A ⟨fun y => ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt y) * f.1 y, smoothGL_mul hp (hc 𝕜 n x).1 f.2⟩).1 g := by
  rw [← ArchimedeanCharacterProperties.quasiChar_neg RealOrComplexCharacters.main]
  rfl

theorem A_val (x : CharacterEntry) (a b : Fin n) (f : SS hp 𝕜 n) :
    (((↑(mU hp hc x : (AddMonoid.End (SS hp 𝕜 n))ˣ)⁻¹ : AddMonoid.End (SS hp 𝕜 n)) * PolarisationOperator (X hp) (PartialDerivativeEnd hp) a b * (↑(mU hp hc x : (AddMonoid.End (SS hp 𝕜 n))ˣ) : AddMonoid.End (SS hp 𝕜 n)) +
      if a = b then ((n - 1 - b.val : ℕ) : AddMonoid.End (SS hp 𝕜 n)) else 0 : AddMonoid.End (SS hp 𝕜 n)) f).1 =
    fun g => elementaryLieDerivative (MonoidHom.id _) a b f.1 g +
      if a = b then (rA 𝕜 x + ((n : ℂ) - 1) / 2 + ((n : ℂ) - 1) / 2 - b.val) * f.1 g else 0 := by
  funext g
  rw [← ev_apply, map_add, ev_apply, conj_val, polarisationOperator_val, (hc 𝕜 n x).2 f.1 f.2,
    inv_mul_cancel_left₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _)]
  have hb : ((n - 1 - b.val : ℕ) : ℂ) = (n : ℂ) - 1 - b.val := by
    have := b.2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  split_ifs
  · have e : ev hp f g ((n - 1 - b.val : ℕ) : AddMonoid.End (SS hp 𝕜 n)) = ((n - 1 - b.val : ℕ) : ℂ) * f.1 g := by
      rw [ev_apply, AddMonoid.End.natCast_apply]
      simp
    rw [e, hb]; ring
  · rw [map_zero, add_zero]

theorem main : PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators → CapelliIdentityColumns → WeylRelationsUnderConjugation → TwistedCapelliIdentityOnGroup := by
  intro hp hc hl hT 𝕜 _ n f x g hf
  have hT' := hT _ n (X hp (𝕜 := 𝕜) (n := n)) (PartialDerivativeEnd hp) (mU hp hc x) (weylOperator₃ hp) fun i j =>
    AddMonoidHom.ext fun f => Subtype.ext (funext fun g => mul_left_comm _ _ _)
  have h := hl _ n _ _ hT'.1
  have h2 := congrArg (fun A => (A ⟨f, hf⟩ : SS hp 𝕜 n).1 g) h
  simp only [hT'.2, columnDet_units_conj] at h2
  rw [columnDet_apply_eq_sum_perm] at h2
  have h3 : ∀ B C : AddMonoid.End (SS hp 𝕜 n), ((B * C) ⟨f, hf⟩).1 g = (B (C ⟨f, hf⟩)).1 g := fun _ _ => rfl
  rw [h3, columnDet_coordinate_apply, conj_val, columnDet_partialDeriv_apply] at h2
  have h4 : capelli (MonoidHom.id _) (rA 𝕜 x + ((n : ℂ) - 1) / 2) f g =
      cc g.val.det * ((ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g))⁻¹ * partialDerivDet (fun y => ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt y) * f y) g) := by
    rw [← h2, capelli]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [foldr_val hp _ (fun b f y => elementaryLieDerivative (MonoidHom.id _) (σ b) b f y +
      if σ b = b then (rA 𝕜 x + ((n : ℂ) - 1) / 2 + ((n : ℂ) - 1) / 2 - b.val) * f y else 0)
      (fun b f => A_val hp hc x (σ b) b f)]
  rw [h4, mul_assoc, mul_assoc, mul_comm _ (ArchimedeanWhittaker.ch x (ArchimedeanWhittaker.dt g)),
    inv_mul_cancel_left₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _)]

end GeneralLinearForms.Proofs₂.CapelliDeterminantFormula
