import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryLevelPrimeToP
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryCompatibleSystems
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreFiniteFlat
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Contragredient
section
open scoped Matrix
open Matrix
noncomputable section
namespace TotallyRealModularity.EqualTracesConjugate
variable {K : Type} [Field K] {H : Type} [Group H]

lemma tr_sq (x : Matrix (Fin 2) (Fin 2) K) : (x * x).trace = x.trace ^ 2 - 2 * x.det := by
  simp only [trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two]; ring

lemma trace_diagonal_mul_fin_two (α β : K) (x : Matrix (Fin 2) (Fin 2) K) : (!![α, 0; 0, β] * x).trace = α * x 0 0 + β * x 1 1 := by
  simp [trace_fin_two, vecMul, dotProduct, Fin.sum_univ_two]

theorem exists_diagonal_conj_of_trace_eq {a b : H → Matrix (Fin 2) (Fin 2) K} (ma : ∀ x y, a (x * y) = a x * a y)
    (mb : ∀ x y, b (x * y) = b x * b y) (t : ∀ h, (a h).trace = (b h).trace) {g₁ g₂ : H} {α β : K} (hαβ : α ≠ β)
    (ha : a g₁ = !![α, 0; 0, β]) (hb : b g₁ = !![α, 0; 0, β]) (h01 : a g₂ 0 1 ≠ 0) (h10 : a g₂ 1 0 ≠ 0) :
    ∃ D : GL (Fin 2) K, ∀ h, b h * D.val = D.val * a h := by
  have hs : α - β ≠ 0 := sub_ne_zero.2 hαβ
  have d : ∀ h, a h 0 0 = b h 0 0 ∧ a h 1 1 = b h 1 1 := fun h => by
    have e1 := t h
    have e2 := t (g₁ * h)
    rw [ma, mb, ha, hb, trace_diagonal_mul_fin_two, trace_diagonal_mul_fin_two] at e2
    rw [trace_fin_two, trace_fin_two] at e1
    have e3 : (α - β) * (a h 0 0 - b h 0 0) = 0 := by linear_combination e2 - β * e1
    have e4 := (mul_eq_zero.1 e3).resolve_left hs
    exact ⟨sub_eq_zero.1 e4, by linear_combination e1 - e4⟩
  have o : ∀ x y, a x 0 1 * a y 1 0 = b x 0 1 * b y 1 0 := fun x y => by
    have e := (d (x * y)).1
    rw [ma, mb, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, (d x).1, (d y).1] at e
    exact add_left_cancel e
  have q := o g₂ g₂
  have hQ : b g₂ 0 1 ≠ 0 := fun e => mul_ne_zero h01 h10 (by rw [q, e, zero_mul])
  have hS : b g₂ 1 0 ≠ 0 := fun e => mul_ne_zero h01 h10 (by rw [q, e, mul_zero])
  have hδ : a g₂ 1 0 / b g₂ 1 0 ≠ 0 := div_ne_zero h10 hS
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![a g₂ 1 0 / b g₂ 1 0, 0; 0, 1] (by simpa [det_fin_two_of] using hδ),
    fun h => ?_⟩
  have o1 := o h g₂
  have o2 := o g₂ h
  have hq : b h 0 1 = a h 0 1 * (a g₂ 1 0 / b g₂ 1 0) := by field_simp; exact o1.symm
  have hr0 : a h 1 0 * b g₂ 1 0 = b h 1 0 * a g₂ 1 0 := mul_left_cancel₀ h01 (by
    linear_combination b g₂ 1 0 * o2 - b h 1 0 * q)
  have hr : b h 1 0 * (a g₂ 1 0 / b g₂ 1 0) = a h 1 0 := by field_simp; linear_combination -hr0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.mkOfDetNeZero, mul_apply, Fin.sum_univ_two, (d h).1, (d h).2, hq, hr, mul_comm]
  ring

theorem bn2 (two : (2 : K) ≠ 0) {a : H → Matrix (Fin 2) (Fin 2) K} {b : H → GL (Fin 2) K}
    (ma : ∀ x y, a (x * y) = a x * a y) (mb : ∀ x y, b (x * y) = b x * b y) (t : ∀ h, (a h).trace = (b h).val.trace)
    {g₁ g₂ : H} {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (ha : a g₁ = !![α, 0; 0, β])
    (h01 : a g₂ 0 1 ≠ 0) (h10 : a g₂ 1 0 ≠ 0) :
    ∃ X : GL (Fin 2) K, ∀ h, (b h).val = X.val * a h * X⁻¹.val := by
  let A : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![α, 0; 0, β] (by simp [det_fin_two_of, hα, hβ])
  have hA : A.val = !![α, 0; 0, β] := rfl
  have t1 : A.val.trace = (b g₁).val.trace := by rw [hA, ← ha]; exact t g₁
  have d1 : A.val.det = (b g₁).val.det := by
    have e := t (g₁ * g₁)
    rw [ma, mb, Units.val_mul, tr_sq, tr_sq, ha, ← hA, t1] at e
    exact mul_left_cancel₀ two (by linear_combination e * (-1 : K))
  obtain ⟨Z, hZ⟩ := EllipticTateModule.InertPlaceTraceZero.exists_conj_of_trace_eq_of_det_eq two A (b g₁) t1 d1 (Or.inl (by
    intro e
    rw [hA, trace_fin_two_of, det_fin_two_of] at e
    exact sub_ne_zero.2 hαβ (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination e))))
  have hb' : ∀ h, (Z⁻¹ * b h * Z).val = Z⁻¹.val * (b h).val * Z.val := fun h => by simp
  obtain ⟨D, hD⟩ := exists_diagonal_conj_of_trace_eq (a := a) (b := fun h => (Z⁻¹ * b h * Z).val) ma
    (fun x y => by
      show (Z⁻¹ * b (x * y) * Z).val = (Z⁻¹ * b x * Z).val * (Z⁻¹ * b y * Z).val
      rw [mb, ← Units.val_mul]; congr 1; group)
    (fun h => by
      rw [t h, hb', Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← Units.val_mul Z, mul_inv_cancel]
      simp)
    hαβ ha (by
      show (Z⁻¹ * b g₁ * Z).val = _
      rw [mul_assoc, hZ, ← mul_assoc, inv_mul_cancel, one_mul, hA]) h01 h10
  refine ⟨Z * D, fun h => ?_⟩
  have e2 : (b h).val * (Z * D).val = (Z * D).val * a h := calc
    (b h).val * (Z * D).val = Z.val * ((Z⁻¹ * b h * Z).val * D.val) := by
      simp only [Units.val_mul, ← Matrix.mul_assoc]
      rw [← Units.val_mul Z, mul_inv_cancel]; simp
    _ = Z.val * (D.val * a h) := by rw [hD h]
    _ = _ := by simp [Matrix.mul_assoc]
  calc (b h).val = (b h).val * ((Z * D).val * (Z * D)⁻¹.val) := by rw [← Units.val_mul, mul_inv_cancel]; simp
    _ = _ := by rw [← Matrix.mul_assoc, e2]

lemma exists_eq_smul_map_of_linear_relation {F : Type} [Field F] (i : F →+* K) {p q : F} (hpq : p ≠ 0 ∨ q ≠ 0) {y : Fin 2 → K} (hy : y ≠ 0)
    (e : i p * y 0 + i q * y 1 = 0) : ∃ (u : Fin 2 → F) (c : K), u ≠ 0 ∧ c ≠ 0 ∧ y = c • (fun j => i (u j)) := by
  have u0 : (![q, -p] : Fin 2 → F) ≠ 0 := fun z => by
    have z0 := congrFun z 0
    have z1 := congrFun z 1
    simp at z0 z1
    rcases hpq with h | h
    · exact h z1
    · exact h z0
  have fin : ∀ c : K, y = c • (fun j => i ((![q, -p] : Fin 2 → F) j)) →
      ∃ (u : Fin 2 → F) (c : K), u ≠ 0 ∧ c ≠ 0 ∧ y = c • (fun j => i (u j)) := fun c h =>
    ⟨_, c, u0, fun z => hy (by rw [h, z, zero_smul]), h⟩
  by_cases hq : q = 0
  · have hp : p ≠ 0 := hpq.resolve_right (by simpa using hq)
    have hi : i p ≠ 0 := (map_ne_zero i).2 hp
    refine fin (-y 1 / i p) (funext fun j => ?_)
    subst hq
    simp only [map_zero, zero_mul, add_zero, mul_eq_zero, hi, false_or] at e
    fin_cases j <;> simp [e]
    field_simp
  · have hi : i q ≠ 0 := (map_ne_zero i).2 hq
    refine fin (y 0 / i q) (funext fun j => ?_)
    fin_cases j
    · simp; field_simp
    · simp; field_simp; linear_combination e

theorem fix_line {F : Type} [Field F] (i : F →+* K) {M : Matrix (Fin 2) (Fin 2) F} (hM : M ≠ 1)
    {y : Fin 2 → K} (hy : y ≠ 0) (h : (M.map i) *ᵥ y = y) :
    ∃ (u : Fin 2 → F) (c : K), u ≠ 0 ∧ c ≠ 0 ∧ y = c • (fun j => i (u j)) := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, map_apply] at e0 e1
  by_cases c : M 0 0 - 1 ≠ 0 ∨ M 0 1 ≠ 0
  · exact exists_eq_smul_map_of_linear_relation i c hy (by rw [map_sub, map_one]; linear_combination e0)
  · have c2 : M 1 0 ≠ 0 ∨ M 1 1 - 1 ≠ 0 := by
      by_contra c3
      push Not at c c3
      exact hM (by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [sub_eq_zero.1 c.1, c.2, c3.1, sub_eq_zero.1 c3.2])
    exact exists_eq_smul_map_of_linear_relation i c2 hy (by rw [map_sub, map_one]; linear_combination e1)

theorem eig_down {F : Type} [Field F] (i : F →+* K) {M : Matrix (Fin 2) (Fin 2) F} {u : Fin 2 → F} (hu : u ≠ 0)
    {c : K} (h : (M.map i) *ᵥ (fun j => i (u j)) = c • (fun j => i (u j))) :
    ∃ t : F, i t = c ∧ M *ᵥ u = t • u := by
  have e : ∀ j, i ((M *ᵥ u) j) = c * i (u j) := fun j => by
    have := congrFun h j
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
  have hi : i (u j) ≠ 0 := (map_ne_zero i).2 hj
  have ht : i ((M *ᵥ u) j / u j) = c := by rw [map_div₀, e]; field_simp
  refine ⟨_, ht, funext fun m => i.injective ?_⟩
  rw [e, Pi.smul_apply, smul_eq_mul, map_mul, ht]

theorem row_ex {F : Type} [Field F] {u : Fin 2 → F} (hu : u ≠ 0) : ∃ X : GL (Fin 2) F, ∀ j, X.val 1 j = u j := by
  by_cases h : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun z => hu (funext fun j => by fin_cases j <;> simp [h, z])
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![1, 0; u 0, u 1] (by simpa [det_fin_two_of] using h1), fun j => ?_⟩
    fin_cases j <;> simp [GeneralLinearGroup.mkOfDetNeZero]
  · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![0, 1; u 0, u 1] (by simpa [det_fin_two_of] using h), fun j => ?_⟩
    fin_cases j <;> simp [GeneralLinearGroup.mkOfDetNeZero]

theorem row_tri {F : Type} [Field F] (X m : GL (Fin 2) F) {t : F}
    (h : (m.val)ᵀ *ᵥ (fun j => X.val 1 j) = t • (fun j => X.val 1 j)) :
    (X * m * X⁻¹).val 1 0 = 0 ∧ (X * m * X⁻¹).val 1 1 = t := by
  have r : ∀ j, (X.val * m.val) 1 j = t * X.val 1 j := fun j => by
    have := congrFun h j
    simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, ← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e : ∀ j, (X * m * X⁻¹).val 1 j = t * (1 : Matrix (Fin 2) (Fin 2) F) 1 j := fun j => by
    rw [Units.val_mul, Units.val_mul, mul_apply]
    simp only [r]
    rw [← (show X.val * X⁻¹.val = 1 by rw [← Units.val_mul, mul_inv_cancel]; rfl), mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  exact ⟨by simpa using e 0, by simpa using e 1⟩
end TotallyRealModularity.EqualTracesConjugate
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open EllipticTateModule (IsOpenKernelHom SplC)
noncomputable section
namespace TotallyRealModularity
def UniformUnramifiedFieldImplication : Prop := ShapeO → ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (r : Rep 2 (ZMod l)), l ≠ 2 → FiniteDimensional ℚ F →
  SplC l F → IsBigResidualCyclotomicDet F r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsOrdinaryDistinguished F P r) → IsPotentiallyPeuRamifiee F r
def FormOfRepresentationOverModel : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : Fld) [NumberField k] (σ : k ≃+* F)
  (π : Cusp k (Fin 2)), W2 π → ∃ φ : GT.G F → ℂ, IsForm φ ∧ ∀ (v : Pl F) (u : Pl k),
    (∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) → (π.loc u).Sph →
    IsSphericalHeckeEigenvector φ v ((√(q u) : ℝ) * (RamanujanSelberg.satR π u).sum)
def FormTOf : Prop := RamanujanSelberg.Tr → WeightTwoIffInfinitesimalCharacter → CentralCharacterFromSatake → ExistsSphericalFixedVector → PassageToParallelWeightTwo → FormOfRepresentationOverModel
structure NumberFieldGaloisModel (F : Type) [Field F] [NumberField F] (k : Fld) (σ : k ≃+* F) (τ : Qb ≃+* AlgebraicClosure F)
    (e : G → Γ F) : Prop where
  ext : ∀ x : k, τ x = algebraMap F _ (σ x)
  act : ∀ g ∈ Gal k, ∀ z, e g (τ z) = τ (g z)
def NumberFieldModelExists : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ k σ τ e, NumberFieldGaloisModel F k σ τ e
def Lat : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (ρ : Rep 2 (Ql l)) (r : Rep 2 (ZMod l)), 5 ≤ l → FiniteDimensional ℚ k →
  IsHom (Gal k) ρ → ContinuousOn (fun g => (ρ g).val) (Gal k) → IsOpenKernelHom (Gal k) r →
  (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, r g = s) → (∀ g ∈ Gal k, (ρ g).val.det = eps l g) →
  (∀ g ∈ Gal k, ‖(ρ g).val.trace - ((r g).val.trace.val : Ql l)‖ < 1) →
  IsBigResidualCyclotomicDet k r ∧ ∃ (R : Rep 2 (Ol l)) (Y : GL (Fin 2) (Ql l)), IsRep (Gal k) R ∧ DualRed (Gal k) R r ∧
    (∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val) ∧ ∀ P : Ideal Zb, ∀ X : GL (Fin 2) (Ql l),
      (∀ g ∈ loc k P, (X * ρ g * X⁻¹).val 1 0 = 0) → (∀ g ∈ Ine P ⊓ Gal k, (X * ρ g * X⁻¹).val 1 1 = 1) →
      (∃ g ∈ loc k P, ¬ ‖(X * ρ g * X⁻¹).val 1 1 ^ 2 - 1‖ < 1) → P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal k → IsOrdinaryDistinguished k P r
def SerreOf : Prop := LiftF → FontaineMazurRankTwo₂ → ShapeO → UniformUnramifiedFieldImplication → FormOfRepresentationOverModel → NumberFieldModelExists → SerreOrd
def FontaineMazurOrdImplication : Prop := OrdBox → FontaineMazurRankTwo₂ → ShapeO → UniformUnramifiedFieldImplication → FormOfRepresentationOverModel → NumberFieldModelExists → Lat → FontaineMazurOrd
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
noncomputable section
namespace TotallyRealModularity
def SphericalAtResidualPrime : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)) (π : Cusp F (Fin 2)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r → W2 π →
  (∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P
def SphLOf : Prop := ResidualPotentialModularityTotallyReal → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → TotallyRealAndCMFunctoriality.FunctorialityTheorems → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → CyclicBaseChange.Adj → TrEq → BcX → CuspCM → SphericalAtResidualPrime
def SerreLOf : Prop := LiftF → FontaineMazurRankTwo₂ → SphericalAtResidualPrime → ShapeO → UniformUnramifiedFieldImplication → FormOfRepresentationOverModel → NumberFieldModelExists → SerreOrdinaryLevelPrimeToP
def FontaineMazurOrdLatticeImplication : Prop := OrdBox → FontaineMazurRankTwo₂ → SphericalAtResidualPrime → ShapeO → UniformUnramifiedFieldImplication → FormOfRepresentationOverModel → NumberFieldModelExists → Lat → FontaineMazurOrdinaryLevelPrimeToP
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsOpenKernelHom SplC ez md Full normOfPlaceUnder IsQuadraticExtensionFld)
noncomputable section
namespace TotallyRealModularity
structure LatticeSystemMember {l : ℕ} [Fact l.Prime] (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]) :
    Prop where
  hom : IsHom (Gal k) ρ
  cont : ContinuousOn (fun g => (ρ g).val) (Gal k)
  det : ∀ g ∈ Gal k, (ρ g).val.det = ez l g
  frob : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → Unram k P ρ ∧
    ∀ φ, IsFrob k P φ → (((ρ φ).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a P)
  ord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ X : GL (Fin 2) ℤ_[l], (∀ g ∈ loc k P, (X * ρ g * X⁻¹).val 1 0 = 0) ∧
    ∀ g ∈ Ine P ⊓ Gal k, (X * ρ g * X⁻¹).val 1 1 = 1
def BigImageForLargePrime : Prop := ∀ (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), TR k → FiniteDimensional ℚ M →
  FiniteDimensional ℚ N → (∀ P, IsIntegral ℤ (a P)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + normOfPlaceUnder k P = 0 → ‖α‖ = √(normOfPlaceUnder k P)) →
  (¬ ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  (∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ ρ, LatticeSystemMember k M a B lam ρ) →
  ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b < l ∧ SplC l N ∧ SplC l k ∧ ∀ ρ, LatticeSystemMember k M a B lam ρ → Full k ρ
def OrdinaryCompatibleSystemImplication : Prop := FontaineMazurOrd → NumberFieldModelExists → BigImageForLargePrime → OrdinaryCompatibleSystemModular
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt TorIso Cen E₁ IsValuationRingOf SplC)
noncomputable section
namespace TotallyRealModularity
variable {l : ℕ} [Fact l.Prime]
def IsPeuRamifieeOnInertia₂ (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := ∃ (X : GL (Fin 2) (ZMod l)) (ζ y : Qb), IsPrimitiveRoot ζ l ∧
  (∀ O, IsValuationRingOf O P → O.valuation y = 1) ∧
  ∀ g ∈ Ine P, ∃ κ : ℕ, g y = ζ ^ κ * y ∧ (X * r g * X⁻¹).val = !![eb l g, (κ : ZMod l); 0, 1]
def HasLevelTwoFundamentalTrace (H : Subgroup G) (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := ∃ π : Qb, π ^ (l ^ 2 - 1) = l ∧ ∀ g ∈ H, ∀ O, IsValuationRingOf O P →
  O.valuation (((r g).val.trace.val : Qb) - (g π / π + (g π / π) ^ l)) < 1
def IsFlatOnInertia (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := IsPeuRamifieeOnInertia₂ P r ∨ HasLevelTwoFundamentalTrace (Ine P) P r
def Fl (K : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop :=
  Peu K P r ∨ (loc K P ≤ Gal (cyc (l ^ 2 - 1)) ∧ HasLevelTwoFundamentalTrace (loc K P) P r)
def IsPotentiallyFlat (F : Fld) (r : Rep 2 (ZMod l)) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ K : Fld, F ≤ K → FiniteDimensional ℚ K → Ine P ≤ Gal K →
    loc K P ≤ Gal N → Fl K P r
def ShapeF : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (r : Rep 2 (ZMod l)), 5 ≤ l → FiniteDimensional ℚ F → UnramIn l F →
  IsOpenKernelHom (Gal F) r → (∀ g ∈ Gal F, (r g).val.det = eb l g) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsFlatOnInertia P r) → IsPotentiallyFlat F r
def CurveA2 : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime], C < l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = eb l g) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal N ∧ Fl F P r) →
  (∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r) →
  ∃ (F' : Fld) (A : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A ∧ TorIso F' (Gal F') A r ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A (g • P) a) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a
def ResidualPotentialModularityFlat : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N₀ X : Fld) (ι : Ql l ≃+* ℂ) (r : Rep 2 (ZMod l)) (B₀ : Finset ℕ),
  TR F → C < l → UnramIn l F → IsBigResidualCyclotomicDet F r → IsPotentiallyFlat F r → l ∉ B₀ → FiniteDimensional ℚ N₀ → FiniteDimensional ℚ X →
  GalOver F X → ∃ (K E₀ : Fld) (_ : NumberField K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)), PotentialModularityDatum ι F K E₀ U r π ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∈ U) ∧ (∀ P ∈ U, loc K P ≤ Gal N₀) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B (K ⊔ E₀) X
def ResidualPotModularityFlatImplication : Prop := CurveA2 → ModularityTotallyRealSubfields → IwahoriLevelBaseChange → UnramifiedExtensionKeepsSLTwo → SplitAbsorbingFieldTower → IntersectionSolubleTotallyReal₂ → CMCurveTorsionFieldSoluble → ChebotarevDegreeOne₂ → GoodModelsExist → ResidualPotentialModularityFlat
def FontaineMazurFlatLevelPrimeToL : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyFlat F r → ∃ π : Cusp F (Fin 2), W2 π ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) ∧
    ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def FontaineMazurFlatImplication : Prop := ResidualPotentialModularityFlat → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → DisjointFieldsGaloisDescent → SolubleDescentTotallyReal → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.Adj → TrEq → BcX → CuspCM → FontaineMazurFlatLevelPrimeToL
def LocalCrystallineLiftSplit : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsOpenKernelHom (loc F P) r →
  (∀ g ∈ loc F P, (r g).val.det = eb l g) → IsFlatOnInertia P r →
  (∃ σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r), PadicHodge.D.cris 2 l F P σ ∧ PadicHodge.D.dR 2 l F P σ (PolarisedDeformation.eta l 2)) ∧
  ∀ σ ∈ Lifts (loc F P) (KhareWintenbergerLifts.dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → ∀ g ∈ Ine P, eps l g * (gen σ g).val.det = 1
def CrystallineReductionFlat : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsRep (loc F P) R → IsOpenKernelHom (loc F P) r →
  (∀ g ∈ loc F P, (r g).val.det = eb l g) → DualRed (loc F P) R r → TameTaylorWilesSystems.Box 2 1 F P R → IsFlatOnInertia P r
def LiftF2 : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (r : Rep 2 (ZMod l)), TR F → C < l → SplC l F →
  IsBigResidualCyclotomicDet F r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsFlatOnInertia P r) → ∃ R, CrystallineLiftDatum F R r
def FontaineMazurCrystalline : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → SplC l F → CrystallineLiftDatum F R r → IsModularWeightTwo (F := F) ι R
def FontaineMazurCrystallineImplication : Prop := FontaineMazurFlatLevelPrimeToL → CrystallineReductionFlat → ShapeF → FontaineMazurCrystalline
def SerreFOf : Prop := LiftF2 → FontaineMazurFlatLevelPrimeToL → ShapeF → FormOfRepresentationOverModel → NumberFieldModelExists → SerreFlat
end TotallyRealModularity
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Matrix
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.EqualTracesConjugate
variable {l : ℕ} [Fact l.Prime]

def io (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l :=
  letI : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  ZMod.castHom (dvd_refl l) (kl l)

def IsIntegralWithReduction (x : Ql l) (b : ZMod l) : Prop := ∃ h : x ∈ Ol l, residue (Ol l) ⟨x, h⟩ = io l b

lemma cg_val {y : Ol l} {b : ZMod l} (h : residue (Ol l) y = io l b) : IsIntegralWithReduction (y : Ql l) b := ⟨y.2, h⟩
lemma IsIntegralWithReduction.res {y : Ol l} {b : ZMod l} (h : IsIntegralWithReduction (y : Ql l) b) : residue (Ol l) y = io l b := h.2

lemma IsIntegralWithReduction.add {x y : Ql l} {a b : ZMod l} (h : IsIntegralWithReduction x a) (h' : IsIntegralWithReduction y b) : IsIntegralWithReduction (x + y) (a + b) := by
  obtain ⟨p, e⟩ := h
  obtain ⟨q, f⟩ := h'
  exact ⟨add_mem p q, by rw [map_add, ← e, ← f, ← map_add]; rfl⟩
lemma IsIntegralWithReduction.mul {x y : Ql l} {a b : ZMod l} (h : IsIntegralWithReduction x a) (h' : IsIntegralWithReduction y b) : IsIntegralWithReduction (x * y) (a * b) := by
  obtain ⟨p, e⟩ := h
  obtain ⟨q, f⟩ := h'
  exact ⟨mul_mem p q, by rw [map_mul, ← e, ← f, ← map_mul]; rfl⟩
lemma IsIntegralWithReduction.neg {x : Ql l} {a : ZMod l} (h : IsIntegralWithReduction x a) : IsIntegralWithReduction (-x) (-a) := by
  obtain ⟨p, e⟩ := h
  exact ⟨neg_mem p, by rw [map_neg, ← e, ← map_neg]; rfl⟩
lemma IsIntegralWithReduction.inj {x : Ql l} {a b : ZMod l} (h : IsIntegralWithReduction x a) (h' : IsIntegralWithReduction x b) : a = b := by
  obtain ⟨p, e⟩ := h
  obtain ⟨q, f⟩ := h'
  exact (io l).injective (e.symm.trans f)
lemma cg_nat (n : ℕ) : IsIntegralWithReduction (n : Ql l) (n : ZMod l) := ⟨natCast_mem _ n, by
  have e : (⟨(n : Ql l), natCast_mem _ n⟩ : Ol l) = (n : Ol l) := Subtype.ext (by simp)
  rw [e, map_natCast, map_natCast]⟩
lemma IsIntegralWithReduction.inv {x : Ql l} {a : ZMod l} (h : IsIntegralWithReduction x a) (ha : a ≠ 0) : IsIntegralWithReduction x⁻¹ a⁻¹ := by
  obtain ⟨p, e⟩ := h
  have h1 : residue (Ol l) ⟨x, p⟩ ≠ 0 := by rw [e]; exact (map_ne_zero _).2 ha
  obtain ⟨y, hy⟩ := (residue_ne_zero_iff_isUnit _).1 h1 |>.exists_right_inv
  have e1 : x * (y : Ql l) = 1 := congrArg Subtype.val hy
  have e2 : (y : Ql l) = x⁻¹ := eq_inv_of_mul_eq_one_right e1
  rw [← e2]
  refine cg_val ?_
  have e3 := congrArg (residue (Ol l)) hy
  rw [map_mul, map_one, e] at e3
  have e4 : io l a * io l a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  exact mul_left_cancel₀ ((map_ne_zero _).2 ha) (e3.trans e4.symm)

lemma cg_norm {x : Ql l} {b : ZMod l} (h : ‖x - (b.val : Ql l)‖ < 1) : IsIntegralWithReduction x b := by
  have hn : (b.val : Ql l) ∈ Ol l := natCast_mem _ _
  have hx : x ∈ Ol l := by
    have e : x = (x - (b.val : Ql l)) + b.val := by ring
    refine mem_padicClosureIntegers_iff_norm_le_one₂.2 ?_
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.le (mem_padicClosureIntegers_iff_norm_le_one₂.1 hn))
  have hr : residue (Ol l) ⟨x - b.val, sub_mem hx hn⟩ = 0 := res_iff.2 h
  have e1 : (⟨x - b.val, sub_mem hx hn⟩ : Ol l) = ⟨x, hx⟩ - ⟨b.val, hn⟩ := rfl
  rw [e1, map_sub, sub_eq_zero] at hr
  refine ⟨hx, hr.trans ?_⟩
  have := (cg_nat (l := l) b.val).2
  simpa using this

lemma cg_eps (g : G) : IsIntegralWithReduction (eps l g) (eb l g) := by
  refine cg_norm ?_
  have h := PadicInt.toZMod_spec (EllipticTateModule.ez l g : ℤ_[l])
  rw [← ZMod.natCast_val, mem_maximalIdeal, PadicInt.mem_nonunits] at h
  have e : eps l g - ((eb l g).val : Ql l) =
      algebraMap ℚ_[l] (Ql l) ((((EllipticTateModule.ez l g : ℤ_[l]) - (((PadicInt.toZMod (EllipticTateModule.ez l g : ℤ_[l]) : ZMod l).val : ℕ) : ℤ_[l]) : ℤ_[l])) : ℚ_[l]) := by
    simp only [PadicInt.coe_sub, map_sub, PadicInt.coe_natCast, map_natCast]
    rfl
  rw [e, PadicAlgCl.norm_extends]
  exact h

section
variable {H : Subgroup G} 

lemma hom_inv {A : Type} [Group A] {r : G → A} (h : IsHom H r) {g : G} (hg : g ∈ H) : r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := EllipticTateModule.InertPlaceTraceZero.hom_one h
  have := h g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact (inv_eq_of_mul_eq_one_right this.symm).symm

lemma trace_sq_sub_trace_mul_self (x : Matrix (Fin 2) (Fin 2) (Ql l)) : x.trace ^ 2 - (x * x).trace = 2 * x.det := by
  rw [tr_sq]; ring
lemma trace_sq_sub_trace_mul_self_zmod (x : Matrix (Fin 2) (Fin 2) (ZMod l)) : x.trace ^ 2 - (x * x).trace = 2 * x.det := by
  rw [tr_sq]; ring

variable {ρ : Rep 2 (Ql l)} {r : Rep 2 (ZMod l)}

lemma two_ne (hl : 5 ≤ l) : (2 : ZMod l) ≠ 0 := fun e => by
  have : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast e
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
lemma three_ne (hl : 5 ≤ l) : (3 : ZMod l) ≠ 0 := fun e => by
  have : ((3 : ℕ) : ZMod l) = 0 := by exact_mod_cast e
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem cg_det (hl : 5 ≤ l) (hρ : IsHom H ρ) (hr : IsHom H r)
    (t : ∀ g ∈ H, ‖(ρ g).val.trace - ((r g).val.trace.val : Ql l)‖ < 1) {g : G} (hg : g ∈ H) :
    IsIntegralWithReduction (ρ g).val.det (r g).val.det := by
  have a := cg_norm (t g hg)
  have b := cg_norm (t _ (mul_mem hg hg))
  rw [hρ g hg g hg, hr g hg g hg, Units.val_mul, Units.val_mul] at b
  have c := (a.mul a).add b.neg
  have c2 : IsIntegralWithReduction (2 : Ql l) 2 := by simpa using cg_nat (l := l) 2
  have d := (c2.inv (two_ne hl)).mul c
  have e1 : (2 : Ql l)⁻¹ * ((ρ g).val.trace * (ρ g).val.trace + -((ρ g).val * (ρ g).val).trace) = (ρ g).val.det := by
    rw [inv_mul_eq_iff_eq_mul₀ (by norm_num)]
    linear_combination trace_sq_sub_trace_mul_self (ρ g).val
  have e2 : (2 : ZMod l)⁻¹ * ((r g).val.trace * (r g).val.trace + -((r g).val * (r g).val).trace) = (r g).val.det := by
    rw [inv_mul_eq_iff_eq_mul₀ (two_ne hl)]
    linear_combination trace_sq_sub_trace_mul_self_zmod (r g).val
  rwa [e1, e2] at d

theorem det_r (hl : 5 ≤ l) (hρ : IsHom H ρ) (hr : IsHom H r)
    (t : ∀ g ∈ H, ‖(ρ g).val.trace - ((r g).val.trace.val : Ql l)‖ < 1)
    (d : ∀ g ∈ H, (ρ g).val.det = eps l g) {g : G} (hg : g ∈ H) : (r g).val.det = eb l g := by
  have := cg_det hl hρ hr t hg
  rw [d g hg] at this
  exact this.inj (cg_eps g)

lemma dual_ex (full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ H, r g = s) {a b c d : ZMod l}
    (h : a * d - b * c = 1) : ∃ g ∈ H, ((r g)⁻¹.val)ᵀ = !![a, b; c, d] := by
  have h1 : (!![d, -c; -b, a] : Matrix (Fin 2) (Fin 2) (ZMod l)).det = 1 := by
    rw [det_fin_two_of]; linear_combination h
  obtain ⟨g, hg, e⟩ := full (GeneralLinearGroup.mkOfDetNeZero _ (by rw [h1]; exact one_ne_zero)) h1
  refine ⟨g, hg, ?_⟩
  have e1 : (r g)⁻¹.val = !![a, c; b, d] := Units.inv_eq_of_mul_eq_one_right (by
    rw [e]
    show !![d, -c; -b, a] * !![a, c; b, d] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> first | linear_combination h | ring)
  rw [e1]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem dual_red (hl : 5 ≤ l) (hρ : IsHom H ρ) (hr : IsHom H r)
    (t : ∀ g ∈ H, ‖(ρ g).val.trace - ((r g).val.trace.val : Ql l)‖ < 1)
    (full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ H, r g = s) {R : Rep 2 (Ol l)} (hR : IsHom H R)
    {Y : GL (Fin 2) (Ql l)} (hY : ∀ g ∈ H, (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val) :
    ∃ X : GL (Fin 2) (kl l), ∀ g ∈ H, (red R g).val = X.val * (((r g)⁻¹.val)ᵀ).map (io l) * X⁻¹.val := by
  have two' : (2 : kl l) ≠ 0 := by
    have := (map_ne_zero (io l)).2 (two_ne hl)
    rwa [map_ofNat] at this
  have n2 := two_ne hl
  obtain ⟨g₁, m₁, e₁⟩ := dual_ex (H := H) (r := r) full (a := 2) (b := 0) (c := 0) (d := 2⁻¹) (by
    simp [mul_inv_cancel₀ n2])
  obtain ⟨g₂, m₂, e₂⟩ := dual_ex (H := H) (r := r) full (a := 1) (b := 1) (c := 1) (d := 2) (by ring)
  have hne : io l 2 ≠ io l 2⁻¹ := fun e => by
    have e3 := (io l).injective e
    have e4 : (2 : ZMod l) * 2 = 1 := by
      nth_rw 2 [e3]; exact mul_inv_cancel₀ n2
    exact three_ne hl (by linear_combination e4)
  have ht : ∀ h : H, ((((r h)⁻¹.val)ᵀ).map (io l)).trace = (red R h).val.trace := fun h => by
    have hh := h.2
    have a1 : IsIntegralWithReduction (gen R h).val.trace ((r h)⁻¹.val.trace) := by
      rw [hY _ hh, trace_units_conj, trace_transpose, ← hom_inv hρ hh, ← hom_inv hr hh]
      exact cg_norm (t _ (inv_mem hh))
    have e1 : (gen R h).val.trace = ((R h).val.trace : Ol l) := by
      simp [gen, trace_fin_two]
    rw [e1] at a1
    have e2 : (red R h).val.trace = residue (Ol l) (R h).val.trace := by
      simp [red, trace_fin_two]
    rw [e2, a1.res]
    simp [trace_fin_two]
  obtain ⟨X, hX⟩ := bn2 (H := H) (a := fun h => (((r h)⁻¹.val)ᵀ).map (io l)) (b := fun h => red R h) two'
    (fun x y => by
      show (((r (x.1 * y.1))⁻¹.val)ᵀ).map (io l) = _
      rw [hr _ x.2 _ y.2, _root_.mul_inv_rev, Units.val_mul, transpose_mul, Matrix.map_mul])
    (fun x y => by
      show red R (x.1 * y.1) = _
      simp only [red]
      rw [hR _ x.2 _ y.2, map_mul])
    ht (g₁ := ⟨g₁, m₁⟩) (g₂ := ⟨g₂, m₂⟩) (α := io l 2) (β := io l 2⁻¹)
    ((map_ne_zero _).2 n2) ((map_ne_zero _).2 (inv_ne_zero n2)) hne
    (by
      show (((r g₁)⁻¹.val)ᵀ).map (io l) = _
      rw [e₁]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by
      show ((((r g₂)⁻¹.val)ᵀ).map (io l)) 0 1 ≠ 0
      rw [e₂]; simp)
    (by
      show ((((r g₂)⁻¹.val)ᵀ).map (io l)) 1 0 ≠ 0
      rw [e₂]; simp)
  exact ⟨X, fun g hg => hX ⟨g, hg⟩⟩
end
end TotallyRealModularity.EqualTracesConjugate
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Matrix
noncomputable section
namespace TotallyRealModularity.EqualTracesConjugate
variable {l : ℕ} [Fact l.Prime]

theorem prim {H : Subgroup G} {R : Rep 2 (Ol l)} {w : Fin 2 → Ql l} (hw : w ≠ 0) {e : G → Ql l}
    (h : ∀ g ∈ H, (gen R g).val *ᵥ w = e g • w) : ∃ wb : Fin 2 → kl l, wb ≠ 0 ∧ ∀ g ∈ H, ∃ m : e g ∈ Ol l,
      (red R g).val *ᵥ wb = residue (Ol l) ⟨e g, m⟩ • wb := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => ‖w i‖
  have h0 : w j ≠ 0 := fun z => hw (funext fun i => by
    have := hj i
    rw [z, norm_zero] at this
    exact norm_le_zero_iff.1 this)
  have hv : ∀ i, (w j)⁻¹ * w i ∈ Ol l := fun i => mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hj i) (norm_nonneg _))
  let v : Fin 2 → Ol l := fun i => ⟨(w j)⁻¹ * w i, hv i⟩
  have vj : v j = 1 := Subtype.ext (inv_mul_cancel₀ h0)
  have key : ∀ g ∈ H, ∀ i, ((((R g).val *ᵥ v) i : Ol l) : Ql l) = e g * (v i : Ql l) := fun g hg i => by
    have t : ((R g).val i 0 : Ql l) * w 0 + ((R g).val i 1 : Ql l) * w 1 = e g * w i := by
      simpa [gen, mulVec, dotProduct, Fin.sum_univ_two] using congrFun (h g hg) i
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    show ((R g).val i 0 : Ql l) * ((w j)⁻¹ * w 0) + ((R g).val i 1 : Ql l) * ((w j)⁻¹ * w 1) = e g * ((w j)⁻¹ * w i)
    linear_combination (w j)⁻¹ * t
  refine ⟨fun i => residue (Ol l) (v i), fun z => ?_, fun g hg => ?_⟩
  · have := congrFun z j
    simp [vj] at this
  · have hm : e g ∈ Ol l := by
      have := key g hg j
      rw [vj] at this
      simp only [OneMemClass.coe_one, mul_one] at this
      rw [← this]
      exact Subtype.property _
    refine ⟨hm, funext fun i => ?_⟩
    have e1 : (R g).val *ᵥ v = (⟨e g, hm⟩ : Ol l) • v := funext fun i => Subtype.ext (key g hg i)
    have e2 := congrArg (residue (Ol l)) (congrFun e1 i)
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_add, map_mul] at e2 ⊢
    exact e2

lemma norm_d {x : Ol l} {d : Ql l} (hd : (x : Ql l) = d⁻¹) (h : residue (Ol l) x ^ 2 = 1) : ‖d ^ 2 - 1‖ < 1 := by
  have h1 : residue (Ol l) (x ^ 2 - 1) = 0 := by rw [map_sub, map_pow, h, map_one, sub_self]
  have h2 : ‖(((x ^ 2 - 1 : Ol l)) : Ql l)‖ < 1 := res_iff.1 h1
  have hx0 : residue (Ol l) x ≠ 0 := fun z => by simp [z] at h
  have h3 : ¬ ‖(x : Ql l)‖ < 1 := fun z => hx0 (res_iff.2 z)
  have h4 : ‖(x : Ql l)‖ = 1 := le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2) (not_lt.1 h3)
  have hd0 : d ≠ 0 := fun z => by simp [hd, z] at h4
  have h5 : ‖d‖ = 1 := by rw [hd, norm_inv, inv_eq_one] at h4; exact h4
  have e : d ^ 2 - 1 = - (d ^ 2 * (((x ^ 2 - 1 : Ol l)) : Ql l)) := by
    simp only [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, OneMemClass.coe_one, hd]
    field_simp
    ring
  rw [e, norm_neg, norm_mul, norm_pow, h5]
  simpa using h2

section
variable {k : Fld} {ρ : Rep 2 (Ql l)} {r : Rep 2 (ZMod l)} {R : Rep 2 (Ol l)} {Y T : GL (Fin 2) (Ql l)}
  {X : GL (Fin 2) (kl l)} {P : Ideal Zb}

lemma mv_ne (Z : GL (Fin 2) (Ql l)) {v : Fin 2 → Ql l} (h : v ≠ 0) : Z.val *ᵥ v ≠ 0 := fun z => h (by
  have e : Z⁻¹.val *ᵥ (Z.val *ᵥ v) = v := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp
  rw [← e, z, mulVec_zero])
lemma mv_ne' (Z : GL (Fin 2) (kl l)) {v : Fin 2 → kl l} (h : v ≠ 0) : Z.val *ᵥ v ≠ 0 := fun z => h (by
  have e : Z⁻¹.val *ᵥ (Z.val *ᵥ v) = v := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp
  rw [← e, z, mulVec_zero])

lemma row_ne (T : GL (Fin 2) (Ql l)) : (fun j => T.val 1 j) ≠ 0 := fun z => by
  have e : (T.val * T⁻¹.val) 1 1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [mul_apply] at e
  simp [congrFun z] at e

lemma row_eig {m : GL (Fin 2) (Ql l)} (h : (T * m * T⁻¹).val 1 0 = 0) :
    (T * m * T⁻¹).val 1 1 ≠ 0 ∧ ((m⁻¹.val)ᵀ) *ᵥ (fun j => T.val 1 j) = ((T * m * T⁻¹).val 1 1)⁻¹ • fun j => T.val 1 j := by
  have hr := row_ne T
  have e1 : ∀ j, (T.val * m.val) 1 j = (T * m * T⁻¹).val 1 1 * T.val 1 j := fun j => by
    have e : T.val * m.val = (T * m * T⁻¹).val * T.val := by
      rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
    rw [e, mul_apply, Fin.sum_univ_two, h, zero_mul, zero_add]
  have a : (m.val)ᵀ *ᵥ (fun j => T.val 1 j) = (T * m * T⁻¹).val 1 1 • fun j => T.val 1 j := funext fun j => by
    have := e1 j
    rw [mul_apply] at this
    simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have b : ((m⁻¹.val)ᵀ) *ᵥ ((m.val)ᵀ *ᵥ (fun j => T.val 1 j)) = fun j => T.val 1 j := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rw [a, mulVec_smul] at b
  have h0 : (T * m * T⁻¹).val 1 1 ≠ 0 := fun z => hr (by rw [← b, z, zero_smul])
  refine ⟨h0, ?_⟩
  nth_rw 2 [← b]
  rw [smul_smul, inv_mul_cancel₀ h0, one_smul]

theorem ord_of (hl : 5 ≤ l) (dr : ∀ g ∈ Gal k, (r g).val.det = eb l g)
    (hY : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val)
    (hX : ∀ g ∈ Gal k, (red R g).val = X.val * (((r g)⁻¹.val)ᵀ).map (io l) * X⁻¹.val)
    (h1 : ∀ g ∈ loc k P, (T * ρ g * T⁻¹).val 1 0 = 0) (h2 : ∀ g ∈ Ine P ⊓ Gal k, (T * ρ g * T⁻¹).val 1 1 = 1)
    (h3 : ∃ g ∈ loc k P, ¬ ‖(T * ρ g * T⁻¹).val 1 1 ^ 2 - 1‖ < 1) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P)
    (hI : Ine P ≤ Gal k) : IsOrdinaryDistinguished k P r := by
  have lk : ∀ {g}, g ∈ loc k P → g ∈ Gal k := fun h => h.2
  have hw := mv_ne Y (row_ne T)
  have he : ∀ g ∈ loc k P, (gen R g).val *ᵥ (Y.val *ᵥ (fun j => T.val 1 j)) =
      ((T * ρ g * T⁻¹).val 1 1)⁻¹ • (Y.val *ᵥ (fun j => T.val 1 j)) := fun g hg => by
    have e : Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val * Y.val = Y.val * ((ρ g)⁻¹.val)ᵀ := by
      rw [Matrix.mul_assoc, ← Units.val_mul Y⁻¹, inv_mul_cancel]; simp
    rw [hY g (lk hg), mulVec_mulVec, e, ← mulVec_mulVec, (row_eig (h1 g hg)).2, mulVec_smul]
  obtain ⟨wb, w0, hb⟩ := prim (e := fun g => ((T * ρ g * T⁻¹).val 1 1)⁻¹) hw he
  have y0 := mv_ne' X⁻¹ w0
  have hN : ∀ g ∈ loc k P, ∃ m : ((T * ρ g * T⁻¹).val 1 1)⁻¹ ∈ Ol l, residue (Ol l) ⟨_, m⟩ ≠ 0 ∧
      (((r g).val)ᵀ.map (io l)) *ᵥ (X⁻¹.val *ᵥ wb) = (residue (Ol l) ⟨_, m⟩)⁻¹ • (X⁻¹.val *ᵥ wb) := fun g hg => by
    obtain ⟨m, e⟩ := hb g hg
    refine ⟨m, ?_⟩
    generalize residue (Ol l) ⟨_, m⟩ = c at e
    have a1 : ((((r g)⁻¹.val)ᵀ).map (io l)) *ᵥ (X⁻¹.val *ᵥ wb) = c • (X⁻¹.val *ᵥ wb) := by
      have e2 := congrArg (X⁻¹.val *ᵥ ·) e
      simp only [mulVec_smul] at e2
      rw [hX g (lk hg), mulVec_mulVec] at e2
      have e3 : X⁻¹.val * (X.val * (((r g)⁻¹.val)ᵀ).map (io l) * X⁻¹.val) = (((r g)⁻¹.val)ᵀ).map (io l) * X⁻¹.val := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      rw [e3, ← mulVec_mulVec] at e2
      exact e2
    have a2 : (((r g).val)ᵀ.map (io l)) * ((((r g)⁻¹.val)ᵀ).map (io l)) = 1 := by
      rw [← Matrix.map_mul, ← transpose_mul, ← Units.val_mul, inv_mul_cancel]; simp
    have a3 : c • ((((r g).val)ᵀ.map (io l)) *ᵥ (X⁻¹.val *ᵥ wb)) = X⁻¹.val *ᵥ wb := by
      rw [← mulVec_smul, ← a1, mulVec_mulVec, a2, one_mulVec]
    have c0 : c ≠ 0 := fun z => y0 (by rw [← a3, z, zero_smul])
    refine ⟨c0, ?_⟩
    nth_rw 2 [← a3]
    rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  obtain ⟨g₀, i₀, z₀⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hlP (-1)
  have m₀ : g₀ ∈ loc k P := ⟨Ine_le_Dec P i₀, hI i₀⟩
  have e₀ : eb l g₀ = -1 := by simp [eb, z₀, EllipticTateModule.um]
  have d₀ := h2 g₀ ⟨i₀, hI i₀⟩
  obtain ⟨m₁, -, n₀⟩ := hN g₀ m₀
  have r₀ : residue (Ol l) ⟨_, m₁⟩ = 1 := by
    have : (⟨_, m₁⟩ : Ol l) = 1 := Subtype.ext (by simp [d₀])
    rw [this, map_one]
  rw [r₀, inv_one, one_smul] at n₀
  have hM : ((r g₀).val)ᵀ ≠ 1 := fun z => by
    have e1 : (r g₀).val = 1 := by simpa using congrArg transpose z
    have e2 := dr g₀ (hI i₀)
    rw [e1, det_one, e₀] at e2
    exact two_ne hl (by linear_combination e2)
  obtain ⟨u, c₀, u0, c0, yu⟩ := fix_line (io l) hM y0 n₀
  obtain ⟨Z, hZ⟩ := row_ex u0
  have K : ∀ g ∈ loc k P, ∃ (m : ((T * ρ g * T⁻¹).val 1 1)⁻¹ ∈ Ol l) (t : ZMod l), residue (Ol l) ⟨_, m⟩ * io l t = 1 ∧
      (Z * r g * Z⁻¹).val 1 0 = 0 ∧ (Z * r g * Z⁻¹).val 1 1 = t := fun g hg => by
    obtain ⟨m, c1, e⟩ := hN g hg
    rw [yu, mulVec_smul, smul_comm] at e
    obtain ⟨t, ht, hu⟩ := eig_down (io l) (M := ((r g).val)ᵀ) u0 (smul_right_injective _ c0 e)
    have := row_tri Z (r g) (t := t) (by rw [show (fun j => Z.val 1 j) = u from funext hZ]; exact hu)
    exact ⟨m, t, by rw [ht, mul_inv_cancel₀ c1], this.1, this.2⟩
  refine ⟨Z, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · obtain ⟨m, t, -, a, -⟩ := K g hg
    exact a
  · obtain ⟨m, t, a, -, b⟩ := K g ⟨Ine_le_Dec P hg.1, hg.2⟩
    have : (⟨_, m⟩ : Ol l) = 1 := Subtype.ext (by simp [h2 g hg])
    rw [this, map_one, one_mul] at a
    rw [b]
    exact (io l).injective (by rw [a, map_one])
  · obtain ⟨g, hg, hn⟩ := h3
    obtain ⟨m, t, a, -, b⟩ := K g hg
    refine ⟨g, hg, fun z => hn (norm_d (x := ⟨_, m⟩) rfl ?_)⟩
    rw [b] at z
    have z2 : io l t ^ 2 = 1 := by rw [← map_pow, z, map_one]
    calc residue (Ol l) ⟨_, m⟩ ^ 2 = (residue (Ol l) ⟨_, m⟩ * io l t) ^ 2 := by rw [mul_pow, z2, mul_one]
      _ = 1 := by rw [a, one_pow]
end
end TotallyRealModularity.EqualTracesConjugate

namespace TotallyRealModularity
variable {l : ℕ} [Fact l.Prime]

lemma EqualTracesConjugate.rep_dual {H : Subgroup G} {ρ : Rep 2 (Ql l)} (hρ : AutomorphicRepresentationsGL.IsRepQ H ρ) : AutomorphicRepresentationsGL.IsRepQ H (AutomorphicRepresentationsGL.dualRep₂ ρ) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, AutomorphicRepresentationsGL.dualRep_val, AutomorphicRepresentationsGL.dualRep_val, AutomorphicRepresentationsGL.dualRep_val, hρ.1 a ha b hb, _root_.mul_inv_rev,
      Units.val_mul, Matrix.transpose_mul]
  · have e : ∀ g ∈ H, (AutomorphicRepresentationsGL.dualRep₂ ρ g).val = (ρ g⁻¹).valᵀ := fun g hg => by
      rw [AutomorphicRepresentationsGL.dualRep_val, EqualTracesConjugate.hom_inv hρ.1 hg]
    refine ContinuousOn.congr ?_ e
    exact (continuous_id.matrix_transpose).comp_continuousOn
      (hρ.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg)

theorem lat : Lat := fun l _ k ρ r hl fd hρ hc hfz full hdet ht => by
  have hr := hfz.1
  have dr : ∀ g ∈ Gal k, (r g).val.det = eb l g := fun g hg => EqualTracesConjugate.det_r hl hρ hr ht hdet hg
  refine ⟨⟨hfz, dr, full⟩, ?_⟩
  obtain ⟨R, hR, Y, hY⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.lat 2 l k fd).1 (AutomorphicRepresentationsGL.dualRep₂ ρ) (EqualTracesConjugate.rep_dual ⟨hρ, hc⟩)
  have hY' : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ g)⁻¹.val)ᵀ * Y⁻¹.val := fun g hg => by
    rw [hY g hg, Units.val_mul, Units.val_mul, AutomorphicRepresentationsGL.dualRep_val]
  obtain ⟨X, hX⟩ := EqualTracesConjugate.dual_red hl hρ hr ht full hR.1 hY'
  exact ⟨R, Y, hR, ⟨EqualTracesConjugate.io l, X, hX⟩, hY', fun P T h1 h2 h3 hP hlP hI => EqualTracesConjugate.ord_of hl dr hY' hX h1 h2 h3 hP hlP hI⟩
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Se
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem h_of (M : NumberFieldGaloisModel F k σ τ e) (a : F) :
    τ.symm (algebraMap F (AlgebraicClosure F) a) = algebraMap k Qb (σ.symm a) := by
  rw [RingEquiv.symm_apply_eq]
  have := M.ext (σ.symm a)
  simpa using this.symm

def Tm (M : NumberFieldGaloisModel F k σ τ e) : Γ F →* G := HilbertGaloisRepresentation.ContragredientRepresentation.T σ.symm τ.symm (h_of M)

theorem galoisTransport_apply (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) (x : Qb) : Tm M γ x = τ.symm (γ (τ x)) := rfl
theorem galoisTransport_mem (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) : Tm M γ ∈ Gal k := HilbertGaloisRepresentation.ContragredientRepresentation.T_mem _ _ _ γ

theorem e_T (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) : e (Tm M γ) = γ := by
  ext z
  have := M.act _ (galoisTransport_mem M γ) (τ.symm z)
  rw [RingEquiv.apply_symm_apply, galoisTransport_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at this
  exact this

theorem T_e (M : NumberFieldGaloisModel F k σ τ e) {g : G} (hg : g ∈ Gal k) : Tm M (e g) = g := by
  ext x
  rw [galoisTransport_apply, M.act g hg, RingEquiv.symm_apply_apply]

theorem e_mul (M : NumberFieldGaloisModel F k σ τ e) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) : e (a * b) = e a * e b := by
  rw [← T_e M ha, ← T_e M hb, ← map_mul, e_T M, e_T M, e_T M]

theorem e_one (M : NumberFieldGaloisModel F k σ τ e) : e 1 = 1 := by
  rw [← map_one (Tm M), e_T M]

theorem e_inv (M : NumberFieldGaloisModel F k σ τ e) {a : G} (ha : a ∈ Gal k) : e a⁻¹ = (e a)⁻¹ := by
  rw [← T_e M ha, ← map_inv, e_T M, e_T M]

theorem galoisTransport_injective (M : NumberFieldGaloisModel F k σ τ e) : Function.Injective (Tm M) := fun a b h => by
  rw [← e_T M a, h, e_T M]

theorem e_cont (M : NumberFieldGaloisModel F k σ τ e) : ContinuousOn e (Gal k) := by
  have c : Continuous (Tm M) := HilbertGaloisRepresentation.ContragredientRepresentation.T_cont _ _ _
  have emb := c.isClosedEmbedding (galoisTransport_injective M)
  rw [continuousOn_iff_continuous_domRestrict]
  refine emb.isInducing.continuous_iff.2 ?_
  exact continuous_subtype_val.congr fun g => (T_e M g.2).symm

theorem hom_of {A : Type} [Monoid A] (M : NumberFieldGaloisModel F k σ τ e) (ρ : Γ F →* A) : IsHom (Gal k) (fun g => ρ (e g)) :=
  fun a ha b hb => by simp only [e_mul M ha hb, map_mul]

theorem fz_of {A : Type} [Monoid A] (M : NumberFieldGaloisModel F k σ τ e) (ρ : Γ F →* A) (h : IsOpen (ρ.ker : Set (Γ F))) :
    EllipticTateModule.IsOpenKernelHom (Gal k) (fun g => ρ (e g)) := by
  refine ⟨hom_of M ρ, ?_⟩
  have hc := e_cont M
  obtain ⟨U, hU, hU'⟩ := continuousOn_iff'.1 hc _ h
  have h1 : (1 : G) ∈ U := by
    have : (1 : G) ∈ e ⁻¹' (ρ.ker : Set (Γ F)) ∩ (Gal k : Set G) :=
      ⟨by simp [e_one M], one_mem _⟩
    rw [hU'] at this
    exact this.1
  obtain ⟨L, fin, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (hU.mem_nhds h1)
  refine ⟨L, (fin : FiniteDimensional ℚ L), fun g hg => ?_⟩
  have : g ∈ e ⁻¹' (ρ.ker : Set (Γ F)) ∩ (Gal k : Set G) := by
    rw [hU']
    exact ⟨hL hg.2, hg.1⟩
  exact this.1

abbrev PulledBackClosureIdeal (τ : Qb ≃+* AlgebraicClosure F) (P : Ideal Zb) : Ideal (𝓞 (AlgebraicClosure F)) :=
  P.comap (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm)

theorem Pm_symm_Pb_eq_self (P : Ideal Zb) : HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm (PulledBackClosureIdeal τ P) = P := by
  ext x
  show HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm ((HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).symm x) ∈ P ↔ _
  rw [RingEquiv.apply_symm_apply]

theorem integerMap_smul_eq_galoisTransport_smul (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) (x : 𝓞 (AlgebraicClosure F)) :
    HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (γ • x) = Tm M γ • HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm x := by
  have := HilbertGaloisRepresentation.ContragredientRepresentation.T_smul σ.symm τ.symm (h_of M) γ (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm x)
  rw [RingEquiv.symm_apply_apply] at this
  exact this.symm

theorem smul_pulledBackClosureIdeal (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) (P : Ideal Zb) : γ • PulledBackClosureIdeal τ P = PulledBackClosureIdeal τ (Tm M γ • P) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap, integerMap_smul_eq_galoisTransport_smul M,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, map_inv]

theorem dec_iff (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) (P : Ideal Zb) : γ • PulledBackClosureIdeal τ P = PulledBackClosureIdeal τ P ↔ Tm M γ ∈ Dec P := by
  rw [smul_pulledBackClosureIdeal M, Dec, MulAction.mem_stabilizer_iff]
  exact (Ideal.comap_injective_of_surjective _ (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).surjective).eq_iff

theorem smul_sub_mem_of_galoisTransport_mem_inertia (M : NumberFieldGaloisModel F k σ τ e) (γ : Γ F) (P : Ideal Zb) (h : Tm M γ ∈ Ine P) (x : 𝓞 (AlgebraicClosure F)) :
    γ • x - x ∈ PulledBackClosureIdeal τ P := by
  rw [Ideal.mem_comap, map_sub, integerMap_smul_eq_galoisTransport_smul M]
  exact h _

theorem ord_tr {A : Type} [Field A] (M : NumberFieldGaloisModel F k σ τ e) {p : ℕ} {ρ : Γ F →* GL (Fin 2) A} {far : A → Prop}
    (h : Ordinary p ρ far) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : ∃ X : GL (Fin 2) A,
    (∀ g ∈ loc k P, (X * ρ (e g) * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ Ine P ⊓ Gal k, (X * ρ (e g) * X⁻¹).val 1 1 = 1) ∧
    ∃ g ∈ loc k P, far ((X * ρ (e g) * X⁻¹).val 1 1 ^ 2) := by
  have hm : (PulledBackClosureIdeal τ P).IsMaximal := Ideal.comap_isMaximal_of_equiv _
  have hq : (p : 𝓞 (AlgebraicClosure F)) ∈ PulledBackClosureIdeal τ P := by
    rw [Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨X, h1, h2, γ, h3, h4⟩ := h _ hm hq
  refine ⟨X, fun g hg => h1 _ ?_, fun g hg => h2 _ fun x => ?_, Tm M γ, ⟨(dec_iff M γ P).1 h3, galoisTransport_mem M γ⟩, ?_⟩
  · rw [dec_iff M, T_e M hg.2]; exact hg.1
  · exact smul_sub_mem_of_galoisTransport_mem_inertia M _ P (by rw [T_e M hg.2]; exact hg.1) x
  · rw [e_T M]; exact h4
end TotallyRealModularity.Se
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Se
section
variable {A : Type} [CommRing A] [IsDedekindDomain A] {u : Ideal A} {p : ℕ}

theorem ex_s (hu : u.IsPrime) (hp : (p : A) ∈ u) (h2 : (p : A) ∉ u ^ 2) :
    ∃ s ∉ u, ∀ a ∈ u, (p : A) ∣ s * a := by
  have hd : u ∣ Ideal.span {(p : A)} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp)
  obtain ⟨J, hJ⟩ := hd
  have : ¬ J ≤ u := fun h => h2 (by
    have m : (p : A) ∈ Ideal.span {(p : A)} := Ideal.mem_span_singleton_self _
    rw [hJ] at m
    rw [pow_two]
    exact Ideal.mul_mono_right h m)
  obtain ⟨s, hs, hn⟩ := SetLike.not_le_iff_exists.1 this
  refine ⟨s, hn, fun a ha => Ideal.mem_span_singleton.1 ?_⟩
  rw [hJ, mul_comm s]
  exact Ideal.mul_mem_mul ha hs

theorem ex_m [Fact p.Prime] (hc : Nat.card (A ⧸ u) = p) (hu : u.IsMaximal) (y : A) : ∃ m : ℤ, y - m ∈ u := by
  haveI : Nontrivial (A ⧸ u) := Ideal.Quotient.nontrivial_iff.2 hu.ne_top
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
    (mem_zmultiples_of_prime_card hc (one_ne_zero (α := A ⧸ u)) (g' := Ideal.Quotient.mk u y))
  refine ⟨m, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hm]
  simp

theorem approx [Fact p.Prime] (hu : u.IsMaximal) (hc : Nat.card (A ⧸ u) = p) (hp : (p : A) ∈ u) (h2 : (p : A) ∉ u ^ 2)
    (θ : A) (n : ℕ) : ∃ (m : ℤ) (s : A), s ∉ u ∧ (p : A) ^ n ∣ s * (θ - m) := by
  obtain ⟨s', hs', H⟩ := ex_s hu.isPrime hp h2
  induction n with
  | zero => exact ⟨0, 1, fun h => hu.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | succ n ih =>
    obtain ⟨m, s, hs, y, hy⟩ := ih
    obtain ⟨t, i, hi, ei⟩ := hu.exists_inv hs
    obtain ⟨m', hm⟩ := ex_m hc hu (t * y)
    have ha : y - s * m' ∈ u := by
      have : y - s * m' = s * (t * y - m') + i * y := by linear_combination (-y) * ei
      rw [this]
      exact u.add_mem (u.mul_mem_left _ hm) (u.mul_mem_right _ hi)
    obtain ⟨b, hb⟩ := H _ ha
    refine ⟨m + (p : ℤ) ^ n * m', s' * s, fun h => ?_, b, ?_⟩
    · rcases hu.isPrime.mem_or_mem h with h | h
      · exact hs' h
      · exact hs h
    · push_cast
      have : s' * s * (θ - (m + (p : A) ^ n * m')) = s' * (s * (θ - m)) - (p : A) ^ n * (s' * (s * m')) := by ring
      rw [this, hy, pow_succ]
      linear_combination (p : A) ^ n * hb
end

section
variable {k : Fld} [NumberField k]

theorem fix_of {p : ℕ} [Fact p.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (H : ∀ (θ : 𝓞 k) (n : ℕ), ∃ (m : ℤ) (s : 𝓞 k), algebraMap (𝓞 k) Zb s ∉ P ∧ (p : 𝓞 k) ^ n ∣ s * (θ - m))
    {g : G} (hg : g ∈ Dec P) (θ : 𝓞 k) : g • algebraMap (𝓞 k) Zb θ = algebraMap (𝓞 k) Zb θ := by
  by_contra hne
  set t := algebraMap (𝓞 k) Zb θ with ht
  have pp : p.Prime := Fact.out
  have hδ : g • t - t ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨r, r0, hr⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) (g • t - t)).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hδ)
  obtain ⟨a, c, hc, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 r0) p pp.ne_one
  have hd : g • t - t ∣ ((p ^ a * c : ℕ) : Zb) := by
    rw [← hN]
    refine hr.trans ?_
    have : (r : ℤ) ∣ (r.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    have h' := map_dvd (algebraMap ℤ Zb) this
    rwa [map_natCast] at h'
  obtain ⟨w, hw⟩ := hd
  obtain ⟨m, s, hs, y, hy⟩ := H θ (a + 1)
  set S := algebraMap (𝓞 k) Zb s with hS
  set Y := algebraMap (𝓞 k) Zb y with hY
  have h1 : S * (t - m) = (p : Zb) ^ (a + 1) * Y := by
    have := congrArg (algebraMap (𝓞 k) Zb) hy
    simpa [map_mul, map_sub, map_pow, map_natCast, map_intCast] using this
  have gN : ∀ n : ℕ, g • (n : Zb) = n := fun n => map_natCast (MulSemiringAction.toRingHom G Zb g) n
  have gZ : ∀ n : ℤ, g • (n : Zb) = n := fun n => map_intCast (MulSemiringAction.toRingHom G Zb g) n
  have h2 : (g • S) * (g • t - m) = (p : Zb) ^ (a + 1) * g • Y := by
    have := congrArg (fun x => g • x) h1
    simpa [smul_mul', smul_sub, smul_pow', gN, gZ] using this
  have p0 : (p : Zb) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  have h3 : (p : Zb) ^ a * (S * (g • S) * c) = (p : Zb) ^ a * ((p : Zb) * ((S * g • Y - (g • S) * Y) * w)) := by
    have e : ((p ^ a * c : ℕ) : Zb) = (p : Zb) ^ a * c := by push_cast; ring
    rw [e] at hw
    linear_combination (S * (g • S)) * hw + (S * w) * h2 - ((g • S) * w) * h1
  have h4 := mul_left_cancel₀ (pow_ne_zero a p0) h3
  have h5 : S * (g • S) * c ∈ P := by
    rw [h4]; exact P.mul_mem_right _ hp
  have gP : g • S ∉ P := fun h => hs (by
    have e : g • P = P := hg
    rw [← e] at h
    exact (Ideal.smul_mem_pointwise_smul_iff).1 h)
  rcases hP.isPrime.mem_or_mem h5 with h | h
  · rcases hP.isPrime.mem_or_mem h with h | h
    · exact hs h
    · exact gP h
  · have co : IsCoprime (p : ℤ) (c : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd pp).2 hc)
    obtain ⟨x, z, e⟩ := co
    have e' := congrArg (Int.castRingHom Zb) e
    simp only [map_add, map_mul, map_one, eq_intCast, Int.cast_natCast] at e'
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ h)))

theorem spl_of {p : ℕ} [Fact p.Prime] (H : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 k), (p : 𝓞 k) ∈ v.asIdeal →
    Ideal.absNorm v.asIdeal = p ∧ (p : 𝓞 k) ∉ v.asIdeal ^ 2) : EllipticTateModule.SplC p k := by
  intro P hP hp g hg
  have hpu : (p : 𝓞 k) ∈ (pl k P hP).asIdeal := by
    show (p : 𝓞 k) ∈ P.under (𝓞 k)
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨h1, h2⟩ := H _ hpu
  have hc : Nat.card (𝓞 k ⧸ (pl k P hP).asIdeal) = p := by
    rw [← h1, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have A := approx (pl k P hP).isMaximal hc hpu h2
  have fx := fix_of hP hp (fun θ n => by
    obtain ⟨m, s, hs, d⟩ := A θ n
    exact ⟨m, s, hs, d⟩) hg
  refine mem_Gal.2 fun x hx => ?_
  have : (g : Qb →ₐ[ℚ] Qb).toLinearMap.comp k.val.toLinearMap = k.val.toLinearMap := (integralBasis k).ext fun i => by
    rw [integralBasis_apply]
    exact congrArg (fun y : Zb => (y : Qb)) (fx (RingOfIntegers.basis k i))
  exact LinearMap.congr_fun this ⟨x, hx⟩
end

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem splitsCompletely_of_splits (M : NumberFieldGaloisModel F k σ τ e) {p : ℕ} [Fact p.Prime] (h : Splits F p) : EllipticTateModule.SplC p k := by
  refine spl_of fun u hu => ?_
  let f : 𝓞 k ≃+* 𝓞 F := RingOfIntegers.mapRingEquiv σ
  let v : Pl F := ArtinSatoTate.Tr.plE f u
  have hI : v.asIdeal = u.asIdeal.map f := (Ideal.map_comap_of_equiv (f := f)).symm
  have hm : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [hI]
    have := Ideal.mem_map_of_mem f hu
    rwa [map_natCast] at this
  obtain ⟨a, b⟩ := h v hm
  refine ⟨(ArtinSatoTate.Tr.absNorm_comap f u.asIdeal).symm.trans a, fun c => b ?_⟩
  rw [hI, ← Ideal.map_pow]
  have := Ideal.mem_map_of_mem f c
  rwa [map_natCast] at this

theorem cyc_e (M : NumberFieldGaloisModel F k σ τ e) (p : ℕ) [Fact p.Prime] {g : G} (hg : g ∈ Gal k) :
    cyclotomicCharacter (AlgebraicClosure F) p (e g).toRingEquiv = cyclotomicCharacter Qb p g.toRingEquiv := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  rw [cyclotomicCharacter.toZModPow (L := AlgebraicClosure F)]
  symm
  refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
  have hz : (τ.symm (t : AlgebraicClosure F)) ^ p ^ n = 1 := by
    have : (t : AlgebraicClosure F) ^ p ^ n = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    rw [← map_pow, this, map_one]
  have := cyclotomicCharacter.spec (L := Qb) p g.toRingEquiv _ hz
  have h2 := M.act g hg (τ.symm t)
  rw [RingEquiv.apply_symm_apply] at h2
  show (e g) (t : AlgebraicClosure F) = _
  rw [h2]
  have h3 : g (τ.symm t) = τ.symm t ^ _ := this
  rw [h3, map_pow, RingEquiv.apply_symm_apply]

theorem det_eq_modCyclotomic_galoisModel (M : NumberFieldGaloisModel F k σ τ e) {p : ℕ} [Fact p.Prime] {r : Γ F →* GL (Fin 2) (ZMod p)}
    (h : ∀ (σ : Γ F) (ζ : AlgebraicClosure F), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) {g : G} (hg : g ∈ Gal k) :
    (r (e g)).val.det = eb p g := by
  have : (modCyclotomicCharacter p g : ZMod p) = ((r (e g)).val.det.val : ℕ) := modCyclotomicCharacter_eq₂ fun z hz => by
    apply τ.injective
    rw [← M.act g hg, h _ _ (by rw [← map_pow, hz, map_one]), map_pow]
  show _ = (modCyclotomicCharacter p g : ZMod p)
  rw [this, ZMod.natCast_zmod_val]
end
end TotallyRealModularity.Se
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.StableLatticeIwasawa
variable {k : Fld} [NumberField k]

theorem ex_ext (f : k →ₐ[ℚ] Qb) : ∃ g : G, ∀ x : k, g x = f x := by
  let h : Qb →ₐ[ℚ] Qb := f.liftNormal Qb
  refine ⟨AlgEquiv.ofBijective h (Algebra.IsAlgebraic.algHom_bijective h), fun x => ?_⟩
  exact f.liftNormal_commutes Qb x

theorem absNorm_eq_and_notMem_sq_of_splitsCompletely {p : ℕ} [Fact p.Prime] (h : EllipticTateModule.SplC p k) (u : Pl k) (hu : (p : 𝓞 k) ∈ u.asIdeal) :
    Ideal.absNorm u.asIdeal = p ∧ (p : 𝓞 k) ∉ u.asIdeal ^ 2 := by
  have pp : p.Prime := Fact.out
  let 𝔭 : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : 𝔭.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have h0 : 𝔭 ≠ ⊥ := by simp [𝔭, pp.ne_zero]
  have s := Ideal.sum_ramification_inertia (R := ℤ) (𝓞 k) ℚ k (p := 𝔭) h0
  have lies : ∀ W : Ideal (𝓞 k), W.IsPrime → W ≠ ⊤ → (p : 𝓞 k) ∈ W → W ∈ IsDedekindDomain.primesOverFinset 𝔭 (𝓞 k) := by
    intro W hW ht hp
    rw [IsDedekindDomain.mem_primesOverFinset_iff h0]
    refine ⟨hW, ⟨(‹𝔭.IsMaximal›.eq_of_le (Ideal.comap_ne_top _ ht) ?_)⟩⟩
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    simpa using hp
  let y := WeilDeligneTheory.ptV k u
  have hm0 : y.P.IsMaximal := y.max
  have hp0 : (p : Zb) ∈ y.P := by
    have ov : y.P.under (𝓞 k) = u.asIdeal := y.ov
    have : (p : 𝓞 k) ∈ y.P.under (𝓞 k) := by rw [ov]; exact hu
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at this
  choose g hg using fun f : k →ₐ[ℚ] Qb => ex_ext f
  let Q : (k →ₐ[ℚ] Qb) → Ideal Zb := fun f => (g f)⁻¹ • y.P
  have Qm : ∀ f, (Q f).IsMaximal := fun f => Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb (g f)⁻¹)
  have Qp : ∀ f, (p : Zb) ∈ Q f := fun f => by
    have := Ideal.smul_mem_pointwise_smul (g f)⁻¹ (p : Zb) y.P hp0
    rwa [show (g f)⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb (g f)⁻¹) p] at this
  let W : (k →ₐ[ℚ] Qb) → Ideal (𝓞 k) := fun f => (Q f).under (𝓞 k)
  have Wmem : ∀ f, W f ∈ IsDedekindDomain.primesOverFinset 𝔭 (𝓞 k) := fun f => by
    have : (Q f).IsPrime := (Qm f).isPrime
    refine lies _ inferInstance (Ideal.IsPrime.ne_top inferInstance) ?_
    show (p : 𝓞 k) ∈ (Q f).under (𝓞 k)
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact Qp f
  have Winj : Function.Injective W := fun f₁ f₂ e => by
    have : (Q f₁).IsPrime := (Qm f₁).isPrime
    have : (Q f₂).IsPrime := (Qm f₂).isPrime
    obtain ⟨t, ht, et⟩ := trans_primes k (Q f₁) (Q f₂) e
    set g₁ := g f₁ with hg₁
    set g₂ := g f₂ with hg₂
    have et' : g₂⁻¹ • y.P = t • g₁⁻¹ • y.P := et
    have hd : g₂ * t * g₁⁻¹ ∈ Dec y.P := by
      rw [Dec, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← et', smul_inv_smul]
    have hc : g₁⁻¹ * (g₂ * t * g₁⁻¹) * g₁ ∈ Dec (Q f₁) := by
      rw [Dec, MulAction.mem_stabilizer_iff]
      show _ • (g₁⁻¹ • y.P) = g₁⁻¹ • y.P
      rw [smul_smul]
      have : g₁⁻¹ * (g₂ * t * g₁⁻¹) * g₁ * g₁⁻¹ = g₁⁻¹ * (g₂ * t * g₁⁻¹) := by group
      rw [this, mul_smul]
      congr 1
    have hk := h _ (Qm f₁) (Qp f₁) hc
    ext x
    have c1 := mem_Gal.1 hk (x : Qb) x.2
    have c2 := mem_Gal.1 ht (x : Qb) x.2
    have e3 : g₁ * (g₁⁻¹ * (g₂ * t * g₁⁻¹) * g₁) = g₂ * t := by group
    have e4 : g₁ ((g₁⁻¹ * (g₂ * t * g₁⁻¹) * g₁) (x : Qb)) = g₂ (t (x : Qb)) := by
      rw [← AlgEquiv.mul_apply, e3, AlgEquiv.mul_apply]
    rw [c1, c2] at e4
    exact (hg f₁ x).symm.trans (e4.trans (hg f₂ x))
  have card : Module.finrank ℚ k ≤ (IsDedekindDomain.primesOverFinset 𝔭 (𝓞 k)).card := by
    rw [← AlgHom.card ℚ k Qb, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn W (fun f _ => Wmem f) Winj.injOn
  have pos : ∀ P ∈ IsDedekindDomain.primesOverFinset 𝔭 (𝓞 k), 1 ≤ 𝔭.ramificationIdx' P * 𝔭.inertiaDeg' P := fun P hP => by
    have : P.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff h0 _).mp hP).1
    have : P.LiesOver 𝔭 := ((IsDedekindDomain.mem_primesOverFinset_iff h0 _).mp hP).2
    exact Right.one_le_mul (Nat.pos_iff_ne_zero.mpr <| Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ h0)
      (Nat.pos_iff_ne_zero.mpr <| Ideal.inertiaDeg'_ne_zero 𝔭 P)
  have all1 : ∀ P ∈ IsDedekindDomain.primesOverFinset 𝔭 (𝓞 k), 𝔭.ramificationIdx' P * 𝔭.inertiaDeg' P = 1 := by
    intro P hP
    by_contra hne
    have hlt := Finset.sum_lt_sum pos ⟨P, hP, lt_of_le_of_ne (pos P hP) (Ne.symm hne)⟩
    rw [s] at hlt
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    omega
  have uin := lies u.asIdeal u.isPrime u.isPrime.ne_top hu
  have e1 := all1 _ uin
  have : u.asIdeal.LiesOver 𝔭 := ((IsDedekindDomain.mem_primesOverFinset_iff h0 _).mp uin).2
  have eE := Nat.eq_one_of_mul_eq_one_right e1
  have eF := Nat.eq_one_of_mul_eq_one_left e1
  constructor
  · rw [Ideal.absNorm_eq_pow_inertiaDeg' (p := p) u.asIdeal pp]
    show p ^ 𝔭.inertiaDeg' u.asIdeal = p
    rw [eF, pow_one]
  · intro hc
    have hne := Ideal.map_ne_bot_of_ne_bot (S := 𝓞 k) h0
    have m := Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity (p := 𝔭) (P := u.asIdeal) hne u.isPrime
    have dv : u.asIdeal ^ 2 ∣ Ideal.map (algebraMap ℤ (𝓞 k)) 𝔭 := Ideal.dvd_iff_le.2 (by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hc)
    have fin : FiniteMultiplicity u.asIdeal (Ideal.map (algebraMap ℤ (𝓞 k)) 𝔭) :=
      FiniteMultiplicity.of_not_isUnit (fun c => u.isPrime.ne_top (Ideal.isUnit_iff.1 c)) hne
    have := fin.le_multiplicity_of_pow_dvd dv
    omega

theorem splits_of {N : Type} [Field N] [NumberField N] (n : N ≃+* k) {p : ℕ} [Fact p.Prime] (h : EllipticTateModule.SplC p k) :
    Splits N p := by
  intro v hv
  let f : 𝓞 N ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv n
  let u : Pl k := ArtinSatoTate.Tr.plE f v
  have hI : u.asIdeal = v.asIdeal.map f := (Ideal.map_comap_of_equiv (f := f)).symm
  have hu : (p : 𝓞 k) ∈ u.asIdeal := by
    rw [hI]
    have := Ideal.mem_map_of_mem f hv
    rwa [map_natCast] at this
  obtain ⟨a, b⟩ := absNorm_eq_and_notMem_sq_of_splitsCompletely h u hu
  refine ⟨(ArtinSatoTate.Tr.absNorm_comap f v.asIdeal).symm.trans a, fun c => b ?_⟩
  rw [hI, ← Ideal.map_pow]
  have := Ideal.mem_map_of_mem f c
  rwa [map_natCast] at this
end TotallyRealModularity.StableLatticeIwasawa
end
end
