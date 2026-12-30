import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ArtinLFunctions
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.GaloisFamilyUnique
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.AdditiveCharacters
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.SymmetricExponents
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RootNumbers
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LambdaInfinitePlaces
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.BrauerDegreeZero
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductFamilies
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.PermutationRepresentation
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ParameterOperations
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ArtinEulerFactors
import Gln.Functoriality.Statements.LFunctions.InducedParameters.Conductors
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.FrobeniusEigenvalues
import Gln.Functoriality.Statements.Assembly.CompletedLFunctions.Main
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel

theorem exZ (N : ℕ) [NeZero N] : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ N := by
  have h : (Polynomial.cyclotomic N (AlgebraicClosure ℚ)).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
    exact_mod_cast this.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).1 hz⟩

def toGL : ℂˣ →* GL (Fin 1) ℂ := Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom

theorem toGL_val (u : ℂˣ) : (toGL u).val 0 0 = u := by
  simp [toGL]

section
variable {N : ℕ} [NeZero N] {ζ : AlgebraicClosure ℚ}

def rho (χ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) : Gal(AlgebraicClosure ℚ/ℚ) →* GL (Fin 1) ℂ :=
  toGL.comp (χ.toUnitHom.comp (hζ.autToPow ℚ))

theorem rho_val (χ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) (σ : Gal(AlgebraicClosure ℚ/ℚ)) (a : ℕ)
    (h : σ ζ = ζ ^ a) : (rho χ hζ σ).val 0 0 = χ a := by
  have e := hζ.autToPow_spec ℚ σ
  rw [h] at e
  have hu := hζ.isUnit_unit (NeZero.ne N)
  have e0 : (hζ.isUnit (NeZero.ne N)).unit ^ (hζ.autToPow ℚ σ : ZMod N).val = (hζ.isUnit (NeZero.ne N)).unit ^ a :=
    Units.ext (by simpa using e)
  have e1 := pow_eq_pow_iff_modEq.1 e0
  rw [← hu.eq_orderOf] at e1
  have e2 : ((hζ.autToPow ℚ σ : ZMod N)) = (a : ZMod N) := by
    rw [← ZMod.natCast_zmod_val (hζ.autToPow ℚ σ : ZMod N)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 e1
  simp only [rho, MonoidHom.comp_apply, toGL_val, MulChar.coe_toUnitHom]
  rw [e2]

theorem rho_inv (χ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    rho χ⁻¹ hζ σ = (rho χ hζ σ)⁻¹ := by
  simp only [rho, MonoidHom.comp_apply, ← map_inv]
  congr 1
  ext
  simp [MulChar.inv_apply_eq_inv']

theorem rho_cont (χ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) : Continuous (rho χ hζ) := by
  refine continuous_of_continuousAt_one _ ?_
  have ho := stabilizer_isOpen_of_isIntegral (K := ℚ) ζ
  have hm : (MulAction.stabilizer Gal(AlgebraicClosure ℚ/ℚ) ζ : Set _) ∈ nhds (1 : Gal(AlgebraicClosure ℚ/ℚ)) :=
    ho.mem_nhds (Subgroup.one_mem _)
  refine (continuousAt_const (y := (1 : GL (Fin 1) ℂ))).congr ?_
  filter_upwards [hm] with σ hσ
  have h1 : σ ζ = ζ ^ 1 := by rw [pow_one]; exact hσ
  have := rho_val χ hζ σ 1 h1
  have h2 : (rho χ hζ σ).val 0 0 = 1 := by rw [this]; simp
  show _ = _
  ext i j
  fin_cases i; fin_cases j
  simp [h2]

end
end CompletedLFunctionTheory.ArtinLFunctionFromModel
end
end
section
open NumberField IsDedekindDomain Complex Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)

theorem submodule_fin_one_eq_bot_or_top (W : Submodule ℂ (Fin 1 → ℂ)) : W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 h
    have h0 : x 0 ≠ 0 := fun e => hx0 (funext fun i => by fin_cases i; simpa using e)
    refine eq_top_iff.2 fun y _ => ?_
    have : y = (y 0 / x 0) • x := funext fun i => by fin_cases i; simp [h0]
    rw [this]
    exact W.smul_mem _ hx

theorem mv1 (A : Matrix (Fin 1) (Fin 1) ℂ) (z : Fin 1 → ℂ) : A *ᵥ z = A 0 0 • z := by
  ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

theorem matrix_fin_one_mul_apply₅ (A B : Matrix (Fin 1) (Fin 1) ℂ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

theorem inv1 (u : GL (Fin 1) ℂ) : (u⁻¹).val 0 0 = (u.val 0 0)⁻¹ := by
  have h := congrArg (fun M : GL (Fin 1) ℂ => M.val 0 0) (mul_inv_cancel u)
  simp only [Units.val_mul, matrix_fin_one_mul_apply₅, Units.val_one, Matrix.one_apply_eq] at h
  exact (eq_inv_of_mul_eq_one_right h)

theorem ext1 {A B : Matrix (Fin 1) (Fin 1) ℂ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

def glOf {N : ℕ} (L : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) : GL (Fin N) ℂ :=
  ⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩

theorem glOf_mv {N : ℕ} (L : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (z : Fin N → ℂ) : (glOf L).val *ᵥ z = L z :=
  LinearMap.toMatrix'_mulVec _ _

theorem scal {N : ℕ} {A : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)} {X : GL (Fin N) ℂ} {c : ℂ}
    (h : ∀ z, A (X.val *ᵥ z) = X.val *ᵥ (c • z)) (z : Fin N → ℂ) : A z = c • z := by
  have e : X.val *ᵥ ((X⁻¹).val *ᵥ z) = z := by simp [Matrix.mulVec_mulVec]
  rw [← e, h, Matrix.mulVec_smul]

variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem gal_iso {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ} {φ₁ φ : Fam F N} (h : φ₁.Gal ρ)
    (hf : ∀ v, (φ₁.fin v).Iso (φ.fin v)) (hi : ∀ τ, Nonempty ((φ₁.inf τ).Equiv (φ.inf τ))) : φ.Gal ρ := by
  refine ⟨fun v ι hι => ?_, fun θ => ?_⟩
  · obtain ⟨hN, Y, hY⟩ := h.1 v ι hι
    obtain ⟨X, hXN, hXρ⟩ := hf v
    refine ⟨?_, X * Y, fun w g hg => ?_⟩
    · have : (φ.fin v).N * X.val * (X⁻¹).val = 0 := by rw [hXN, hN]; simp
      simpa [Matrix.mul_assoc] using this
    · rw [Units.val_mul, ← Matrix.mul_assoc, hXρ w, Matrix.mul_assoc, hY w g hg, Matrix.mul_assoc]
  · obtain ⟨Y, hY⟩ := h.2 θ
    obtain ⟨e⟩ := hi (θ.comp (algebraMap F _))
    refine ⟨glOf ((GaloisFamilyUniqueness₂.lin Y).trans e.toLinearEquiv), fun w g hg z => ?_⟩
    have hw := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' w) (Y.val *ᵥ z)
    simp only [LinearMap.comp_apply] at hw
    rw [glOf_mv, glOf_mv]
    simp only [LinearEquiv.trans_apply]
    rw [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.toLinearEquiv_apply]
    change _ = e.toIntertwiningMap.toLinearMap (Y.val *ᵥ ((ρ g).val *ᵥ z))
    rw [← hY w g hg z]
    exact hw.symm
theorem ne1 (u : GL (Fin 1) ℂ) : u.val 0 0 ≠ 0 := fun e => by
  have := inv1 u
  have h := congrArg (fun M : GL (Fin 1) ℂ => M.val 0 0) (mul_inv_cancel u)
  simp only [Units.val_mul, matrix_fin_one_mul_apply₅, Units.val_one, Matrix.one_apply_eq, e, zero_mul] at h
  exact zero_ne_one h

theorem gal_dual {ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin 1) ℂ} (hρ' : ∀ g, ρ' g = (ρ g)⁻¹) {φ φ' : Fam F 1}
    (h : φ.Gal ρ) (hD : CompletedLFunctionResults.IsDualParameterFamily φ φ') : φ'.Gal ρ' := by
  refine ⟨fun v ι hι => ?_, fun θ => ?_⟩
  · obtain ⟨hN, X, hX⟩ := h.1 v ι hι
    obtain ⟨B, hB1, hB2⟩ := hD.1 v
    have hUN : (φ'.fin v).N = 0 := by
      rw [hN, Matrix.transpose_zero, Matrix.zero_mul, zero_eq_neg] at hB1
      have : (B⁻¹).val * (B.val * (φ'.fin v).N) = 0 := by rw [hB1, Matrix.mul_zero]
      rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at this
    refine ⟨hUN, 1, fun w g hg => ext1 ?_⟩
    have e1 := congrArg (fun M => M 0 0) (hX w g hg)
    have e2 := congrArg (fun M => M 0 0) (hB2 w)
    simp only [matrix_fin_one_mul_apply₅, Matrix.transpose_apply] at e1 e2
    have hx := ne1 X
    have hb := ne1 B
    have ha : (φ.fin v).ρ w 0 0 = (ρ g).val 0 0 := by
      have : ((φ.fin v).ρ w 0 0 - (ρ g).val 0 0) * X.val 0 0 = 0 := by rw [sub_mul, e1]; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx)
    simp only [Units.val_one, Matrix.mul_one, Matrix.one_mul, hρ', inv1]
    rw [← ha]
    have : (φ.fin v).ρ w 0 0 * (φ'.fin v).ρ w 0 0 = 1 := by
      have : ((φ.fin v).ρ w 0 0 * (φ'.fin v).ρ w 0 0 - 1) * B.val 0 0 = 0 := by
        linear_combination e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hb)
    exact eq_inv_of_mul_eq_one_right this
  · obtain ⟨X, hX⟩ := h.2 θ
    obtain ⟨e⟩ := hD.2 (θ.comp (algebraMap F _))
    refine ⟨1, fun w g hg z => ?_⟩
    have s1 : ∀ (w : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F (AlgebraicClosure F)))) g,
        (∀ y, (θ (g y) : Quaternion ℝ) * w.1.val = w.1.val * θ y) →
        ∀ z, φ.inf _ w z = (ρ g).val 0 0 • z := fun w g hg =>
      scal (A := φ.inf _ w) (X := X) fun z => by rw [hX w g hg z, mv1 (ρ g).val z]
    have hg' : ∀ y, (θ (g⁻¹ y) : Quaternion ℝ) * (w⁻¹).1.val = (w⁻¹).1.val * θ y := fun y => by
      have := hg (g⁻¹ y)
      have gg : g (g⁻¹ y) = y := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [gg] at this
      have hu : ((w⁻¹).1.val : Quaternion ℝ) * w.1.val = 1 := by
        rw [← Units.val_mul]; simp
      have hu' : (w.1.val : Quaternion ℝ) * (w⁻¹).1.val = 1 := by
        rw [← Units.val_mul]; simp
      calc (θ (g⁻¹ y) : Quaternion ℝ) * (w⁻¹).1.val
          = (w⁻¹).1.val * (w.1.val * (θ (g⁻¹ y) : Quaternion ℝ)) * (w⁻¹).1.val := by
            rw [← mul_assoc ((w⁻¹).1.val : Quaternion ℝ), hu, one_mul]
        _ = (w⁻¹).1.val * θ y := by
            rw [← this, mul_assoc, mul_assoc, hu', mul_one]
    have s2 := s1 w⁻¹ g⁻¹ hg'
    have key : e.toLinearEquiv (φ'.inf _ w z) = e.toLinearEquiv (((ρ g).val 0 0)⁻¹ • z) := by
      have hw := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' w) z
      simp only [LinearMap.comp_apply] at hw
      rw [Representation.Equiv.toLinearEquiv_apply, map_smul, Representation.Equiv.toLinearEquiv_apply]
      change e.toIntertwiningMap.toLinearMap _ = _
      rw [hw]
      refine LinearMap.ext fun u => ?_
      change (e.toIntertwiningMap.toLinearMap z) (φ.inf _ w⁻¹ u) = _
      rw [s2, map_smul, map_inv, inv1]
      rfl
    have := e.toLinearEquiv.injective key
    rw [Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec, mv1, hρ', inv1, ← this]
end CompletedLFunctionTheory.ArtinLFunctionFromModel
end
end
section
open NumberField IsDedekindDomain Complex Filter Matrix
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel
open AutomorphicRepresentation (Fam)

theorem qcomm (a b : ℂ) : (a : ℍ) * (b : ℍ) = (b : ℍ) * (a : ℍ) := by
  rw [← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, mul_comm]

theorem qj (z : ℂ) : ((starRingEnd ℂ z : ℂ) : ℍ) * ArchimedeanWeilGroup.WeilGroupStructure.quatJ = ArchimedeanWeilGroup.WeilGroupStructure.quatJ * (z : ℍ) := by
  ext <;> simp

theorem isReal (τ : ℚ →+* ℂ) : ComplexEmbedding.IsReal τ := Subsingleton.elim _ _

theorem exC (θ : AlgebraicClosure ℚ →+* ℂ) :
    ∃ c : Gal(AlgebraicClosure ℚ/ℚ), ∀ z, θ (c z) = starRingEnd ℂ (θ z) :=
  GaloisFamilyUniqueness₂.exG θ (fun a => by simp) (Complex.conjAe.restrictScalars ℚ)

variable {N : ℕ} [NeZero N] {ζ : AlgebraicClosure ℚ}

theorem conj_z (hζ : IsPrimitiveRoot ζ N) (θ : AlgebraicClosure ℚ →+* ℂ) {c : Gal(AlgebraicClosure ℚ/ℚ)}
    (hc : ∀ z, θ (c z) = starRingEnd ℂ (θ z)) : c ζ = ζ ^ (N - 1) := by
  have hz := hζ.map_of_injective θ.injective
  have n1 : ‖θ ζ‖ = 1 := hz.norm'_eq_one (NeZero.ne N)
  have e1 : starRingEnd ℂ (θ ζ) * θ ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, n1]; simp
  have e2 : θ (ζ ^ (N - 1)) * θ ζ = 1 := by
    rw [← map_mul, pow_sub_one_mul (NeZero.ne N), hζ.pow_eq_one, map_one]
  have h0 : θ ζ ≠ 0 := fun e => by simp [e] at e1
  apply θ.injective
  rw [hc]
  exact mul_right_cancel₀ h0 (e1.trans e2.symm)

theorem rho_conj (ψ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) (θ : AlgebraicClosure ℚ →+* ℂ)
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : ∀ z, θ (c z) = starRingEnd ℂ (θ z)) : (rho ψ hζ c).val 0 0 = ψ (-1) := by
  rw [rho_val ψ hζ c (N - 1) (conj_z hζ θ hc)]
  congr 1
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)), ZMod.natCast_self]
  simp

theorem par (ψ : DirichletCharacter ℂ N) : ψ (-1) = (-1 : ℂ) ^ (if ψ.Even then 0 else 1 : ℕ) := by
  rcases ψ.even_or_odd with h | h
  · simp [h, show ψ (-1) = 1 from h]
  · simp [h.not_even, show ψ (-1) = -1 from h]

theorem infiniteLFactorInv_eq_gammaFactor_inv (ψ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) {φ : Fam ℚ 1} (h : φ.Gal (rho ψ hζ))
    (A : CompletedLFunctionResults.Aux ℚ) (s : ℂ) : CompletedLFunctionResults.InfiniteLFactorInv A φ s = (ψ.gammaFactor s)⁻¹ := by
  rw [CompletedLFunctionResults.InfiniteLFactorInv, Fintype.prod_subsingleton _ default]
  have hw : (default : InfinitePlace ℚ).IsReal := InfinitePlace.isReal_iff.2 (isReal _)
  show CompletedLFunctionResults.ArchLocalLFactorInv (φ.inf (A.t default)) (default : InfinitePlace ℚ).IsReal s = _
  rw [eq_true hw]
  obtain ⟨θ, hθ⟩ := GaloisFamilyUniqueness₂.exT (A.t default)
  obtain ⟨X, hX⟩ := h.2 θ
  generalize A.t default = τ at hθ ⊢
  subst hθ
  obtain ⟨c, hc⟩ := exC θ
  have sc : ∀ (w : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap ℚ (AlgebraicClosure ℚ)))) g,
      (∀ y, (θ (g y) : Quaternion ℝ) * w.1.val = w.1.val * θ y) →
      ∀ z, φ.inf _ w z = (rho ψ hζ g).val 0 0 • z := fun w g hg =>
    scal (A := φ.inf _ w) (X := X) fun z => (hX w g hg z).trans (congrArg _ (mv1 _ z))
  let j : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap ℚ (AlgebraicClosure ℚ))) := ⟨ArchimedeanWeilGroup.WeilGroupStructure.quatJUnit, ArchimedeanWeilGroup.WeilGroupStructure.j_mem _ (isReal _)⟩
  have hj : ∀ z, φ.inf _ j z = ψ (-1) • z := fun z => by
    rw [sc j c (fun y => by rw [hc]; exact qj (θ y)) z, rho_conj ψ hζ θ hc]
  have hC : ∀ (x : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap ℚ (AlgebraicClosure ℚ)))) (z : ℂ), x.1.val = z → ∀ v, φ.inf _ x v = v :=
    fun x z hx v => by
      rw [sc x 1 (fun y => by rw [AlgEquiv.one_apply, hx]; exact qcomm _ _) v, map_one]
      simp
  have hWt : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := 1) (φ.inf (θ.comp (algebraMap ℚ (AlgebraicClosure ℚ)))) (Pi.basisFun ℂ (Fin 1))
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun x z a hx => ?_, fun _ _ _ => le_rfl⟩
    rw [hC x z hx]
    simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  have := ((coord ℚ _ 1 _ _ _ _ 1 s hWt).2 (fun _ => if ψ.Even then 0 else 1) j rfl fun i _ => by
    rw [hj, par]).1
  refine Eq.trans ?_ (Eq.trans this (Eq.symm ?_))
  · rfl
  · rcases ψ.even_or_odd with he | ho
    · simp [he, he.gammaFactor_def]
    · simp [ho.not_even, ho.gammaFactor_def]
end CompletedLFunctionTheory.ArtinLFunctionFromModel
end
end
section
open NumberField IsDedekindDomain Complex Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel
open AutomorphicRepresentation (Fam Rep)
open LocalCorrespondence (lf)

theorem detOn_bot_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) : LocalCorrespondence.detOn A ⊥ = 1 := by
  rw [LocalCorrespondence.detOn, dif_pos (fun v hv => by rw [(Submodule.mem_bot ℂ).1 hv]; simp)]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem detOn_top_fin_one (A : Matrix (Fin 1) (Fin 1) ℂ) : LocalCorrespondence.detOn A ⊤ = A 0 0 := by
  have hs : ∀ a ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ)) :=
    fun _ _ => Submodule.mem_top
  rw [LocalCorrespondence.detOn, dif_pos hs]
  have e := LinearMap.det_conj (A.mulVecLin.restrict hs) (LinearEquiv.ofTop (⊤ : Submodule ℂ (Fin 1 → ℂ)) rfl)
  have e2 : ((LinearEquiv.ofTop (⊤ : Submodule ℂ (Fin 1 → ℂ)) rfl).toLinearMap ∘ₗ A.mulVecLin.restrict hs ∘ₗ
      (LinearEquiv.ofTop (⊤ : Submodule ℂ (Fin 1 → ℂ)) rfl).symm.toLinearMap) = Matrix.toLin' A := by
    ext; simp
  rw [← e, e2, LinearMap.det_toLin', Matrix.det_unique]
  rfl

theorem roots1 (A : Matrix (Fin 1) (Fin 1) ℂ) : A.charpoly.roots = {A 0 0} := by
  have : A = Matrix.diagonal fun _ => A 0 0 := ext1 (by simp)
  rw [this, Matrix.charpoly_diagonal]
  simp

variable {N : ℕ} [NeZero N] {ζ : AlgebraicClosure ℚ} {ε : LocalCorrespondence.EpsilonFactorFunction}

theorem tr_rho (ψ : DirichletCharacter ℂ N) (hζ : IsPrimitiveRoot ζ N) (g : Gal(AlgebraicClosure ℚ/ℚ)) :
    (rho ψ hζ g).val = ((rho ψ⁻¹ hζ g⁻¹).val)ᵀ := by
  rw [rho_inv, map_inv, inv_inv]
  exact ext1 rfl

theorem euler (ψ : DirichletCharacter ℂ N) (hψ : ψ.IsPrimitive) (hζ : IsPrimitiveRoot ζ N) {v : RamanujanSelberg.Pl ℚ}
    (Φ : @ArtinSatoTate.FrobAt ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instAlgebra ℚ) v) (x : ℂ) :
    Φ.euler (rho ψ hζ) x = 1 - ψ (Ideal.absNorm v.asIdeal : ℕ) * x :=
  ArtinSatoTate.RootsOfUnityResidue.factor ArtinSatoTate.profiniteHilbertTheory_holds hζ hψ (rho_val ψ hζ) Φ x

theorem fin_eq (afe : CompletedLFunctionResults.ArtinFunctionalEquation ℚ ε) (ψ : DirichletCharacter ℂ N) (hψ : ψ.IsPrimitive) (hζ : IsPrimitiveRoot ζ N)
    {φ : Fam ℚ 1} (hG : φ.Gal (rho ψ⁻¹ hζ)) (A : CompletedLFunctionResults.Aux ℚ) (v : RamanujanSelberg.Pl ℚ) (s : ℂ) :
    CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inl v) s = 1 - ψ (Ideal.absNorm v.asIdeal : ℕ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  obtain ⟨φ', hD⟩ := GaloisFamilyUniqueness₂.exDual φ
  obtain ⟨Φ⟩ := (ArtinSatoTate.sanFrob ℚ (AlgebraicClosure ℚ) v :
    Nonempty (@ArtinSatoTate.FrobAt ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instAlgebra ℚ) v))
  have := ((afe 1 (rho ψ⁻¹ hζ) (rho_cont _ _)).2 φ φ' A hG hD).2.2.1 (rho ψ hζ) (tr_rho ψ hζ) v Φ s
  refine this.trans ((euler ψ hψ hζ Φ _).trans ?_)
  simp [RamanujanSelberg.q]

theorem gam_inv (ψ : DirichletCharacter ℂ N) : ψ⁻¹.gammaFactor = ψ.gammaFactor := by
  have : ψ⁻¹.Even ↔ ψ.Even := by
    simp only [DirichletCharacter.Even, MulChar.inv_apply_eq_inv', inv_eq_one]
  funext s
  simp only [DirichletCharacter.gammaFactor, this]

theorem gam_ne (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) : ψ.gammaFactor s ≠ 0 := by
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

theorem lam_eq (afe : CompletedLFunctionResults.ArtinFunctionalEquation ℚ ε) (ψ : DirichletCharacter ℂ N) (hψ : ψ.IsPrimitive) (hζ : IsPrimitiveRoot ζ N)
    {φ : Fam ℚ 1} (hG : φ.Gal (rho ψ⁻¹ hζ)) (A : CompletedLFunctionResults.Aux ℚ) {s : ℂ} (hs : 1 < s.re) :
    CompletedLFunctionResults.HasCompletedEulerProduct A φ s (ψ.completedLFunction s) := by
  have hΦ : ∀ v : RamanujanSelberg.Pl ℚ, Nonempty (@ArtinSatoTate.FrobAt ℚ (AlgebraicClosure ℚ) _ _ _ (AlgebraicClosure.instAlgebra ℚ) v) :=
    fun v => ArtinSatoTate.sanFrob ℚ _ v
  have h1 := ArtinSatoTate.sanDir ArtinSatoTate.profiniteHilbertTheory_holds (AlgebraicClosure ℚ) N ζ ψ (rho ψ hζ) hζ hψ (rho_val ψ hζ) (fun v => (hΦ v).some) s hs
  have hfin : HasProd (fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ A φ (.inl v) s)⁻¹) (ψ.LFunction s) := by
    refine (HasProd.congr_fun h1 ?_)
    intro v
    rw [fin_eq afe ψ hψ hζ hG A v s]
    exact (congrArg (·⁻¹) (euler ψ hψ hζ (hΦ v).some _)).symm
  have hinf := hasProd_fintype ((fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ A φ v s)⁻¹) ∘ (Sum.inr : InfinitePlace ℚ → _))
  have e : ∏ w, ((fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ A φ v s)⁻¹) ∘ (Sum.inr : InfinitePlace ℚ → _)) w = ψ.gammaFactor s := by
    rw [← inv_inv (ψ.gammaFactor s), ← gam_inv ψ, ← infiniteLFactorInv_eq_gammaFactor_inv ψ⁻¹ hζ hG A s, CompletedLFunctionResults.InfiniteLFactorInv, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun w _ => rfl
  rw [e] at hinf
  have h2 : HasProd (fun v => (CompletedLFunctionResults.InverseLocalLFactor₂ A φ v s)⁻¹) (ψ.LFunction s * ψ.gammaFactor s) := HasProd.sum hfin hinf
  have s0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have e3 : ψ.LFunction s * ψ.gammaFactor s = ψ.completedLFunction s := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inl s0),
      div_mul_cancel₀ _ (gam_ne ψ (by linarith))]
  rw [e3] at h2
  exact h2

end CompletedLFunctionTheory.ArtinLFunctionFromModel
end
end
section
open NumberField IsDedekindDomain Complex Filter Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel
open AutomorphicRepresentation (Fam Rep)
open LocalCorrespondence (lf)

theorem cont_eq {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ g s)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) : ∀ᶠ s in 𝓝[≠] z, f s = g s := by
  have hV : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  have hpc : IsPreconnected ({0, 1}ᶜ : Set ℂ) :=
    ((Set.toFinite ({0, 1} : Set ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have mem : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → s ∈ ({0, 1}ᶜ : Set ℂ) := fun s a b => by simp [a, b]
  have hgA : ∀ s ∈ ({0, 1}ᶜ : Set ℂ), AnalyticAt ℂ g s := fun s hs => by
    refine DifferentiableOn.analyticAt (s := ({0, 1}ᶜ : Set ℂ)) (fun t ht => ?_) (hV.mem_nhds hs)
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact (hg t ht.1 ht.2).differentiableWithinAt
  have hm : MeromorphicOn (fun s => f s - g s) ({0, 1}ᶜ : Set ℂ) := fun s hs => (hf s).sub (hgA s hs).meromorphicAt
  have h2 : meromorphicOrderAt (fun s => f s - g s) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    rw [h s hs, sub_self]
  have hz : meromorphicOrderAt (fun s => f s - g s) z = ⊤ := by
    by_contra hne
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected hpc (mem z hz0 hz1) (mem 2 (by norm_num) (by norm_num)) hne h2
  exact (meromorphicOrderAt_eq_top_iff.1 hz).mono fun s hs => sub_eq_zero.1 hs

variable {N : ℕ} [NeZero N] {ζ : AlgebraicClosure ℚ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

theorem fin_zero (χ : DirichletCharacter ℂ N) : {v : RamanujanSelberg.Pl ℚ | χ (Ideal.absNorm v.asIdeal) = 0}.Finite := by
  have inj : Function.Injective fun v : RamanujanSelberg.Pl ℚ => Ideal.absNorm v.asIdeal := fun v w e => by
    have h1 := ArtinSatoTate.RootsOfUnityResidue.absNorm_eq v
    have h2 := ArtinSatoTate.RootsOfUnityResidue.absNorm_eq w
    simp only at e
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    exact Subtype.ext (h1.symm.trans (e.trans h2))
  refine ((N.divisors.finite_toSet).preimage inj.injOn).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, NeZero.ne N⟩
  by_contra hd
  have hp := ArtinSatoTate.RootsOfUnityResidue.absNorm_prime v
  have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime _ _).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
  exact (hu.map χ).ne_zero hv

theorem sats (sl : AutomorphicRepresentation.SatLink) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (afe : CompletedLFunctionResults.ArtinFunctionalEquation ℚ ε) (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hζ : IsPrimitiveRoot ζ N) {π₁ : Rep ℚ 1} {φ₁ : Fam ℚ 1} (hr : π₁.Rec rec φ₁)
    (hG : φ₁.Gal (rho χ⁻¹ hζ)) : π₁.HasSatakeFamily fun v => {χ (Ideal.absNorm v.asIdeal)} := by
  obtain ⟨A, -⟩ := CompletedLFunctionTheory.psiE ℚ 1
  filter_upwards [(fin_zero χ).compl_mem_cofinite] with v hv
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
  have e0 := fin_eq afe χ hχ hζ hG A v 0
  simp only [neg_zero, cpow_zero, mul_one] at e0
  change LocalCorrespondence.detOn (1 - ((lf v).q : ℂ) ^ (-(0 : ℂ)) • (φ₁.fin v).ρ (A.Φ v)) (φ₁.fin v).inertiaInvariantsKerMonodromy = _ at e0
  simp only [neg_zero, cpow_zero, one_smul] at e0
  rcases submodule_fin_one_eq_bot_or_top (φ₁.fin v).inertiaInvariantsKerMonodromy with hb | ht
  · rw [hb, detOn_bot_fin_one] at e0
    exact absurd (by linear_combination e0) hv
  · rw [ht, detOn_top_fin_one] at e0
    have hΦ : ((φ₁.fin v).ρ (A.Φ v)) 0 0 = χ (Ideal.absNorm v.asIdeal) := by
      simp only [Matrix.sub_apply, Matrix.one_apply_eq] at e0
      linear_combination -e0
    obtain ⟨ι, hι⟩ := GaloisFamilyUniqueness₂.exI v
    have hN := (hG.1 v ι hι).1
    have unr : (φ₁.fin v).Unr := ⟨hN, top_unique (ht ▸ inf_le_left)⟩
    have hs := sl a ε rec hL ℚ 1 π₁ φ₁ hr.1 v
    obtain ⟨b, hb⟩ := hs.1.1 unr
    have := hs.2 b hb (A.Φ v) (A.frob v)
    rw [roots1, hΦ] at this
    rw [this]
    exact hb

end CompletedLFunctionTheory.ArtinLFunctionFromModel
end
end
section
open NumberField IsDedekindDomain Complex Filter Matrix Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel
open AutomorphicRepresentation (Fam Rep)

variable {N : ℕ} [NeZero N]

theorem conductorNorm_pos₂ (χ : Fam ℚ 1) : 0 < CompletedLFunctionResults.globalConductorNorm χ := by
  unfold CompletedLFunctionResults.globalConductorNorm
  apply mul_pos
  · have := NumberField.discr_ne_zero ℚ
    positivity
  · rw [finprod_def]
    split_ifs
    · refine Finset.prod_pos fun v _ => pow_pos ?_ _
      have hp := ArtinSatoTate.RootsOfUnityResidue.absNorm_prime v
      simp only [RamanujanSelberg.q]
      exact_mod_cast hp.pos
    · exact one_pos

theorem epsilon_eq_rootNumber_mul_cpow (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {E Λ Λ' : ℂ → ℂ} (mΛ : Meromorphic Λ)
    (u1 : ∀ s : ℂ, 1 < s.re → Λ s = χ.completedLFunction s) (u2 : ∀ s : ℂ, 1 < s.re → Λ' s = χ⁻¹.completedLFunction s)
    (hFE : ∀ᶠ s in codiscrete ℂ, Λ s = E s * Λ' (1 - s)) (hE : Differentiable ℂ E) (s : ℂ) :
    E s = χ.rootNumber * (N : ℂ) ^ (1 / 2 - s) := by
  have t1 : Tendsto (fun s : ℂ => 1 - s) (𝓝 (-1)) (𝓝 2) := by
    have := ((continuous_const (y := (1 : ℂ))).sub continuous_id).tendsto (-1)
    norm_num at this
    exact this
  have o2 : {t : ℂ | 1 < t.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have a1 : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), Λ s = χ.completedLFunction s :=
    cont_eq mΛ (fun s h0 h1 => DirichletCharacter.differentiableAt_completedLFunction χ s (Or.inl h0) (Or.inl h1)) u1
      (by norm_num) (by norm_num)
  have a2 : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), Λ' (1 - s) = χ⁻¹.completedLFunction (1 - s) :=
    nhdsWithin_le_nhds ((t1.eventually (Filter.mem_of_superset o2 fun t ht => ht)).mono fun s hs => u2 _ hs)
  have n2 : χ⁻¹.completedLFunction 2 ≠ 0 := by
    have hl := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 2 (Or.inl (by norm_num))
    have hg := gam_ne χ⁻¹ (s := 2) (by norm_num)
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (s := 2) (Or.inr (by norm_num)) (by norm_num)
    intro h0
    rw [h0, zero_div] at hl
    exact hn hl
  have c2 : ContinuousAt (fun s : ℂ => χ⁻¹.completedLFunction (1 - s)) (-1) := by
    have d := DirichletCharacter.differentiableAt_completedLFunction χ⁻¹ 2 (Or.inl (by norm_num)) (Or.inl (by norm_num))
    have : ContinuousAt χ⁻¹.completedLFunction (1 - (-1)) := by norm_num; exact d.continuousAt
    exact this.comp ((continuous_const.sub continuous_id).continuousAt)
  have a3 : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), χ⁻¹.completedLFunction (1 - s) ≠ 0 :=
    nhdsWithin_le_nhds (c2.eventually_ne (by norm_num; exact n2))
  have a4 : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), Λ s = E s * Λ' (1 - s) := BaseChangeAndInduction.ev_cod.1 hFE (-1)
  have ev : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), E s = χ.rootNumber * (N : ℂ) ^ (1 / 2 - s) := by
    filter_upwards [a1, a2, a3, a4] with s h1 h2 h3 h4
    have fe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hχ (1 - s)
    rw [sub_sub_cancel] at fe
    have ex : (1 - s - 1 / 2 : ℂ) = 1 / 2 - s := by ring
    rw [ex] at fe
    rw [h2, h1, fe] at h4
    have : (E s - χ.rootNumber * (N : ℂ) ^ (1 / 2 - s)) * χ⁻¹.completedLFunction (1 - s) = 0 := by
      linear_combination -h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h3)
  have hG : Differentiable ℂ fun s : ℂ => χ.rootNumber * (N : ℂ) ^ (1 / 2 - s) := fun s =>
    (DifferentiableAt.const_cpow ((differentiableAt_const _).sub differentiableAt_id)
      (Or.inl (by exact_mod_cast NeZero.ne N))).const_mul _
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun z _ => hE.analyticAt z) (fun z _ => hG.analyticAt z)
    isPreconnected_univ (Set.mem_univ (-1)) ev.frequently (Set.mem_univ s)

end CompletedLFunctionTheory.ArtinLFunctionFromModel
namespace CompletedLFunctionTheory
open AutomorphicRepresentation (Fam Rep)

theorem dirA : DirichletLFunctionReduction := by
  intro kit kd sl gu afe a ε rec hL N _ χ hχ
  have afe' := afe a ε rec hL
  obtain ⟨ζ, hζ⟩ := ArtinLFunctionFromModel.exZ N
  have hχi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]; exact hχ
  have hQ : SolubleTowers.Admissible ℚ := AutomorphicRepComparison.models.2.2.2.1 ℚ (Or.inl inferInstance)
  have sc : AutomorphicRepresentation.ScalarConj ℚ 1 (ArtinLFunctionFromModel.rho χ⁻¹ hζ) := fun c ι _ =>
    ⟨(ArtinLFunctionFromModel.rho χ⁻¹ hζ c).val 0 0, ArtinLFunctionFromModel.ext1 (by simp)⟩
  have adm := AutomorphicRepComparison.models.2.2.2.2 ℚ 1 (ArtinLFunctionFromModel.rho χ⁻¹ hζ) (ArtinLFunctionFromModel.rho_cont _ _) sc
  have tA := AutomorphicRepComparison.tAr kit kd AutomorphicRepComparison.models (AutomorphicRepComparison.cuspidalModelLifting_holds kit)
  obtain ⟨π₁, φ₁, cu, un, hr, hG₁⟩ :=
    tA.1 a ε rec hL ℚ hQ 1 (ArtinLFunctionFromModel.rho χ⁻¹ hζ) (ArtinLFunctionFromModel.rho_cont _ _) one_pos (fun W _ => ArtinLFunctionFromModel.submodule_fin_one_eq_bot_or_top W) adm
  have hS₁ := ArtinLFunctionFromModel.sats sl hL afe' χ hχ hζ hr hG₁
  refine ⟨⟨π₁, cu, un, hS₁⟩, fun π φ A s hc hS hR => ?_⟩
  have e1 : π = π₁ := by
    have hV := AutomorphicRepComparison.checks.2.2.1 ℚ 1 π π₁ hc cu ((hS.and hS₁).mono fun v h => ⟨_, h.1, h.2⟩)
    have hW : π.W = π₁.W := hc.2.1.trans cu.2.1.symm
    cases π
    cases π₁
    simp only at hV hW
    subst hV hW
    rfl
  subst e1
  have iso := (tA.2 a ε rec hL ℚ 1 π hc).2.2 φ₁ φ hr hR
  have hG : φ.Gal (ArtinLFunctionFromModel.rho χ⁻¹ hζ) := ArtinLFunctionFromModel.gal_iso hG₁ iso.1 iso.2
  obtain ⟨φ', hD⟩ := GaloisFamilyUniqueness₂.exDual φ
  have hG' : φ'.Gal (ArtinLFunctionFromModel.rho χ⁻¹⁻¹ hζ) := ArtinLFunctionFromModel.gal_dual (fun g => ArtinLFunctionFromModel.rho_inv χ⁻¹ hζ g) hG hD
  have hL1 : ∀ s : ℂ, 1 < s.re → CompletedLFunctionResults.HasCompletedEulerProduct A φ s (χ.completedLFunction s) := fun s hs =>
    ArtinLFunctionFromModel.lam_eq afe' χ hχ hζ hG A hs
  have hL2 : ∀ s : ℂ, 1 < s.re → CompletedLFunctionResults.HasCompletedEulerProduct A φ' s (χ⁻¹.completedLFunction s) := fun s hs =>
    ArtinLFunctionFromModel.lam_eq afe' χ⁻¹ hχi hζ hG' A hs
  obtain ⟨hRoot, -, -, Λ, Λ', mΛ, mΛ', hLam, hFE, -⟩ := (afe' 1 (ArtinLFunctionFromModel.rho χ⁻¹ hζ) (ArtinLFunctionFromModel.rho_cont _ _)).2 φ φ' A hG hD
  refine ⟨?_, fun hs => hL1 s hs⟩
  have u1 : ∀ s : ℂ, 1 < s.re → Λ s = χ.completedLFunction s := fun s hs => (hLam s hs).1.unique (hL1 s hs)
  have u2 : ∀ s : ℂ, 1 < s.re → Λ' s = χ⁻¹.completedLFunction s := fun s hs => (hLam s hs).2.unique (hL2 s hs)
  obtain ⟨-, W, -, hWe⟩ := hRoot
  have hE : Differentiable ℂ (CompletedLFunctionResults.globalEpsilon ε A φ) := by
    have e : CompletedLFunctionResults.globalEpsilon ε A φ = fun s => W * (CompletedLFunctionResults.globalConductorNorm φ : ℂ) ^ (1 / 2 - s) := funext (hWe A)
    rw [e]
    exact fun s => (DifferentiableAt.const_cpow ((differentiableAt_const _).sub differentiableAt_id)
      (Or.inl (by exact_mod_cast (ArtinLFunctionFromModel.conductorNorm_pos₂ φ).ne'))).const_mul _
  exact ArtinLFunctionFromModel.epsilon_eq_rootNumber_mul_cpow χ hχ mΛ u1 u2 hFE hE s
end CompletedLFunctionTheory
end
end
section
namespace CompletedLFunctionTheory
open AutomorphicRepComparison (AdmissibleModelClauses)
theorem rootNumberUnitNorm_holds : RootNumberUnitNorm := unitI shape infiniteLFactorGammaRealProduct_holds
section
variable (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists)
include S
theorem conductorComparison_holds : ConductorComparison := conductorComparisonReduction_holds S additiveCharacterUniqueness_holds psiE (dFc S) dIc
theorem artinFamilyFunctionalEquation_holds : ArtinFamilyFunctionalEquation := artinLFunctionOfBrauer_holds S brF epsilonInductivityDegreeZero_holds (pairC S) duD infiniteLFactorGammaRealProduct_holds fI1 fI2
theorem inducedTrivialEpsilonFormula_holds : InducedTrivialEpsilonFormula := inducedTrivialEpsilonReduction_holds S (artinFamilyFunctionalEquation_holds S) permutationRepresentationFamily_holds (pairC S) duD infiniteLFactorGammaRealProduct_holds fI1 fI2
end
variable (k : AutomorphicRepComparison.AutomorphicHypotheses)
include k
theorem artinFE : ForallLocalLanglands fun ε _ => ∀ (F : Type) [Field F] [NumberField F], CompletedLFunctionResults.ArtinFunctionalEquation F ε :=
  artinEveryFieldReduction_holds (galP k galoisFamilyUniqueness_holds (finiteFactors_statement_holds k)) (artinFamilyFunctionalEquation_holds k.sch) artLk (hermitianFamilyReduction_holds k.sch) rootNumberUnitNorm_holds (conductorComparison_holds k.sch) (dFc k.sch) dIc (finiteFactors_statement_holds k) infiniteLFactorGammaRealProduct_holds
theorem rootN : ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], CompletedLFunctionResults.RootNumber F ε rec :=
  rootNumberReduction_holds k duD (sumsC k.sch) (finiteFactors_statement_holds k) (hermitianFamilyReduction_holds k.sch) rootNumberUnitNorm_holds (conductorComparison_holds k.sch)
theorem hFour (x : TransferCuspidality.CuspidalityInputs) : CompletedLFunctionResults.PoleOrdersRootNumbersArtin := fun a ε rec h F _ _ =>
  ⟨poleOrderReduction_holds k x infiniteLFactorGammaRealProduct_holds duD (sumsC k.sch) (dFc k.sch) dIc (finiteFactors_statement_holds k) (wKc k) (cD k) a ε rec h F,
    rootN k a ε rec h F, artinFE k a ε rec h F,
    fun K _ _ _ => ⟨epsA k duD epsilonInductivityDegreeZero_holds (inducedTrivialEpsilonFormula_holds k.sch) (conductorComparison_holds k.sch) (finiteFactors_statement_holds k) (conv k (finiteFactors_statement_holds k)) fI1 fI2 a ε rec h F K,
      inducedConductorReduction_holds k duD epsilonInductivityDegreeZero_holds (inducedTrivialEpsilonFormula_holds k.sch) (conductorComparison_holds k.sch) additiveCharacterUniqueness_holds psiE (dFc k.sch) dIc (finiteFactors_statement_holds k) (conv k (finiteFactors_statement_holds k)) fI1 fI2 a ε rec h F K⟩⟩
theorem zeta : CompletedLFunctionResults.DedekindZetaAsAutomorphicL := dedekindZetaReduction_holds k duD (pairC k.sch) (dFc k.sch) dIc (cD k) (hermitianFamilyReduction_holds k.sch) rootNumberUnitNorm_holds (conductorComparison_holds k.sch)
theorem dirichlet (d : AdmissibleModelClauses) (l : AutomorphicRepresentation.SatLink) : CompletedLFunctionResults.Dirichlet := dirA k d l galoisFamilyUniqueness_holds fun a ε rec h => artinFE k a ε rec h ℚ
theorem frobOps (x : TransferCuspidality.CuspidalityInputs) (l : AutomorphicRepresentation.SatLink) : CompletedLFunctionResults.FrobOps := frobeniusOperationsReduction_holds k x l (finiteFactors_statement_holds k) (conv k (finiteFactors_statement_holds k))
theorem condChk (d : AdmissibleModelClauses) (l : AutomorphicRepresentation.SatLink) : CompletedLFunctionResults.TrivialAndDirichletConductors := dirichletComparison_holds k duD psiE (rootN k) (zeta k) (dirichlet k d l)
end CompletedLFunctionTheory
end
section
namespace CompletedLFunctionResults
theorem h4G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : PoleOrdersRootNumbersArtin := CompletedLFunctionTheory.hFour (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) TransferCuspidality.CuspidalityAssembly.localIsogenyCalculus_holds
theorem complementsG (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Complements :=
  have k := AutomorphicRepComparison.automorphicHypotheses_of_assumption hG
  have d := AdmissibleField.admissibleFieldClauses_hold hG
  have l := AutomorphicRepComparison.tLa (WeilDeligneDictionary.checksS (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG))
  ⟨h4G hG, CompletedLFunctionTheory.zeta k, CompletedLFunctionTheory.dirichlet k d l, CompletedLFunctionTheory.nV2 k d (LocalCorrespondence.llc_of_GA1 hG) (CompletedLFunctionTheory.finiteFactors_statement_holds k), CompletedLFunctionTheory.frobOps k TransferCuspidality.CuspidalityAssembly.localIsogenyCalculus_holds l,
    CompletedLFunctionTheory.condChk k d l⟩
end CompletedLFunctionResults
end
