import Gln.ArtinConjecture.GaloisFields.NumberFields.PrescribedSplitting.RootsOfUnityTraces
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Ideal Polynomial
namespace ArtinGaloisProofs.SplitPrimesGaloisFields

theorem cyc_core (p f : ℕ) [hp : Fact p.Prime] (hf : 0 < f) :
    ∃ (C : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField C), IsTotallyReal C ∧
      IsAbelianGalois ℚ C ∧ ∀ (q : Ideal (𝓞 C)) [q.IsPrime] [q.LiesOver (span {(p : ℤ)})],
        q.ramificationIdx ℤ = 1 ∧ q.inertiaDeg ℤ = f := by
  haveI : NeZero (p ^ f + 1) := ⟨by omega⟩
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  haveI : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := inferInstance
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (p ^ f + 1)
  set K := IntermediateField.adjoin ℚ {ζ} with hKdef
  haveI hK : IsCyclotomicExtension {p ^ f + 1} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField K := IsCyclotomicExtension.numberField {p ^ f + 1} ℚ K
  have hz := IsCyclotomicExtension.zeta_spec (p ^ f + 1) ℚ K
  set z : K := IsCyclotomicExtension.zeta (p ^ f + 1) ℚ K
  set x : AlgebraicClosure ℚ := (z : AlgebraicClosure ℚ)
  have hx : x ^ (p ^ f + 1) = 1 := by
    rw [← IntermediateField.coe_pow, hz.pow_eq_one]; rfl
  have hpf : p ^ f + 1 - 1 = p ^ f := by omega
  set C := IntermediateField.adjoin ℚ {x + x ^ (p ^ f + 1 - 1)}
  have hwK : x + x ^ (p ^ f + 1 - 1) ∈ K := add_mem z.2 (pow_mem z.2 _)
  have hCK : C ≤ K := IntermediateField.adjoin_simple_le_iff.2 hwK
  haveI : FiniteDimensional ℚ C :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  haveI : NumberField C := { }
  refine ⟨C, inferInstance, tr (by omega) hx, ?_, ?_⟩
  · have h1 : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p ^ f + 1} ℚ K
    exact @IsAbelianGalois.of_algHom _ _ _ _ _ _ _ _ (IntermediateField.inclusion hCK) h1
  intro q _ _
  letI : Algebra C K := (IntermediateField.inclusion hCK).toAlgebra
  set τ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod (p ^ f + 1) K).symm (-1) with hτdef
  set θ : 𝓞 K := hz.toInteger
  have hθ : IsPrimitiveRoot θ (p ^ f + 1) := hz.toInteger_isPrimitiveRoot
  have hgen : Algebra.adjoin ℤ {θ} = ⊤ := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz
  have hv : ((IsCyclotomicExtension.Rat.galEquivZMod (p ^ f + 1) K τ : ZMod (p ^ f + 1))).val = p ^ f := by
    rw [hτdef, MulEquiv.apply_symm_apply, Units.val_neg, Units.val_one]
    exact ZMod.val_neg_one (p ^ f)
  have hτz : τ z = z ^ (p ^ f) := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq _ _ τ hz.pow_eq_one, hv]
  have hτ : τ • θ = θ ^ (p ^ f) := by
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq _ _ τ hθ.pow_eq_one, hv]
  have hττ : ∀ y : K, τ (τ y) = y := by
    intro y
    have : τ * τ = 1 := by
      rw [hτdef, ← map_mul, neg_one_mul, neg_neg, map_one]
    rw [← AlgEquiv.mul_apply, this, AlgEquiv.one_apply]
  have hwz : (⟨x + x ^ (p ^ f + 1 - 1), hwK⟩ : K) = z + τ z := by
    apply Subtype.ext
    rw [hτz]
    show x + x ^ (p ^ f + 1 - 1) = ((z + z ^ (p ^ f) : K) : AlgebraicClosure ℚ)
    rw [hpf]; rfl
  have hwE : (⟨x + x ^ (p ^ f + 1 - 1), hwK⟩ : K) ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hst : τ ∈ MulAction.stabilizer Gal(K/ℚ) (⟨x + x ^ (p ^ f + 1 - 1), hwK⟩ : K) := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, hwz, map_add, hττ, add_comm]
    exact (Subgroup.zpowers_le.2 hst) hσ
  have hCE : C ≤ (IntermediateField.fixedField (Subgroup.zpowers τ)).map K.val :=
    IntermediateField.adjoin_simple_le_iff.2 ⟨_, hwE, rfl⟩
  have hfix : ∀ c : 𝓞 C, τ • (algebraMap (𝓞 C) (𝓞 K) c) = algebraMap (𝓞 C) (𝓞 K) c := by
    intro c
    obtain ⟨y, hy, hyc⟩ := hCE (c : C).2
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have e : algebraMap (𝓞 K) K (algebraMap (𝓞 C) (𝓞 K) c) = y := by
      apply Subtype.ext
      exact (show _ = ((c : C) : AlgebraicClosure ℚ) from rfl).trans hyc.symm
    show τ (algebraMap (𝓞 K) K (algebraMap (𝓞 C) (𝓞 K) c)) = _
    rw [e]
    exact (IntermediateField.mem_fixedField_iff _ _).1 hy τ (Subgroup.mem_zpowers τ)
  have hwC : x + x ^ (p ^ f + 1 - 1) ∈ C := IntermediateField.mem_adjoin_simple_self ℚ _
  have hint : IsIntegral ℤ (⟨_, hwC⟩ : C) := by
    have hinj : Function.Injective ((IntermediateField.inclusion hCK).restrictScalars ℤ) :=
      (IntermediateField.inclusion hCK).injective
    rw [← isIntegral_algHom_iff _ hinj]
    have : ((IntermediateField.inclusion hCK).restrictScalars ℤ) ⟨_, hwC⟩ =
        algebraMap (𝓞 K) K (θ + θ ^ (p ^ f)) := by
      rw [map_add, map_pow]
      exact hwz.trans (by rw [hτz]; rfl)
    rw [this]
    exact (θ + θ ^ (p ^ f)).isIntegral_coe
  have hw : algebraMap (𝓞 C) (𝓞 K) ⟨⟨_, hwC⟩, hint⟩ = θ + θ ^ (p ^ f) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_add, map_pow]
    exact hwz.trans (by rw [hτz]; rfl)
  exact prime_part hf K C τ hθ hgen hτ hfix _ hw q

end ArtinGaloisProofs.SplitPrimesGaloisFields
