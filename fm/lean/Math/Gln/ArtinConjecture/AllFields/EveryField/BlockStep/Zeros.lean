import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasures
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Hensel
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.DeepPrime
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Derivative
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.NearbyCharacters
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble Iwasawa
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T₀ : F.Lev} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CA.IsCNL O]
  [PComplete p O] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {g : F.G}

theorem exists_zeros (f1 : F.F1) (large : S.Large) (deep : S.IsDeep) (pair : IsPair S ρ χ) (reg : IsReg S ρ χ g) (sp : (ρ g).charpoly.Splits)
    (zero : der χ (xi S ρ) 1 = 0) (sm : Smooth χ (xi S ρ)) (good : IsGood S T₀ ρ χ) :
    ∃ T ≥ T₀, IsGood S T ρ χ ∧ ∀ μ : Iwasawa O (ClassGroupModTorsion T), der χ μ 1 ≠ 0 → ∃ χ', IsPair T ρ χ' ∧ der χ' μ 1 ≠ 0 ∧ der χ' (xi T ρ) 1 = 0 ∧
      ∃ w ∉ T, IsGood S (T.add w) ρ χ ∧ Smooth χ' (xi (T.add w) ρ) ∧ ∃ φ : F.G, w.IsFrob F.G φ ∧ (ρ φ).charpoly.eval (χ' φ : O) = 0 := by
  classical
  obtain ⟨T, hT0, goodT, unif, τ, ρτ, τS, ⟨η₂, h₂⟩, η₁, h₁, d⟩ :=
    ArtinAllFieldsProofs.CharacterZeros.exists_level f1 large deep pair reg zero sm good
  obtain ⟨ι₀, ι₁, _, _, _, _, ρ₀, ρ₁, α, r₀, r₁, prod, -, hα1, hα, prim⟩ :=
    ArtinAllFieldsProofs.CharacterZeros.exists_prime f1 large deep pair reg sp zero sm
  obtain ⟨N₁, hN₁⟩ := prim T goodT τ ρτ τS
  have le : S ≤ T := goodT.le
  have levelT := ArtinAllFieldsProofs.CharacterZeros.level_of_le le pair.level
  obtain ⟨N₂, -, hN₂⟩ := ArtinAllFieldsProofs.CharacterZeros.isPair_close (ArtinAllFieldsProofs.CharacterZeros.isPair_of_good pair goodT)
  obtain ⟨zT, -⟩ := IsGood.simple goodT pair zero sm
  obtain ⟨N₃, hN₃⟩ := ArtinAllFieldsProofs.CharacterZeros.exists_not_mem_pow (sub_ne_zero.2 hα)
  refine ⟨T, hT0, goodT, fun μ hμ => ?_⟩
  obtain ⟨N₄, hN₄⟩ := ArtinAllFieldsProofs.CharacterZeros.exists_not_mem_pow hμ
  have hτ : χ τ = 1 := pair.level τ τS
  obtain ⟨k, hk, χ', lev', close, z', eq'⟩ := ArtinAllFieldsProofs.CharacterZeros.exists_zero_near pair.char levelT pair.small zT
    (g := g) hτ hα hα1 η₁ η₂ h₁ h₂ d (max (max N₁ N₂) (max N₃ N₄) + 1)
  have cl : ∀ M ≤ max (max N₁ N₂) (max N₃ N₄) + 1, ∀ h, (χ' h : O) - χ h ∈ IsLocalRing.maximalIdeal O ^ M :=
    fun M hM h => Ideal.pow_le_pow_right hM (close h)
  have pair' : IsPair T ρ χ' := hN₂ χ' lev' (cl N₂ (by omega))
  have k1 : 1 ≤ k := by omega
  have dμ : der χ' μ 1 ≠ 0 := by
    intro h0
    have := ArtinAllFieldsProofs.CharacterZeros.der_one_sub_mem pair.char levelT lev' pair.small (cl N₄ (by omega)) μ
    rw [h0, zero_sub] at this
    exact hN₄ ((Ideal.neg_mem_iff _).1 this)
  have hτ' : χ' τ ≠ 1 := by
    intro h1
    apply hN₃
    have e : (χ' g : O) ^ p ^ k = α ^ p ^ k := by
      rw [← eq', map_mul, Units.val_mul, h1, Units.val_one, one_mul, map_pow, Units.val_pow_eq_pow_val]
    have := ArtinAllFieldsProofs.CharacterZeros.eq_of_pow_eq pair.char e
    have c3 := cl N₃ (by omega) g
    rwa [this] at c3
  obtain ⟨q, hq, hw, good', hφT, ev, e₁, d₁, ℓ, lined, ne⟩ :=
    hN₁ k χ' k1 pair' (cl N₁ (by omega)) z' eq' hτ'
  have hφ : ∃ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), η (toG T (Lines.inK F.G q.φ)) ≠ 1 := by
    refine ⟨η₂, ?_⟩
    rw [hφT, map_mul, map_mul, map_pow, map_pow, ArtinAllFieldsProofs.CharacterZeros.multiplicative_zmod_pow_prime_pow_eq_one _ k1, mul_one]
    exact h₂
  have sm' := ArtinAllFieldsProofs.CharacterZeros.smooth_add_of_galVec large deep pair goodT pair' z'
    (ArtinAllFieldsProofs.CharacterZeros.isRep_mono r₀ le) (ArtinAllFieldsProofs.CharacterZeros.isRep_mono r₁ le) prod hq hw good' hφ (unif q hq hw) e₁ d₁ lined ne
  have hK : q.φ ∈ F.G := hq.isFrob.1
  have e : ((Lines.inK F.G q.φ : F.G) : 𝔾 p) = q.φ := by rw [Lines.inK_of_mem hK]
  refine ⟨χ', pair', dμ, z', q.w, hw, good', sm', Lines.inK F.G q.φ, ?_, ev⟩
  rw [e]; exact hq.isFrob

end ArtinAllFields.EF.BlockStep₂
