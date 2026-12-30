import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.CharacterGlobalLocal
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.AutomorphicDatum
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.LocalArtinTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
set_option autoImplicit false
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem cc_sq {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  rw [AlgEquiv.mul_apply, hφ, hφ, star_star, AlgEquiv.one_apply]

theorem isComplexConjugation_of_isCC {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : AutomorphicRepresentationsGL.IsCx c := by
  obtain ⟨φ, hφ⟩ := hc
  exact ⟨φ, fun z => by rw [hφ z]; rfl⟩

theorem noZeta {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) {K : Fld}
    (hK : ∀ P : Ideal Zb, ArtinGalois.Data.Over p P → Ine P ≤ Gal K) : AutomorphyLiftingStatement.NoZeta p K := by
  intro z hz hzp
  by_contra h1
  have o : orderOf z = p := orderOf_eq_prime hzp h1
  have prim : IsPrimitiveRoot z p := o ▸ IsPrimitiveRoot.orderOf z
  have prim2 : IsPrimitiveRoot (z ^ 2) p :=
    prim.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm p2))
  obtain ⟨P, hP, hpP⟩ := AutomorphyLiftingStatement.exists_over hp.out
  obtain ⟨h, hh, e⟩ := TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq hP hpP prim prim2
  have := CharactersWithLocalConditions.mem_Gal.1 (hK P ⟨hP, hpP⟩ hh) z hz
  rw [this] at e
  have z0 : z ≠ 0 := prim.ne_zero hp.out.ne_zero
  have : z = 1 := by
    have : z * z = z * 1 := by rw [mul_one, ← pow_two, ← e]
    exact mul_left_cancel₀ z0 this
  exact h1 this

def ConjugationFixedSubfield (K : Fld) (c : G) : Fld where
  carrier := {a | a ∈ K ∧ c a = a}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [map_mul, ha.2, hb.2]⟩
  one_mem' := ⟨one_mem _, map_one _⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  algebraMap_mem' := fun r => ⟨K.algebraMap_mem r, AlgEquiv.commutes c r⟩
  inv_mem' := fun a ha => ⟨inv_mem ha.1, by rw [map_inv₀, ha.2]⟩

theorem mem_fixedSubfield_iff {K : Fld} {c : G} {a : Qb} : a ∈ ConjugationFixedSubfield K c ↔ a ∈ K ∧ c a = a := Iff.rfl

section
variable {K : Fld} {c₀ : G}

theorem c_mem (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K) {a : Qb} (ha : a ∈ K) : c₀ a ∈ K :=
  CharactersWithLocalConditions.mem_of_fixed fun g hg => by
    have h2 := CharactersWithLocalConditions.mem_Gal.1 (hn g hg) a ha
    have s := cc_sq hc
    calc g (c₀ a) = c₀ ((c₀ * g * c₀) a) := by
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply c₀ c₀, s, AlgEquiv.one_apply]
      _ = c₀ a := by rw [h2]

theorem cc_agree (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K)
    (hall : ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → c' * c₀ ∈ Gal K) {c' : G} (h' : RegularReciprocity.St.IsComplexConjugationElement c') {a : Qb} (ha : a ∈ K) :
    c' a = c₀ a := by
  have := CharactersWithLocalConditions.mem_Gal.1 (hall c' h') (c₀ a) (c_mem hc hn ha)
  rwa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply c₀ c₀, cc_sq hc, AlgEquiv.one_apply] at this

end
end ArtinGaloisProofs.GlobalMinusCharacter

namespace ArtinGaloisProofs.GlobalMinusCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement
section
variable {K : Fld} {c₀ : G}

def cK (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K) : K ≃ₐ[ℚ] K where
  toFun x := ⟨c₀ (x : Qb), c_mem hc hn x.2⟩
  invFun x := ⟨c₀ (x : Qb), c_mem hc hn x.2⟩
  left_inv x := Subtype.ext (by
    show c₀ (c₀ (x : Qb)) = x
    rw [← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply])
  right_inv x := Subtype.ext (by
    show c₀ (c₀ (x : Qb)) = x
    rw [← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply])
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' r := Subtype.ext (by simp)

theorem coe_cK_apply (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K) (x : K) :
    ((cK hc hn x : K) : Qb) = c₀ (x : Qb) := rfl

theorem isCMField_of_complexConj [FiniteDimensional ℚ K] (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K)
    (hall : ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → c' * c₀ ∈ Gal K) (hout : c₀ ∉ Gal K) :
    letI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    NumberField.IsCMField K := by
  letI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  refine WeilDeligneTheory.R.cm_of (cK hc hn) (fun φ x => ?_) (fun e => hout (CharactersWithLocalConditions.mem_Gal.2 fun a ha => ?_))
  · obtain ⟨j, hj⟩ := WeilDeligneTheory.R.ext_emb (T := K) (E := ℂ) (IntermediateField.val K).toRingHom φ
    obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj j
    have h' : RegularReciprocity.St.IsComplexConjugationElement c' := ⟨j, fun z => by rw [hc' z]; rfl⟩
    rw [← hj, ← hj]
    show j (c₀ (x : Qb)) = _
    rw [← cc_agree hc hn hall h' x.2, hc']
    rfl
  · have := congrArg (fun f : K ≃ₐ[ℚ] K => ((f ⟨a, ha⟩ : K) : Qb)) e
    simpa [coe_cK_apply] using this

theorem plus [FiniteDimensional ℚ K] (hc : RegularReciprocity.St.IsComplexConjugationElement c₀) (hn : ∀ g ∈ Gal K, c₀ * g * c₀ ∈ Gal K)
    (hall : ∀ c', RegularReciprocity.St.IsComplexConjugationElement c' → c' * c₀ ∈ Gal K) (hout : c₀ ∉ Gal K) : AutomorphicRepresentationsGL.Plus (ConjugationFixedSubfield K c₀) K := by
  letI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  refine ⟨inferInstance, .inr (isCMField_of_complexConj hc hn hall hout), fun a => ⟨fun ⟨ha, hca⟩ => ⟨ha, fun φ => ?_⟩,
    fun ⟨ha, h⟩ => ⟨ha, ?_⟩⟩⟩
  · obtain ⟨c', hc'⟩ := CharactersWithLocalConditions.exists_conj φ
    have h' : RegularReciprocity.St.IsComplexConjugationElement c' := ⟨φ, fun z => by rw [hc' z]; rfl⟩
    rw [← hc', cc_agree hc hn hall h' ha, hca]
  · obtain ⟨φ, hφ⟩ := hc
    exact φ.injective ((hφ a).trans (h φ))
end
end ArtinGaloisProofs.GlobalMinusCharacter
