import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
set_option autoImplicit false
open ArtinSoluble
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.ModelBaseChange

theorem card_bot' (v : QPlace) :
    Nat.card (𝓞 (⊥ : DworkFamily.St.Fld) ⧸ Ideal.under (𝓞 (⊥ : DworkFamily.St.Fld)) v.ideal) = v.char :=
  AutomorphyLiftingStatement.card_bot v.char_prime v.isMaximal v.char_mem

theorem frob_bot (v : QPlace) {s0 : GQ} (hs : v.IsFrob s0) : CharactersWithLocalConditions.IsFrob ⊥ v.ideal s0⁻¹ := by
  refine ⟨?_, fun x => ?_⟩
  · show s0⁻¹ ∈ IntermediateField.fixingSubgroup (⊥ : IntermediateField ℚ CharactersWithLocalConditions.Qb)
    rw [IntermediateField.fixingSubgroup_bot]; trivial
  · rw [card_bot' v]
    exact hs x

theorem dvd_of_C {k : DworkFamily.St.Fld} [NumberField k] {v : QPlace} {s0 : GQ} (hs : v.IsFrob s0) {r n : ℕ}
    (hr : Nat.card (𝓞 k ⧸ Ideal.under (𝓞 k) v.ideal) = v.char ^ r)
    (h : ∃ y ∈ DworkFamily.St.Gal k, (s0 ^ n)⁻¹ * y ∈ v.I) : r ∣ n := by
  obtain ⟨y, hy, hi⟩ := h
  have hφ := frob_bot v hs
  have hmax : (Ideal.under (𝓞 k) v.ideal).IsMaximal := CharactersWithLocalConditions.under_max k v.ideal
  have hnorm : Ideal.absNorm (Ideal.under (𝓞 k) v.ideal) = v.char ^ r := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hr
  refine (ArtinSatoTate.EmbeddingsAndPrimes.pow_mem_iff (Ideal.under (𝓞 k) v.ideal) (CharactersWithLocalConditions.under_ne_bot k v.ideal)
    v.char_prime.two_le hnorm n).1 fun a => ?_
  set x := algebraMap (𝓞 k) CharactersWithLocalConditions.Zb a
  have h1 : ((s0 ^ n)⁻¹ * y) • x - x ∈ v.ideal := CharactersWithLocalConditions.mem_Ine.1 hi x
  rw [mul_smul, CharactersWithLocalConditions.smul_alg hy a, ← inv_pow] at h1
  have h2 := CharactersWithLocalConditions.frob_pow hφ n x
  rw [card_bot' v] at h2
  rw [← Ideal.Quotient.eq, h2] at h1
  show algebraMap (𝓞 k) CharactersWithLocalConditions.Zb (a ^ v.char ^ n - a) ∈ v.ideal
  rw [map_sub, map_pow, ← Ideal.Quotient.eq, map_pow]
  exact h1

theorem C_of {k : DworkFamily.St.Fld} [NumberField k] {v : QPlace} {s0 : GQ} (hs : v.IsFrob s0) {r : ℕ}
    (hr : Nat.card (𝓞 k ⧸ Ideal.under (𝓞 k) v.ideal) = v.char ^ r) :
    ∃ y ∈ DworkFamily.St.Gal k, (s0 ^ r)⁻¹ * y ∈ v.I := by
  obtain ⟨ψ, hψ⟩ := CharactersWithLocalConditions.exists_frob k v.ideal
  have hφ := frob_bot v hs
  refine ⟨ψ⁻¹, inv_mem hψ.1, CharactersWithLocalConditions.mem_Ine.2 fun x => ?_⟩
  rw [← Ideal.Quotient.eq, mul_smul, ← inv_pow, CharactersWithLocalConditions.frob_pow hφ r, card_bot' v]
  have e2 := CharactersWithLocalConditions.frob_pow hψ 1 (ψ⁻¹ • x)
  rw [pow_one, pow_one, smul_inv_smul, hr] at e2
  exact e2.symm

theorem resDeg_eq {p : ℕ} [Fact p.Prime] {w : Place p} {v : QPlace} {g : 𝔾 p} (hw : w = g • Place.ofQ p v)
    (hI : Set.BijOn (toAbsoluteGalois p) w.I v.I) (hF : ∀ φ, w.IsFrobQ φ → v.IsFrob (toAbsoluteGalois p φ))
    (K : LimitField p) (k : DworkFamily.St.Fld) [NumberField k] (hK : ∀ x, x ∈ K ↔ toAbsoluteGalois p x ∈ DworkFamily.St.Gal k) {r : ℕ}
    (hr : Nat.card (𝓞 k ⧸ Ideal.under (𝓞 k) v.ideal) = v.char ^ r) : w.resDeg K = r := by
  obtain ⟨s1, hs1⟩ := v.exists_isFrob
  set φL : 𝔾 p := g * ArtinSoluble.ofSeq p (fun _ => s1) * g⁻¹
  have hQ : w.IsFrobQ φL := ⟨g, fun _ => v, fun _ => s1, hw, fun _ => hs1, by
    show φL⁻¹ * φL ∈ w.I
    rw [inv_mul_cancel]; exact w.I.one_mem⟩
  have hs0 : v.IsFrob (toAbsoluteGalois p φL) := hF φL hQ
  refine Nat.dvd_antisymm ?_ ?_
  · refine (Place.Aux.resDeg_dvd_iff hQ K r).2 ?_
    obtain ⟨y', hy', hi'⟩ := C_of hs0 hr
    obtain ⟨i, hiw, hie⟩ := hI.surjOn hi'
    refine ⟨φL ^ r * i, (hK _).2 ?_, ?_⟩
    · rw [map_mul, hie, map_pow, mul_inv_cancel_left]
      exact hy'
    · rw [inv_mul_cancel_left]; exact hiw
  · obtain ⟨y, hyK, hyI⟩ := (Place.Aux.resDeg_dvd_iff hQ K _).1 (dvd_refl (Place.resDeg (K : Subgroup (𝔾 p)) w))
    have h1 : toAbsoluteGalois p y ∈ DworkFamily.St.Gal k := (hK y).1 hyK
    have h2 := hI.mapsTo hyI
    rw [map_mul, map_inv, map_pow] at h2
    exact dvd_of_C hs0 hr ⟨toAbsoluteGalois p y, h1, h2⟩

end ArtinGaloisProofs.ModelBaseChange
