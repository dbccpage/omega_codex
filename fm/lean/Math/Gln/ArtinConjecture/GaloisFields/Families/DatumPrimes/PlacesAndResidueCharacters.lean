import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat

lemma mem_Gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := CharactersWithLocalConditions.mem_Gal

lemma Gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := CharactersWithLocalConditions.Gal_anti h

lemma under_smul {k : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal k) (P : Ideal Zb) :
    (g • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext x
  simp only [Ideal.under, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, CharactersWithLocalConditions.smul_alg (inv_mem hg)]

lemma under_eq_of_le {k k' : Fld} (h : k ≤ k') {P P' : Ideal Zb}
    (e : P.under (𝓞 k') = P'.under (𝓞 k')) : P.under (𝓞 k) = P'.under (𝓞 k) := by
  ext x
  obtain ⟨a, ha⟩ := CharactersWithLocalConditions.exists_alg (k := k') (algebraMap (𝓞 k) Zb x) (by rw [CharactersWithLocalConditions.coe_alg]; exact h (x : k).2)
  have := congrArg (fun I => a ∈ I) e
  simpa [Ideal.under, Ideal.mem_comap, ha] using this

lemma under_ne_bot (k : Fld) [NumberField k] (P : Ideal Zb) [hP : P.IsMaximal] : P.under (𝓞 k) ≠ ⊥ := by
  have : (P.under (𝓞 k)).IsMaximal := Ideal.IsMaximal.under (𝓞 k) P
  exact Ring.ne_bot_of_isMaximal_of_not_isField this (NumberField.RingOfIntegers.not_isField k)

def placeOf (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : RamanujanSelberg.Pl k where
  asIdeal := P.under (𝓞 k)
  isPrime := Ideal.IsPrime.under (𝓞 k) P
  ne_bot := under_ne_bot k P

@[simp] lemma placeOf_asIdeal (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) :
    (placeOf k P hP).asIdeal = P.under (𝓞 k) := rfl

lemma place_ext {k : Fld} {v w : RamanujanSelberg.Pl k} (h : v.asIdeal = w.asIdeal) : v = w :=
  HeightOneSpectrum.ext h

lemma finite_over (k : Fld) [NumberField k] (p : ℕ) (hp : p ≠ 0) :
    {v : RamanujanSelberg.Pl k | (p : 𝓞 k) ∈ v.asIdeal}.Finite := by
  have hI : (Ideal.span {(p : 𝓞 k)}) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hp
  refine (Ideal.finite_factors hI).subset fun v hv => ?_
  show v.asIdeal ∣ _
  rw [Ideal.dvd_span_singleton]; exact hv

lemma exists_unif (k : Fld) [NumberField k] (v : RamanujanSelberg.Pl k) :
    ∃ u : v.adicCompletion k, Valued.v u = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  exact ⟨_, (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v π).trans hπ⟩

lemma exists_surjective_log_residueField_units (k : Fld) [NumberField k] (v : RamanujanSelberg.Pl k) (m : ℕ) (h : (Ideal.absNorm v.asIdeal : ZMod m) = 1) :
    ∃ f : (𝓞 k ⧸ v.asIdeal)ˣ →* Multiplicative (ZMod m), Function.Surjective f := by
  have hM : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 k ⧸ v.asIdeal) := Ideal.Quotient.field _
  have hfin : Nat.card (𝓞 k ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have hcyc : IsCyclic (𝓞 k ⧸ v.asIdeal)ˣ := inferInstance
  have hcu : Nat.card (𝓞 k ⧸ v.asIdeal)ˣ = Nat.card (𝓞 k ⧸ v.asIdeal) - 1 := Nat.card_units _
  have h1 : 1 ≤ Ideal.absNorm v.asIdeal := by
    rw [← hfin]; exact Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  have hd : m ∣ Nat.card (𝓞 k ⧸ v.asIdeal)ˣ := by
    rw [hcu, hfin, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, h, Nat.cast_one, sub_self]
  refine ⟨(AddMonoidHom.toMultiplicative (ZMod.castHom hd (ZMod m)).toAddMonoidHom).comp
    (zmodCyclicMulEquiv hcyc).symm.toMonoidHom, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := ZMod.ringHom_surjective (ZMod.castHom hd (ZMod m)) (Multiplicative.toAdd y)
  refine ⟨zmodCyclicMulEquiv hcyc (Multiplicative.ofAdd z), ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact hz
end ArtinGaloisProofs.F0K_dat
