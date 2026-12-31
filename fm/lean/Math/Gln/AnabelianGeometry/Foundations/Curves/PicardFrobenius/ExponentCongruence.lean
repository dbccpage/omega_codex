import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerRoots

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_isPrimitiveRoot_mem_closureConstantField {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p] (n : ℕ)
    (hn : 1 ≤ n) (hpn : ¬ p ∣ n) : ∃ ζ : Cl K, IsPrimitiveRoot ζ n ∧ ζ ∈ ClosureConstantField (K := K) p := by
  have : NeZero (n : Cl K) := ⟨by rw [Ne, CharP.cast_eq_zero_iff (Cl K) p]; exact hpn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cl K) n
  refine ⟨ζ, hζ, Subfield.subset_closure ?_⟩
  have hco : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpn
  refine ⟨n.totient, Nat.totient_pos.mpr (by omega), ?_⟩
  have hm : p ^ n.totient ≡ 1 [MOD n] := Nat.ModEq.pow_totient hco
  rw [pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, hm, ← pow_eq_pow_mod_of_pow_eq_one₇ hζ.pow_eq_one, pow_one]

theorem fxM_of_parts (hFr : FrobeniusOverConstantsExists) (hP : PowerAgreesWithFrobeniusOnTorsion) : FrobeniusModelForPicardAction := by
  intro p hp ka K _ _ _ _ _ hKf L hL hK hT r hr hrp σ hσK b hb
  obtain ⟨q, s, hq, hsc, hso, hsK⟩ := hFr p hp ka K hKf L hL hK hT
  obtain ⟨M, hM, hMc⟩ := hP p hp ka K hKf L hL hK hT r hr hrp σ hσK q s hq hsc hso hsK
  refine ⟨q, M, s, hM, hq, hsc, hso, fun c => ?_⟩
  obtain ⟨n, hPic, hroot⟩ := hMc c
  refine ⟨n, hPic, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have hpn : ¬ p ∣ r ^ c := by
    intro h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr.out).mp (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨ζ, hζ, hζK⟩ := exists_isPrimitiveRoot_mem_closureConstantField (K := K) p (r ^ c) (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ hr.out.ne_zero)) hpn
  let _ := SubfieldInclusionAlgebra hL
  set zc : ClosureConstantField (K := K) p := ⟨ζ, hζK⟩
  set zL : L := algebraMap _ L zc with hzL
  have hzL' : ((zL : L) : Cl K) = ζ := rfl
  have hzp : IsPrimitiveRoot zL (r ^ c) :=
    IsPrimitiveRoot.of_map_of_injective (f := L.subtype) (by exact hζ) Subtype.val_injective
  have hz1 : zL ^ (r ^ c) = 1 := hzp.pow_eq_one
  have hσit : ∀ k : ℕ, (⇑σ.σ)^[k] zL = zL ^ (PadicInt.appr b c ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hb c zL hz1, ← pow_mul, pow_succ, mul_comm]
  have hsit : ∀ k : ℕ, (PadicSections.O.ConstantPreservingAutPowers.pow s k).σ zL = zL ^ (q ^ k) := by
    intro k
    induction k with
    | zero => simp [PadicSections.O.ConstantPreservingAutPowers.pow_zero_apply]
    | succ k ih =>
      rw [PadicSections.O.ConstantPreservingAutPowers.pow_succ_apply, ih, map_pow, hzL, hsc, ← pow_mul, pow_succ']
  have e := hroot zL hz1
  have hm0 : 0 < r ^ c := pow_pos hr.out.pos c
  rw [hσit, hsit, pow_eq_pow_mod_of_pow_eq_one₇ hz1 (PadicInt.appr b c ^ M), pow_eq_pow_mod_of_pow_eq_one₇ hz1 (q ^ n)] at e
  have e' : PadicInt.appr b c ^ M ≡ q ^ n [MOD r ^ c] :=
    hzp.pow_inj (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) e
  show ((PadicInt.appr b c : ℕ) : ZMod (r ^ c)) ^ M = ((q : ℕ) : ZMod (r ^ c)) ^ n
  rw [← Nat.cast_pow, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr e'

end G
end PadicSections

end
