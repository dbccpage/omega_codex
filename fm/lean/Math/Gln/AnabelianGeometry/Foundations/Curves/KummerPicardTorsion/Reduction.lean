import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.ClassMapEquivariant
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B HE

theorem kummerPicardMapExists_of_parts (hDiv : FunctionHasUniqueDivisorDegZero) (apply_eq_root_pow_mul : UnramifiedCharIsKummerChar) (hFix : GeomFixedRootMemField)
    (hUnr : RootInertiaFixedIffDivisorDvd) (hAut : AutInducesDivisorMap) (hConst : ConstOfNoZerosNoPoles) :
    KummerPicardMapExists := by
  intro p hp ka K _ _ _ _ _ hK L hL hKL hT
  let _ := SubfieldInclusionAlgebra hL
  intro hkb hLf
  have ctx : IsKummerFieldSetting p ka K L hL := ⟨hp, hK, hKL, hT, hkb, hLf⟩
  have hinj : Function.Injective ((algebraMap K (Cl K)).comp (algebraMap ka K)) :=
    (algebraMap K (Cl K)).injective.comp (algebraMap ka K).injective
  have : CharP (Cl K) p := charP_of_injective_ringHom hinj p
  obtain ⟨hdiv0, huniq⟩ := hDiv p ka K L hL ctx
  have H : ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n →
      KummerClassHypotheses (L := L) (ClosureConstantField (K := K) p) p n (ClosureConstantField (K := K) p) := by
    intro n hn hpn
    exact
      { hp := hp
        hn := hn
        hpn := hpn
        hSL := hL
        hS := fun c hc => Subfield.subset_closure hc
        hSf := closureConstantField_frobenius (E := K) hp
        div0 := hdiv0
        uniq := huniq
        fix := hFix p ka K L hL ctx n hn hpn
        const := fun q hq hd => by
          obtain ⟨c, hc⟩ := hConst p ka K L hL ctx q hq hd
          rw [hc]
          exact c.2
        kummer₄ := apply_eq_root_pow_mul p ka K L hL ctx n hn hpn
        unr := hUnr p ka K L hL ctx n hn hpn }
  refine ⟨fun n χ => KummerDivisorClass (L := L) (ClosureConstantField (K := K) p) n χ, ?_, ?_, ?_⟩
  · intro n hn hpn
    exact ⟨fun χ hχ => (H n hn hpn).tors hχ, fun χ χ' h h' => (H n hn hpn).add h h',
      fun χ χ' h h' => (H n hn hpn).iff h h', fun x hx => (H n hn hpn).onto x hx⟩
  · intro n m hn hm hpnm χ hχ
    have hpn : ¬ p ∣ n := fun h => hpnm (dvd_mul_of_dvd_left h m)
    exact (H n hn hpn).compat (H (n * m) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hpnm) hχ
  · intro s hs
    obtain ⟨σ, hσ, hσd⟩ := hAut p ka K L hL ctx s hs
    exact ⟨σ, hσ, fun n hn hpn χ hχ =>
      (H n hn hpn).equiv placeDegreeAutInvariant_holds s hs σ hσ hσd hχ⟩

end G
end PadicSections

end
