import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.LiftingLemmas

namespace PadicSections
namespace G

theorem unramifiedCharLiftAtClosure_of_kummerPicard (hB : KummerPicardCorrespondence) (hG : GeneratedGroupIsGeomGroup) (hO : OpenSubgroupContainsOpenNormal) : UnramifiedCharLiftAtClosure := by
  intro p ka E _ _ _ hS r hr hrp x hx N hN χ hχ c hc
  have hS' := hS
  obtain ⟨hp, hfin, hchar, hfun, -⟩ := hS'
  have : Finite ka := hfin
  have : CharP ka p := hchar
  have : CharP (HE.Cl E) p := charP_of_isFiniteFunctionFieldSetting hS
  obtain ⟨L, hL, hE, hT, hHL⟩ := hG p ka E hS x hx N hN
  obtain ⟨hkb, hLf, Φ, hΦ, hcomp, -⟩ := hB p hp ka E hfun L hL hE hT
  let _ := SubfieldInclusionAlgebra hL
  have : IsAlgClosed (ClosureConstantField (K := E) p) := hkb
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_pow_of_functionFieldSetting hS hr hrp c
  have hc1 : c - 1 + 1 = c := by omega
  have hrc : r ^ c = r ^ (c - 1) * r := by rw [← pow_succ, hc1]
  have hrc' : r * r ^ (c - 1) = r ^ c := by rw [mul_comm, hrc]
  have hn : 0 < r ^ c := pow_pos hr.pos c
  have hζr : IsPrimitiveRoot (ζ ^ (r ^ (c - 1))) r := hζ.pow hn hrc
  have hU : IsUnramifiedGeometricCharacter r L (RootOfUnityFunOfCharacter (GeometricSpanWith p N x) (ζ ^ (r ^ (c - 1))) χ) := by
    apply isUnramifiedGeometricCharacter_rootOfUnityFun hr.pos hζr hHL χ
    · exact ⟨N, isOpen_of_isOpenNormalGalois₂ N hN, fun h hh => hχ.1 h hh⟩
    · intro h w hw hi
      exact hχ.2 h w hw ((isInertiaElement_iff_inertAt (h : HE.GK E) w).mpr hi)
  obtain ⟨hΦ0, -, hΦi, hΦo⟩ := hΦ r hr.one_le (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
  have hnp : ¬ p ∣ r ^ c := fun h =>
    hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨-, -, -, hΦoc⟩ := hΦ (r ^ c) hn hnp
  obtain ⟨y, hy⟩ := picZero_divisible (ClosureConstantField (K := E) p) L (closureConstantField_isAlgebraicOverFiniteField hp) hLf (r ^ (c - 1))
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hr.ne_zero)) (Φ r (RootOfUnityFunOfCharacter (GeometricSpanWith p N x) (ζ ^ (r ^ (c - 1))) χ))
  have hy0 : (r ^ c) • y = 0 := by
    rw [← hrc', mul_smul, hy, hΦ0 _ hU]
  obtain ⟨φ, hφU, hφy⟩ := hΦoc y hy0
  have hφU' : IsUnramifiedGeometricCharacter (r * r ^ (c - 1)) L φ := by rw [hrc']; exact hφU
  have hcm := hcomp r (r ^ (c - 1)) hr.one_le
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hr.ne_zero)) (by rw [hrc']; exact hnp) φ hφU'
  rw [hrc', hφy, hy] at hcm
  have hagree := (hΦi _ _ (isUnramifiedGeometricCharacter_pow hφU') hU).mp hcm
  refine ⟨CharacterOfRootOfUnityFun hn hζ hHL hφU, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨N0, hN0, hk⟩ := hφU.2.2.1
    obtain ⟨N1, hN1, hle⟩ := hO E N0 hN0
    refine ⟨N1, hN1, fun h hh => ?_⟩
    exact characterOfRootOfUnityFun_one hn hζ hHL hφU h (hk h (hle hh) ((hHL h).mp h.2))
  · intro h W hW hi
    exact characterOfRootOfUnityFun_one hn hζ hHL hφU h
      (hφU.2.2.2 W hW h ((hHL h).mp h.2) ((isInertiaElement_iff_inertAt (h : HE.GK E) W).mp hi))
  · intro h
    have : NeZero r := ⟨hr.ne_zero⟩
    have : NeZero (r ^ c) := ⟨hn.ne'⟩
    have e1 := characterOfRootOfUnityFun_spec hn hζ hHL hφU h
    have e2 := rootOfUnityFunOfCharacter_mem (ζ := ζ ^ (r ^ (c - 1))) χ h
    have e3 := hagree h ((hHL h).mp h.2)
    rw [e1, e2, ← pow_mul, mul_comm, pow_mul] at e3
    rw [primitiveRoot_pow_eq_pow_iff_natCast_eq hr.pos hζr, ZMod.natCast_zmod_val] at e3
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (CharacterOfRootOfUnityFun hn hζ hHL hφU h)), map_natCast]
    exact e3

end G
end PadicSections
