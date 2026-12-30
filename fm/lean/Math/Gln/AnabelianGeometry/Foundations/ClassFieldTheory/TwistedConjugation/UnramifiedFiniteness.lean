import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.AtAlgebraicClosure
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TwistedConjugation.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness

namespace PadicSections
namespace G

theorem unramifiedCharsFinite_of_kummerPicard (hB : KummerPicardCorrespondence) (hG : GeneratedGroupIsGeomGroup) : UnramifiedCharsFinite := by
  intro p ka E _ _ _ hS r hr hrp x hx N hN c
  classical
  have hS' := hS
  obtain ⟨hp, hfin, hchar, hfun, -⟩ := hS'
  have : Finite ka := hfin
  have : CharP ka p := hchar
  have : CharP (HE.Cl E) p := charP_of_isFiniteFunctionFieldSetting hS
  obtain ⟨L, hL, hE, hT, hHL⟩ := hG p ka E hS x hx N hN
  obtain ⟨hkb, hLf, Φ, hΦ, -, -⟩ := hB p hp ka E hfun L hL hE hT
  let _ := SubfieldInclusionAlgebra hL
  have : IsAlgClosed (ClosureConstantField (K := E) p) := hkb
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_pow_of_functionFieldSetting hS hr.out hrp c
  have hn : 0 < r ^ c := pow_pos hr.out.pos c
  have : NeZero (r ^ c) := ⟨hn.ne'⟩
  have hnp : ¬ p ∣ r ^ c := fun h =>
    hrp ((Nat.prime_dvd_prime_iff_eq hp hr.out).mp (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨hΦ0, -, hΦi, -⟩ := hΦ (r ^ c) hn hnp
  have hn0 : ((r ^ c : ℕ) : ClosureConstantField (K := E) p) ≠ 0 := by
    intro h
    apply natCast_prime_pow_ne_zero_of_functionFieldSetting hS hr.out hrp c
    have h2 := congrArg (fun z : ClosureConstantField (K := E) p => (z : HE.Cl E)) h
    simpa using h2
  have hfinT : Finite (B.Pic0Tors (ClosureConstantField (K := E) p) L (r ^ c)) :=
    PadicSections.K.ClTorC_fin _ _ (Or.inr (closureConstantField_isAlgebraicOverFiniteField hp)) hLf (r ^ c) hn hn0
  have hU : ∀ ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)), IsUnramifiedCharModPrimePow p r c N x ψ →
      IsUnramifiedGeometricCharacter (r ^ c) L (RootOfUnityFunOfCharacter (GeometricSpanWith p N x) ζ ψ) := by
    intro ψ hψ
    apply isUnramifiedGeometricCharacter_rootOfUnityFun hn hζ hHL ψ
    · obtain ⟨N', hN', h1⟩ := hψ.1
      exact ⟨N', isOpen_of_isOpenNormalGalois₂ N' hN', fun h hh => h1 h hh⟩
    · intro h w hw hi
      exact hψ.2 h w hw ((isInertiaElement_iff_inertAt (h : HE.GK E) w).mpr hi)
  let F : {ψ : GeometricSpanWith p N x →* Multiplicative (ZMod (r ^ c)) | IsUnramifiedCharModPrimePow p r c N x ψ} →
      B.Pic0Tors (ClosureConstantField (K := E) p) L (r ^ c) :=
    fun ψ => ⟨Φ (r ^ c) (RootOfUnityFunOfCharacter (GeometricSpanWith p N x) ζ ψ.1), hΦ0 _ (hU ψ.1 ψ.2)⟩
  have hinj : Function.Injective F := by
    intro ψ ψ' he
    have he' := congrArg Subtype.val he
    have hag := (hΦi _ _ (hU ψ.1 ψ.2) (hU ψ'.1 ψ'.2)).mp he'
    apply Subtype.ext
    apply MonoidHom.ext
    intro h
    have e := hag (h : HE.GK E) ((hHL h).mp h.2)
    rw [rootOfUnityFunOfCharacter_mem, rootOfUnityFunOfCharacter_mem] at e
    have e2 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e
    exact Multiplicative.toAdd.injective (ZMod.val_injective _ e2)
  exact Set.finite_coe_iff.mp (Finite.of_injective F hinj)

end G
end PadicSections
