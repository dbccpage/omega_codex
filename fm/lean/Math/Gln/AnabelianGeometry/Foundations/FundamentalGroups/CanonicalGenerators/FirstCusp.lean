import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.CyclotomicAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.UniqueRoot
import Gln.AnabelianGeometry.Foundations.Families.Statements.AllGenera
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.ActionOnConstants


noncomputable section

namespace PadicSections
namespace G
namespace FamilyRootUniqueness

open B FrattiniFrame CompatibleAutomorphismTransport TowerTransport₂ StabilizerTransport CyclicSubgroupClosure ConjugacyStableCyclicCoset HR

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def IsCanonicalAtFirstCusp (C : CurveFamilyAnyGenus p l n K π) (c : Fin n → π.ker) (hn : 1 ≤ n) (b : ℕ)
    (s : ValuationSubring (HE.Cl K)) (ζ : kF (K := K) p) : Prop :=
  IsPrimitiveRoot ζ (l ^ b) ∧ ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)),
    W.1.comap (algebraMap (C.L s) _) = (C.S s ⟨0, hn⟩).1 ∧ IsCanonicalGeneratorAtLevel l b ζ W ((C.al s).symm (c ⟨0, hn⟩))

variable {g : ℕ} {ka : Type} [Field ka] [Finite ka] [CharP ka p] [Algebra ka K] [CompactSpace E]
  [T2Space E] {c : Fin n → π.ker} {S₀ : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} (hy : AllGeneraHypotheses p l n g π c PL ka S₀) (hn : 1 ≤ n)
  {C : CurveFamilyAnyGenus p l n K π} (hOK : FamCut.IsCurveFamilyWithTransports p l n π c PL C)

omit [CompactSpace E] [T2Space E] in
include hy hOK in
theorem tow {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) :
    twTowHyp (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)) := by
  obtain ⟨hp, hl, hpl, -⟩ := hy
  have hchar : CharP (HE.Cl K) p := ConstantsGaloisStable.charP_cl ka
  have hcop : p.Coprime l := (Nat.coprime_primes hp hl).2 hpl
  have hlz : ((l : kF (K := K) p)) ≠ 0 := by
    intro h
    have h3 := congrArg (kF (K := K) p).subtype h
    rw [map_natCast, map_zero, CharP.cast_eq_zero_iff (HE.Cl K) p] at h3
    have h1 : p ∣ Nat.gcd p l := Nat.dvd_gcd dvd_rfl h3
    rw [hcop] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have h := hOK.1 s hs
  exact ⟨FrobeniusFixedConstants.isAlgClosed_constantField hp hchar, FrobeniusFixedConstants.isAlgebraicOverFiniteField_constantField hp hchar, h.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, hl, hlz, h.2.2.2.1⟩

omit [CompactSpace E] [T2Space E] in
include hy hOK in
theorem ex_at {b : ℕ} (hb : 1 ≤ b) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL) :
    ∃ ζ, IsCanonicalAtFirstCusp C c hn b s ζ := by
  obtain ⟨ζ, hζ, W, hW, hcB⟩ := MarkedCurveRootUnique.root_ex (tow hy hOK hs) hb (C.al s) (c ⟨0, hn⟩) ⟨0, hn⟩
    ((hOK.1 s hs).2.2.2.2.2.2 ⟨0, hn⟩)
  exact ⟨ζ, hζ, W, hW, hcB⟩

omit [CompactSpace E] [T2Space E] in
include hy hOK in
theorem uniq_at (hsep : InertiaGroupsSeparated) {b : ℕ} (hb : 1 ≤ b) {s : ValuationSubring (HE.Cl K)}
    (hs : s ∈ PL) {ζ₁ ζ₂ : kF (K := K) p} (h₁ : IsCanonicalAtFirstCusp C c hn b s ζ₁) (h₂ : IsCanonicalAtFirstCusp C c hn b s ζ₂) :
    ζ₁ = ζ₂ := by
  obtain ⟨hp₁, W₁, hW₁, hc₁⟩ := h₁
  obtain ⟨hp₂, W₂, hW₂, hc₂⟩ := h₂
  have h1 : c ⟨0, hn⟩ ∈ conjugateCosetSet (c ⟨0, hn⟩) (l ^ b) (1 : ℕ) := ⟨1, 1, (zc _).one_mem, by simp⟩
  have := MarkedCurveRootUnique.root_pow (tow hy hOK hs) hb (C.al s) (c ⟨0, hn⟩) ⟨0, hn⟩
    ((hOK.1 s hs).2.2.2.2.2.2 ⟨0, hn⟩) hsep hp₁ hp₂ hW₁ hW₂ hc₁ h1 hc₂
  rwa [pow_one] at this

include hy hOK in
theorem move (hsep : InertiaGroupsSeparated) {b : ℕ} (hb : 1 ≤ b) {s : ValuationSubring (HE.Cl K)} (hs : s ∈ PL)
    (gg : HE.GK K) {ζ : kF (K := K) p} (hP : IsCanonicalAtFirstCusp C c hn b s ζ) : IsCanonicalAtFirstCusp C c hn b (HE.act gg s) ζ := by
  have hy' := hy
  obtain ⟨hp, hl, hpl, -, -, -, -, -, -, hDen, -⟩ := hy'
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (HE.Cl K) p := ConstantsGaloisStable.charP_cl ka
  set s' := HE.act gg s with hs'def
  have hs' : s' ∈ PL := hDen.2.1 gg s hs
  have h : HE.act gg s = s' := rfl
  set tr := C.tr gg s s' h with htr
  set thK := KummerActionOnConstants.constantsRingEquiv₃ p gg with hthK
  have hk : Compat thK tr := fun x => hOK.2.1 gg s s' h hs x (thK x) (KummerActionOnConstants.gkE_coe p gg x)
  have hSC := MarkedCurveRootUnique.setC_of (tr := tr) (fun i => hOK.2.2.2.1 gg s s' h hs i)
  have hc := hOK.1 s hs
  have hc' := hOK.1 s' hs'
  obtain ⟨gh, hgh⟩ := MarkedCurveRootUnique.ext_ex hk hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc'.2.2.2.2.1 hc'.2.2.2.2.2.1 l hSC
  obtain ⟨e, he, hrel⟩ := hOK.2.2.2.2.2.2 gg s s' h hs gh hgh
  obtain ⟨a, hχ, x, hx, hk'⟩ := CyclotomicCuspAction.cyc p l n g ka K E π c S₀ PL hy hn exists_root_of_parameter_up_to_unit hsep hb e
  obtain ⟨hζ, W, hW, hcB⟩ := hP
  have hV : ∀ y, y ∈ (C.S s ⟨0, hn⟩).1 ↔ tr y ∈ (C.S s' ⟨0, hn⟩).1 := fun y => by
    rw [hOK.2.2.2.1 gg s s' h hs ⟨0, hn⟩, ValuationSubring.mem_comap]
    simp [tr]
  obtain ⟨W', hW', -, hcan⟩ := CanonicalGeneratorTransport.canonicalGenerator_transport₂ hk gh hgh hV hW hcB
  set σ' := conjAutMulEquiv tr gh hgh ((C.al s).symm (c ⟨0, hn⟩)) with hσ'
  have hσ'p : ∀ y, σ' (gh y) = gh (((C.al s).symm (c ⟨0, hn⟩)) y) := fun y => by
    rw [hσ', conjAutMulEquiv_apply, RingEquiv.symm_apply_apply]
  have hr := hrel _ _ hσ'p
  rw [ContinuousMulEquiv.apply_symm_apply] at hr
  have hxe : C.al s' σ' = x := Subtype.ext (by rw [hr, hx])
  have hcan2 : IsCanonicalGeneratorAtLevel l b (thK ζ) W' ((C.al s').symm x) := by
    rw [← hxe, ContinuousMulEquiv.symm_apply_apply]; exact hcan σ' hσ'p
  have hthKζ : thK ζ = ζ ^ a := by
    apply Subtype.ext
    rw [hthK, KummerActionOnConstants.gkE_coe, ← he, hχ _ (by
      have h5 := congrArg (kF (K := K) p).subtype hζ.pow_eq_one
      simpa using h5)]
    simp
  rw [hthKζ] at hcan2
  have hζa : IsPrimitiveRoot (ζ ^ a) (l ^ b) := hthKζ ▸ hζ.map_of_injective thK.injective
  obtain ⟨ζ', hζ', W₁, hW₁, hc₁⟩ := ex_at hy hn hOK hb hs'
  have e1 := MarkedCurveRootUnique.root_pow (tow hy hOK hs') hb (C.al s') (c ⟨0, hn⟩) ⟨0, hn⟩
    (hc'.2.2.2.2.2.2 ⟨0, hn⟩) hsep hζ' hζa hW₁ hW' hc₁ hk' hcan2
  have hN0 : 0 < l ^ b := pow_pos hl.pos b
  have hcopa : a.Coprime (l ^ b) := (hζ.pow_iff_coprime hN0 a).1 hζa
  obtain ⟨a', r, har⟩ := StabiliserPowerClasses.inv_mod hN0 hcopa
  have key : ∀ ξ : kF (K := K) p, IsPrimitiveRoot ξ (l ^ b) → (ξ ^ a) ^ a' = ξ := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
    rw [← pow_mul, ← zpow_natCast]
    push_cast
    rw [show (a : ℤ) * a' = 1 + ((l ^ b : ℕ) : ℤ) * r by linarith, zpow_add₀ hξ0, zpow_mul,
      zpow_natCast, hξ.pow_eq_one]
    simp
  have hζeq : ζ' = ζ := by rw [← key ζ' hζ', e1, key ζ hζ]
  rw [← hζeq]
  exact ⟨hζ', W₁, hW₁, hc₁⟩

end FamilyRootUniqueness
end G
end PadicSections

end
