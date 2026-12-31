import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Lemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.Main

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveRootUnique

open B FrattiniFrame CompatibleAutomorphismTransport TowerTransport₂ StabilizerTransport CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace
open Pointwise

section ext

variable {k L A L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Field L']
  [Algebra k L'] [Field A'] [Algebra L' A']

theorem ext_ex {thK : k ≃+* k} {tr : L ≃+* L'} (hk : Compat thK tr) (hA : IsAlgClosed A)
    (hAl : Algebra.IsAlgebraic L A) (hA' : IsAlgClosed A') (hAl' : Algebra.IsAlgebraic L' A')
    (l : ℕ) {S : Set (HPlace k L)} {S' : Set (HPlace k L')} (hS : PlaceSetsCorrespond tr S S') :
    ∃ gh : twT k L A l S ≃+* twT k L' A' l S', Compat tr gh := by
  have : IsAlgClosure L A := ⟨hA, hAl⟩
  have : IsAlgClosure L' A' := ⟨hA', hAl'⟩
  have hL : Compat tr (IsAlgClosure.equivOfEquiv A A' tr) :=
    fun x => IsAlgClosure.equivOfEquiv_algebraMap A A' tr x
  exact ⟨tT hk hL l hS, compat_tT hk hL l hS⟩

theorem setC_of {n : ℕ} {tr : L ≃+* L'} {S : Fin n → HPlace k L} {S' : Fin n → HPlace k L'}
    (hS : ∀ i, (S' i).1 = (S i).1.comap tr.symm.toRingHom) :
    PlaceSetsCorrespond tr (Set.range S) (Set.range S') := by
  have hP : ∀ i, PlacesCorrespond tr (S i) (S' i) := fun i x => by
    rw [hS i]; show _ ↔ tr.symm (tr x) ∈ (S i).1; rw [RingEquiv.symm_apply_apply]
  exact ⟨fun V ⟨i, hi⟩ => ⟨S' i, ⟨i, rfl⟩, hi ▸ hP i⟩,
    fun V' ⟨i, hi⟩ => ⟨S i, ⟨i, rfl⟩, hi ▸ hP i⟩⟩

end ext

section roots

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l n : ℕ}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {Fs : Subgroup E}
  {S : Fin n → HPlace k L} (hT : twTowHyp k L A l (Set.range S)) {b : ℕ} (hb : 1 ≤ b)
  (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* Fs) (c0 : Fs) (i0 : Fin n)
  (hmk : ∃ W : towerPlace k L A l (Set.range S), twOverSet k L {S i0} _ W.1 ∧ ∃ f : Fs,
    (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers c0).topologicalClosure)
include hT hb hmk

omit hb hmk in
theorem hasY : HasY k L A l b (Set.range S) :=
  fun W hW V hV t ht => exists_root_of_parameter_up_to_unit k L A l b _ hT W hW V hV t ht

theorem root_ex : ∃ ζ : k, IsPrimitiveRoot ζ (l ^ b) ∧ ∃ W : towerPlace k L A l (Set.range S),
    W.1.comap (algebraMap L _) = (S i0).1 ∧ IsCanonicalGeneratorAtLevel l b ζ W (al.symm c0) := by
  have : IsAlgClosed k := hT.1
  obtain ⟨W₀, ⟨V, hVi, hV0⟩, f₀, hm⟩ := hmk
  rw [Set.mem_singleton_iff] at hVi
  subst hVi
  have hmk1 := FrobeniusCuspPowerClass.shift al c0 f₀ W₀ hm
  have hW₁ := (LimitLayerStabilizers.galoisActPlace_comap (al.symm f₀⁻¹) W₀).trans hV0
  obtain ⟨z, hz⟩ := exists_twRoots l hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  obtain ⟨ζ, hζ, hcB⟩ := MarkedPlacePrimitiveRoot.ex_root hT hb (hasY (b := b) hT)
    hz al c0 _ ⟨S i0, ⟨i0, rfl⟩, hW₁⟩ hmk1
  exact ⟨ζ, hζ, _, hW₁, hcB⟩

theorem root_pow (hsep : InertiaGroupsSeparated) {ζ₁ ζ₂ : k} (h₁ : IsPrimitiveRoot ζ₁ (l ^ b))
    (h₂ : IsPrimitiveRoot ζ₂ (l ^ b)) {W₁ W₂ : towerPlace k L A l (Set.range S)}
    (hW₁ : W₁.1.comap (algebraMap L _) = (S i0).1) (hW₂ : W₂.1.comap (algebraMap L _) = (S i0).1)
    (hc₁ : IsCanonicalGeneratorAtLevel l b ζ₁ W₁ (al.symm c0)) {x : Fs} {a : ℕ} (hx : x ∈ conjugateCosetSet c0 (l ^ b) a)
    (hc₂ : IsCanonicalGeneratorAtLevel l b ζ₂ W₂ (al.symm x)) : ζ₁ ^ a = ζ₂ := by
  have : IsAlgClosed k := hT.1
  have hY := hasY (b := b) hT
  obtain ⟨W₀, ⟨V, hVi, hV0⟩, f₀, hm⟩ := hmk
  rw [Set.mem_singleton_iff] at hVi
  subst hVi
  obtain ⟨z, hz⟩ := exists_twRoots l hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  have hb1 : 1 < l ^ b := lt_of_lt_of_le hT.2.2.2.2.2.1.one_lt (Nat.le_self_pow (by omega) l)
  have h1 : c0 ∈ conjugateCosetSet c0 (l ^ b) 1 := ⟨1, 1, (zc _).one_mem, by simp⟩
  have e := StabiliserPowerClasses.root_zpow_eq_root_zpow_of_canonicalGenerator hT hY hz al c0 f₀ (S i0) ⟨i0, rfl⟩ W₀ hV0 hm hsep hb1 h₁ h₂ hW₁ hW₂ h1 hx
    hc₁ hc₂
  rw [zpow_one, zpow_natCast] at e
  exact e

end roots

end MarkedCurveRootUnique
end G
end PadicSections

end
