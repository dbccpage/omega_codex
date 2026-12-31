import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.SuccessiveRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusCuspPowerClass

open B FrattiniFrame CompatibleAutomorphismTransport StabilizerTransport CyclicSubgroupClosure ConjugacyStableCyclicCoset CanonicalGeneratorsOverPlace
open Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem shift (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (c f₀ : F) (W : towerPlace k L A l S)
    (hmk : (twStab W).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f₀ • (Subgroup.zpowers c).topologicalClosure) :
    (twStab (LimitLayerStabilizers.galoisActPlace (al.symm f₀⁻¹) W)).map al.toMulEquiv.toMonoidHom =
      (Subgroup.zpowers c).topologicalClosure := by
  ext x
  rw [Subgroup.mem_map_equiv, CanonicalGeneratorMarking.mem_stab_galoisActPlace]
  have e : (al.symm f₀⁻¹)⁻¹ * al.toMulEquiv.symm x * al.symm f₀⁻¹ = al.symm (f₀ * x * f₀⁻¹) := by
    simp only [map_mul, map_inv, inv_inv]; rfl
  rw [e, CanonicalGeneratorsUnderMarking.stab_iff al c f₀ W hmk]
  rw [show f₀⁻¹ * (f₀ * x * f₀⁻¹) * f₀ = x by group]
  rfl

theorem frobenius_conj_mem_kset {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (Sx : Fin n → HPlace k L) (hT : twTowHyp k L A l (Set.range Sx)) (hY : existsRootOfParameterUpToUnit)
    (hsep : InertiaGroupsSeparated) {b : ℕ} (hb : 1 ≤ b) (Fs : Subgroup E) (c : Fin n → Fs)
    (al : towerGaloisGroup₂ k L A l (Set.range Sx) ≃ₜ* Fs) (hmark : HR.IsInertiaMarking Fs c l Sx al) {Q : ℕ}
    (ph : twT k L A l (Set.range Sx) ≃+* twT k L A l (Set.range Sx)) (hF : twFrob Q ph)
    (hK : HR.KeepsS l Sx ph) (e : E) (hR : HR.MarkingIntertwinesConj Fs l Sx ph al e) (hQ : Q.Coprime l)
    (i : Fin n) : ∃ x : Fs, (x : E) = e * c i * e⁻¹ ∧ x ∈ conjugateCosetSet (c i) (l ^ b) Q := by
  have : IsAlgClosed k := hT.1
  obtain ⟨W₀, ⟨V, hVi, hV0⟩, f₀, hmk⟩ := hmark i
  rw [Set.mem_singleton_iff] at hVi
  subst hVi
  have hmk1 := shift al (c i) f₀ W₀ hmk
  set W₁ := LimitLayerStabilizers.galoisActPlace (al.symm f₀⁻¹) W₀ with hW₁def
  have hW₁ : W₁.1.comap (algebraMap L _) = (Sx i).1 := (LimitLayerStabilizers.galoisActPlace_comap _ W₀).trans hV0
  have hVS : Sx i ∈ Set.range Sx := ⟨i, rfl⟩
  have hYb : HasY k L A l b (Set.range Sx) := fun W hW V hV t ht => hY k L A l b _ hT W hW V hV t ht
  obtain ⟨z, hz⟩ := exists_twRoots l hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  obtain ⟨ζ, hζ, hcB⟩ := MarkedPlacePrimitiveRoot.ex_root hT hb hYb hz al (c i) W₁ ⟨Sx i, hVS, hW₁⟩ hmk1
  obtain ⟨thL, hc⟩ := CanonicalGeneratorTransport.exists_compat_functionField_of_towerFrobenius hF
  obtain ⟨thK, hthK, hk⟩ := CanonicalGeneratorTransport.exists_compat_constants_pow_of_towerFrobenius hF hc
  obtain ⟨W', hRW⟩ := exists_related_towerPlace_right ph hc hk W₁
  have hcB' := CanonicalGeneratorTransport₃.isCanonicalGeneratorAtLevel_conjAutMulEquiv hk ph hc hRW ζ (al.symm (c i)) hcB
  set σ' := conjAutMulEquiv thL ph hc (al.symm (c i)) with hσ'
  have hconj : twIsConj ph (al.symm (c i)) σ' := fun x => rfl
  have hrel := hR _ _ hconj
  have hcomap : W'.1.comap ph.toRingHom = W₁.1 := by
    ext x; exact (hRW x).symm
  have hov : twOverSet k L {Sx i} _ W'.1 := by
    rw [hK i W'.1, hcomap]; exact ⟨Sx i, rfl, hW₁⟩
  obtain ⟨V', hV'i, hW'⟩ := hov
  rw [Set.mem_singleton_iff] at hV'i
  subst hV'i
  have hb1 : 1 < l ^ b := lt_of_lt_of_le hT.2.2.2.2.2.1.one_lt (Nat.le_self_pow (by omega) l)
  have ha : IsPrimitiveRoot (ζ ^ Q) (l ^ b) := hζ.pow_of_coprime Q (Nat.Coprime.pow_right b hQ)
  have hcB2 : IsCanonicalGeneratorAtLevel l b (ζ ^ Q) W' (al.symm (al σ')) := by
    rw [ContinuousMulEquiv.symm_apply_apply, ← hthK]; exact hcB'
  have hmk1' : (twStab W₁).map al.toMulEquiv.toMonoidHom =
      MulAut.conj (1 : Fs) • (Subgroup.zpowers (c i)).topologicalClosure := by
    rw [map_one, one_smul]; exact hmk1
  have hx := StabiliserPowerClasses.mem_kset_of_canonicalGenerator hT hYb hz al (c i) 1 (Sx i) hVS W₁ hW₁ hmk1' hsep hb1 hζ hW₁ hcB
    ha hW' hcB2
  exact ⟨al σ', by rw [hrel, ContinuousMulEquiv.apply_symm_apply], hx⟩

end FrobeniusCuspPowerClass
end G
end PadicSections

end
