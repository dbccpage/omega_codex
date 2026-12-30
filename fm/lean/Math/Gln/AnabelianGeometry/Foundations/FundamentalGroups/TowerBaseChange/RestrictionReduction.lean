import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.RestrictionMap

noncomputable section

namespace PadicSections.G
namespace TowerBaseChangeRestriction

open B GenBCGlue

def TowerAutExtendsAlongBaseChange : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∀ τ : towerGaloisGroup₂ ka Lb Ab l (Set.range Sb), ∃ σ : towerGaloisGroup₂ A' L' A'' l (Set.range S'),
      ∀ a, σ (j a) = j (τ a)

def PlaceStabiliserExtends : Prop :=
  ∀ (p l n g : ℕ) (ka Lb Ab A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field Ab]
    [Algebra Lb Ab] [Field A'] [Algebra ka A'] (Sb : Fin n → HPlace ka Lb),
    Hyp p l n g ka Lb Ab A' Sb →
    ∀ (L' A'' : Type) [Field L'] [Field A''] [Algebra A' L'] [Algebra L' A'']
      (S' : Fin n → HPlace A' L') (jL : Lb →+* L'), Cons g ka Lb Ab A' L' A'' Sb S' jL →
    ∀ j : twT ka Lb Ab l (Set.range Sb) →+* twT A' L' A'' l (Set.range S'),
      (∀ x : Lb, j (algebraMap Lb _ x) = algebraMap L' _ (jL x)) →
    ∀ i (W' : towerPlace A' L' A'' l (Set.range S')), twOverSet A' L' {S' i} _ W'.1 →
    ∀ τ : towerGaloisGroup₂ ka Lb Ab l (Set.range Sb), (∀ a, τ a ∈ W'.1.comap j ↔ a ∈ W'.1.comap j) →
      ∃ σ : towerGaloisGroup₂ A' L' A'' l (Set.range S'), (∀ b, σ b ∈ W'.1 ↔ b ∈ W'.1) ∧
        ∀ a, σ (j a) = j (τ a)

theorem normal_proEllTower (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (S : Set (HPlace k L)) : Normal L (twT k L A l S) := by
  unfold twT
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => E.2.2.1.to_normal
  exact IntermediateField.normal_iSup _ _ _

theorem genBCStepRes_of (hO : TowerAutExtendsAlongBaseChange) (hS : PlaceStabiliserExtends) : StepRes := by
  intro p l n g ka Lb Ab A' _ _ _ _ _ _ _ Sb hH L' A'' _ _ _ _ S' jL hC j hj
  have := normal_proEllTower ka Lb Ab l (Set.range Sb)
  have := normal_proEllTower A' L' A'' l (Set.range S')
  refine ⟨GenBCResMap.res hj, GenBCResMap.res_cont hj, ?_, fun σ a => GenBCResMap.res_spec hj σ a, ?_⟩
  · intro τ
    obtain ⟨σ, hσ⟩ := hO p l n g ka Lb Ab A' Sb hH L' A'' S' jL hC j hj τ
    refine ⟨σ, ?_⟩
    ext a
    have : j (GenBCResMap.res hj σ a) = j (τ a) := by rw [GenBCResMap.res_spec, hσ]
    rw [j.injective this]
  · intro i W' hW'
    obtain ⟨V, hV, hVe⟩ := hW'
    rw [Set.mem_singleton_iff] at hV
    subst hV
    have hcomap : (W'.1.comap j).comap (algebraMap Lb (twT ka Lb Ab l (Set.range Sb))) =
        (Sb i).1 := by
      rw [ValuationSubring.comap_comap,
        show j.comp (algebraMap Lb (twT ka Lb Ab l (Set.range Sb))) =
          (algebraMap L' (twT A' L' A'' l (Set.range S'))).comp jL from RingHom.ext hj,
        ← ValuationSubring.comap_comap, hVe, hC.2.2.2.1 i]
    have hne : W'.1.comap j ≠ ⊤ := by
      intro h
      apply (Sb i).2.2
      rw [← hcomap, h]
      ext x
      simp [ValuationSubring.mem_comap]
    have hk : ∀ c : ka, algebraMap Lb (twT ka Lb Ab l (Set.range Sb)) (algebraMap ka Lb c) ∈
        W'.1.comap j := by
      intro c
      have := (Sb i).2.1 c
      rw [← hcomap] at this
      exact this
    refine ⟨⟨W'.1.comap j, hne, hk⟩, ⟨Sb i, Set.mem_singleton _, hcomap⟩, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      intro a
      change j (GenBCResMap.res hj σ a) ∈ W'.1 ↔ j a ∈ W'.1
      rw [GenBCResMap.res_spec]
      exact hσ (j a)
    · intro hτ
      obtain ⟨σ, hσW, hσj⟩ := hS p l n g ka Lb Ab A' Sb hH L' A'' S' jL hC j hj i W'
        ⟨S' i, Set.mem_singleton _, hVe⟩ τ hτ
      refine ⟨σ, hσW, ?_⟩
      ext a
      have : j (GenBCResMap.res hj σ a) = j (τ a) := by rw [GenBCResMap.res_spec, hσj]
      rw [j.injective this]

end TowerBaseChangeRestriction
end PadicSections.G
