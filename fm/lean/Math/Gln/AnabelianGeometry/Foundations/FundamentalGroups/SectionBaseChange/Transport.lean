import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.ConstantFieldIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace ClosedConstantsTransport

open B PuncturedLineFrobeniusOrbits ConstantFieldIsoTransport

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]

def TrOut (l : ℕ) {n : ℕ} (th : k1 ≃+* k) (b : Fin n → Option k) : Prop :=
  ∃ (Th : MarkedLineTower l (pb th b) ≃+* MarkedLineTower l b) (Ad : MarkedLineGaloisGroup l (pb th b) ≃ₜ* MarkedLineGaloisGroup l b),
    (∀ c : k1, Th (cM l (pb th b) c) = cM l b (th c)) ∧ Th (tM l (pb th b)) = tM l b ∧
    (∀ (σ : MarkedLineGaloisGroup l (pb th b)) x, Ad σ x = Th (σ (Th.symm x))) ∧
    (∀ (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS (pb th b)))
      (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b)),
      W.1 = W'.1.comap Th.symm.toRingHom →
      (∀ i, twOverSet k1 (RatFunc k1) {V | OverPt (pb th b i) V} _ W'.1 ↔
        twOverSet k (RatFunc k) {V | OverPt (b i) V} _ W.1) ∧
      (SecOff l (pb th b) W' ↔ SecOff l b W) ∧
      (twStab W').map Ad.toMulEquiv.toMonoidHom = twStab W) ∧
    (∀ W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS (pb th b)),
      ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b), W.1 = W'.1.comap Th.symm.toRingHom) ∧
    (∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      ∃ W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS (pb th b)), W.1 = W'.1.comap Th.symm.toRingHom)

theorem tr (l : ℕ) (hl : l.Prime) (hl0 : (l : k) ≠ 0) {n : ℕ} (th : k1 ≃+* k) (b : Fin n → Option k)
    (hb : PtNorm b) : TrOut l th b := by
  have ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {tM l b}) :=
    Subfield.subset_closure (Or.inr rfl)
  have h1 : ∀ j, ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 ∧ hasValueAtValuationRing l b (tM l b) W.1 (Option.map th (pb th b j)) := by
    intro j
    obtain ⟨V, hV⟩ := FamilyPointExtension.ptEx (b j)
    obtain ⟨W, hW⟩ := exists_towerPlace_comap_eq (A := AlgebraicClosure (RatFunc k)) (l := l) (ptS b) V
    refine ⟨W, ⟨V, ⟨j, hV⟩, hW⟩, ?_⟩
    rw [option_map_pb]
    exact (CoordinateValueAtPlace.overPt_iff_hasValueAtValuationRing l b W.1 V hW _).1 hV
  have h2 : ∀ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b),
      twOverSet k (RatFunc k) (ptS b) _ W.1 → ∃ j, hasValueAtValuationRing l b (tM l b) W.1 (Option.map th (pb th b j)) := by
    rintro W ⟨V, ⟨j, hV⟩, hWV⟩
    refine ⟨j, ?_⟩
    rw [option_map_pb]
    exact (CoordinateValueAtPlace.overPt_iff_hasValueAtValuationRing l b W.1 V hWV _).1 hV
  obtain ⟨Th, hTc, hTt, Ad0, hAd, hov, hst⟩ := cover_iso_holds l k k1 inferInstance hl hl0 th b (pb th b)
    hb (ptNorm_pb th b hb) (tM l b) ht h1 h2
  refine ⟨Th, Ad0.trans (fixingSubgroupEquivGaloisGroup l b), hTc, hTt, fun σ x => hAd σ x, ?_, ?_, ?_⟩
  · intro W' W hW
    obtain ⟨hS, hSt⟩ := hst W' W hW
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hov W' i, ← hW, option_map_pb]
      exact over_iff l b W (b i)
    · exact not_congr hS
    · ext σ
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have : Ad0 τ ∈ Subgroup.map Ad0.toMonoidHom (twStab W') := ⟨τ, hτ, rfl⟩
        rw [hSt] at this
        exact this
      · intro hσ
        have : (⟨σ, fix_top l b σ⟩ : lineCoverFixingSubgroup l b (tM l b)) ∈ (twStab W).subgroupOf (lineCoverFixingSubgroup l b (tM l b)) := hσ
        rw [← hSt] at this
        obtain ⟨τ, hτ, he⟩ := this
        exact ⟨τ, hτ, congrArg Subtype.val he⟩
  · intro W'
    refine ⟨⟨W'.1.comap Th.symm.toRingHom, fun h => W'.2.1 ?_, fun c => ?_⟩, rfl⟩
    · rw [eq_top_iff]
      intro x _
      have : Th x ∈ W'.1.comap Th.symm.toRingHom := by rw [h]; trivial
      simpa using this
    · show Th.symm (cM l b c) ∈ W'.1
      have : Th.symm (cM l b c) = cM l (pb th b) (th.symm c) := by
        apply Th.injective; rw [RingEquiv.apply_symm_apply, hTc, RingEquiv.apply_symm_apply]
      rw [this]; exact W'.2.2 _
  · intro W
    refine ⟨⟨W.1.comap Th.toRingHom, fun h => W.2.1 ?_, fun c => ?_⟩, (valuationSubring_comap_comap_symm₃ Th W.1).symm⟩
    · rw [eq_top_iff]
      intro x _
      have : Th.symm x ∈ W.1.comap Th.toRingHom := by rw [h]; trivial
      simpa using this
    · show Th (cM l (pb th b) c) ∈ W.1
      rw [hTc]; exact W.2.2 _

end ClosedConstantsTransport
end HR
end G
end PadicSections
