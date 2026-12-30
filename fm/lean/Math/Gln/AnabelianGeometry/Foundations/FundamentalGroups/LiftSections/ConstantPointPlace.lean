import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ContractionProper

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ}

theorem not_twOverSet_of_comap_eq
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {x0 : HPlace k L} {V0 : towerPlace k L A l (∅ : Set (HPlace k L))}
    (hV0 : V0.1.comap (algebraMap L _) = x0.1)
    {Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} (hW : Wx.1.comap io = V0.1) :
    ¬ twOverSet A F (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))) _ Wx.1 := by
  rintro ⟨P, hP, hPW⟩
  rcases hP with ⟨V, hV, -⟩ | hP
  · simp at hV
  obtain ⟨a, ha⟩ : ∃ a : L, a ∉ x0.1 := by
    by_contra! hc
    exact x0.2.2 (eq_top_iff.2 fun a _ => hc a)
  have h1 : algebraMap L F a - algebraMap A F (algebraMap L A a) ∈ P.1 :=
    (P.1.valuation_le_one_iff _).1 (hP a).le
  have h2 : algebraMap A F (algebraMap L A a) ∈ P.1 := P.2.1 _
  have h3 : algebraMap L F a ∈ P.1 := by
    have := P.1.add_mem _ _ h1 h2
    simpa using this
  rw [← hPW, ValuationSubring.mem_comap] at h3
  have h4 : algebraMap L (twT k L A l (∅ : Set (HPlace k L))) a ∈ V0.1 := by
    rw [← hW, ValuationSubring.mem_comap, hio]; exact h3
  apply ha
  rw [← hV0, ValuationSubring.mem_comap]; exact h4

theorem exists_towerPlace_over_constant_point
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hPt2 : ∀ V : towerPlace k L A l (∅ : Set (HPlace k L)),
      ∃ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))), W.1.comap io = V.1)
    (x0 : HPlace k L) :
    ∃ (V0 : towerPlace k L A l (∅ : Set (HPlace k L)))
      (Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))),
      V0.1.comap (algebraMap L _) = x0.1 ∧ Wx.1.comap io = V0.1 := by
  obtain ⟨B, hB⟩ := exists_valuationSubring_comap_eq₇
    (algebraMap L (twT k L A l (∅ : Set (HPlace k L)))) x0.1
  let V0 : towerPlace k L A l (∅ : Set (HPlace k L)) := ⟨B, fun ht => x0.2.2 (by
      rw [← hB, ht]; ext a; simp), fun c => by
      have : algebraMap k L c ∈ x0.1 := x0.2.1 c
      rw [← hB, ValuationSubring.mem_comap] at this
      exact this⟩
  obtain ⟨Wx, hWx⟩ := hPt2 V0
  exact ⟨V0, Wx, hB, hWx⟩

variable [Algebra k A] [IsScalarTower k L A]

theorem exists_isPairLift_keeps_place (hExt : TowerAutomorphismExtension) (hPt : TowerPlacesOverPoints) (hB : IsBaseChangeFunctionField k L A F)
    (hAA : IsAlgClosed AA) (hAlg : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hlk : (l : k) ≠ 0)
    {io : twT k L A l (∅ : Set (HPlace k L)) →+* twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {V0 : towerPlace k L A l (∅ : Set (HPlace k L))}
    {Wx : towerPlace A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))} (hW : Wx.1.comap io = V0.1)
    (si : A ≃ₐ[L] A) :
    ∃ τ, IsPairLift io si 1 τ ∧ ∀ m, τ m ∈ Wx.1 ↔ m ∈ Wx.1 := by
  have hk : ∀ c : k, si (algebraMap k A c) = algebraMap k A c := by
    intro c; rw [IsScalarTower.algebraMap_apply k L A]; exact si.commutes _
  obtain ⟨τ0, h1, h2⟩ := (hExt k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio
    si.toRingEquiv (RingEquiv.refl _) (fun a => ⟨a, si.commutes a, rfl⟩)
    (fun a => ⟨a, by rw [RingEquiv.symm_apply_eq]; exact (si.commutes a).symm, rfl⟩)
    (fun c => ⟨c, hk c⟩)
    (fun c => ⟨c, by rw [RingEquiv.symm_apply_eq]; exact (hk c).symm⟩)
    (fun V hV => by simp at hV)).1
  have hτ0 : IsPairLift io si 1 τ0 := ⟨fun y => h1 y, fun b => h2 b⟩
  refine isPairLift_keepW hτ0 Wx (fun W' hW' => ?_)
  obtain ⟨-, huniq⟩ := (hPt k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio).2 V0
  refine huniq W' Wx ?_ hW
  rw [← hW, hW']
  ext y
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [show τ0.symm (io y) = io y from by rw [RingEquiv.symm_apply_eq, hτ0.1]; rfl]

end

end G
end PadicSections

end
