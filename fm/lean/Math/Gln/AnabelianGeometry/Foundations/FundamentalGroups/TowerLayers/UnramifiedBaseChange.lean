import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.ValuationTransport

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_one_iff_and_lt_one_iff_map {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K)
    (W' : ValuationSubring K') (e : K' ≃+* K) (he : ∀ x, x ∈ W' ↔ e x ∈ W) (x : K') :
    (W'.valuation x = 1 ↔ W.valuation (e x) = 1) ∧
      (W'.valuation x < 1 ↔ W.valuation (e x) < 1) := by
  have h1 : W'.valuation x = 1 ↔ W.valuation (e x) = 1 := by
    rw [valuation_eq_one_iff_mem_inv_mem, valuation_eq_one_iff_mem_inv_mem, he, he, map_inv₀]
    simp
  refine ⟨h1, ?_⟩
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, W'.valuation_le_one_iff, W.valuation_le_one_iff, he,
    ne_eq, ne_eq, h1]

theorem unramifiedOff_base_change {k L K A : Type} [Field k] [Field L] [Field K] [Field A] [Algebra k L]
    [Algebra L A] [Algebra K A] [Algebra L K] [Algebra k K]
    (hLK : ∀ y : L, algebraMap K A (algebraMap L K y) = algebraMap L A y)
    (hkK : ∀ c : k, algebraMap k K c = algebraMap L K (algebraMap k L c))
    (S : Set (HPlace k L)) (SK : Set (HPlace k K))
    (hS : ∀ V : HPlace k K, (∃ V₀ ∈ S, V.1.comap (algebraMap L K) = V₀.1) → V ∈ SK)
    (M : IntermediateField L A) (E : IntermediateField K A) (hME : ∀ x, x ∈ E ↔ x ∈ M)
    (hM : twUnramOff k L A S M) : twUnramOff k K A SK E := by
  let e : E ≃+* M :=
    { toFun := fun x => ⟨x.1, (hME x.1).1 x.2⟩
      invFun := fun x => ⟨x.1, (hME x.1).2 x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_mul' := fun a b => rfl
      map_add' := fun a b => rfl }
  have heL : ∀ y : L, e.symm (algebraMap L M y) = algebraMap K E (algebraMap L K y) := by
    intro y; apply Subtype.ext
    show algebraMap L A y = algebraMap K A (algebraMap L K y)
    rw [hLK]
  intro W hW hWk hWS
  let WM : ValuationSubring M := W.comap e.symm.toRingHom
  have hmem : ∀ a : M, a ∈ WM ↔ e.symm a ∈ W := fun a => Iff.rfl
  have hne : WM ≠ ⊤ := by
    intro h
    apply hW
    rw [eq_top_iff]
    intro x _
    have : e x ∈ WM := by rw [h]; trivial
    simpa [hmem] using this
  have hkM : ∀ c : k, algebraMap L M (algebraMap k L c) ∈ WM := by
    intro c
    rw [hmem, heL, ← hkK]
    exact hWk c
  have hSM : ¬ twOverSet k L S M WM := by
    rintro ⟨V₀, hV₀, hV⟩
    have hVc : ∀ y : L, y ∈ V₀.1 ↔ algebraMap L K y ∈ W.comap (algebraMap K E) := by
      intro y
      rw [← hV]
      show e.symm (algebraMap L M y) ∈ W ↔ algebraMap K E (algebraMap L K y) ∈ W
      rw [heL]
    have hVne : W.comap (algebraMap K E) ≠ ⊤ := by
      intro h
      apply V₀.2.2
      rw [eq_top_iff]
      intro y _
      rw [hVc, h]
      trivial
    let V : HPlace k K := ⟨W.comap (algebraMap K E), fun c => by
      rw [ValuationSubring.mem_comap]; exact hWk c, hVne⟩
    apply hWS
    refine ⟨V, hS V ⟨V₀, hV₀, ?_⟩, rfl⟩
    ext y
    exact (hVc y).symm
  have hI := hM WM hne hkM hSM
  ext σ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hσ
    obtain ⟨hσ1, hσ2⟩ := hσ
    let σM : M ≃ₐ[L] M := AlgEquiv.ofRingEquiv (f := (e.symm.trans σ.toRingEquiv).trans e) (by
      intro y
      apply e.symm.injective
      show e.symm (e (σ (e.symm (algebraMap L M y)))) = e.symm (algebraMap L M y)
      rw [RingEquiv.symm_apply_apply, heL, AlgEquiv.commutes])
    have hσMa : ∀ a, σM a = e (σ (e.symm a)) := fun a => rfl
    have hin : σM ∈ galoisInertiaSet L M WM := by
      refine ⟨fun a => ?_, fun a ha => ?_⟩
      · rw [hmem, hmem, hσMa, RingEquiv.symm_apply_apply]
        exact hσ1 _
      · refine (valuation_one_iff_and_lt_one_iff_map W WM e.symm hmem _).2.2 ?_
        rw [map_sub, hσMa, RingEquiv.symm_apply_apply]
        exact hσ2 _ ha
    rw [hI] at hin
    have h1 : σM = 1 := hin
    ext x
    have := congrArg (fun τ : M ≃ₐ[L] M => e.symm (τ (e x))) h1
    simpa [hσMa] using this
  · rintro rfl
    exact ⟨fun a => Iff.rfl, fun a _ => by simp⟩

end G
end PadicSections

end
