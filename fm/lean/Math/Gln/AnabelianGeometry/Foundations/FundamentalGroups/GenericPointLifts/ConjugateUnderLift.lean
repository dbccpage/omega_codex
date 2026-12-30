import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.ConjugateLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.KrullConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusOnInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.FrobeniusOnCanonicalGenerator
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.RelativeTransitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.InertiaConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem liftPreservesGeneratorConjugacy_main : LiftPreservesGeneratorConjugacy := by
  intro hH k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l x z W Wc D e hr eb O _ G io R hc si g hsi α hα
  obtain ⟨τ, hτio, hτA, hτc⟩ := hα
  have hB := hc.1
  have hAA := hc.2.1
  have hAlg := hc.2.2.1
  have hT := hc.2.2.2.1.1
  have hdat := hc.2.2.2.2.1
  have hio := hc.2.2.2.2.2.1
  have hWO := hc.2.2.2.2.2.2.2.2.2
  have hl : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  have hPt := hH.2.2.2.2.2.2.2.1
  have hRes := restriction_preserves_tower_image hH k L A F AA l x z W Wc D e hr eb O G io R hc
  set Φ := GenericPointGroupIso e R with hΦ
  have hxi : ∀ c : k, (IntermediateField.val (twT k L A l (∅ : Set (HPlace k L)))).toRingHom
      (algebraMap L _ (algebraMap k L c)) = algebraMap k A c := by
    intro c
    exact (IsScalarTower.algebraMap_apply k L A c).symm
  have hPtx := (hPt k L A F AA l hB hAA hAlg hl hl0 ∅ Set.finite_empty io hio).1 _ hxi
  obtain ⟨Weta, hWeta⟩ := hPtx.1
  have hWeta' : ∀ y : twT k L A l (∅ : Set (HPlace k L)),
      Weta.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1 := hWeta
  obtain ⟨W', _, hW'stab, hW'O⟩ := R.eta_over Weta hWeta'
  obtain ⟨ρ, hρfix, hρW⟩ := towerRelativeTransitive_holds k L A l ∅ (insert x ∅) (twBase_of_twTowHyp hT)
    (Set.empty_subset _) W W'
    (fun y y' h => (hWO y y' h).trans (hW'O y' ⟨y, h.symm⟩).symm)
  have hde : e D.de ∈ twStab W := hdat.2.1.1
  have hs := twStab_map_conj_eq W W' ρ.toRingEquiv (MulAut.conj ρ) (twIsConj_mulAut_conj ρ)
    (fun a => hρW a)
  have hm : MulAut.conj ρ (e D.de) ∈ twStab W' := by
    rw [← hs]; exact Subgroup.mem_map_of_mem _ hde
  rw [← hW'stab] at hm
  obtain ⟨σ, hσ, hσred⟩ := Subgroup.mem_map.1 hm
  set P := R.red.symm ρ with hPdef
  have hP : ∀ y, P (io y) = io y := by
    intro y
    have h1 := hRes (e.symm ρ) y
    have h2 : Φ (e.symm ρ) = P := by
      show R.red.symm (e (e.symm ρ)) = _
      rw [e.apply_symm_apply]
    rw [h2] at h1
    rw [h1]
    congr 1
    apply Subtype.ext
    let y' : twT k L A l (insert x (∅ : Set (HPlace k L))) :=
      ⟨(y : A), liftPreservesGeneratorConjugacy_mono (Set.empty_subset _) y.2⟩
    refine (hdat.1 (e.symm ρ) y y' rfl).trans ?_
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val (hρfix y y' rfl)
  have hσ' : σ = P * Φ D.de * P⁻¹ := by
    have h3 : R.red σ = ρ * e D.de * ρ⁻¹ := hσred
    have h4 : σ = R.red.symm (ρ * e D.de * ρ⁻¹) := by rw [← h3, R.red.symm_apply_apply]
    rw [h4, map_mul, map_mul, map_inv]
    rfl
  have hsiS : ∀ y : twT k L A l (∅ : Set (HPlace k L)), ((g.symm y : twT k L A l ∅) : A) = si.symm (y : A) := by
    intro y
    rw [AlgEquiv.eq_symm_apply, ← hsi, g.apply_symm_apply]
  have hτsA : ∀ b : A, τ.symm (algebraMap F _ (algebraMap A F b)) =
      algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F ∅)) (algebraMap A F (si.symm b)) := by
    intro b
    rw [RingEquiv.symm_apply_eq, hτA, si.apply_symm_apply]
  have hτsio : ∀ y, τ.symm (io y) = io (g.symm y) := by
    intro y
    rw [RingEquiv.symm_apply_eq, hτio, g.apply_symm_apply]
  have hk : ∀ c : A, τ.symm (algebraMap F _ (algebraMap A F c)) ∈ Weta.1 := by
    intro c; rw [hτsA]; exact Weta.2.2 _
  set W2 := TowerPlaceImageRingAut Weta τ hk with hyp329
  have hv : ∀ m, W2.1.valuation m < 1 ↔ Weta.1.valuation (τ.symm m) < 1 := by
    intro m
    rw [liftPreservesGeneratorConjugacy_lt, liftPreservesGeneratorConjugacy_lt, towerPlaceImageRingAut_mem, map_inv₀,
      EmbeddingLike.map_eq_zero_iff]
  have hW2 : ∀ y : twT k L A l (∅ : Set (HPlace k L)),
      W2.1.valuation (io y - algebraMap F _ (algebraMap A F (y : A))) < 1 := by
    intro y
    rw [hv, map_sub, hτsio, hτsA, ← hsiS]
    exact hWeta' _
  obtain ⟨jM, hjio, hjW⟩ := hPtx.2 Weta W2 hWeta hW2
  set τ₀ := τ.trans jM.symm.toRingEquiv with hτ0def
  have hτ0 : ∀ m, τ₀ m = jM.symm (τ m) := fun m => rfl
  have hτ0s : ∀ m, τ₀.symm m = τ.symm (jM m) := fun m => rfl
  have hτ0W : ∀ m, τ₀ m ∈ Weta.1 ↔ m ∈ Weta.1 := by
    intro m
    rw [hτ0, ← hjW, jM.apply_symm_apply, towerPlaceImageRingAut_mem, τ.symm_apply_apply]
  have hτ0A : ∀ b : A, τ₀ (algebraMap F _ (algebraMap A F b)) =
      algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F ∅)) (algebraMap A F (si b)) := by
    intro b; rw [hτ0, hτA]; exact jM.symm.commutes _
  have hτ0sA : ∀ b : A, τ₀.symm (algebraMap F _ (algebraMap A F b)) =
      algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F ∅)) (algebraMap A F (si.symm b)) := by
    intro b; rw [hτ0s, jM.commutes, hτsA]
  have hjsio : ∀ y, jM.symm (io y) = io y := fun y => jM.symm_apply_eq.2 (hjio y).symm
  have hτ0io : ∀ y, τ₀ (io y) = io (g y) := by
    intro y; rw [hτ0, hτio, hjsio]
  have hτ0sio : ∀ y, τ₀.symm (io y) = io (g.symm y) := by
    intro y; rw [hτ0s, hjio, hτsio]
  have hLF : ∀ a : L, algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F ∅)) (algebraMap L F a) =
      io (algebraMap L _ a) := fun a => (hio a).symm
  have hgen := hB.2.2.2.2.2.2
  have hkF1 := liftPreservesGeneratorConjugacy_gen hgen τ₀ (fun b => ⟨_, hτ0A b⟩)
    (fun a => ⟨algebraMap L F a, by rw [hLF, hτ0io, g.commutes]⟩)
  have hkF2 := liftPreservesGeneratorConjugacy_gen hgen τ₀.symm (fun b => ⟨_, hτ0sA b⟩)
    (fun a => ⟨algebraMap L F a, by rw [hLF, hτ0sio, g.symm.commutes]⟩)
  obtain ⟨c, hcc⟩ := krull_conj_homeomorph_holds F (twT A F AA l (ConstantAndGenericPlaces k L A F ∅)) τ₀ hkF1 hkF2
  have hIner : FrobeniusActionOnInertia :=
    frobenius_on_generic_inertia_of_function_field krull_conj_homeomorph_holds (twFrobCan canonical_inertia_generators) baseChangeCurveIsFunctionField_holds
  have hcσ : c σ = σ := by
    have := hIner k L A F AA l hB hAA hAlg hl hl0 ∅ Set.finite_empty io hio 1 ⟨0, by simp⟩
      si.toRingEquiv (fun c' => by
        rw [pow_one, IsScalarTower.algebraMap_apply k L A c']
        exact si.commutes _) τ₀ hkF1 hkF2 (fun b => hτ0A b) Weta hWeta' hτ0W σ (c σ) hσ
      (fun m => hcc σ m)
    simpa using this
  have hcP : ∀ y, c P (io y) = io y := by
    intro y
    rw [hcc P, hτ0sio, hP, hτ0io, g.apply_symm_apply]
  have hcPs : ∀ y, (c P)⁻¹ (io y) = io y := fun y => (c P).symm_apply_eq.2 (hcP y).symm
  set u := jM * (c P)⁻¹ * P with hudef
  have hu : ∀ y, u (io y) = io y := by
    intro y
    show jM ((c P)⁻¹ (P (io y))) = io y
    rw [hP, hcPs, hjio]
  have hδ : Φ D.de = P⁻¹ * σ * P := by rw [hσ']; group
  have hconj : Φ (α D.de) = jM * c (Φ D.de) * jM⁻¹ := by
    refine AlgEquiv.ext fun m => ?_
    rw [hτc D.de m]
    show _ = jM (c (Φ D.de) (jM.symm m))
    rw [hcc (Φ D.de), hτ0, hτ0s, jM.apply_symm_apply, jM.apply_symm_apply]
  have hfin : Φ (α D.de) = u * Φ D.de * u⁻¹ := by
    rw [hconj, hδ, map_mul, map_mul, map_inv, hcσ, hudef]
    group
  refine ⟨Φ.symm u, liftPreservesGeneratorConjugacy_J io D eb Φ hRes _ (fun y => by rw [Φ.apply_symm_apply]; exact hu y), ?_⟩
  apply Φ.injective
  rw [map_mul, map_mul, map_inv, Φ.apply_symm_apply]
  exact hfin

end G
end PadicSections

end
