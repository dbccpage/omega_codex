import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.GenericPointLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def InertiaOntoLowerTower : Prop :=
  ∀ (k L A F AA : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (l : ℕ), IsBaseChangeFunctionField k L A F → IsAlgClosed AA → Algebra.IsAlgebraic F AA → l.Prime →
    (l : k) ≠ 0 → ∀ S : Set (HPlace k L), twTowHyp k L A l S →
    ∀ (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)),
      (∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) →
    ∀ W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), twOverSet A F (ConstantPlacesOver k L A F S) _ W.1 →
    ∀ W₀ : towerPlace k L A l S, (∀ y, io y ∈ W.1 ↔ y ∈ W₀.1) →
    ∀ h ∈ twStab W₀, ∃ σ ∈ twStab W, ∀ y, σ (io y) = io (h y)

theorem valuationSubring_comap_comap_algebraMap {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E]
    [Algebra K E'] (ι : E →+* E') (hι : ∀ a : K, ι (algebraMap K E a) = algebraMap K E' a)
    (W : ValuationSubring E') : (W.comap ι).comap (algebraMap K E) = W.comap (algebraMap K E') := by
  ext a
  simp only [ValuationSubring.mem_comap, hι]

theorem valuationSubring_ne_top_of_comap_eq {K E : Type} [Field K] [Field E] [Algebra K E]
    (W : ValuationSubring E) (V : ValuationSubring K) (hV : V ≠ ⊤)
    (h : W.comap (algebraMap K E) = V) : W ≠ ⊤ := by
  rintro rfl
  apply hV
  rw [← h]
  ext a
  simp

theorem exists_place_eq_comap_over {k L E E' : Type} [Field k] [Field L] [Algebra k L] [Field E] [Field E']
    [Algebra L E] [Algebra L E'] (ι : E →+* E') (hι : ∀ a : L, ι (algebraMap L E a) = algebraMap L E' a)
    (W' : ValuationSubring E') (z : HPlace k L) (hW' : W'.comap (algebraMap L E') = z.1) :
    ∃ W₁ : {W : ValuationSubring E // W ≠ ⊤ ∧ ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W},
      W₁.1 = W'.comap ι ∧ W₁.1.comap (algebraMap L E) = z.1 := by
  have hc : (W'.comap ι).comap (algebraMap L E) = z.1 := (valuationSubring_comap_comap_algebraMap ι hι W').trans hW'
  refine ⟨⟨W'.comap ι, valuationSubring_ne_top_of_comap_eq _ z.1 z.2.2 hc, fun c => ?_⟩, rfl, hc⟩
  have hk : algebraMap k L c ∈ z.1 := z.2.1 c
  rw [← hc] at hk
  exact hk

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem exists_towerPlace_below_twOverSet (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)) (hW : twOverSet A F (ConstantPlacesOver k L A F S) _ W.1) :
    ∃ W₀ : towerPlace k L A l S, twOverSet k L S _ W₀.1 ∧ ∀ y, io y ∈ W.1 ↔ y ∈ W₀.1 := by
  obtain ⟨P, hP, hWP⟩ := hW
  obtain ⟨V, hV, hPV⟩ := hP
  have hc : (W.1.comap io).comap (algebraMap L (twT k L A l S)) = V.1 := by
    ext a
    rw [← hPV, ← hWP]
    simp only [ValuationSubring.mem_comap, hio]
  refine ⟨⟨W.1.comap io, ?_, ?_⟩, ⟨V, hV, hc⟩, fun y => Iff.rfl⟩
  · intro htop
    apply V.2.2
    rw [← hc, htop]
    ext a
    simp
  · intro c
    have hk : algebraMap k L c ∈ V.1 := V.2.1 c
    rw [← hc] at hk
    exact hk

end
section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_ringHom_towerInclusion_insert (z : HPlace k L) :
    ∃ ι : twT k L A l S →+* twT k L A l (insert z S),
      (∀ y, ι y = TowerInclusionOfSubset (Set.subset_insert z S) y) ∧
      ∀ a : L, ι (algebraMap L _ a) = algebraMap L _ a :=
  ⟨(IntermediateField.inclusion (proLTower_mono_places k L A l S (insert z S) (Set.subset_insert z S))).toRingHom,
    fun _ => rfl, fun a =>
      (IntermediateField.inclusion (proLTower_mono_places k L A l S (insert z S) (Set.subset_insert z S))).commutes a⟩

theorem exists_place_below_over_added_point {z : HPlace k L} (W' : towerPlace k L A l (insert z S))
    (hW' : W'.1.comap (algebraMap L _) = z.1) (ι : twT k L A l S →+* twT k L A l (insert z S))
    (hιL : ∀ a : L, ι (algebraMap L _ a) = algebraMap L _ a) :
    ∃ W₁ : towerPlace k L A l S, W₁.1 = W'.1.comap ι ∧ W₁.1.comap (algebraMap L _) = z.1 :=
  exists_place_eq_comap_over ι hιL W'.1 z hW'

theorem not_over_set_of_comap_eq_added_point {z : HPlace k L} (hz : z ∉ S) (W₁ : towerPlace k L A l S)
    (hc : W₁.1.comap (algebraMap L _) = z.1) : ¬ twOverSet k L S _ W₁.1 := by
  rintro ⟨V, hV, hVe⟩
  rw [hc] at hVe
  have hVz : V = z := Subtype.ext hVe.symm
  rw [hVz] at hV
  exact hz hV

theorem mem_stabilizer_of_restrict_added_point {z : HPlace k L} (W' : towerPlace k L A l (insert z S))
    (ι : twT k L A l S →+* twT k L A l (insert z S))
    (hι : ∀ y, ι y = TowerInclusionOfSubset (Set.subset_insert z S) y)
    (g : towerGaloisGroup₂ k L A l (insert z S)) (hg : g ∈ twStab W') (h : towerGaloisGroup₂ k L A l S)
    (hgh : ∀ y, g (TowerInclusionOfSubset (Set.subset_insert z S) y) =
      TowerInclusionOfSubset (Set.subset_insert z S) (h y)) (W₁ : towerPlace k L A l S)
    (hW₁ : W₁.1 = W'.1.comap ι) : h ∈ twStab W₁ := by
  have hg' : ∀ a, g a ∈ W'.1 ↔ a ∈ W'.1 := hg
  show ∀ a, h a ∈ W₁.1 ↔ a ∈ W₁.1
  intro a
  have e1 : ∀ b, b ∈ W₁.1 ↔ ι b ∈ W'.1 := fun b => by rw [hW₁]; exact Iff.rfl
  rw [e1, e1, hι, hι, ← hgh]
  exact hg' _

theorem eq_one_of_inertia_over_added_point (hUnr : TowerUnramifiedOutside) (hT : twTowHyp k L A l S) {z : HPlace k L}
    (hz : z ∉ S) (W' : towerPlace k L A l (insert z S)) (hW' : W'.1.comap (algebraMap L _) = z.1)
    (g : towerGaloisGroup₂ k L A l (insert z S)) (hg : g ∈ twStab W') (h : towerGaloisGroup₂ k L A l S)
    (hgh : ∀ y, g (TowerInclusionOfSubset (Set.subset_insert z S) y) =
      TowerInclusionOfSubset (Set.subset_insert z S) (h y)) : h = 1 := by
  obtain ⟨ι, hι, hιL⟩ := exists_ringHom_towerInclusion_insert (A := A) (l := l) (S := S) z
  obtain ⟨W₁, hW₁, hc⟩ := exists_place_below_over_added_point W' hW' ι hιL
  have hbot : twStab W₁ = ⊥ :=
    (hUnr k L A l S (twBase_of_twTowHyp hT)).2.1 W₁ (not_over_set_of_comap_eq_added_point hz W₁ hc)
  have hmem := mem_stabilizer_of_restrict_added_point W' ι hι g hg h hgh W₁ hW₁
  rw [hbot] at hmem
  exact (Subgroup.mem_bot).1 hmem

end

theorem cusp_reduction_of_inertia_onto (hUnr : TowerUnramifiedOutside) (hSep : InertiaGroupsSeparated)
    (hObjectMapSurjective : InertiaOntoLowerTower) : CuspReductionOfTowerHyp := by
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hB hAA hAl hl hl0 S z hT hz O _ G hG hR hO io hio R W hW
  have hWA : twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 := by
    obtain ⟨P, hP, hWP⟩ := hW
    exact ⟨P, Or.inl hP, hWP⟩
  obtain ⟨W', ⟨V, hV, hW'V⟩, hst⟩ := R.cusps W hWA
  rcases Set.mem_insert_iff.1 hV with hVz | hVS
  · exfalso
    obtain ⟨W₀, hW₀S, hW₀⟩ := exists_towerPlace_below_twOverSet io hio W hW
    obtain ⟨h, hh, hh1⟩ : ∃ h ∈ twStab W₀, h ≠ 1 := by
      have hne := (hSep k L A l S hT).1 W₀ hW₀S
      by_contra hcon
      push Not at hcon
      exact hne ((Subgroup.eq_bot_iff_forall _).2 hcon)
    obtain ⟨σ, hσ, hσio⟩ := hObjectMapSurjective k L A F AA l hB hAA hAl hl hl0 S hT io hio W hW W₀ hW₀ h hh
    have hred : R.red σ ∈ twStab W' := by
      rw [← hst]
      exact ⟨σ, hσ, rfl⟩
    exact hh1 (eq_one_of_inertia_over_added_point hUnr hT hz W' (hW'V.trans (by rw [hVz])) (R.red σ) hred h
      (fun y => reduction_apply_on_lower_tower R σ y (h y) (hσio y)))
  · exact ⟨W', ⟨V, hVS, hW'V⟩, hst⟩

end G
end PadicSections
