import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Module IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem residueMap_sum_range {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k}
    {d : Derivation k E E} {r : F → E} (na : IsNonarchimedean v) (re : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) (f : ℕ → F) (hf : ∀ j, f j ∈ L ∧ v (f j) ≤ 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, f j ∈ L ∧ v (∑ j ∈ Finset.range n, f j) ≤ 1 ∧ r (∑ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, r (f j) := by
  induction n with
  | zero =>
    have z : v (0 : F) < 1 := by rw [map_zero]; exact one_pos
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨L.zero_mem, z.le, ((re.1 0 L.zero_mem 0 L.zero_mem z.le z.le).2.2.1).2 z⟩
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨L.add_mem ih.1 (hf n).1, (na _ _).trans (max_le ih.2.1 (hf n).2), by rw [(re.1 _ ih.1 _ (hf n).1 ih.2.1 (hf n).2).1, ih.2.2]⟩
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {U H : Subgroup X.P} {l : ℕ}
theorem good_line_ordinary (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (tg : InertiaProPTameLayersGood) (o3 : O3) (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hs : CurvesPositiveChar.HS) (rp : CurvesPositiveChar.ReductionPointsAndForms) {ζ : Qb p} (V : OpenNormalSubgroup X.P) (hζ : IsPrimitiveRoot ζ p) (hV : ¬ p ∣ V.toSubgroup.index)
    {k : Type} [Field k] {ρ : Qb p → k} (hρ : CurvesPositiveChar.IsConstantResidueMap ρ) (hl : l.Prime) (ab : ∀ u ∈ U, ∀ w ∈ U, u * w * u⁻¹ * w⁻¹ ∈ V.toSubgroup) (ex : ∀ u ∈ U, u ^ l ∈ V.toSubgroup)
    (v0 : ∀ H, IsLineSubgroup X U V.toSubgroup l H → ∀ s ∈ U, s ∉ H → HoldsOnReduction X ρ H fun Y _ r K => ∃ γ : Y.F ≃ₐ[k] Y.F, (∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → γ (r a) = r (X.T.af s a)) ∧
      l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l) = (l - 1) * (H.index * (X.g - 1))) (gh : NoNewExactForm X U V.toSubgroup l H) :
    ∃ s ∈ U, s ∉ H ∧ ∀ Z : Submodule ℤ_[p] (H → ℤ_[p]), (∀ E, E ∈ Z ↔ E ∈ v2_N X H s l ∧ ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0) → finrank ℤ_[p] (v2_N X H s l) ≤ 2 * finrank ℤ_[p] Z ∧
      ∀ E ∈ v2_N X H s l, (∃ ξ, IsFormOfClassModP X ζ H E ξ ∧ X.v ξ < 1) → ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ E d - z d := by
  obtain ⟨⟨hVH, hHU, hi⟩, gh⟩ := gh
  have nr : ∀ u ∈ U, ∀ h ∈ H, u * h * u⁻¹ ∈ H := fun u hu h hh => by simpa using H.mul_mem (hVH (ab u hu h (hHU hh))) hh
  obtain ⟨s₀, s₀U, s₀H⟩ := SetLike.not_le_iff_exists.1 fun c : U ≤ H => hl.ne_one (hi ▸ Subgroup.relIndex_eq_one.2 c)
  obtain ⟨δ, hδ, w⟩ := ((tg p X).2 V hV).2 s₀
  have δU : δ ∈ U := by simpa using U.mul_mem (U.inv_mem (hHU (hVH w))) s₀U
  have δH : δ ∉ H := fun c => s₀H (by simpa using H.mul_mem (hVH w) c)
  refine ⟨δ, δU, δH, fun Z hZ => ?_⟩
  have oH : IsOpen (H : Set X.P) := Subgroup.isOpen_mono hVH V.isOpen
  obtain ⟨-, -, gn, gal, -⟩ := km p X ⟨H, oH⟩ _ rfl
  have gd := ((tl p X ζ V hζ hV).2 H hVH).1
  obtain ⟨ac, cp, -⟩ := (rc p).2 k ρ hρ
  obtain ⟨Y, d, r, re⟩ := rf p X.T.KK X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn X.gd.2.2.1 gd.1 k ρ hρ
  have v1 : X.v 1 = 1 := map_one _
  have r1 : r 1 = 1 := by
    have a := re.1 1 (one_mem _) 1 (one_mem _) v1.le v1.le
    have n : r 1 ≠ 0 := fun c => absurd (a.2.2.1.1 c) (by rw [v1]; exact lt_irrefl _)
    have := a.2.1; rw [mul_one] at this
    exact (mul_eq_left₀ n).1 this.symm
  have dx : d (r X.x) = 1 := by rw [(re.1 _ gd.1.1.1 _ gd.1.1.1 gd.1.1.2.1 gd.1.1.2.1).2.2.2, X.gd.2.2.1, r1]
  obtain ⟨K, kn⟩ := (hs p k Y d _ dx).2.1
  obtain ⟨γ, g1, g2⟩ := v0 H ⟨hVH, hHU, hi⟩ δ δU δH Y d r K re kn
  have af2 : ∀ a b x, X.T.af (a * b) x = X.T.af a (X.T.af b x) := fun a b x => by rw [map_mul]; rfl
  have sL : ∀ a ∈ fx (Qb p) X.T.af H, X.T.af δ a ∈ fx (Qb p) X.T.af H := fun a m => (tower_mem_fixedField_iff _ _ _).2 fun h hh => by
    rw [← af2, show h * δ = δ * (δ⁻¹ * h * δ⁻¹⁻¹) by group, af2, (tower_mem_fixedField_iff _ _ _).1 m _ (nr _ (U.inv_mem δU) h hh)]
  have nm : δ ∈ Subgroup.normalizer (H : Set X.P) := Subgroup.mem_normalizer_iff.2 fun h => ⟨nr δ δU h, fun m => by simpa [mul_assoc] using nr _ (U.inv_mem δU) _ m⟩
  have hex : ∀ a, d a ∈ CurvesPositiveChar.TraceZeroRegularForms K γ l → d a = 0 := fun a ha => by
    obtain ⟨G, hG, vG, rfl⟩ := re.2.2 a
    have dG : d (r G) = r (X.D G) := (re.1 G hG G hG vG vG).2.2.2
    obtain ⟨mD, vD⟩ := gd.1.2.2.2.2 G hG
    rw [X.gd.2.2.1, v1, mul_one] at vD
    have it : ∀ j : ℕ, (X.T.af (δ ^ j) (X.D G) ∈ fx (Qb p) X.T.af H ∧ X.v (X.T.af (δ ^ j) (X.D G)) ≤ 1) ∧ r (X.T.af (δ ^ j) (X.D G)) = (γ ^ j) (r (X.D G)) := fun j => by
      induction j with
      | zero => simpa using ⟨mD, vD.trans vG⟩
      | succ j ih =>
        rw [pow_succ', af2, pow_succ']
        exact ⟨⟨sL _ ih.1.1, by rw [hδ]; exact ih.1.2⟩, by rw [← g1 _ ih.1.1 ih.1.2, ih.2]; rfl⟩
    have sm := residueMap_sum_range X.gd.1 re (fun j => X.T.af (δ ^ j) (X.D G)) (fun j => (it j).1) l
    have z : r (∑ j ∈ Finset.range l, X.T.af (δ ^ j) (X.D G)) = 0 := by
      rw [sm.2.2, Finset.sum_congr rfl fun j _ => (it j).2, ← dG]; exact ha.2
    have := gh δ δU δH G hG vG ((((rp p X.T.KK X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn gal X.gd.2.2.1 gd k ρ Y d r K hρ re kn).2.2) _ mD).2 ⟨vD.trans vG, dG ▸ ha.1⟩)
      (((re.1 _ sm.1 _ sm.1 sm.2.1 sm.2.1).2.2.1).1 z)
    rw [dG]; exact ((re.1 _ mD _ mD (vD.trans vG) (vD.trans vG)).2.2.1).2 this
  obtain ⟨c1, -, -, c4⟩ := o3 p X ζ V hζ hV k ρ hρ H δ l hVH hl hδ nm δH (hVH (ex δ δU)) Y d r K re kn γ g1 hex g2 (v2_N X H δ l) Z rfl hZ
  exact ⟨c1, fun E hE h => c4 E hE (.inr h)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
