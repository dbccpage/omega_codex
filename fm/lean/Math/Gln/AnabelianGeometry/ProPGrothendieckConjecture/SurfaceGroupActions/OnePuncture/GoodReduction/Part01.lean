import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.GoodReduction.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.InertiaGeneratedSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem cappedTower_holds : CappedTower := by
  intro k Q _ _ _ _ _ _ _ _ _ T R _ _ _ _ g x P q _ ⟨h1, h2, h3⟩ qc qs qk
  have : CompactSpace R := qs.compactSpace qc
  have cj : ∀ (O : Place k T.KK) d, MapsPlaceTo T.af d O O → ∃ f, f⁻¹ * d * f ∈ Cyc x := fun O d m => by
    by_cases e : d = 1
    · exact ⟨1, by simp [e]⟩
    obtain ⟨f, hf⟩ := h3 O d e m
    exact ⟨f, (h2 _).1 (quo_mul hf (quo_mul m (quo_inv hf)))⟩
  have kr : ∀ d f, f⁻¹ * d * f ∈ Cyc x → q d = 1 := fun d f h => by
    have a : Cyc x ≤ SurfaceGroupOuterActions.K.Kx x := Subgroup.topologicalClosure_mono (s := Subgroup.zpowers x) (Subgroup.zpowers_le_of_mem (Subgroup.subset_normalClosure (Set.mem_singleton x)))
    have : f⁻¹ * d * f ∈ q.ker := qk.ge (a h)
    simpa [mul_assoc, inv_mul_eq_one] using this
  have cx : ∀ (σ : k ≃ k) τ κ, T.LiesOverWithActionFixing σ τ κ ∅ → ∃ f, f⁻¹ * κ x * f ∈ Cyc x := fun σ τ κ h => by
    obtain ⟨O, m⟩ := exists_place_stabilized_of_tower_lift T σ.surjective h ((h2 x).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)))
    exact cj O _ m
  have kk : ∀ (σ : k ≃ k) τ κ, T.LiesOverWithActionFixing σ τ κ ∅ → ∀ v ∈ q.ker, κ v ∈ q.ker := fun σ τ κ h => by
    obtain ⟨f, hf⟩ := cx σ τ κ h
    have : SurfaceGroupOuterActions.K.Kx x ≤ (q.comp (κ : Q →* Q)).ker := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact kr _ f hf))
      (isClosed_singleton.preimage (qc.comp ((towerGaloisCorrespondence_holds k Q T).2.2.1 _ _ _ _ h)))
    exact fun v hv => this (qk.le hv)
  let L := fx k T.af q.ker
  obtain ⟨bf, he⟩ := quo_act q qs L (tower_mem_fixedField_iff T _)
  let r := q.comp (⊤ : Subgroup Q).subtype
  have rs : Function.Surjective r := fun y => (qs y).elim fun v e => ⟨⟨v, trivial⟩, e⟩
  have rc : Continuous r := qc.comp continuous_subtype_val
  have he' : ∀ (v : (⊤ : Subgroup Q)) z, L.val (bf (r v) z) = T.af v (L.val z) := fun v => he v
  have hq : ∀ y, y ∈ Set.range L.val ↔ ∀ v ∈ q.ker, T.af v y = y := fun y => Iff.trans ⟨fun ⟨z, e⟩ => e ▸ z.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩ (tower_mem_fixedField_iff T _ y)
  have hr : ∀ y, y ∈ Set.range L.val ↔ ∀ v ∈ r.ker, T.af v y = y := fun y => (hq y).trans ⟨fun h v => h v, fun h v => h ⟨v, trivial⟩⟩
  have gn := genus_fixedField_top_of_genus_fixedField rs he' hr (genusBasicProperties_holds k) h1
  let U : BranchedGaloisCover k R := { KK := L, af := bf, lin := quo_lin rs he' isOpen_univ rc, inj := quo_inj rs he' hr isOpen_univ rc, curveCondition := ⟨g, gn⟩, ram := quo_ram rs he' hr isOpen_univ rc }
  refine ⟨U, L.val, ⟨gn, fun O d m => ?_⟩, map_fixedField_top_eq_fixedField rs he' hr, fun σ τ κ h => ?_⟩
  · obtain ⟨v, rfl⟩ := rs d
    obtain ⟨O', e⟩ := (quo_orb hr isOpen_univ rc).1 O
    obtain ⟨w, a, b⟩ := quo_up he' hr isOpen_univ rc e e m
    obtain ⟨f, hf⟩ := cj _ _ b
    exact a.symm.trans (kr _ f hf)
  have hk : ∀ v, (κ : Q →* Q) v ∈ q.ker ↔ v ∈ q.ker := fun v => ⟨fun a => by simpa using kk _ _ _ (tower_lift_symm T σ.toEquiv h) _ a, kk σ.toEquiv τ κ h v⟩
  obtain ⟨μ, hμ⟩ := exists_mulAut_descend_of_ker_iff q qs κ κ.surjective hk
  obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff (L.val : L →+* T.KK) τ fun y => by
    show τ y ∈ Set.range L.val ↔ y ∈ Set.range L.val
    rw [hq, hq]
    refine ⟨fun H v hv => τ.injective ?_, fun H v hv => ?_⟩
    · rw [h.2.1]; exact H _ ((hk v).2 hv)
    · obtain ⟨v, rfl⟩ := κ.surjective v
      rw [← h.2.1, H v ((hk v).1 hv)]
  replace hψ : ∀ z : L, (ψ z).1 = τ z.1 := hψ
  have o : U.LiesOverWithActionFixing σ ψ μ ∅ := by
    refine ⟨fun c => Subtype.ext ((hψ _).trans (h.1 c)), fun d z => Subtype.ext ?_, by simp⟩
    obtain ⟨v, rfl⟩ := qs d
    show (ψ (bf _ z)).1 = (bf _ (ψ z)).1
    rw [hψ, hμ, he, he, h.2.1, hψ]; rfl
  refine ⟨(towerGaloisCorrespondence_holds k Q T).2.2.1 _ _ _ _ h, cx σ.toEquiv τ κ h, ⟨ψ, μ, o, hψ⟩, fun τ₁ κ₁ o₁ e => ?_⟩
  obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes U.lin.2 ⊤ isClosed_univ (τ₁⁻¹ * ψ) fun z hz =>
    τ₁.symm_apply_eq.2 (Subtype.ext ((hψ z).trans (e z ((tower_mem_fixedField_iff U ⊤ z).2 hz)).symm))
  have s : ∀ z, ψ z = τ₁ (U.af d z) := fun z => by rw [hd]; exact (τ₁.apply_symm_apply _).symm
  refine ⟨κ₁ d, fun y => eq_mul_inv_of_mul_eq (U.inj (RingEquiv.ext fun z => ?_))⟩
  obtain ⟨z, rfl⟩ := τ₁.surjective z
  rw [branchedGaloisCover_action_mul, branchedGaloisCover_action_mul, ← o₁.2.1, ← o₁.2.1, ← o₁.2.1, ← s, ← s]
  exact ((o.2.1 _ z).trans (by rw [hμ]; rfl)).symm
end ProPGrothendieck.SurfaceActionWeightCriterion
