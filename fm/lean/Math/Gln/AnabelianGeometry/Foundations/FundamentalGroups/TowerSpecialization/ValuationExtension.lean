import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V

theorem existsUnique_valuationSubring_comap_eq (hD : UnramifiedLTowerHasGoodReduction) (hUnr : TrivialInertiaIffUnramified)
    {l : ℕ} {k F A Fb : Type} [Field k] [Field F] [Field A] [Field Fb] [Algebra k F] [Algebra F A]
    {O : ValuationSubring k} [Algebra (IsLocalRing.ResidueField O) Fb]
    {S : Set (HPlace k F)} (R : GoodReductionWithPlaces k O F Fb S) (hS : IsClosedEquicharRankOneValuedField k O) (hb : twBase k F A l)
    (hlR : (l : IsLocalRing.ResidueField O) ≠ 0)
    (E : IntermediateField F A) (hE : IsUnramifiedGaloisLExtension k F A l S E) :
    ∃ B : ValuationSubring E, B.comap (algebraMap F E) = R.Gr.A ∧
      ∀ B' : ValuationSubring E, B'.comap (algebraMap F E) = R.Gr.A → B' = B := by
  obtain ⟨hfin, hgal, hdeg, hunr⟩ := hE
  let _ : Algebra k A := ((algebraMap F A).comp (algebraMap k F)).toAlgebra
  have _ : IsScalarTower k F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcu : IsUnramifiedOffPlaces S E :=
    (hUnr k F A l hb.1 hb.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 S E hfin hgal hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', hA1, -, -, huniq, -⟩ :=
    hD k O F Fb S l hS hb.2.2.2.2.1 hlR R E hdeg hcu
  exact ⟨R'.Gr.A, hA1, huniq⟩

theorem mem_layerRing_iff_inclusion_mem {l : ℕ} {k F A : Type} [Field k] [Field F] [Field A] [Algebra k F] [Algebra F A]
    {S : Set (HPlace k F)} (S₀ : ValuationSubring F)
    (Bf : ∀ E : IntermediateField F A, IsUnramifiedGaloisLExtension k F A l S E → ValuationSubring E)
    (hBu : ∀ (E : IntermediateField F A) (h : IsUnramifiedGaloisLExtension k F A l S E) (B' : ValuationSubring E),
      B'.comap (algebraMap F E) = S₀ → B' = Bf E h)
    (hBc : ∀ (E : IntermediateField F A) (h : IsUnramifiedGaloisLExtension k F A l S E),
      (Bf E h).comap (algebraMap F E) = S₀)
    (E₁ E₂ : IntermediateField F A) (h₁ : IsUnramifiedGaloisLExtension k F A l S E₁)
    (h₂ : IsUnramifiedGaloisLExtension k F A l S E₂) (hle : E₁ ≤ E₂) (x : E₁) :
    x ∈ Bf E₁ h₁ ↔ IntermediateField.inclusion hle x ∈ Bf E₂ h₂ := by
  have e := hBu E₁ h₁ ((Bf E₂ h₂).comap (IntermediateField.inclusion hle).toRingHom) (by
    rw [ValuationSubring.comap_comap]
    rw [← hBc E₂ h₂]
    rfl)
  rw [← e]
  rfl

theorem towerValuationUniqueExtension_of_unramified (hD : UnramifiedLTowerHasGoodReduction) (hUnr : TrivialInertiaIffUnramified) : TowerValuationUniqueExtension := by
  intro l k F A Fb Ab _ _ _ _ _ _ _ O _ _ S R hS hb hb'
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := hb'.2.2.2.2.2
  have hlay := fun E hE => existsUnique_valuationSubring_comap_eq hD hUnr R hS hb hlR E hE
  choose Bf hBc hBu using hlay
  have hcons := mem_layerRing_iff_inclusion_mem R.Gr.A Bf hBu hBc
  have hall : ∀ (x : twT k F A l S) (E : IntermediateField F A) (h : IsUnramifiedGaloisLExtension k F A l S E)
      (hx : (x : A) ∈ E),
      (∃ (E' : IntermediateField F A) (h' : IsUnramifiedGaloisLExtension k F A l S E') (hx' : (x : A) ∈ E'),
        (⟨x, hx'⟩ : E') ∈ Bf E' h') ↔ (⟨x, hx⟩ : E) ∈ Bf E h := by
    intro x E h hx
    refine ⟨fun ⟨E', h', hx', hm⟩ => ?_, fun hm => ⟨E, h, hx, hm⟩⟩
    have h'' := towerLayersDirected_sup hb S h h'
    have m2 := (hcons E' (E ⊔ E') h' h'' le_sup_right _).1 hm
    exact (hcons E (E ⊔ E') h h'' le_sup_left _).2 m2
  have hmem : ∀ x : twT k F A l S, ∃ E, IsUnramifiedGaloisLExtension k F A l S E ∧ (x : A) ∈ E :=
    fun x => towerLayersDirected_mem hb S x.2
  have hmem2 : ∀ x y : twT k F A l S, ∃ E, IsUnramifiedGaloisLExtension k F A l S E ∧ (x : A) ∈ E ∧ (y : A) ∈ E := by
    intro x y
    obtain ⟨E₁, h₁, hx⟩ := hmem x
    obtain ⟨E₂, h₂, hy⟩ := hmem y
    exact ⟨E₁ ⊔ E₂, towerLayersDirected_sup hb S h₁ h₂, (le_sup_left : E₁ ≤ E₁ ⊔ E₂) hx,
      (le_sup_right : E₂ ≤ E₁ ⊔ E₂) hy⟩
  have hbot := towerLayersDirected_bot hb S
  let V : ValuationSubring (twT k F A l S) :=
    { carrier := {x | ∃ (E' : IntermediateField F A) (h' : IsUnramifiedGaloisLExtension k F A l S E')
        (hx' : (x : A) ∈ E'), (⟨x, hx'⟩ : E') ∈ Bf E' h'}
      mul_mem' := by
        intro a c ha hc
        obtain ⟨E, h, hx, hy⟩ := hmem2 a c
        exact ⟨E, h, mul_mem hx hy, mul_mem ((hall a E h hx).1 ha) ((hall c E h hy).1 hc)⟩
      one_mem' := ⟨⊥, hbot, one_mem _, one_mem _⟩
      add_mem' := by
        intro a c ha hc
        obtain ⟨E, h, hx, hy⟩ := hmem2 a c
        exact ⟨E, h, add_mem hx hy, add_mem ((hall a E h hx).1 ha) ((hall c E h hy).1 hc)⟩
      zero_mem' := ⟨⊥, hbot, zero_mem _, zero_mem _⟩
      neg_mem' := by
        intro a ha
        obtain ⟨E, h, hx⟩ := hmem a
        exact ⟨E, h, neg_mem hx, neg_mem ((hall a E h hx).1 ha)⟩
      mem_or_inv_mem' := by
        intro a
        obtain ⟨E, h, hx⟩ := hmem a
        rcases (Bf E h).mem_or_inv_mem ⟨a, hx⟩ with h1 | h1
        · exact Or.inl ⟨E, h, hx, h1⟩
        · exact Or.inr ⟨E, h, inv_mem hx, h1⟩ }
  have hVmem : ∀ (x : twT k F A l S) (E : IntermediateField F A) (h : IsUnramifiedGaloisLExtension k F A l S E)
      (hx : (x : A) ∈ E), x ∈ V ↔ (⟨x, hx⟩ : E) ∈ Bf E h := hall
  have hVc : V.comap (algebraMap F (twT k F A l S)) = R.Gr.A := by
    ext a
    rw [ValuationSubring.mem_comap, hVmem _ ⊥ hbot (IntermediateField.algebraMap_mem _ a),
      ← hBc ⊥ hbot, ValuationSubring.mem_comap]
    rfl
  refine ⟨V, fun V' => ⟨fun hV' => ?_, fun e => e ▸ hVc⟩⟩
  ext x
  obtain ⟨E, h, hx⟩ := hmem x
  have hle := towerLayersDirected_le h
  have e := hBu E h (V'.comap (IntermediateField.inclusion hle).toRingHom) (by
    rw [ValuationSubring.comap_comap, ← hV']
    rfl)
  rw [hVmem x E h hx, ← e]
  rfl

end PadicSections.G.FunctionFieldLanglands
