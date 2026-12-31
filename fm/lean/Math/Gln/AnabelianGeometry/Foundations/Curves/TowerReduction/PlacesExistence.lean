import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.PlacesLayerCompatibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.DirectedUnion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers

noncomputable section
namespace PadicSections
namespace G
namespace TowerPlaceReductionExists₂

open PadicSections.B PadicSections.V LayerPlaceReduction LayerReductionUnique

def Red {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A] {l : ℕ}
    {S0 : Set (HPlace E F)} {Tb : Type} [Field Tb] (B : ValuationSubring (twT E F A l S0))
    (r : B →+* Tb) (W : ValuationSubring (twT E F A l S0)) (V : ValuationSubring Tb) : Prop :=
  ∀ (M : IntermediateField F A), FiniteDimensional F M → IsGalois F M →
    (∃ a : ℕ, Module.finrank F M = l ^ a) → twUnramOff E F A S0 M →
    ∀ hle : M ≤ twT E F A l S0, ra B r M hle W V

theorem lay {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hAc : IsAlgClosed A) (halgA : Algebra.IsAlgebraic F A)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb) (hrs : Function.Surjective r)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x)) (s : Finset A) (hs : ∀ x ∈ s, x ∈ twT E F A l S0) :
    ∃ M : IntermediateField F A, FiniteDimensional F M ∧ IsGalois F M ∧
      (∃ a : ℕ, Module.finrank F M = l ^ a) ∧ twUnramOff E F A S0 M ∧
      M ≤ twT E F A l S0 ∧ ∀ x ∈ s, x ∈ M := by
  have hbase : twBase E F A l := ⟨hE.1, R.Gr.fun_F, hAc, halgA, hl, TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0⟩
  obtain ⟨M, hfd, hgal, hdeg, hunr, hsM⟩ := towerLayersDirected_main E F A l hbase S0 s hs
  exact ⟨M, hfd, hgal, hdeg, hunr, towerLayersDirected_le ⟨hfd, hgal, hdeg, hunr⟩, hsM⟩

theorem cst {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hAc : IsAlgClosed A) (halgA : Algebra.IsAlgebraic F A)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb) (hrs : Function.Surjective r)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x)) (c : IsLocalRing.ResidueField O) :
    ∃ y : F, ∃ h : algebraMap F (twT E F A l S0) y ∈ B,
      r ⟨_, h⟩ = algebraMap Fb Tb (algebraMap (IsLocalRing.ResidueField O) Fb c) := by
  obtain ⟨e, rfl⟩ := IsLocalRing.residue_surjective c
  have he : algebraMap E F (e : E) ∈ R.Gr.A := (R.Gr.int_iff e).2 e.2
  have hB : algebraMap F (twT E F A l S0) (algebraMap E F (e : E)) ∈ B := by
    have : algebraMap E F (e : E) ∈ B.comap (algebraMap F (twT E F A l S0)) := by
      rw [hBc]; exact he
    exact this
  refine ⟨_, hB, ?_⟩
  rw [hrF, goodRed_red_eq_res _ _ he, R.Gr.res_const e e.2]

end TowerPlaceReductionExists₂
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerPlaceReductionExists₂
open PadicSections.B PadicSections.V LayerPlaceReduction LayerReductionUnique

theorem ex {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    [Algebra E A] [IsScalarTower E F A] {l : ℕ} {S0 : Set (HPlace E F)}
    {O : ValuationSubring E} {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {Tb : Type} [Field Tb] [Algebra Fb Tb] (halgT : Algebra.IsAlgebraic Fb Tb)
    (hAc : IsAlgClosed A) (halgA : Algebra.IsAlgebraic F A)
    (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime) (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0)
    (R : GoodReductionWithPlaces E O F Fb S0)
    (B : ValuationSubring (twT E F A l S0))
    (hBc : B.comap (algebraMap F (twT E F A l S0)) = R.Gr.A)
    (r : B →+* Tb) (hrs : Function.Surjective r)
    (hrk : ∀ b : B, r b = 0 ↔ B.valuation (b : twT E F A l S0) < 1)
    (hrF : ∀ (x : F) (h : algebraMap F (twT E F A l S0) x ∈ B),
      r ⟨_, h⟩ = algebraMap Fb Tb (R.Gr.red x))
    (W : ValuationSubring (twT E F A l S0)) (hW : W ≠ ⊤)
    (hc : ∀ c : E, algebraMap F _ (algebraMap E F c) ∈ W) :
    ∃ V, Good (κ := IsLocalRing.ResidueField O) (Fb := Fb) V ∧ Red B r W V := by
  let ι := {M : IntermediateField F A // FiniteDimensional F M ∧ IsGalois F M ∧
    (∃ a : ℕ, Module.finrank F M = l ^ a) ∧ twUnramOff E F A S0 M ∧ M ≤ twT E F A l S0}
  have hlay : ∀ s : Finset A, (∀ x ∈ s, x ∈ twT E F A l S0) → ∃ i : ι, ∀ x ∈ s, x ∈ i.1 := by
    intro s hs
    obtain ⟨M, hfd, hgal, hdeg, hunr, hle, hsM⟩ :=
      lay halgT hAc halgA hE hl hl0 R B hBc r hrs hrk hrF s hs
    exact ⟨⟨M, hfd, hgal, hdeg, hunr, hle⟩, hsM⟩
  have hfg : ∀ i : ι, ∃ t : Finset A, IntermediateField.adjoin F (t : Set A) = i.1 := by
    intro i
    have := i.2.1
    exact IntermediateField.fg_of_fg_toSubalgebra i.1
      (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 inferInstance))
  let mem : ι → Subring B := fun i =>
    (i.1.toSubalgebra.toSubring).comap
      (((twT E F A l S0).val : (twT E F A l S0) →+* A).comp B.subtype)
  have hmem : ∀ (i : ι) (f : B), f ∈ mem i ↔ ((f : twT E F A l S0) : A) ∈ i.1 :=
    fun _ _ => Iff.rfl
  let Gd : ValuationSubring Tb → Prop := Good (κ := IsLocalRing.ResidueField O) (Fb := Fb)
  let RA : ι → ValuationSubring Tb → Prop := fun i V => Gd V ∧ ra B r i.1 i.2.2.2.2.2 W V
  have hne : Nonempty ι := by
    obtain ⟨i, -⟩ := hlay ∅ (by simp)
    exact ⟨i⟩
  have hdir : ∀ i j : ι, ∃ m, mem i ≤ mem m ∧ mem j ≤ mem m ∧ (∀ V, RA m V → RA i V) ∧
      (∀ V, RA m V → RA j V) := by
    classical
    intro i j
    obtain ⟨t₁, ht₁⟩ := hfg i
    obtain ⟨t₂, ht₂⟩ := hfg j
    have hs : ∀ x ∈ t₁ ∪ t₂, x ∈ twT E F A l S0 := by
      intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact i.2.2.2.2.2 (ht₁ ▸ IntermediateField.subset_adjoin F _ h)
      · exact j.2.2.2.2.2 (ht₂ ▸ IntermediateField.subset_adjoin F _ h)
    obtain ⟨m, hm⟩ := hlay (t₁ ∪ t₂) hs
    have hi : i.1 ≤ m.1 := by
      rw [← ht₁, IntermediateField.adjoin_le_iff]
      intro x hx; exact hm x (Finset.mem_union_left _ hx)
    have hj : j.1 ≤ m.1 := by
      rw [← ht₂, IntermediateField.adjoin_le_iff]
      intro x hx; exact hm x (Finset.mem_union_right _ hx)
    have := i.2.1; have := i.2.2.1; have := j.2.1; have := j.2.2.1
    have := m.2.1; have := m.2.2.1
    refine ⟨m, fun f hf => hi hf, fun f hf => hj hf, fun V hV => ⟨hV.1, ?_⟩,
      fun V hV => ⟨hV.1, ?_⟩⟩
    · exact LayerReductionCompat.compat halgT hE hl hl0 R B hBc r hrk hrF i.1 i.2.2.2.1 i.2.2.2.2.1
        i.2.2.2.2.2 m.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 hi W hW hc V hV.1 hV.2
    · exact LayerReductionCompat.compat halgT hE hl hl0 R B hBc r hrk hrF j.1 j.2.2.2.1 j.2.2.2.2.1
        j.2.2.2.2.2 m.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 hj W hW hc V hV.1 hV.2
  have hcov : ∀ t : Tb, ∃ i, ∃ x ∈ mem i, r x = t := by
    intro t
    obtain ⟨f, rfl⟩ := hrs t
    obtain ⟨i, hi⟩ := hlay {((f : twT E F A l S0) : A)} (by
      intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact (f : twT E F A l S0).2)
    exact ⟨i, f, (hmem i f).2 (hi _ (Finset.mem_singleton_self _)), rfl⟩
  have hex : ∀ i, ∃ V, Gd V ∧ RA i V := by
    intro i
    have := i.2.1; have := i.2.2.1
    obtain ⟨V, hV1, hV2⟩ := ((layer halgT hE hl hl0 R B hBc r hrk hrF i.1 i.2.2.2.1
      i.2.2.2.2.1 i.2.2.2.2.2).1 W hW hc).1
    exact ⟨V, hV1, hV1, hV2⟩
  have hun : ∀ i V₁ V₂, Gd V₁ → Gd V₂ → RA i V₁ → RA i V₂ → ∀ x ∈ mem i,
      (r x ∈ V₁ ↔ r x ∈ V₂) := by
    intro i V₁ V₂ hg₁ hg₂ h₁ h₂ f hf
    have := i.2.1; have := i.2.2.1
    exact ((layer halgT hE hl hl0 R B hBc r hrk hrF i.1 i.2.2.2.1
      i.2.2.2.2.1 i.2.2.2.2.2).1 W hW hc).2.1 V₁ V₂ hg₁ hg₂ h₁.2 h₂.2 f hf
  obtain ⟨V, hV⟩ := exists_valuationSubring_of_directed_layers r mem RA Gd hdir hcov hex hun
  obtain ⟨i₀⟩ := hne
  have hVne : V ≠ ⊤ := by
    obtain ⟨Vi, -, ⟨-, f, hf, -, hn⟩, hiff⟩ := hV i₀
    intro h
    apply hn
    exact (hiff f hf).1 (by rw [h]; exact ValuationSubring.mem_top _)
  have hVk : ∀ c : IsLocalRing.ResidueField O,
      algebraMap Fb Tb (algebraMap (IsLocalRing.ResidueField O) Fb c) ∈ V := by
    intro c
    obtain ⟨Vi, hg, -, hiff⟩ := hV i₀
    obtain ⟨y, h0, e0⟩ := cst halgT hAc halgA hE hl hl0 R B hBc r hrs hrk hrF c
    rw [← e0]
    refine (hiff _ ?_).2 (by rw [e0]; exact hg.2 c)
    exact i₀.1.algebraMap_mem _
  refine ⟨V, ⟨hVne, hVk⟩, fun M hfd hgal hdeg hunr hle => ?_⟩
  obtain ⟨Vi, -, ⟨-, f, hf, hreg, hn⟩, hiff⟩ := hV ⟨M, hfd, hgal, hdeg, hunr, hle⟩
  exact ⟨f, hf, hreg, fun h => hn ((hiff f hf).1 h)⟩

end TowerPlaceReductionExists₂
end G
end PadicSections
