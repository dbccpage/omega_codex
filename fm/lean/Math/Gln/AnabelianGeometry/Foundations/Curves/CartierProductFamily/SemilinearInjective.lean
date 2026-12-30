import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.Part01

noncomputable section

open Classical

namespace PadicSections.G.SemilinearInjectiveSurjective

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
  (φ : V →+ V) (τ : Ω → Ω) (hφ : ∀ (c : Ω) (t : V), φ (c • t) = τ c • φ t)
  (hτ : Function.Surjective τ) (hτ0 : ∀ c, τ c = 0 ↔ c = 0)
  (W W' : Submodule Ω V) [FiniteDimensional Ω W] [FiniteDimensional Ω W']
  (hmap : ∀ t ∈ W, φ t ∈ W')
include hφ hτ hτ0 hmap

theorem semi_sum {ι : Type} (s : Finset ι) (c : ι → Ω) (x : ι → V) :
    φ (∑ i ∈ s, c i • x i) = ∑ i ∈ s, τ (c i) • φ (x i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hφ _ _

theorem linearIndependent_semilinear_finBasis (hinj : ∀ t ∈ W, φ t = 0 → t = 0) :
    LinearIndependent Ω (fun i : Fin (Module.finrank Ω W) =>
      (⟨φ ((Module.finBasis Ω W) i), hmap _ ((Module.finBasis Ω W) i).2⟩ : W')) := by
  set b := Module.finBasis Ω W
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose c hc using fun i => hτ (g i)
  have h1 : φ (∑ j, c j • ((b j : W) : V)) = 0 := by
    rw [semi_sum φ τ hφ hτ hτ0 W W' hmap]
    have := congrArg (fun z : W' => (z : V)) hg
    simpa [hc] using this
  have h2 := hinj _ (sum_mem fun j _ => Submodule.smul_mem _ _ (b j).2) h1
  have h3 : ∑ j, c j • b j = 0 := Subtype.ext (by simpa using h2)
  have h4 := (Fintype.linearIndependent_iff.mp b.linearIndependent) c h3 i
  rw [← hc i, h4]
  exact (hτ0 0).mpr rfl

theorem semi_le (hinj : ∀ t ∈ W, φ t = 0 → t = 0) :
    Module.finrank Ω W ≤ Module.finrank Ω W' := by
  have := (linearIndependent_semilinear_finBasis φ τ hφ hτ hτ0 W W' hmap hinj).fintype_card_le_finrank
  simpa using this

theorem semi_onto (hinj : ∀ t ∈ W, φ t = 0 → t = 0)
    (hd : Module.finrank Ω W = Module.finrank Ω W') : ∀ t ∈ W', ∃ t' ∈ W, φ t' = t := by
  set b := Module.finBasis Ω W
  have hli := linearIndependent_semilinear_finBasis φ τ hφ hτ hτ0 W W' hmap hinj
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simpa using hd)
  intro t ht
  have hmem : (⟨t, ht⟩ : W') ∈ Submodule.span Ω (Set.range (fun i : Fin (Module.finrank Ω W) =>
      (⟨φ ((Module.finBasis Ω W) i), hmap _ ((Module.finBasis Ω W) i).2⟩ : W'))) := by
    rw [hsp]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hmem
  choose c hc using fun i => hτ (g i)
  refine ⟨∑ j, c j • ((b j : W) : V), sum_mem fun j _ => Submodule.smul_mem _ _ (b j).2, ?_⟩
  rw [semi_sum φ τ hφ hτ hτ0 W W' hmap]
  have := congrArg (fun z : W' => (z : V)) hg
  simpa [hc] using this

theorem semi_inj (honto : ∀ t ∈ W', ∃ t' ∈ W, φ t' = t)
    (hd : Module.finrank Ω W = Module.finrank Ω W') : ∀ t ∈ W, φ t = 0 → t = 0 := by
  set b := Module.finBasis Ω W
  let v : Fin (Module.finrank Ω W) → W' := fun i => ⟨φ (b i), hmap _ (b i).2⟩
  have hsp : ⊤ ≤ Submodule.span Ω (Set.range v) := by
    rintro ⟨t, ht⟩ -
    obtain ⟨t', ht', rfl⟩ := honto t ht
    have e := b.sum_repr ⟨t', ht'⟩
    have e' : t' = ∑ j, (b.repr ⟨t', ht'⟩ j) • ((b j : W) : V) := by
      have := congrArg (fun z : W => (z : V)) e
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have : (⟨φ t', hmap _ ht'⟩ : W') = ∑ j, τ (b.repr ⟨t', ht'⟩ j) • v j := by
      apply Subtype.ext
      simp only [v, Submodule.coe_sum, Submodule.coe_smul]
      conv_lhs => rw [e']
      exact semi_sum φ τ hφ hτ hτ0 W W' hmap _ _ _
    rw [this]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hsp (by simpa using hd)
  intro t ht h0
  have e := b.sum_repr ⟨t, ht⟩
  have e' : t = ∑ j, (b.repr ⟨t, ht⟩ j) • ((b j : W) : V) := by
    have := congrArg (fun z : W => (z : V)) e
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have h1 : ∑ j, τ (b.repr ⟨t, ht⟩ j) • v j = 0 := by
    apply Subtype.ext
    simp only [v, Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
    rw [← semi_sum φ τ hφ hτ hτ0 W W' hmap, ← e', h0]
  have h2 := Fintype.linearIndependent_iff.mp hli _ h1
  rw [e']
  exact Finset.sum_eq_zero fun j _ => by rw [(hτ0 _).mp (h2 j), zero_smul]

end PadicSections.G.SemilinearInjectiveSurjective
