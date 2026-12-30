import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.LayerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.GeneralDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitQuotientMap.Existence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms

noncomputable section

namespace PadicSections
namespace G
namespace LayerRankPreliminaries

open B LabelledGroupData UltralimitFunctionField

theorem up_char {U : Ultrafilter ℕ} {k : ℕ → Type} [∀ i, Field (k i)] {p : ℕ} (hp : p.Prime)
    (hc : ∀ i, CharP (k i) p) : ringChar (UP U k) = p := by
  refine CharP.ringChar_of_prime_eq_zero hp ?_
  have : ((p : ∀ i, k i)) ∈ eventuallyZeroIdeal U k := by
    show ∀ᶠ i in (U : Filter ℕ), (p : ∀ i, k i) i = 0
    exact Filter.Eventually.of_forall fun i => by
      rw [Pi.natCast_apply]; exact CharP.cast_eq_zero (k i) p
  rw [← map_natCast (Ideal.Quotient.mk (eventuallyZeroIdeal U k)) p]
  exact Ideal.Quotient.eq_zero_iff_mem.2 this

theorem ae_const {U : Ultrafilter ℕ} (f : ℕ → ℕ) (B : ℕ) (h : ∀ᶠ i in (U : Filter ℕ), f i ≤ B) :
    ∃ c, ∀ᶠ i in (U : Filter ℕ), f i = c := by
  have h1 : (⋃ c ∈ (Set.Iic B), {i | f i = c}) ∈ U := by
    refine Filter.mem_of_superset h fun i hi => ?_
    exact Set.mem_biUnion (x := f i) (Set.mem_Iic.2 hi) rfl
  obtain ⟨c, -, hc⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iic B)).1 h1
  exact ⟨c, hc⟩

theorem isOpen_frattini_of_finite_quotient {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l m : ℕ)
    (hf : Finite (G ⧸ FrattiniFrame.frattiniSeries₂ G l m)) : IsOpen (FrattiniFrame.frattiniSeries₂ G l m : Set G) := by
  haveI := Subgroup.finiteIndex_of_finite_quotient (H := FrattiniFrame.frattiniSeries₂ G l m)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_frat G l m)

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem towHyp (hyp : FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    {s : ℕ} (P : Fin s → ∀ i, HPlace (k i) (L i)) (i : ℕ) :
    twTowHyp (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
  obtain ⟨hstd, -, -, hci, hl, hlk, hA, hS, -⟩ := hyp
  obtain ⟨-, hSg⟩ := (hS i).2.1
  have hfin : (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine ⟨(hstd i).1, hci i, (hstd i).2.1, (hA i).1, (hA i).2, hl, hlk i, hfin, fun g' hg' => ?_⟩
  have h1 := hSg g' hg'
  have h2 : (Set.range fun c => S c i).ncard ≤ (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).ncard :=
    Set.ncard_le_ncard Set.subset_union_left hfin
  have : ((Set.range fun c => S c i).ncard : ℤ) ≤ ((FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).ncard : ℤ) := by
    exact_mod_cast h2
  linarith

end LayerRankPreliminaries
end G
end PadicSections
