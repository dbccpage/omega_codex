import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.TranscendentalElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Places

noncomputable section
namespace PadicSections
namespace G
namespace UltralimitFunctionField
open PadicSections.B

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem deg_divAt_of_eventualGenus {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (h1 : PlaceDegreeOne) {r : ℕ}
    (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) (i : ℕ) :
    HDiv.deg (divAt P n i) = ∑ j, n j := by
  unfold divAt
  rw [RiemannRochSpaceMul.deg_sum_single]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 _ _ (hs.1 i).1 (hs.1 i).2 (P j i)]
  simp

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_divLim_of_eventualGenus {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (h1 : PlaceDegreeOne)
    (h2 : RiemannRochUpperBound)
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (h4 : A4 S pl) {r : ℕ} (P : Fin r → ∀ i, B.HPlace (k i) (L i)) (n : Fin r → ℤ) :
    FiniteDimensional (UP U k) (LSp (divLim pl P n)) ∧ ∃ d : ℕ,
      Module.finrank (UP U k) (LSp (divLim pl P n)) = d ∧
      (∀ᶠ i in (U : Filter ℕ), Module.finrank (k i) (LSp (divAt P n i)) = d) ∧
      (d : ℤ) ≤ max 0 (∑ j, n j + 1) := by
  have hb : ∀ i, (Module.finrank (k i) (LSp (divAt P n i)) : ℤ) ≤ max 0 (∑ j, n j + 1) := by
    intro i
    have := h2 _ _ (hs.1 i).1 (hs.1 i).2 (divAt P n i)
    rwa [deg_divAt_of_eventualGenus hs h1] at this
  have hev : ∀ᶠ i in (U : Filter ℕ), ∃ a ∈ (Finset.range ((max 0 (∑ j, n j + 1)).toNat + 1) : Set ℕ),
      Module.finrank (k i) (LSp (divAt P n i)) = a := by
    refine Filter.Eventually.of_forall fun i => ⟨_, ?_, rfl⟩
    have := hb i
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  obtain ⟨d, hd, hdi⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 hev
  have hdS := (h4 r P n).2 d hdi
  have hdb : (d : ℤ) ≤ max 0 (∑ j, n j + 1) := by
    simp only [Finset.coe_range, Set.mem_Iio] at hd
    omega
  refine ⟨?_, d, hdS, hdi, hdb⟩
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have hbot : LSp (divLim pl P n) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨f, hf, hfi⟩ := ((h4 r P n).1 x).1 hx
      have hz : ∀ᶠ i in (U : Filter ℕ), f i = 0 := by
        filter_upwards [hfi, hdi] with i hi hi'
        obtain ⟨m, hm⟩ := LimitPlacesAE.genus_at hs i
        have := (hm.1 (divAt P n i)).1
        have hb0 : LSp (divAt P n i) = ⊥ := Submodule.finrank_eq_zero.1 (hi'.trans h0)
        rw [hb0] at hi
        exact (Submodule.mem_bot _).1 hi
      have hmk : mk U f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hz
      rw [hmk] at hf
      exact Subtype.ext hf.symm
    rw [hbot]
    infer_instance
  · exact Module.finite_of_finrank_pos (hdS.symm ▸ hpos)

set_option synthInstance.maxHeartbeats 400000 in
theorem limitDivisorAE_exists_transcendental {g : ℤ} (hs : EventualGenusHypotheses (k := k) (L := L) U g) (h1 : PlaceDegreeOne)
    (h2 : RiemannRochUpperBound) [IsAlgClosed (UP U k)]
    {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S}
    (h4 : A4 S pl) (Pt : ∀ i, B.HPlace (k i) (L i)) (m : ℕ) (hm : g + 1 ≤ m) :
    ∃ t : S, t ∈ LSp (divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))) ∧
      Transcendental (UP U k) t := by
  obtain ⟨hfin, d, hd, hdi, -⟩ := finrank_divLim_of_eventualGenus hs h1 h2 h4 (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))
  have h2d : 2 ≤ d := by
    obtain ⟨i, hi, hgi⟩ := (hdi.and hs.2).exists
    have hg := (hgi.1 (divAt (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ)) i)).2
    rw [deg_divAt_of_eventualGenus hs h1, hi] at hg
    simp at hg
    omega
  by_contra hno
  push Not at hno
  have hle : LSp (divLim pl (fun _ : Fin 1 => Pt) (fun _ => (m : ℤ))) ≤
      Submodule.span (UP U k) {(1 : S)} := by
    intro x hx
    have hx' : ¬ Transcendental (UP U k) x := fun h => hno x hx h
    rw [Transcendental, not_not] at hx'
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_isAlgebraic x hx'
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have := Submodule.finrank_mono hle
  have h1' : Module.finrank (UP U k) (Submodule.span (UP U k) {(1 : S)}) ≤ 1 := by
    have := finrank_span_le_card (R := UP U k) ({(1 : S)} : Set S)
    simpa using this
  omega

end UltralimitFunctionField
end G
end PadicSections
