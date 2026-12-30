import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ProductEigenSection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.NonvanishingTuples

noncomputable section

open Classical

namespace PadicSections.G.BasePointFreeGenerators

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem span_eq (hF3 : F3) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l m : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m)
    (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f) (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (hpe : ¬ p ∣ e)
    (hle : ¬ l ∣ e) (he : 2 ≤ e) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (S : Set (T.M → Ω))
    (hS : S ⊆ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e)
    (hstab : ∀ b ∈ T.TorsionPreimageSubgroup (e ^ 2), T.IsFixedOverSubfield (k0 K k Ω) b → ∀ g ∈ Submodule.span L S,
      T.Tr (e ^ 2 * l ^ (2 * m)) b g ∈ Submodule.span L S)
    (hne : ∃ g ∈ S, g ≠ 0) :
    Submodule.span L S = Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e) := by
  have H := (hF3 p K k Ω hp hU h T hT l m W β f e L hl hlp hm hSy hMi hpe hle he hL).2.2
  rcases H (Submodule.span L S) (Submodule.span_le.2 (hS.trans Submodule.subset_span)) hstab with h0 | h0
  · obtain ⟨g, hg, hg0⟩ := hne
    exact absurd ((Submodule.eq_bot_iff _).1 h0 g (Submodule.subset_span hg)) hg0
  · exact h0

theorem rel_gen (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l ν W β f)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) {e : ℕ} (he : 1 ≤ e) (S : Set (T.M → Ω))
    (hspan : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L →
      Submodule.span L S = Submodule.span L (EigenSectionsOfSquareLevel T ν W β f L e))
    (X Y : T.M) (a : Ω) (hXY : ∀ g ∈ S, g Y = a * g X) (B : Fin (e ^ 2) → T.M) (hB0 : ∑ i, B i = 0) :
    ∏ i, f (Y + B i) = a * ∏ i, f (X + B i) := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  obtain ⟨L, hL, hkL, hF⟩ := PadicSections.G.GenericPointNeg.cl_over hp hU hT (k0 K k Ω) hk0 (Finset.univ.image B)
  have hB : ∀ i, T.IsFixedOverSubfield L (B i) := fun i => hF _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hG := PadicSections.G.EigenspaceMonotone.prod_translates_mem_eigenSections hS0a hS0b hS0c hp hU hT hSy hMi hν hk0 hL hkL he B hB hB0
  have hmem : (fun Z => ∏ i, f (Z + B i)) ∈ Submodule.span L S := by
    rw [hspan L hL hkL]; exact Submodule.subset_span hG
  have key : ∀ g ∈ Submodule.span L S, g Y = a * g X := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hXY x hx
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
    | smul c x _ hx =>
      simp only [Pi.smul_apply, hx, Algebra.smul_def]; ring
  exact key _ hmem

theorem exists_ne_zero_of_span_eq_eigenSections (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l ν : ℕ} {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω} (hSy : IsSymmetricEigenSection k T l ν W β f)
    (hMi : IsStableMaximalIsotropic T ν W) (hν : 2 ≤ ν) {e : ℕ} (he : 2 ≤ e) (S : Set (T.M → Ω))
    (hspan : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L →
      Submodule.span L S = Submodule.span L (EigenSectionsOfSquareLevel T ν W β f L e))
    (X : T.M) : ∃ g ∈ S, g X ≠ 0 := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  obtain ⟨hβ, -, hfS, hf0, -, -⟩ := id hSy
  have hAv := PadicSections.G.GenericPointNeg.section_avoids_zeros hS0b hp hU hT (k0 K k Ω) hk0 hν (PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hβ ν) hfS hf0
  have hr : e ^ 2 - 2 + 2 = e ^ 2 := by
    have : 4 ≤ e ^ 2 := by nlinarith
    omega
  obtain ⟨B₀, hs₀, hn₀⟩ := PadicSections.G.TupleNonvanishing.tuple_nz hAv X (e ^ 2 - 2)
  let B : Fin (e ^ 2) → T.M := fun i => B₀ (Fin.cast hr.symm i)
  have hB0 : ∑ i, B i = 0 := by
    rw [← hs₀]; exact (finCongr hr.symm).sum_comp B₀
  by_contra hall
  push Not at hall
  have := rel_gen hS0a hS0b hS0c hp hU hT hSy hMi hν (by omega) S hspan X X 0
    (fun g hg => by rw [hall g hg, zero_mul]) B hB0
  rw [zero_mul] at this
  obtain ⟨i, hi⟩ := Finset.prod_eq_zero_iff.1 this
  exact hn₀ _ hi.2

end PadicSections.G.BasePointFreeGenerators
