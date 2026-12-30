import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.Defs

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PolarDivisorExistence

open PadicSections.B PadicSections.G.PolarDivisorUniqueness

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exist (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {ι : Type} [Finite ι]
    (a : ι → F) (ha : a ≠ 0) : ∃ D : HDiv k F, PDt a D := by
  letI := Fintype.ofFinite ι
  let Dd : ι → HDiv k F := fun i => if h : a i ≠ 0 then Classical.choose (hdiv _ h) else 0
  have hDd : ∀ i, a i ≠ 0 → IsDivOf k F (a i) (Dd i) := fun i h => by
    simp only [Dd, dif_pos h]; exact Classical.choose_spec (hdiv _ h)
  let S : Finset ι := Finset.univ.filter (fun i => a i ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    exact ⟨i, by simpa [S] using hi⟩
  let g : HPlace k F → ℤ := fun V => S.sup' hS (fun i => -(Dd i V))
  have hg : ∀ V, g V ≠ 0 → V ∈ S.biUnion (fun i => (Dd i).support) := by
    intro V hV
    by_contra hn
    apply hV
    have h0 : ∀ i ∈ S, Dd i V = 0 := fun i hi => by
      by_contra h1
      exact hn (Finset.mem_biUnion.2 ⟨i, hi, Finsupp.mem_support_iff.2 h1⟩)
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i hi => by rw [h0 i hi]; simp
    · obtain ⟨i, hi⟩ := hS
      exact Finset.le_sup'_of_le _ hi (by rw [h0 i hi]; simp)
  refine ⟨Finsupp.onFinset _ g hg, fun V t ht => ?_⟩
  rw [Finsupp.onFinset_apply]
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : a j = 0
    · rw [hj, map_zero]; exact zero_le'
    · rw [hDd j hj V t ht, PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V ht]
      have : -(Dd j V) ≤ g V := Finset.le_sup' (fun i => -(Dd i V)) (by simp [S, hj])
      omega
  · obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_sup' hS (fun i => -(Dd i V))
    refine ⟨i, ?_⟩
    have hi' : a i ≠ 0 := by simpa [S] using hi
    rw [hDd i hi' V t ht]
    change _ = _ ^ (-(S.sup' hS (fun i => -(Dd i V))))
    rw [hgi, neg_neg]

theorem nonneg (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hprin : ∀ D ∈ Prin k F, HDiv.deg D = 0) {ι : Type} (a : ι → F) (ha : a ≠ 0)
    {D : HDiv k F} (hD : PDt a D) : 0 ≤ D.deg := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨Di, hDi⟩ := hdiv _ hi
  have h1 : 0 ≤ (D + Di).deg := deg_nonneg_of fun V => by
    obtain ⟨t, ht⟩ := hu V
    have := ge_div hD i hDi V t ht
    simp only [Finsupp.add_apply]; omega
  have h2 : Di.deg = 0 := hprin Di ⟨a i, hi, hDi⟩
  have h3 : (D + Di).deg = D.deg + Di.deg := (degHom k F).map_add D Di
  omega

theorem const (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D)
    (hprin : ∀ D ∈ Prin k F, HDiv.deg D = 0) (hd1 : ∀ V : HPlace k F, V.deg = 1)
    (hL : Module.finrank k (LSp (0 : HDiv k F)) = 1) {ι : Type} (a : ι → F)
    {D : HDiv k F} (hD : PDt a D) (h0 : D.deg = 0) :
    ∀ i j, a i / a j ∈ Set.range (algebraMap k F) := by
  intro i j
  by_cases hi : a i = 0
  · exact ⟨0, by rw [hi, zero_div, map_zero]⟩
  by_cases hj : a j = 0
  · exact ⟨0, by rw [hj, div_zero, map_zero]⟩
  have key : ∀ l, a l ≠ 0 → ∀ Dl : HDiv k F, IsDivOf k F (a l) Dl → D + Dl = 0 := by
    intro l hl Dl hDl
    have hp : ∀ V, 0 ≤ (D + Dl) V := fun V => by
      obtain ⟨t, ht⟩ := hu V
      have := ge_div hD l hDl V t ht
      simp only [Finsupp.add_apply]; omega
    have h2 : Dl.deg = 0 := hprin Dl ⟨a l, hl, hDl⟩
    have h3 : (D + Dl).deg = D.deg + Dl.deg := (degHom k F).map_add D Dl
    exact eq_zero_of hd1 hp (by omega)
  obtain ⟨Di, hDi⟩ := hdiv _ hi
  obtain ⟨Dj, hDj⟩ := hdiv _ hj
  have ei := key i hi Di hDi
  have ej := key j hj Dj hDj
  have hf : a i / a j ∈ LSp (0 : HDiv k F) := by
    apply Submodule.subset_span
    intro V t ht
    have h0t := Voc_unif_ne_zero V ht
    have e1 : Di V = Dj V := by
      have := congrArg (fun E : HDiv k F => E V) (ei.trans ej.symm)
      simp only [Finsupp.add_apply] at this; omega
    rw [map_div₀, hDi V t ht, hDj V t ht, e1, div_self (zpow_ne_zero _ h0t)]
    simp
  have h1 : (1 : F) ∈ LSp (0 : HDiv k F) := by
    apply Submodule.subset_span
    intro V t ht
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : LSp (0 : HDiv k F))
    (by simp)).1 hL ⟨_, hf⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.algebraMap_eq_smul_one]
