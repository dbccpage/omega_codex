import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerDegree.DegreeComparison
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.Main

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem limitLayer_degree_of_uniform_bounds (hK2 : UniformLayerBounds) :
    LimitLayerDegreeOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As := by
  intro hyp J hJ s P hP j hL
  obtain ⟨hStd, -, -, hCI, hl, hl0, hA, -, hR, -, -, -, -, -⟩ := hyp
  have hfin : ∀ i, (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).Finite := fun i =>
    (Set.finite_range _).union (Set.finite_range _)
  have hcard : ∀ i, (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)).ncard ≤ n + s := fun i =>
    (Set.ncard_union_le _ _).trans (add_le_add (ncard_range_fin_le _) (ncard_range_fin_le _))
  choose Nt hNt using fun t => hK2 g l (n + s) t hl
  have hK := fun t i => hNt t (k i) (L i) (A i) (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
      (hStd i).1 (hStd i).2.1 (hStd i).2.2 (hCI i) (hA i).1 (hA i).2 (hl0 i) (hfin i) (hcard i)
  let B := ∑ t ∈ Finset.range (j + 1), Nt t
  have hB : ∀ i, ∀ u, u ≤ j →
      FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l u (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ∧
      Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l u (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) ≤ B :=
    fun i u hu => ⟨(hK u i).1, (hK u i).2.1.trans
      (Finset.single_le_sum (f := Nt) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))⟩
  let fr : ℕ → Fin (B + 1) := fun i =>
    ⟨Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))),
      Nat.lt_succ_of_le (hB i j le_rfl).2⟩
  obtain ⟨c, hc⟩ := exists_eventually_eq_const_of_finite (U := U) fr
  choose ys hys using fun t i => (hK t i).2.2.2
  have hgen := fun i t (_ : t < j) => (hys t i).2
  have hdeg := fun i t (_ : t < j) u => ((hys t i).1 u).2.2
  let Mf : ∀ i, IntermediateField (L i) (A i) := fun i =>
    LayerInClosure (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) j
  let dgf : ∀ i, A i → ℕ := fun i =>
    LayerDegreeOnClosure (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) j
  let ysg : ∀ i, Fin (∑ t : Fin j, Nt t) → Mf i := fun i a =>
    LayerGeneratorInClosure (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) j (fun t => ys t i)
      (hgen i) (finSigmaFinEquiv.symm a)
  let Tst := twT (UP U k) Sf As l (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))
  let Mst := FrattiniLayerField (UP U k) Sf As l j (FrattiniFrame.labelledPlaces (fun c => pl (S c)) (fun a => pl (P a)))
  let ρ : Mst →+* UP U A := J.comp (Tst.val.toRingHom.comp Mst.val.toRingHom)
  let ι0 : Sf →+* UP U A := J.comp (algebraMap Sf As)
  have hle : ι0.fieldRange ≤ ρ.fieldRange := by
    rintro x ⟨z, rfl⟩; exact ⟨algebraMap Sf Mst z, rfl⟩
  have hR0 : (ρ.fieldRange : Set (UP U A)) = BoundedDegreeGerms (U := U) Mf dgf := by
    have h1 : (ρ.fieldRange : Set (UP U A)) = LimitLayerImage (l := l) S Sf pl As J P j := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨((y : Tst) : As), ⟨(y : Tst).2, y.2⟩, rfl⟩
      · rintro ⟨a, ⟨h, hm⟩, rfl⟩
        exact ⟨⟨⟨a, h⟩, hm⟩, rfl⟩
    rw [h1, hL]
    ext x
    constructor
    · rintro ⟨yi, h1, ⟨N, h2⟩, rfl⟩
      refine ⟨fun i => (yi i : A i), ?_, ⟨N, ?_⟩, rfl⟩
      · filter_upwards [h1] with i hi
        exact ⟨yi i, hi, rfl⟩
      · filter_upwards [h2] with i hi
        show LayerDegreeOnClosure _ _ _ l _ j ((yi i : _) : A i) ≤ N
        rw [layerDegreeOnClosure_coe]; exact hi
    · rintro ⟨w, h1, ⟨N, h2⟩, rfl⟩
      classical
      let yi : ∀ i, twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := fun i =>
        if h : w i ∈ twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
        then ⟨w i, h⟩ else 0
      have hyi : ∀ i, w i ∈ Mf i → ∃ h, yi i = ⟨w i, h⟩ ∧ yi i ∈
          FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) := by
        intro i hi
        obtain ⟨z, hz, hzw⟩ : ∃ z ∈ FrattiniLayerField (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)),
            (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))).val z = w i := hi
        have hT : w i ∈ twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) :=
          hzw ▸ z.2
        have e : yi i = ⟨w i, hT⟩ := by simp only [yi, dif_pos hT]
        refine ⟨hT, e, ?_⟩
        rw [e]
        have : z = ⟨w i, hT⟩ := Subtype.ext hzw
        exact this ▸ hz
      refine ⟨yi, ?_, ⟨N, ?_⟩, ?_⟩
      · filter_upwards [h1] with i hi
        exact (hyi i hi).2.2
      · filter_upwards [h1, h2] with i hi hN
        obtain ⟨hT, e, _⟩ := hyi i hi
        rw [e]
        have := hN
        change LayerDegreeOnClosure _ _ _ l _ j (w i) ≤ N at this
        rwa [show w i = (((⟨w i, hT⟩ : twT (k i) (L i) (A i) l _) : A i)) from rfl, layerDegreeOnClosure_coe] at this
      · rw [ultraproduct_mk_eq_mk_iff]
        filter_upwards [h1] with i hi
        obtain ⟨hT, e, _⟩ := hyi i hi
        rw [e]
  have hH : GaloisGermHypotheses (U := U) Mf dgf c.val (∑ t : Fin j, Nt t) ysg ρ.fieldRange ι0.fieldRange := by
    refine ⟨?_, ?_, ?_, ?_, hR0, ?_, ?_⟩
    · filter_upwards [hc] with i hi
      have h3 := layerInClosure_finite_isGalois_finrank_eq (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) j (hB i j le_rfl).1
      exact ⟨h3.1, h3.2.1, h3.2.2.trans (congrArg Fin.val hi)⟩
    · exact Filter.Eventually.of_forall fun i σ y => layerDegreeOnClosure_algEquiv_apply _ _ _ l _ j σ y
    · exact ⟨B ^ j * ∑ t ∈ Finset.range j, Nt t, Filter.Eventually.of_forall fun i a =>
        layerDegreeOnClosure_generator_le _ _ _ l _ j B (fun t => ys t i) (hgen i) (hdeg i) (hB i) _⟩
    · refine Filter.Eventually.of_forall fun i σ hσ => ?_
      refine eq_one_of_fixes_layerGeneratorInClosure _ _ _ l _ j (fun t => ys t i) (hgen i) σ (fun a => ?_)
      have := hσ (finSigmaFinEquiv a)
      simp only [ysg, Equiv.symm_apply_apply] at this
      exact this
    · rintro x ⟨z, rfl⟩
      obtain ⟨f, hf, -⟩ : iota z ∈ BoundedDegreeClasses (k := k) U := hR ▸ ⟨z, rfl⟩
      refine ⟨fun i => algebraMap (L i) (A i) (f i),
        Filter.Eventually.of_forall fun i => IntermediateField.algebraMap_mem _ _, ?_⟩
      show J (algebraMap Sf As z) = _
      rw [hJ, ← hf]; rfl
    · intro w hw hm
      classical
      rw [← SetLike.mem_coe, hR0] at hm
      obtain ⟨w', hw'M, ⟨C', hC'⟩, heq⟩ := hm
      rw [ultraproduct_mk_eq_mk_iff] at heq
      let f : ∀ i, L i := fun i =>
        if h : w i ∈ (⊥ : IntermediateField (L i) (A i)) then (IntermediateField.mem_bot.mp h).choose else 0
      have hf : ∀ᶠ i in (U : Filter ℕ), algebraMap (L i) (A i) (f i) = w i := by
        filter_upwards [hw] with i hi
        simp only [f, dif_pos hi]
        exact (IntermediateField.mem_bot.mp hi).choose_spec
      have hLs : mk U f ∈ BoundedDegreeClasses (k := k) U := by
        refine ⟨f, rfl, C', ?_⟩
        filter_upwards [hf, heq, hC'] with i h1 h2 h3
        have h4 : dgf i (w' i) = layerDegree₂ (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
            (algebraMap (L i) (twT (k i) (L i) (A i) l _) (f i)) := by
          rw [← h2, ← h1]
          exact layerDegreeOnClosure_coe (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i)) j
            (algebraMap (L i) (twT (k i) (L i) (A i) l (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))) (f i))
        have h5 := h3
        rw [h4] at h5
        exact (fdeg_le_mdeg_algebraMap (k i) (L i) (A i) l j (FrattiniFrame.labelledPlaces (fun c => S c i) (fun a => P a i))
          (hB i j le_rfl).1 (f i)).trans h5
      rw [← hR] at hLs
      obtain ⟨z, hz⟩ := hLs
      refine ⟨z, ?_⟩
      show J (algebraMap Sf As z) = _
      rw [hJ, hz, algebraMap_ultraproduct_mk, ultraproduct_mk_eq_mk_iff]
      exact hf
  have hdeg0 := germExtensionDegree_holds (U := U) (Nb := L) (Om := A) Mf dgf c.val _ ysg ρ.fieldRange
    ι0.fieldRange hle hH
  refine ⟨c.val, ?_, ?_⟩
  · filter_upwards [hc] with i hi
    exact ⟨(hB i j le_rfl).1, congrArg Fin.val hi⟩
  · letI : Algebra ι0.fieldRange ρ.fieldRange := (Subfield.inclusion hle).toAlgebra
    rw [← hdeg0]
    exact Algebra.finrank_eq_of_equiv_equiv ι0.rangeRestrictFieldEquiv ρ.rangeRestrictFieldEquiv
      (RingHom.ext fun z => Subtype.ext rfl)

theorem limitLayer_degree_holds : LimitLayerDegreeOfGermsGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As :=
  limitLayer_degree_of_uniform_bounds S nu ze Sf iota pl As uniformLayerBounds_holds

end UltralimitFunctionField
end G
end PadicSections
