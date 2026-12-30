import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.IntersectionSign
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.ShortRegionScaling
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrientationInvariance
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Leibniz
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
open ArtinGaloisProofs.CapProductCycle
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def co : X.H ≃ₗ[ℝ] Vec (Fintype.card X.ι) := ArtinGaloisProofs.OrientationInvariance.coordE X (Fintype.equivFin X.ι).symm

def sgn (r : ℕ) {d : ℕ} (l : Fin (d + 1)) : ℝ := if l.val < r then 1 else -1

lemma sgn_or (r : ℕ) {d : ℕ} (l : Fin (d + 1)) : sgn r l = 1 ∨ sgn r l = -1 := by
  unfold sgn; split_ifs <;> simp

def SignedConeIntersection (r : ℕ) (u : ℕ → X.H) : ℝ := signedIntersection (sgn r) fun l : Fin (Fintype.card X.ι + 1) => co X (u l)

def cat (r : ℕ) {b : ℕ} (y : ℕ → X.H) (x : Fin b → X.H) : ℕ → X.H :=
  fun i => if i < r then y i else if h : i - r < b then x ⟨i - r, h⟩ else 0

lemma cat_lo {r b i : ℕ} (y : ℕ → X.H) (x : Fin b → X.H) (h : i < r) : cat X r y x i = y i := if_pos h

lemma cat_hi {r b i : ℕ} (y : ℕ → X.H) (x : Fin b → X.H) (h : r ≤ i) (h' : i - r < b) :
    cat X r y x i = x ⟨i - r, h'⟩ := by rw [cat, if_neg (not_lt.2 h), dif_pos h']

def AveragedIntersectionCount (r : ℕ) {b : ℕ} (y : ℕ → X.H) (ν : Fin b → Measure X.H) : ℝ :=
  ∫ x, SignedConeIntersection X r (cat X r y x) ∂Measure.pi ν

structure Good (ν : Measure X.H) : Prop where
  prob : IsProbabilityMeasure ν
  ac : ν ≪ (volume : Measure X.H)
  cpt : ∃ C, IsCompact C ∧ C ⊆ X.cone ∧ ∀ᵐ x ∂ν, x ∈ C

lemma meas_Is (r : ℕ) {b : ℕ} (y : ℕ → X.H) : Measurable fun x : Fin b → X.H => SignedConeIntersection X r (cat X r y x) := by
  refine (measurable_signedIntersection _).comp (CompatibilityTheory.measurable_pi_lambda _ fun l => ?_)
  refine (LinearMap.continuous_of_finiteDimensional (co X).toLinearMap).measurable.comp ?_
  unfold cat
  split_ifs
  exacts [measurable_const, measurable_pi_apply _, measurable_const]

lemma int_Is (r : ℕ) {b : ℕ} (y : ℕ → X.H) (ν : Fin b → Measure X.H) (h : ∀ i, Good X (ν i)) :
    Integrable (fun x => SignedConeIntersection X r (cat X r y x)) (Measure.pi ν) := by
  have := fun i => (h i).prob
  exact Integrable.of_bound (meas_Is X r y).aestronglyMeasurable 1 (ae_of_all _ fun x => abs_signedIntersection_le _ _)

lemma Is_congr (r : ℕ) {u v : ℕ → X.H} (h : ∀ l < Fintype.card X.ι + 1, u l = v l) : SignedConeIntersection X r u = SignedConeIntersection X r v := by
  simp only [SignedConeIntersection, h _ (Fin.isLt _)]

lemma Is_sk (r : ℕ) (u : ℕ → X.H) (l : Fin (Fintype.card X.ι + 2)) :
    signedIntersection (sgn r ∘ l.succAbove) ((fun i : Fin (Fintype.card X.ι + 2) => co X (u i)) ∘ l.succAbove) =
      SignedConeIntersection X (if l.val < r then r - 1 else r) fun i => u (sk l i) := by
  unfold SignedConeIntersection
  congr 1
  · funext j
    simp only [Function.comp_apply, sgn, sk_val, sk]
    refine if_congr ?_ rfl rfl
    split_ifs <;> omega
  · funext j; simp only [Function.comp_apply, sk_val]

def phi : X.H → ℝ := fun x => ∑ σ, (hm (x σ)).trace.re

lemma phi_pos {x : X.H} (hx : x ∈ X.cone) : 0 < phi X x := by
  haveI : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  refine Finset.sum_pos (fun σ _ => (Complex.pos_iff.1 (hx σ).trace_pos).1) ?_
  obtain ⟨i⟩ : Nonempty X.ι := Fintype.card_pos_iff.1 (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X)
  exact ⟨i.1, Finset.mem_univ _⟩

lemma pointed {α : Type} [Fintype α] (t : α → ℝ) (ht : ∀ a, 0 ≤ t a) (y : α → X.H)
    (hy : ∀ a, t a ≠ 0 → y a ∈ X.cone) (h : ∑ a, t a • y a = 0) : t = 0 := by
  let L : X.H →ₗ[ℝ] ℝ :=
    { toFun := phi X
      map_add' := fun a b => by simp [phi, ArtinGaloisProofs.z6quo.hermitianMatrix_add₆, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [phi, ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅, Finset.mul_sum] }
  have h1 := congrArg L h
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h1
  have h2 : ∀ a ∈ Finset.univ, 0 ≤ t a * L (y a) := fun a _ => by
    by_cases e : t a = 0
    · simp [e]
    · exact mul_nonneg (ht a) (phi_pos X (hy a e)).le
  funext a
  by_contra e
  exact e ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 a (Finset.mem_univ _))).resolve_right
    (phi_pos X (hy a e)).ne')

lemma closed_span {m : ℕ} {Ω : Type} [TopologicalSpace Ω] (f : Ω → X.H) (w : Fin m → Ω → X.H) (hf : Continuous f)
    (hw : ∀ k, Continuous (w k)) (R : ℕ) :
    IsClosed {p : Ω | ∃ t ∈ Set.Icc (fun _ : Fin m => -(R : ℝ)) (fun _ => (R : ℝ)), f p = ∑ k, t k • w k p} := by
  haveI : CompactSpace (Set.Icc (fun _ : Fin m => -(R : ℝ)) (fun _ => (R : ℝ))) :=
    isCompact_iff_compactSpace.1 isCompact_Icc
  set T := Set.Icc (fun _ : Fin m => -(R : ℝ)) (fun _ => (R : ℝ))
  have hS : IsClosed {q : Ω × T | f q.1 = ∑ k, q.2.1 k • w k q.1} :=
    isClosed_eq (hf.comp continuous_fst) (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)).smul ((hw k).comp continuous_fst))
  have := isClosedMap_fst_of_compactSpace _ hS
  convert this using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
  exact ⟨fun ⟨t, ht, e⟩ => ⟨p, ⟨t, ht⟩, e, rfl⟩, fun ⟨p', t, e, hp⟩ => ⟨t.1, t.2, hp ▸ e⟩⟩

lemma ae_span {b : ℕ} (ν : Fin (b + 1) → Measure X.H) (h : ∀ i, Good X (ν i)) (i : Fin (b + 1)) {m : ℕ}
    (hm : m < Fintype.card X.ι) (w : Fin m → (Fin b → X.H) → X.H) (hw : ∀ k, Continuous (w k)) :
    ∀ᵐ x ∂Measure.pi ν, ∀ t : Fin m → ℝ, x i ≠ ∑ k, t k • w k (fun j => x (i.succAbove j)) := by
  have := fun i => (h i).prob
  haveI i1 : SecondCountableTopology X.H := inferInstance
  haveI i2 : OpensMeasurableSpace X.H := inferInstance
  haveI i3 : OpensMeasurableSpace (Fin b → X.H) := inferInstance
  haveI i4 : OpensMeasurableSpace (X.H × (Fin b → X.H)) := inferInstance
  set B : Set (X.H × (Fin b → X.H)) := ⋃ R : ℕ,
    {p | ∃ t ∈ Set.Icc (fun _ : Fin m => -(R : ℝ)) (fun _ => (R : ℝ)), p.1 = ∑ k, t k • w k p.2}
  have hB : MeasurableSet B := MeasurableSet.iUnion fun R =>
    (closed_span X Prod.fst (fun k p => w k p.2) continuous_fst (fun k => (hw k).comp continuous_snd) R).measurableSet
  have h0 : ((ν i).prod (Measure.pi fun j => ν (i.succAbove j))) B = 0 := by
    rw [Measure.prod_apply_symm hB]
    refine (lintegral_congr fun r => ?_).trans lintegral_zero
    refine measure_mono_null (t := (Submodule.span ℝ (Set.range fun k => w k r) : Set X.H)) ?_ ?_
    · rintro x hx
      obtain ⟨R, t, -, e⟩ := Set.mem_iUnion.1 hx
      exact (show x = ∑ k, t k • w k r from e) ▸
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · refine (h i).ac (Measure.addHaar_submodule _ _ fun htop => ?_)
      have h1 := finrank_range_le_card (R := ℝ) fun k => w k r
      rw [Set.finrank, htop, finrank_top, LinearEquiv.finrank_eq (co X), Module.finrank_fin_fun, Fintype.card_fin] at h1
      omega
  have he := (measurePreserving_piFinSuccAbove ν i).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [he] with x hx t e
  obtain ⟨R, hR⟩ := exists_nat_ge ‖t‖
  refine hx (Set.mem_iUnion.2 ⟨R, t, ⟨fun k => ?_, fun k => ?_⟩, e⟩)
  · have := (norm_le_pi_norm t k).trans hR; rw [Real.norm_eq_abs, abs_le] at this; exact this.1
  · have := (norm_le_pi_norm t k).trans hR; rw [Real.norm_eq_abs, abs_le] at this; exact this.2

lemma ae_gen (r b : ℕ) (hrb : r + b = Fintype.card X.ι + 2) (y : ℕ → X.H) (hy : ∀ i < r, y i ∈ X.cone)
    (ν : Fin b → Measure X.H) (h : ∀ i, Good X (ν i)) :
    ∀ᵐ x ∂Measure.pi ν, Gen (sgn r) fun l : Fin (Fintype.card X.ι + 2) => co X (cat X r y x l) := by
  have := fun i => (h i).prob
  have key : ∀ᵐ x ∂Measure.pi ν, ∀ (i : Fin b) (p a : Fin (Fintype.card X.ι + 2)), p ≠ a → p.val ≠ r + i → a.val ≠ r + i →
      ∀ v : Fin (Fintype.card X.ι + 2) → ℝ, v p = 0 → v a = 0 → ∑ l, v l • cat X r y x l = 0 →
        ∀ q : Fin (Fintype.card X.ι + 2), q.val = r + i → v q = 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro p
    rw [ae_all_iff]; intro a
    by_cases hc : p ≠ a ∧ p.val ≠ r + i ∧ a.val ≠ r + i
    swap
    · exact ae_of_all _ fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
    obtain ⟨h1, h2, h3⟩ := hc
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := i.isLt; omega⟩
    let q : Fin (Fintype.card X.ι + 2) := ⟨r + i, by have := i.isLt; omega⟩
    set S := ({p, a, q} : Finset (Fin (Fintype.card X.ι + 2)))ᶜ
    have hS : S.card < Fintype.card X.ι := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem, Finset.card_pair, Fintype.card_fin]
      · omega
      · exact fun e => h3 (congrArg Fin.val e)
      · simp [h1, Fin.ext_iff, q, h2]
    let e := S.equivFin
    let w : Fin S.card → (Fin b' → X.H) → X.H := fun k z => cat X r y (i.insertNth 0 z) (e.symm k).1
    have hins : Continuous fun z : Fin b' → X.H => (i.insertNth (0 : X.H) z : Fin (b' + 1) → X.H) :=
      continuous_const.finInsertNth i continuous_id
    have hw : ∀ k, Continuous (w k) := fun k => by
      simp only [w, cat]
      split_ifs
      exacts [continuous_const, (continuous_apply _).comp hins,
        continuous_const]
    filter_upwards [ae_span X ν h i hS w hw] with x hx _ _ _ v hp ha hsum q' hq'
    obtain rfl : q' = q := Fin.ext hq'
    by_contra hv
    refine hx (fun k => -(v (e.symm k).1 / v q)) ?_
    have hw' : ∀ k, w k (fun j => x (i.succAbove j)) = cat X r y x (e.symm k).1 := fun k => by
      have hk := (e.symm k).2
      simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, q] at hk
      simp only [w, cat]
      split_ifs with u1 u2
      · rfl
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (show (⟨_, u2⟩ : Fin (b' + 1)) ≠ i from fun e => by
          have := congrArg Fin.val e; simp only at this; omega)
        rw [← hj, Fin.insertNth_apply_succAbove]
      · rfl
    simp only [hw', neg_smul, Finset.sum_neg_distrib, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
    rw [e.symm.sum_comp (fun k : S => v k.1 • cat X r y x k.1), Finset.sum_coe_sort S fun k => v k • cat X r y x k]
    have hs : ∑ k ∈ S, v k • cat X r y x k + v q • cat X r y x q = 0 := by
      rw [← Finset.sum_compl_add_sum {p, a, q} (fun k => v k • cat X r y x k)] at hsum
      rw [Finset.sum_insert, Finset.sum_pair, hp, ha, zero_smul, zero_smul, zero_add, zero_add] at hsum
      · exact hsum
      · exact fun e => h3 (congrArg Fin.val e)
      · simp [h1, Fin.ext_iff, q, h2]
    have hxi : cat X r y x q = x i := by
      rw [cat_hi X y x (Nat.le_add_right r i) (by have := i.isLt; show r + i.val - r < _; omega)]
      simp [q]
    rw [hxi] at hs
    rw [eq_neg_of_add_eq_zero_left hs, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hv, one_smul]
  filter_upwards [key] with x hx v p a hpa hp ha hsum hs
  have hsum' : ∑ l, v l • cat X r y x l = 0 := (co X).injective (by simpa [map_sum] using hsum)
  have hhi : ∀ q : Fin (Fintype.card X.ι + 2), r ≤ q.val → v q = 0 := by
    intro q hq
    by_cases e1 : q = p
    · rw [e1, hp]
    by_cases e2 : q = a
    · rw [e2, ha]
    have e : q.val = r + (⟨q.val - r, by omega⟩ : Fin b).val := by simp; omega
    refine hx ⟨q.val - r, by omega⟩ p a hpa ?_ ?_ v hp ha hsum' q e
    · exact fun h => e1 (Fin.ext (e.trans h.symm))
    · exact fun h => e2 (Fin.ext (e.trans h.symm))
  refine pointed X v (fun q => ?_) _ (fun q hq => ?_) hsum'
  · by_cases hq : q.val < r
    · simpa [sgn, hq] using hs q
    · rw [hhi q (not_lt.1 hq)]
  · have : q.val < r := not_le.1 fun e => hq (hhi q e)
    rw [cat_lo X y x this]; exact hy _ this

lemma integral_pi_succAbove_marginal {b : ℕ} (ν : Fin (b + 1) → Measure X.H) (h : ∀ i, Good X (ν i)) (j : Fin (b + 1))
    (f : (Fin b → X.H) → ℝ) (hf : Measurable f) :
    ∫ x, f (fun k => x (j.succAbove k)) ∂Measure.pi ν = ∫ x, f x ∂Measure.pi fun k => ν (j.succAbove k) := by
  have := fun i => (h i).prob
  have h1 := (measurePreserving_snd (μ := ν j) (ν := Measure.pi fun k => ν (j.succAbove k))).comp
    (measurePreserving_piFinSuccAbove ν j)
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem Jc_boundary_eq_zero (r b : ℕ) (hrb : r + (b + 1) = Fintype.card X.ι + 2) (y : ℕ → X.H) (hy : ∀ i < r, y i ∈ X.cone)
    (ν : Fin (b + 1) → Measure X.H) (h : ∀ i, Good X (ν i)) :
    ∑ l ∈ Finset.range r, (-1 : ℝ) ^ l * AveragedIntersectionCount X (r - 1) (fun i => y (sk l i)) ν -
      ∑ j : Fin (b + 1), (-1 : ℝ) ^ (r + j.val) * AveragedIntersectionCount X r y (fun k => ν (j.succAbove k)) = 0 := by
  have := fun i => (h i).prob
  have key : ∀ᵐ x ∂Measure.pi ν,
      ∑ l ∈ Finset.range r, (-1 : ℝ) ^ l * SignedConeIntersection X (r - 1) (cat X (r - 1) (fun i => y (sk l i)) x) -
      ∑ j : Fin (b + 1), (-1 : ℝ) ^ (r + j.val) * SignedConeIntersection X r (cat X r y fun k => x (j.succAbove k)) = 0 := by
    filter_upwards [ae_gen X r (b + 1) hrb y hy ν h] with x hx
    have h0 := signedIntersection_bdry _ (sgn_or r) _ hx
    simp only [Is_sk, sgn] at h0
    rw [Fin.sum_univ_eq_sum_range (fun l => (-1 : ℝ) ^ l * (if l < r then (1 : ℝ) else -1) *
      SignedConeIntersection X (if l < r then r - 1 else r) (fun i => cat X r y x (sk l i))), ← hrb, Finset.sum_range_add] at h0
    rw [← h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [if_pos hl, if_pos hl, mul_one]
      congr 1
      refine Is_congr X _ fun i hi => ?_
      by_cases h1 : i < r - 1
      · rw [cat_lo X _ _ h1, cat_lo X _ _ (by simp only [sk]; split_ifs <;> omega)]
      · have e : sk l i = i + 1 := by simp only [sk]; split_ifs <;> omega
        rw [cat_hi X _ _ (by omega) (by omega), cat_hi X _ _ (by omega) (by omega)]
        congr 1; ext; simp only; omega
    · rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_neg (by omega), if_neg (by omega), mul_neg, mul_one, neg_mul]
      congr 2
      refine Is_congr X _ fun i hi => ?_
      by_cases h1 : i < r
      · rw [cat_lo X _ _ h1, cat_lo X _ _ (by simp only [sk]; split_ifs <;> omega)]
        simp only [sk]; rw [if_pos (by omega)]
      · rw [cat_hi X _ _ (by omega) (by omega), cat_hi X _ _ (by simp only [sk]; split_ifs <;> omega)
          (by simp only [sk]; split_ifs <;> omega)]
        congr 1; ext; simp only [sk_val, sk]; split_ifs <;> omega
  have hI1 : ∀ l, Integrable (fun x => SignedConeIntersection X (r - 1) (cat X (r - 1) (fun i => y (sk l i)) x)) (Measure.pi ν) :=
    fun l => int_Is X _ _ ν h
  have hI2 : ∀ j : Fin (b + 1), Integrable (fun x => SignedConeIntersection X r (cat X r y fun k => x (j.succAbove k))) (Measure.pi ν) :=
    fun j => Integrable.of_bound ((meas_Is X r y).comp (f := fun (x : Fin (b + 1) → X.H) k => x (j.succAbove k))
      (CompatibilityTheory.measurable_pi_lambda _ fun k => measurable_pi_apply _)).aestronglyMeasurable
      1 (ae_of_all _ fun x => abs_signedIntersection_le _ _)
  have := integral_congr_ae key
  rw [integral_zero, integral_sub (integrable_finsetSum _ fun l _ => (hI1 l).const_mul _)
    (integrable_finsetSum _ fun j _ => (hI2 j).const_mul _), integral_finsetSum _ fun l _ => (hI1 l).const_mul _,
    integral_finsetSum _ fun j _ => (hI2 j).const_mul _] at this
  simp only [integral_const_mul, integral_pi_succAbove_marginal X ν h _ _ (meas_Is X r y)] at this
  exact this

theorem exists_sum_smul_eq_of_Jc_ne_zero (r b : ℕ) (hrb : r + b = Fintype.card X.ι + 1) (y : ℕ → X.H) (ν : Fin b → Measure X.H)
    (h : ∀ i, Good X (ν i)) (C : Set X.H) (hC : ∀ i, ∀ᵐ x ∂ν i, x ∈ C) (hne : AveragedIntersectionCount X r y ν ≠ 0) :
    ∃ (t : ℕ → ℝ) (s : Fin b → ℝ) (x : Fin b → X.H), (∀ l < r, 0 < t l) ∧ (∀ j, 0 < s j) ∧ (∀ j, x j ∈ C) ∧
      ∑ l ∈ Finset.range r, t l • y l = ∑ j, s j • x j := by
  have := fun i => (h i).prob
  obtain ⟨x, hxC, hx⟩ : ∃ x : Fin b → X.H, (∀ j, x j ∈ C) ∧ SignedConeIntersection X r (cat X r y x) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (integral_eq_zero_of_ae ?_)
    filter_upwards [Filter.eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hC i)] with x hx
    exact hc x hx
  obtain ⟨t, ht, hsum⟩ := signedIntersection_ne_zero _ _ hx
  let T : ℕ → ℝ := fun l => if h : l < Fintype.card X.ι + 1 then t ⟨l, h⟩ else 0
  have hT : ∀ l : Fin (Fintype.card X.ι + 1), T l = t l := fun l => dif_pos l.isLt
  have hsum' : ∑ l : Fin (Fintype.card X.ι + 1), T l • cat X r y x l = 0 := (co X).injective (by
    simp only [hT, map_sum, map_smul, map_zero]; exact hsum)
  rw [Fin.sum_univ_eq_sum_range (fun l => T l • cat X r y x l), ← hrb, Finset.sum_range_add,
    Finset.sum_range (fun j => T (r + j) • cat X r y x (r + j))] at hsum'
  refine ⟨T, fun j => -T (r + j), x, fun l hl => ?_, fun j => ?_, hxC, ?_⟩
  · have := ht ⟨l, by omega⟩
    rw [← hT] at this
    simpa only [sgn, if_pos hl, one_mul] using this
  · have := ht ⟨r + j, by have := j.isLt; omega⟩
    rw [← hT] at this
    simpa only [sgn, if_neg (not_lt.2 (Nat.le_add_right r j.val)), neg_one_mul] using this
  · simp only [neg_smul, Finset.sum_neg_distrib]
    rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ hsum'
    congr 1
    · exact Finset.sum_congr rfl fun l hl => by rw [cat_lo X y x (Finset.mem_range.1 hl)]
    · exact Finset.sum_congr rfl fun j _ => by
        rw [cat_hi X y x (Nat.le_add_right r j) (by simp)]; simp

theorem Jc_act_map_eq (g : GL (Fin N) K) (r b : ℕ) (y : ℕ → X.H) (ν : Fin b → Measure X.H) (h : ∀ i, Good X (ν i)) :
    AveragedIntersectionCount X r (fun i => X.act g (y i)) (fun i => (ν i).map (X.act g)) = AveragedIntersectionCount X r y ν := by
  have := fun i => (h i).prob
  have hg : Measurable (X.act g) := (ArtinGaloisProofs.z6quo.continuous_setup_act X g).measurable
  have hG : Measurable fun (x : Fin b → X.H) (i : Fin b) => X.act g (x i) :=
    CompatibilityTheory.measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
  rw [AveragedIntersectionCount, ← Measure.pi_map_pi fun i => hg.aemeasurable, integral_map hG.aemeasurable (meas_Is X _ _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : ∀ l, cat X r (fun i => X.act g (y i)) (fun i => X.act g (x i)) l = X.act g (cat X r y x l) := by
    intro l
    simp only [cat]
    split_ifs
    exacts [rfl, rfl, (map_zero (ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X g)).symm]
  let L := (co X).toLinearMap ∘ₗ ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X g ∘ₗ (co X).symm.toLinearMap
  have hL : 0 < LinearMap.det L := by
    rw [show LinearMap.det L = LinearMap.det (ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X g) from LinearMap.det_conj _ (co X)]
    exact ArtinGaloisProofs.OrientationInvariance.det_conjugationActionLinearMap_pos X g
  show SignedConeIntersection X r (cat X r (fun i => X.act g (y i)) fun i => X.act g (x i)) = SignedConeIntersection X r (cat X r y x)
  simp only [SignedConeIntersection, e]
  refine Eq.trans ?_ (signedIntersection_map L hL _ _)
  congr 1; funext l
  simp only [L, Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rfl

end ArtinGaloisProofs.IntersectionSignPoincareDuality
