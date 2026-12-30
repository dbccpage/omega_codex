import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtension

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Ext2

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem isConstExt_map_algebraMap_mul {ι : F →+* F'} (hι : IsConstExt k k' ι) (a : k) (f : F) :
    ι (algebraMap k F a * f) = algebraMap k' F' (algebraMap k k' a) * ι f := by
  rw [map_mul, hι.const]

theorem valuation_sum_eq_of_linearIndependent {ι : F →+* F'} (hι : IsConstExt k k' ι) {V' : Place k' F'} {V : Place k F}
    (h : Over ι V' V)
    (hval : ∀ g ∈ V.1, ∃ a : k, V.1.valuation (g - algebraMap k F a) < 1)
    {m : ℕ} (c : Fin m → k') (hc : LinearIndependent k c) (f : Fin m → F) (j0 : Fin m)
    (hj0 : f j0 ≠ 0) (hmax : ∀ j, V.1.valuation (f j) ≤ V.1.valuation (f j0)) :
    V'.1.valuation (∑ j, algebraMap k' F' (c j) * ι (f j)) = V'.1.valuation (ι (f j0)) := by
  have hg : ∀ j, f j / f j0 ∈ V.1 := fun j => (ext_val_le_iff V.1 hj0 (f j)).1 (hmax j)
  choose a ha using fun j => hval (f j / f j0) (hg j)
  have ha0 : a j0 = 1 := by
    by_contra hne
    have h1 : f j0 / f j0 - algebraMap k F (a j0) = algebraMap k F (1 - a j0) := by
      rw [div_self hj0, map_sub, map_one]
    have := ha j0
    rw [h1, places_val_const V (sub_ne_zero.2 (Ne.symm hne))] at this
    exact lt_irrefl _ this
  set C : k' := ∑ j, c j * algebraMap k k' (a j) with hC
  have hC0 : C ≠ 0 := by
    intro h0
    have := (Fintype.linearIndependent_iff.1 hc) a (by
      rw [← h0, hC]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm])
    have := this j0
    rw [ha0] at this
    exact one_ne_zero this
  have hsplit : ∑ j, algebraMap k' F' (c j) * ι (f j) = ι (f j0) * (algebraMap k' F' C +
      ∑ j, algebraMap k' F' (c j) * ι (f j / f j0 - algebraMap k F (a j))) := by
    have hι0 : ι (f j0) ≠ 0 := (_root_.map_ne_zero ι).2 hj0
    rw [hC, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub, map_div₀, hι.const, map_mul]
    field_simp
    ring
  have hE : V'.1.valuation
      (∑ j, algebraMap k' F' (c j) * ι (f j / f j0 - algebraMap k F (a j))) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ((V'.1.valuation_le_one_iff _).2 (V'.2.1 _)))
      ?_
    exact (valuation_lt_one_over_thm hι h _).2 (ha j)
  have hCv : V'.1.valuation (algebraMap k' F' C) = 1 := places_val_const V' hC0
  have hsum : V'.1.valuation (algebraMap k' F' C +
      ∑ j, algebraMap k' F' (c j) * ι (f j / f j0 - algebraMap k F (a j))) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hCv]; exact hE), hCv]
  rw [hsplit, map_mul, hsum, mul_one]

theorem exists_linearIndependent_repr_of_mem_span_image {ι : F →+* F'} (hι : IsConstExt k k' ι) (P : Submodule k F) {z : F'}
    (hz : z ∈ Submodule.span k' (ι '' (P : Set F))) :
    ∃ (m : ℕ) (c : Fin m → k') (f : Fin m → F), LinearIndependent k c ∧ (∀ i, f i ∈ P) ∧
      z = ∑ j, algebraMap k' F' (c j) * ι (f j) := by
  obtain ⟨n, d, g, hz⟩ := Submodule.mem_span_set'.1 hz
  choose f0 hP0 hf0 using fun i => (g i).2
  let W : Submodule k k' := Submodule.span k (Set.range d)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range d)
  let b := Module.finBasis k W
  have hdW : ∀ j, d j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  refine ⟨Module.finrank k W, fun i => (b i : k'),
    fun i => ∑ j, algebraMap k F (b.repr ⟨d j, hdW j⟩ i) * f0 j, ?_, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · intro i
    refine P.sum_mem fun j _ => ?_
    rw [← Algebra.smul_def]
    exact P.smul_mem _ (hP0 j)
  · rw [← hz]
    simp only [map_sum, isConstExt_map_algebraMap_mul hι, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : d j = ∑ i, algebraMap k k' (b.repr ⟨d j, hdW j⟩ i) * (b i : k') := by
      have e1 := congrArg Subtype.val (b.sum_repr ⟨d j, hdW j⟩)
      calc d j = ((⟨d j, hdW j⟩ : W) : k') := rfl
        _ = ((∑ i, b.repr ⟨d j, hdW j⟩ i • b i : W) : k') := e1.symm
        _ = ∑ i, algebraMap k k' (b.repr ⟨d j, hdW j⟩ i) * (b i : k') := by
          rw [Submodule.coe_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Submodule.coe_smul, Algebra.smul_def]
    rw [Algebra.smul_def, ← hf0]
    conv_lhs => rw [hd]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring

theorem exists_linearIndependent_repr_of_mem_span_range {ι : F →+* F'} (hι : IsConstExt k k' ι) {z : F'}
    (hz : z ∈ Submodule.span k' (Set.range ι)) :
    ∃ (m : ℕ) (c : Fin m → k') (f : Fin m → F), LinearIndependent k c ∧
      z = ∑ j, algebraMap k' F' (c j) * ι (f j) := by
  have hz' : z ∈ Submodule.span k' (ι '' ((⊤ : Submodule k F) : Set F)) := by
    rwa [Submodule.top_coe, Set.image_univ]
  obtain ⟨m, c, f, hc, -, rfl⟩ := exists_linearIndependent_repr_of_mem_span_image hι ⊤ hz'
  exact ⟨m, c, f, hc, rfl⟩

theorem exists_valuation_eq_of_mem_span {ι : F →+* F'} (hι : IsConstExt k k' ι) {V : Place k F}
    (hval : ∀ g ∈ V.1, ∃ a : k, V.1.valuation (g - algebraMap k F a) < 1) {z : F'}
    (hz : z ∈ Submodule.span k' (Set.range ι)) :
    ∃ f0 : F, ∀ V' : Place k' F', Over ι V' V → V'.1.valuation z = V'.1.valuation (ι f0) := by
  obtain ⟨m, c, f, hc, rfl⟩ := exists_linearIndependent_repr_of_mem_span_range hι hz
  by_cases hall : ∀ j, f j = 0
  · refine ⟨0, fun V' _ => ?_⟩
    simp [hall]
  push Not at hall
  obtain ⟨j1, hj1⟩ := hall
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => V.1.valuation (f j))
    ⟨j1, Finset.mem_univ _⟩
  have hf0 : f j0 ≠ 0 := by
    intro h0
    have := hj0 j1 (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hj1 this
  exact ⟨f j0, fun V' h => valuation_sum_eq_of_linearIndependent hι h hval c hc f j0 hf0 fun j => hj0 j (Finset.mem_univ _)⟩

theorem exists_valuation_eq_valuation_map {ι : F →+* F'} (hι : IsConstExt k k' ι) {V : Place k F}
    (hval : ∀ g ∈ V.1, ∃ a : k, V.1.valuation (g - algebraMap k F a) < 1)
    (H2 : ∀ z : F', ∃ a ∈ Submodule.span k' (Set.range ι), ∃ b ∈ Submodule.span k' (Set.range ι),
      b ≠ 0 ∧ z * b = a) (z : F') :
    ∃ q : F, ∀ V' : Place k' F', Over ι V' V → V'.1.valuation z = V'.1.valuation (ι q) := by
  obtain ⟨a, ha, b, hb, hb0, hzb⟩ := H2 z
  obtain ⟨fa, hfa⟩ := exists_valuation_eq_of_mem_span hι hval ha
  obtain ⟨fb, hfb⟩ := exists_valuation_eq_of_mem_span hι hval hb
  refine ⟨fa / fb, fun V' hV' => ?_⟩
  have hz : z = a / b := by rw [eq_div_iff hb0]; exact hzb
  rw [hz, map_div₀, hfa V' hV', hfb V' hV', map_div₀ ι, map_div₀]

theorem place_over_unique_constExt {ι : F →+* F'} (hι : IsConstExt k k' ι) {V : Place k F}
    (hval : ∀ g ∈ V.1, ∃ a : k, V.1.valuation (g - algebraMap k F a) < 1)
    (H2 : ∀ z : F', ∃ a ∈ Submodule.span k' (Set.range ι), ∃ b ∈ Submodule.span k' (Set.range ι),
      b ≠ 0 ∧ z * b = a) {V₁ V₂ : Place k' F'} (h₁ : Over ι V₁ V) (h₂ : Over ι V₂ V) :
    V₁ = V₂ := by
  apply Subtype.ext
  ext z
  obtain ⟨q, hq⟩ := exists_valuation_eq_valuation_map hι hval H2 z
  rw [← V₁.1.valuation_le_one_iff, ← V₂.1.valuation_le_one_iff, hq V₁ h₁, hq V₂ h₂,
    V₁.1.valuation_le_one_iff, V₂.1.valuation_le_one_iff, ext_mem_over h₁, ext_mem_over h₂]

theorem isUnif_map_of_over {ι : F →+* F'} (hι : IsConstExt k k' ι) {V : Place k F}
    (hval : ∀ g ∈ V.1, ∃ a : k, V.1.valuation (g - algebraMap k F a) < 1)
    (H2 : ∀ z : F', ∃ a ∈ Submodule.span k' (Set.range ι), ∃ b ∈ Submodule.span k' (Set.range ι),
      b ≠ 0 ∧ z * b = a) {V' : Place k' F'} (h : Over ι V' V) {t : F} (ht : IsUnif V t) :
    IsUnif V' (ι t) := by
  refine ⟨(_root_.map_ne_zero ι).2 ht.1, (valuation_lt_one_over_thm hι h t).2 ht.2.1,
    fun z hz => ?_⟩
  obtain ⟨q, hq⟩ := exists_valuation_eq_valuation_map hι hval H2 z
  rw [hq V' h] at hz ⊢
  have e := valuation_le_pow_over_thm hι h ht q 1
  rw [pow_one, pow_one] at e
  exact e.2 (ht.2.2 q ((valuation_lt_one_over_thm hι h q).1 hz))

def placeMaximalIdealSubmodule (V : Place k F) : Submodule k F where
  carrier := {f | V.1.valuation f < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact Valuation.map_add_lt _ ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))) hf

theorem mul_mem_span_image {ι : F →+* F'} {X Y Z : Set F} (hXYZ : ∀ a ∈ X, ∀ b ∈ Y, a * b ∈ Z)
    {x y : F'} (hx : x ∈ Submodule.span k' (ι '' X)) (hy : y ∈ Submodule.span k' (ι '' Y)) :
    x * y ∈ Submodule.span k' (ι '' Z) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, hXYZ a ha b hb, map_mul ι a b⟩

theorem one_not_mem_span_placeMaximalIdeal {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (H1 : ∀ (m : ℕ) (c : Fin m → k') (f : Fin m → F), LinearIndependent k c →
      ∑ j, algebraMap k' F' (c j) * ι (f j) = 0 → ∀ j, f j = 0) (V : Place k F) :
    (1 : F') ∉ Submodule.span k' (ι '' (placeMaximalIdealSubmodule V : Set F)) := by
  intro h1
  obtain ⟨m, c, f, hc, hf, he⟩ := exists_linearIndependent_repr_of_mem_span_image hι (placeMaximalIdealSubmodule V) h1
  by_cases hs : (1 : k') ∈ Submodule.span k (Set.range c)
  · obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hs
    have h0 : ∑ j, algebraMap k' F' (c j) * ι (f j - algebraMap k F (μ j)) = 0 := by
      simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hι.const]
      rw [← he, sub_eq_zero]
      have := congrArg (algebraMap k' F') hμ
      rw [map_one, map_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, mul_comm]
    have hfj := H1 m c _ hc h0
    have hμ0 : ∀ j, μ j = 0 := by
      intro j
      by_contra hne
      have e : f j = algebraMap k F (μ j) := sub_eq_zero.1 (hfj j)
      have := hf j
      simp only [placeMaximalIdealSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq] at this
      rw [e, places_val_const V hne] at this
      exact lt_irrefl _ this
    rw [show (∑ i, μ i • c i) = 0 by simp [hμ0]] at hμ
    exact zero_ne_one hμ
  · have hc' : LinearIndependent k (Fin.cons (1 : k') c : Fin (m + 1) → k') :=
      linearIndependent_finCons.2 ⟨hc, hs⟩
    have h0 : ∑ j, algebraMap k' F' ((Fin.cons (1 : k') c : Fin (m + 1) → k') j) *
        ι ((Fin.cons (-1 : F) f : Fin (m + 1) → F) j) = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_one, map_neg, one_mul]
      rw [← he]
      ring
    have := H1 (m + 1) _ _ hc' h0 0
    simp only [Fin.cons_zero, neg_eq_zero, one_ne_zero] at this

theorem exists_place_over_constExt {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (H1 : ∀ (m : ℕ) (c : Fin m → k') (f : Fin m → F), LinearIndependent k c →
      ∑ j, algebraMap k' F' (c j) * ι (f j) = 0 → ∀ j, f j = 0) (V : Place k F) :
    ∃ V' : Place k' F', Over ι V' V := by
  let SV : Submodule k' F' := Submodule.span k' (ι '' (V.1 : Set F))
  let SM : Submodule k' F' := Submodule.span k' (ι '' (placeMaximalIdealSubmodule V : Set F))
  have hone : (1 : F') ∈ SV := Submodule.subset_span ⟨1, V.1.one_mem, map_one ι⟩
  have hmul : ∀ x y : F', x ∈ SV → y ∈ SV → x * y ∈ SV := fun x y hx hy =>
    mul_mem_span_image (fun a ha b hb => V.1.mul_mem _ _ ha hb) hx hy
  let A : Subring F' := (Submodule.toSubalgebra SV hone hmul).toSubring
  have hVM : ∀ a ∈ (V.1 : Set F), ∀ b ∈ (placeMaximalIdealSubmodule V : Set F), a * b ∈ (placeMaximalIdealSubmodule V : Set F) := by
    intro a ha b hb
    change V.1.valuation (a * b) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 ha)) hb
  let I : Ideal A :=
    { carrier := {z | (z : F') ∈ SM}
      add_mem' := fun {a b} ha hb => SM.add_mem ha hb
      zero_mem' := SM.zero_mem
      smul_mem' := fun a z hz => mul_mem_span_image hVM a.2 hz }
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    exact one_not_mem_span_placeMaximalIdeal hι H1 V h1
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hιV : ∀ f ∈ V.1, ι f ∈ B := fun f hf =>
    hAB (show ι f ∈ SV from Submodule.subset_span ⟨f, hf, rfl⟩)
  have hιM : ∀ f, V.1.valuation f < 1 → B.valuation (ι f) < 1 := by
    intro f hf
    have hfA : ι f ∈ A := show ι f ∈ SV from
      Submodule.subset_span ⟨f, (V.1.valuation_le_one_iff _).1 hf.le, rfl⟩
    exact (ValuationSubring.mem_nonunits_iff _).1
      (hnon ⟨⟨ι f, hfA⟩, show ι f ∈ SM from Submodule.subset_span ⟨f, show V.1.valuation f < 1 from hf, rfl⟩, rfl⟩)
  have hcomap : ∀ f, ι f ∈ B ↔ f ∈ V.1 := by
    intro f
    refine ⟨fun hB => ?_, hιV f⟩
    by_contra hfV
    have hf0 : f ≠ 0 := fun h0 => hfV (h0 ▸ V.1.zero_mem)
    have hlt : V.1.valuation f⁻¹ < 1 := by
      rw [ext_val_lt_one_iff V.1 (inv_ne_zero hf0), inv_inv]
      exact hfV
    have := (ext_val_lt_one_iff B ((_root_.map_ne_zero ι).2 (inv_ne_zero hf0))).1 (hιM _ hlt)
    rw [← map_inv₀, inv_inv] at this
    exact this hB
  have hk' : ∀ c : k', algebraMap k' F' c ∈ B := by
    intro c
    apply hAB
    show algebraMap k' F' c ∈ SV
    rw [← mul_one (algebraMap k' F' c), ← Algebra.smul_def]
    exact SV.smul_mem c hone
  have hne : B ≠ ⊤ := by
    intro hB
    obtain ⟨f, hf⟩ : ∃ f, f ∉ V.1 := by
      by_contra hall
      push Not at hall
      exact V.2.2 (eq_top_iff.2 fun f _ => hall f)
    exact hf ((hcomap f).1 (hB ▸ ValuationSubring.mem_top _))
  refine ⟨⟨B, hk', hne⟩, ?_⟩
  show B.comap ι = V.1
  ext f
  rw [ValuationSubring.mem_comap, hcomap]

end Ext2

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
