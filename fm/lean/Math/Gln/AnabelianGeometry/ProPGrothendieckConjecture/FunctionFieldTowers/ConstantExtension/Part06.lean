import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable {k k' : Type} [Field k] [Field k']

theorem valuation_map_lt_one_iff_of_comap_eq {K U : Type} [Field K] [Field U] (J : K →+* U) (O : ValuationSubring K) (P : ValuationSubring U)
    (h : P.comap J = O) (y : K) : P.valuation (J y) < 1 ↔ O.valuation y < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← h, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem valuation_algebraMap_eq_one_of_ne_zero₄ {U : Type} [Field U] [Algebra k U] (P : ValuationSubring U) (hP : ∀ c : k, algebraMap k U c ∈ P)
    (c : k) (hc : c ≠ 0) : P.valuation (algebraMap k U c) = 1 := by
  refine le_antisymm ((P.valuation_le_one_iff _).2 (hP c)) (not_lt.1 fun h => ?_)
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero] at h
  exact h.elim hc fun h => h (hP _)

section
variable [Algebra k k'] {K U I : Type} [Field K] [Algebra k K] [Field U] [Algebra k' U] (J : K →+* U)
  (B : Module.Basis I k k')

theorem sum_basis_repr_smul_eq_mul (hc : ∀ c, J (algebraMap k K c) = algebraMap k' U (algebraMap k k' c)) (c : k') (z : K) :
    ((B.repr c).mapRange (fun e => e • z) (zero_smul _ _)).sum (fun i y => algebraMap k' U (B i) * J y)
      = algebraMap k' U c * J z := by
  rw [Finsupp.sum_mapRange_index (by simp)]
  conv_rhs => rw [← B.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def, map_mul, hc]
  ring

theorem exists_finsupp_basis_repr_of_mem_span_image (hc : ∀ c, J (algebraMap k K c) = algebraMap k' U (algebraMap k k' c)) (M : Submodule k K) (u : U)
    (hu : u ∈ Submodule.span k' (J '' M)) :
    ∃ f : I →₀ K, (∀ i, f i ∈ M) ∧ u = f.sum (fun i y => algebraMap k' U (B i) * J y) := by
  suffices h : ∀ c : k', ∃ f : I →₀ K, (∀ i, f i ∈ M) ∧ c • u = f.sum (fun i y => algebraMap k' U (B i) * J y) by
    simpa using h 1
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    intro c
    exact ⟨(B.repr c).mapRange (fun e => e • z) (zero_smul _ _), fun i => M.smul_mem _ hz,
      by rw [sum_basis_repr_smul_eq_mul J B hc, Algebra.smul_def]⟩
  | zero => exact fun c => ⟨0, fun _ => M.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    intro c
    obtain ⟨f, hf, e⟩ := hx c
    obtain ⟨f', hf', e'⟩ := hy c
    refine ⟨f + f', fun i => M.add_mem (hf i) (hf' i), ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [mul_add]), smul_add, e, e']
  | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

theorem coeff_eq_zero_of_sum_basis_eq_zero (s : Finset I) (e : I → k) (h : ∑ i ∈ s, algebraMap k k' (e i) * B i = 0) : ∀ i ∈ s, e i = 0 :=
  linearIndependent_iff'.1 B.linearIndependent s e (by simpa [Algebra.smul_def] using h)

theorem finsupp_eq_zero_of_sum_basis_mul_eq_zero (hX : Cx (algebraMap k k') J) (f : I →₀ K)
    (h : f.sum (fun i y => algebraMap k' U (B i) * J y) = 0) : f = 0 := by
  let φ := f.support.equivFin.symm
  have hli : LinearIndependent k (fun j => B (φ j)) :=
    B.linearIndependent.comp (fun j => (φ j : I)) (Subtype.val_injective.comp φ.injective)
  have := hX.ld' _ (fun j => B (φ j)) (fun j => f (φ j)) (fun e he => funext
    (Fintype.linearIndependent_iff.1 hli e (by simpa [Algebra.smul_def] using he))) (by
      rw [← h, Finsupp.sum, ← Finset.sum_coe_sort f.support]
      exact φ.sum_comp (fun i => algebraMap k' U (B i) * J (f i)))
  ext i
  by_contra hi
  have := congrFun this (φ.symm ⟨i, Finsupp.mem_support_iff.2 hi⟩)
  exact hi (by simpa using this)

include B in
theorem exists_valuation_eq_over_place_of_mem_adjoin (hX : Cx (algebraMap k k') J) (hR : AllPlacesRational k K) (O : Place k K) (u : U)
    (hu : u ∈ Algebra.adjoin k' (Set.range J)) :
    ∃ z, ∀ P : Place k' U, P.1.comap J = O.1 → P.1.valuation u = P.1.valuation (J z) := by
  have hu' : u ∈ Submodule.span k' (J '' (⊤ : Submodule k K)) := by
    have : u ∈ Subalgebra.toSubmodule (Algebra.adjoin k' (Set.range J)) := hu
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    intro y hy
    obtain ⟨z, rfl⟩ : y ∈ MonoidHom.mrange J := Submonoid.closure_le.2 (fun y hy => hy) hy
    exact ⟨z, trivial, rfl⟩
  obtain ⟨f, -, rfl⟩ := exists_finsupp_basis_repr_of_mem_span_image J B hX.cst ⊤ u hu'
  by_cases hf : f = 0
  · exact ⟨0, fun P _ => by simp [hf]⟩
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (fun i => O.1.valuation (f i)) (Finsupp.support_nonempty_iff.2 hf)
  have hm0 : f m ≠ 0 := Finsupp.mem_support_iff.1 hm
  have he : ∀ i, ∃ c : k, i ∈ f.support → O.1.valuation (f i / f m - algebraMap k K c) < 1 := by
    intro i
    by_cases hi : i ∈ f.support
    · have : f i / f m ∈ O.1 := by
        rw [← O.1.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ (hmax i hi) zero_le
      obtain ⟨c, hc⟩ := hR O _ this
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose e he using he
  have hne : ∑ i ∈ f.support, algebraMap k k' (e i) * B i ≠ 0 := by
    intro h
    have h1 := he m hm
    rw [coeff_eq_zero_of_sum_basis_eq_zero B _ e h m hm, div_self hm0] at h1
    simp at h1
  refine ⟨f m, fun P hP => ?_⟩
  have hJ : J (f m) ≠ 0 := (map_ne_zero J).2 hm0
  have : f.sum (fun i y => algebraMap k' U (B i) * J y) = J (f m) *
      (algebraMap k' U (∑ i ∈ f.support, algebraMap k k' (e i) * B i) +
        ∑ i ∈ f.support, algebraMap k' U (B i) * J (f i / f m - algebraMap k K (e i))) := by
    rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_sub, map_div₀, hX.cst]
    field_simp
    ring
  have h1 := valuation_algebraMap_eq_one_of_ne_zero₄ P.1 P.2.1 _ hne
  rw [this, map_mul, Valuation.map_add_eq_of_lt_left, h1, mul_one]
  rw [h1]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
  rw [map_mul, valuation_algebraMap_eq_one_of_ne_zero₄ P.1 P.2.1 _ (B.ne_zero i), one_mul]
  exact (valuation_map_lt_one_iff_of_comap_eq J _ _ hP _).2 (he i hi)

include B in
theorem exists_mem_place_iff_of_allPlacesRational (hX : Cx (algebraMap k k') J) (hR : AllPlacesRational k K) (O : Place k K) (x : U) :
    ∃ z, ∀ P : Place k' U, P.1.comap J = O.1 → (x ∈ P.1 ↔ z ∈ O.1) := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 (show x ∈ adjoin k' (Set.range J) from hX.gen ▸ mem_top)
  obtain ⟨z, hz⟩ := exists_valuation_eq_over_place_of_mem_adjoin J B hX hR O r hr
  obtain ⟨w, hw⟩ := exists_valuation_eq_over_place_of_mem_adjoin J B hX hR O s hs
  refine ⟨z / w, fun P hP => ?_⟩
  rw [← hP, ValuationSubring.mem_comap, ← P.1.valuation_le_one_iff, ← P.1.valuation_le_one_iff, map_div₀, map_div₀,
    map_div₀, hz P hP, hw P hP]

include B in
theorem exists_place_comap_eq_of_constantExtension (hX : Cx (algebraMap k k') J) (O : Place k K) : ∃ P : Place k' U, P.1.comap J = O.1 := by
  have hmul : ∀ a ∈ O.1, ∀ y, O.1.valuation y < 1 → O.1.valuation (a * y) < 1 := fun a ha y hy => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.1.valuation_le_one_iff _).2 ha)) hy
  let M : Submodule k K :=
    { carrier := {y | O.1.valuation y < 1}
      add_mem' := fun {a b} h h' => show O.1.valuation (a + b) < 1 from Valuation.map_add_lt _ h h'
      zero_mem' := by simp
      smul_mem' := fun c y hy => by rw [Algebra.smul_def]; exact hmul _ (O.2.1 c) y hy }
  let N := Submodule.span k' (J '' M)
  have h1 : (1 : U) ∉ N := by
    intro h
    obtain ⟨f, hf, e⟩ := exists_finsupp_basis_repr_of_mem_span_image J B hX.cst M 1 h
    have e' := sum_basis_repr_smul_eq_mul J B hX.cst 1 1
    have := finsupp_eq_zero_of_sum_basis_mul_eq_zero J B hX (f - (B.repr 1).mapRange (fun e => e • (1 : K)) (zero_smul _ _)) (by
      rw [Finsupp.sum_sub_index (by intros; simp [mul_sub]), e', ← e]; simp)
    rw [sub_eq_zero] at this
    have h0 : B.repr 1 = 0 := by
      ext i
      by_contra hi
      have h2 : O.1.valuation (f i) < 1 := hf i
      rw [this, Finsupp.mapRange_apply, ← Algebra.algebraMap_eq_smul_one, valuation_algebraMap_eq_one_of_ne_zero₄ O.1 O.2.1 _ hi] at h2
      exact lt_irrefl _ h2
    simp at h0
  let A : Subring U :=
    { carrier := {a | ∀ x ∈ N, a * x ∈ N}
      mul_mem' := fun ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
      one_mem' := fun x hx => by rwa [one_mul]
      add_mem' := fun ha hb x hx => by rw [add_mul]; exact N.add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x hx => by rw [zero_mul]; exact N.zero_mem
      neg_mem' := fun ha x hx => by rw [neg_mul]; exact N.neg_mem (ha x hx) }
  let Id : Ideal A :=
    { carrier := {a | (a : U) ∈ N}
      add_mem' := fun h h' => N.add_mem h h'
      zero_mem' := N.zero_mem
      smul_mem' := fun c y hy => c.2 _ hy }
  obtain ⟨V, hA, hV⟩ := Id.image_subset_nonunits_valuationSubring ((Ideal.ne_top_iff_one _).2 h1)
  have hO : ∀ a ∈ O.1, J a ∈ A := by
    intro a ha x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      exact Submodule.subset_span ⟨a * z, hmul a ha z hz, map_mul _ _ _⟩
    | zero => rw [mul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact N.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact N.smul_mem c hx
  have hc : V.comap J = O.1 := by
    ext z
    refine ⟨fun hz => by_contra fun hz' => ?_, fun hz => hA (hO z hz)⟩
    have hn : z⁻¹ ∈ O.1.nonunits := O.1.inv_mem_nonunits_iff.2 (Or.inr hz')
    have := hV ⟨⟨J z⁻¹, hO _ (O.1.nonunits_subset hn)⟩, Submodule.subset_span ⟨z⁻¹, O.1.mem_nonunits_iff.1 hn, rfl⟩, rfl⟩
    have h2 : (J z)⁻¹ ∈ V.nonunits := by simpa using this
    rcases V.inv_mem_nonunits_iff.1 h2 with h | h
    · rw [map_eq_zero] at h
      exact hz' (h ▸ O.1.zero_mem)
    · exact h hz
  refine ⟨⟨V, fun c => hA fun x hx => ?_, fun h => O.2.2 ?_⟩, hc⟩
  · rw [← Algebra.smul_def]; exact N.smul_mem c hx
  · rw [← hc, h]; ext; simp
end

variable (k k') in
theorem constantExtension_existsUnique_place : ConstantExtensionUniquePlace k k' := by
  intro ι K U _ _ _ _ J hX hR O
  letI := ι.toAlgebra
  let B := Module.Basis.ofVectorSpace k k'
  obtain ⟨P, hP⟩ := exists_place_comap_eq_of_constantExtension J B hX O
  refine ⟨P, hP, fun P' hP' => Subtype.ext ?_⟩
  ext x
  obtain ⟨z, hz⟩ := exists_mem_place_iff_of_allPlacesRational J B hX hR O x
  rw [hz P hP, hz P' hP']
end ProPGrothendieck
