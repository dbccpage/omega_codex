import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField TensorProduct ProPGrothendieck.SurfaceActionLimitTower.A
section
variable (k Ω A : Type) {L : Type} [Field k] [Field Ω] [Field A] [Field L] [Algebra k Ω] [Algebra k A] [Algebra Ω L] [Algebra A L] [Algebra k L] [IsScalarTower k Ω L] [IsScalarTower k A L]
def valuesOnSubfieldAreConstants (V : ValuationSubring L) : Prop := (∀ c, algebraMap Ω L c ∈ V) ∧ ∀ f, algebraMap A L f ∈ V → ∃ r, V.valuation (algebraMap A L f - algebraMap k L r) < 1
variable {k Ω A}
omit [Algebra k A] [IsScalarTower k A L] in
theorem dp_val {V : ValuationSubring L} (h : valuesOnSubfieldAreConstants k Ω A V) {I : Type} (f : I →₀ A) (f0 : f ≠ 0) : ∃ j, f j ≠ 0 ∧ ∀ c : I → Ω, LinearIndependent k c →
    V.valuation (∑ i ∈ f.support, algebraMap Ω L (c i) * algebraMap A L (f i)) = V.valuation (algebraMap A L (f j)) := by
  obtain ⟨j, hj, mx⟩ := f.support.exists_max_image (fun i => V.valuation (algebraMap A L (f i))) (Finsupp.support_nonempty_iff.2 f0)
  have j0 := Finsupp.mem_support_iff.1 hj
  have j1 : algebraMap A L (f j) ≠ 0 := (map_ne_zero _).2 j0
  choose! r hr using fun i (hi : i ∈ f.support) => h.2 (f i / f j) (by
    rw [← V.valuation_le_one_iff, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (mx i hi) zero_le)
  refine ⟨j, j0, fun c hc => ?_⟩
  have s0 : ∑ i ∈ f.support, r i • c i ≠ 0 := fun e => by simpa [linearIndependent_iff'.1 hc _ _ e j hj, j1] using hr j hj
  have s1 := FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ V ((map_ne_zero (algebraMap Ω L)).2 s0) (h.1 _) (by rw [← map_inv₀]; exact h.1 _)
  have e : ∑ i ∈ f.support, algebraMap Ω L (c i) * algebraMap A L (f i) = algebraMap A L (f j) * (algebraMap Ω L (∑ i ∈ f.support, r i • c i) +
      ∑ i ∈ f.support, algebraMap Ω L (c i) * (algebraMap A L (f i / f j) - algebraMap k L (r i))) := by
    rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, map_div₀]
    field_simp
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ ((Valuation.map_sum_lt _ one_ne_zero fun i hi => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (h.1 _))).trans_lt (hr i hi))).trans_eq s1.symm), s1, mul_one]
theorem dp_lift (gen : adjoin Ω (Set.range (algebraMap A L)) = ⊤) {V0 : ValuationSubring L} (h0 : valuesOnSubfieldAreConstants k Ω A V0) (σ : Ω ≃+* Ω) (hσ : ∀ c, σ (algebraMap k Ω c) = algebraMap k Ω c) :
    ∃ τ : RingAut L, (∀ c, τ (algebraMap Ω L c) = algebraMap Ω L (σ c)) ∧ (∀ f, τ (algebraMap A L f) = algebraMap A L f) ∧ ∀ V, valuesOnSubfieldAreConstants k Ω A V → ∀ z, τ z ∈ V ↔ z ∈ V := by
  let m (s : Ω →ₐ[k] Ω) : Ω ⊗[k] A →+* L := (Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Ω L).comp s) (IsScalarTower.toAlgHom k A L)).toRingHom
  have mt : ∀ s c f, m s (c ⊗ₜ f) = algebraMap Ω L (s c) * algebraMap A L f := fun _ _ _ => rfl
  clear_value m
  have key : ∀ V, valuesOnSubfieldAreConstants k Ω A V → ∀ a ≠ 0, ∃ f ≠ 0, ∀ s, V.valuation (m s a) = V.valuation (algebraMap A L f) := fun V h a a0 => by
    obtain ⟨f, rfl⟩ := eq_repr_basis_left (Module.Basis.ofVectorSpace k Ω) a
    obtain ⟨j, j0, e⟩ := dp_val h f (by rintro rfl; simp at a0)
    refine ⟨_, j0, fun s => ?_⟩
    rw [← e _ ((Module.Basis.ofVectorSpace k Ω).linearIndependent.map' s.toLinearMap (LinearMap.ker_eq_bot.2 s.toRingHom.injective)), Finsupp.sum, map_sum]
    simp only [mt]
    rfl
  have inj : ∀ s, Function.Injective (m s) := fun s => (injective_iff_map_eq_zero _).2 fun a e => by_contra fun n => by
    obtain ⟨f, f0, h⟩ := key V0 h0 a n
    have := h s
    rw [e, map_zero, eq_comm, map_eq_zero, map_eq_zero] at this
    exact f0 this
  have fr : ∀ (s : Ω →ₐ[k] Ω), Function.Surjective s → ∀ z, ∃ a b, z = m s a / m s b := fun s hs z => by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 (gen.ge trivial : z ∈ _)
    have le : Algebra.adjoin Ω (Set.range (algebraMap A L)) ≤ { (m s).range with algebraMap_mem' := fun c => let ⟨d, e⟩ := hs c; ⟨d ⊗ₜ 1, by rw [mt, e, map_one, mul_one]⟩ } :=
      Algebra.adjoin_le fun _ ⟨f, e⟩ => ⟨1 ⊗ₜ f, by rw [mt, map_one, map_one, one_mul, e]⟩
    obtain ⟨a, rfl⟩ := le ha
    obtain ⟨b, rfl⟩ := le hb
    exact ⟨a, b, rfl⟩
  let s : Ω →ₐ[k] Ω := ⟨σ, hσ⟩
  obtain ⟨τ, e⟩ : ∃ τ : L →+* L, ∀ a, τ (m (.id k Ω) a) = m s a := by
    let := (m (.id k Ω)).toAlgebra
    have := (faithfulSMul_iff_algebraMap_injective (Ω ⊗[k] A) L).2 (inj _)
    have := IsFractionRing.of_field (Ω ⊗[k] A) L (fr _ Function.surjective_id)
    exact ⟨IsFractionRing.lift (inj s), IsFractionRing.lift_algebraMap _⟩
  refine ⟨.ofBijective τ ⟨τ.injective, fun z => ?_⟩, fun c => ?_, fun f => ?_, fun V h z => ?_⟩
  · obtain ⟨a, b, rfl⟩ := fr s σ.surjective z
    exact ⟨m (.id k Ω) a / m (.id k Ω) b, by rw [map_div₀, e, e]⟩
  · show τ _ = algebraMap Ω L (s c)
    simpa [mt] using e (c ⊗ₜ 1)
  · show τ _ = _
    simpa [mt] using e (1 ⊗ₜ f)
  · have v : ∀ a, V.valuation (m s a) = V.valuation (m (.id k Ω) a) := fun a => by
      rcases eq_or_ne a 0 with rfl | n
      · simp
      · obtain ⟨f, -, h⟩ := key V h a n
        rw [h, h]
    obtain ⟨a, b, rfl⟩ := fr (.id k Ω) Function.surjective_id z
    show τ _ ∈ V ↔ _
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_div₀, e, e, map_div₀, map_div₀, v, v]
end
theorem dp_ext {A Ω : Type} [Field A] [Field Ω] [IsAlgClosed Ω] (i : A →+* Ω) (σ : A ≃+* A) : ∃ φ : Ω ≃+* Ω, ∀ a, φ (i a) = i (σ a) := by
  let := i.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := hs.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω ((e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv _ σ)).trans e.toRingEquiv), fun a =>
    (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ (algebraMap A _ a)).trans ?_⟩
  show ((e (MvPolynomial.map σ (e.symm (algebraMap A _ a)))) : Ω) = _
  rw [e.symm.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, e.commutes]
  rfl
theorem dp_pt {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] {x y : F} (tr : Transcendental k x) (tp : k⟮x, y⟯ = ⊤) (rk : Module.finrank k⟮x⟯ F = 2) (sq : y ^ 2 ∈ k⟮x⟯)
    {V W : ValuationSubring F} (v : IsPlaceTrivialOnConstants k V) (w : IsPlaceTrivialOnConstants k W) {α β : k} (b0 : β ≠ 0) (a1 : V.valuation (x - algebraMap k F α) < 1) (a2 : W.valuation (x - algebraMap k F α) < 1)
    (b1 : V.valuation (y - algebraMap k F β) < 1) (b2 : W.valuation (y - algebraMap k F β) < 1) : V = W := by
  have : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Algebra.IsQuadraticExtension k⟮x⟯ F := { finrank_eq_two' := rk }
  obtain ⟨g, h⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ V W (place_comap_adjoin_eq_of_same_residue tr v w a1 a2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show g y ^ 2 = y ^ 2 by rw [← map_pow, algEquiv_apply_eq_of_mem_adjoin g sq]) with e | e
  · ext z
    rw [← h, hs_fix g (S := {x, y}) (by simpa [e] using algEquiv_apply_eq_of_mem_adjoin g (mem_adjoin_simple_self k x)) z (tp.ge trivial)]
  · have := (CuspidalExtension.valuation_map_lt_one_iff₆ (g : F →+* F) (fun z => (h z).symm) _).2 b1
    rw [map_sub, RingHom.coe_coe, e, algEquiv_apply_eq_of_mem_adjoin g (IntermediateField.algebraMap_mem _ β), ← Valuation.map_neg, neg_sub', neg_neg, ← map_neg] at this
    exact absurd (place_residue_unique w this b2) (by simpa [CharZero.neg_eq_self_iff] using b0)
theorem dp_alg {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] {x z : L} (h : IsAlgebraic Ω⟮x⟯ z) : ∃ C : Set Ω, C.Countable ∧ ∀ k : Subfield Ω, C ⊆ k → IsAlgebraic k⟮x⟯ z := by
  have a : ∀ w ∈ Ω⟮x⟯, ∃ C : Set Ω, C.Countable ∧ ∀ k : Subfield Ω, C ⊆ k → w ∈ k⟮x⟯ := fun w hw => by
    induction hw using adjoin_induction with
    | mem w hw => exact ⟨∅, Set.countable_empty, fun k _ => subset_adjoin _ _ hw⟩
    | algebraMap c => exact ⟨{c}, Set.countable_singleton c, fun k h => IntermediateField.algebraMap_mem _ (⟨c, h rfl⟩ : k)⟩
    | add _ _ _ _ a b => exact let ⟨C, c, a⟩ := a; let ⟨D, d, b⟩ := b; ⟨C ∪ D, c.union d, fun k h => add_mem (a k (Set.union_subset_iff.1 h).1) (b k (Set.union_subset_iff.1 h).2)⟩
    | inv _ _ a => exact a.imp fun C a => ⟨a.1, fun k h => inv_mem (a.2 k h)⟩
    | mul _ _ _ _ a b => exact let ⟨C, c, a⟩ := a; let ⟨D, d, b⟩ := b; ⟨C ∪ D, c.union d, fun k h => mul_mem (a k (Set.union_subset_iff.1 h).1) (b k (Set.union_subset_iff.1 h).2)⟩
  obtain ⟨q, q0, e⟩ := h
  choose C c a using fun n => a _ (q.coeff n).2
  refine ⟨⋃ n, C n, Set.countable_iUnion c, fun k h => ?_⟩
  obtain ⟨r, hr⟩ := (Polynomial.lifts_iff_coeff_lifts (f := algebraMap k⟮x⟯ L) (q.map (algebraMap _ L))).2 fun n =>
    ⟨⟨_, a n k (Set.iUnion_subset_iff.1 h n)⟩, (Polynomial.coeff_map (algebraMap Ω⟮x⟯ L) n).symm⟩
  rw [Polynomial.coe_mapRingHom] at hr
  refine ⟨r, fun o => q0 ?_, by rw [← Polynomial.eval_map_algebraMap, hr, Polynomial.eval_map_algebraMap, e]⟩
  rwa [o, Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at hr
end ProPGrothendieck.MarkedSurfaceGroups
