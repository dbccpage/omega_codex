import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ConjugateValuations

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField Filter Topology
open scoped Pointwise
theorem p5_two {A Ω : Type} [Field A] [Field Ω] [Algebra A Ω] (V : ValuationSubring Ω) {r : Ω} (r0 : r ≠ 0) {q : Polynomial A} (q0 : q ≠ 0) (z : Polynomial.aeval r q = 0) :
    ∃ e ≠ 0, e ≤ q.natDegree ∧ ∃ c : A, V.valuation r ^ e = V.valuation (algebraMap A Ω c) := by
  classical
  have n : ∀ i ∈ q.support, V.valuation (algebraMap A Ω (q.coeff i)) ≠ 0 := by simp
  have w : ∀ i j, i < j → j ∈ q.support → V.valuation (algebraMap A Ω (q.coeff i) * r ^ i) = V.valuation (algebraMap A Ω (q.coeff j) * r ^ j) →
      ∃ e ≠ 0, e ≤ q.natDegree ∧ ∃ c : A, V.valuation r ^ e = V.valuation (algebraMap A Ω c) := fun i j l m e => ⟨j - i, by omega, (Nat.sub_le j i).trans (Polynomial.le_natDegree_of_mem_supp j m),
      q.coeff i / q.coeff j, by
    rw [map_div₀, map_div₀, eq_div_iff (n j m), ← mul_left_inj' (c := V.valuation r ^ i) (by simp [r0]), mul_right_comm, pow_sub_mul_pow _ l.le, mul_comm]
    simpa using e.symm⟩
  obtain ⟨j, m, l⟩ := q.support.exists_max_image (fun i => V.valuation (algebraMap A Ω (q.coeff i) * r ^ i)) (by simpa using q0)
  by_contra o
  have := V.valuation.map_sum_eq_of_lt m fun i b => (l i (Finset.mem_sdiff.1 b).1).lt_of_ne fun e => o ((lt_or_gt_of_ne (a := i) (b := j) (by simpa using (Finset.mem_sdiff.1 b).2)).elim
    (w i j · m e) (w j i · (Finset.mem_sdiff.1 b).1 e.symm))
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum] at z
  rw [z, map_zero, map_mul] at this
  exact mul_ne_zero (n j m) (by simp [r0]) this.symm
theorem p5_deg {k E : Type} [Field k] [Field E] [Algebra k E] {x : E} (L : IntermediateField k⟮x⟯ E) [FiniteDimensional k⟮x⟯ L] (A : Type) [Field A] [Algebra k A] [Algebra A E] [IsScalarTower k A E]
    [Algebra.IsAlgebraic A E] : ∃ D, ∀ s ∈ L, (minpoly A s).natDegree ≤ D := by
  have := Module.Free.of_divisionRing k⟮x⟯ L
  have β := Module.finBasis k⟮x⟯ L
  obtain ⟨K, f, i, j⟩ : ∃ K : IntermediateField A E, FiniteDimensional A K ∧ x ∈ K ∧ ∀ i, (β i).1 ∈ K := ⟨adjoin A (insert x (Set.range fun i => (β i).1)),
    finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y, subset_adjoin _ _ (Set.mem_insert _ _), fun j => subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)⟩
  have i' : ∀ y ∈ k⟮x⟯, y ∈ K := fun y m => (adjoin_simple_le_iff (K := K.restrictScalars k)).2 i m
  refine ⟨Module.finrank A K, fun s m => ?_⟩
  have m' : s ∈ K := by
    have : s = ∑ l, (β.repr ⟨s, m⟩ l).1 * (β l).1 := by
      have := congrArg L.val (β.sum_repr ⟨s, m⟩).symm
      rw [map_sum] at this
      exact this
    rw [this]
    exact sum_mem fun l _ => mul_mem (i' _ (Subtype.prop _)) (j l)
  have e2 := minpoly.natDegree_le (A := A) (⟨s, m'⟩ : K)
  rwa [IntermediateField.minpoly_eq] at e2
theorem p5_bd {k E : Type} [Field k] [Field E] [Algebra k E] {x : E} (L : IntermediateField k⟮x⟯ E) [FiniteDimensional k⟮x⟯ L] [Algebra.IsAlgebraic L E] (b : E) :
    ∀ᶠ M in atTop, ∀ (W : ValuationSubring E) s, IsPlaceTrivialOnConstants k W → s ∈ L → s ≠ 0 → W.valuation s < 1 → b / s ^ M ∈ W → b = 0 := by
  by_cases b0 : b = 0
  · simp [b0]
  suffices h : ∃ D, ∀ (W : ValuationSubring E) s, IsPlaceTrivialOnConstants k W → s ∈ L → s ≠ 0 → W.valuation s < 1 → W.valuation b < 1 → W.valuation s ^ D ≤ W.valuation b by
    obtain ⟨D, h⟩ := h
    refine (eventually_gt_atTop D).mono fun M o W s v m s0 l i => ?_
    have s1 : 0 < W.valuation s := by simpa [pos_iff_ne_zero] using s0
    rw [← W.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos s1 _)] at i
    exact absurd ((pow_le_pow_iff_right_of_lt_one₀ s1 l).1 ((h W s v m s0 l (i.trans_lt (pow_lt_one₀ s1.le l (by omega)))).trans i)) o.not_ge
  by_cases n : IsAlgebraic k b
  · exact ⟨0, fun W s v _ _ _ l => absurd (FinitelyGeneratedFields.valuation_eq_one_of_mem_of_inv_mem₉ W b0 (v.2 _ n) (v.2 _ n.inv)) l.ne⟩
  have := Algebra.IsAlgebraic.trans k⟮x⟯ L E
  have t : Transcendental k x := fun o => have := isAlgebraic_adjoin_simple o.isIntegral; n ((Algebra.IsAlgebraic.trans k k⟮x⟯ E).1 b)
  have := MarkedLine.isAlgebraic_over_simple_adjoin ((hs_tr _).symm.trans (FinitelyGeneratedFields.Cv_adjoin_of_transcendental _ t).2.1) n
  obtain ⟨D, hD⟩ := p5_deg L k⟮b⟯
  refine ⟨D, fun W s v m s0 l o => ?_⟩
  have s1 : 0 < W.valuation s := by simpa [pos_iff_ne_zero] using s0
  have b1 : 0 < W.valuation b := by simpa [pos_iff_ne_zero] using b0
  obtain ⟨e, e0, e1, c, h⟩ := p5_two W s0 (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := k⟮b⟯) s)) (minpoly.aeval _ s)
  refine ((pow_le_pow_iff_right_of_lt_one₀ s1 l).2 (e1.trans (hD s m))).trans ?_
  obtain ⟨a, a', f⟩ := (mem_adjoin_simple_iff k c.1).1 c.2
  rw [show algebraMap _ E c = _ from f, map_div₀] at h
  have z := FinitelyGeneratedFields.valuation_aeval_eq_pow_rootMultiplicity₃ W b 0 (fun c => v.2 _ (isAlgebraic_algebraMap c)) (by simpa using o)
  rw [z a (by rintro rfl; simp [s0] at h), z a' (by rintro rfl; simp [s0] at h), map_zero, sub_zero] at h
  have y := pow_lt_one₀ s1.le l e0
  rw [h, div_lt_one₀ (pow_pos b1 _), pow_lt_pow_iff_right_of_lt_one₀ b1 o] at y
  rw [h, div_le_iff₀ (pow_pos b1 _), ← pow_succ', pow_le_pow_iff_right_of_lt_one₀ b1 o]
  exact y
open MvPolynomial in
theorem p5_gen {k E I : Type} [Field k] [Field E] [Algebra k E] [Finite I] {p : ℕ} (hp : p.Prime) (h : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c) (m : I → E) : ∃ T : Set (MvPolynomial I k × ℕ), T.Finite ∧
    ∀ σ : k →+* k, (∀ P e, P.IsHomogeneous e → aeval m P = 0 → (map σ P, e) ∈ T → aeval m (map σ P) = 0) → ∀ P e, P.IsHomogeneous e → aeval m P = 0 → aeval m (map σ P) = 0 := by
  have f : ∀ P : MvPolynomial I k, (Set.range fun σ : k →+* k => map σ P).Finite := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨n, n0, e⟩ := h c
      refine (((Polynomial.X ^ p ^ n - Polynomial.X : Polynomial k).rootSet_finite k).image C).subset ?_
      rintro _ ⟨σ, rfl⟩
      exact ⟨σ c, Polynomial.mem_rootSet.2 ⟨FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow n0 hp.one_lt), by simp [← map_pow, e]⟩, (map_C σ c).symm⟩
    | add P P' i j =>
      refine (i.add j).subset ?_
      rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_add _ _ _).symm⟩
    | mul_X P n i =>
      refine (i.image (· * X n)).subset ?_
      rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, by simp⟩
  obtain ⟨G, g1, g2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial I k) {P : MvPolynomial I k | (∃ e, P.IsHomogeneous e) ∧ aeval m P = 0}).1 (IsNoetherian.noetherian _)
  choose! d hd using fun P (o : P ∈ G) => (g1 o).1
  refine ⟨⋃ P ∈ G, (·, d P) '' Set.range fun σ : k →+* k => map σ P, G.finite_toSet.biUnion fun P _ => (f P).image _, fun σ o P e i j => ?_⟩
  exact (g2.le.trans (Submodule.span_le.2 fun Q q => o Q _ (hd Q q) (g1 q).2 (Set.mem_biUnion q ⟨_, ⟨σ, rfl⟩, rfl⟩)) :
    _ ≤ RingHom.ker ((aeval m : _ →ₐ[k] E).toRingHom.comp (map σ))) (Submodule.subset_span ⟨⟨e, i⟩, j⟩)
open PowerSeries in
theorem p5_sub {F k : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : ∀ U : OpenSubgroup F, Finite {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l}) (V : OpenSubgroup F) (N : ℕ) :
    ∃ U ≤ V, ∀ χ : V.toSubgroup →* k⟦X⟧, (∀ n, ∀ᶠ γ in 𝓝 1, X ^ n ∣ χ γ - 1) → (∀ γ, constantCoeff (χ γ) = 1) → ∀ γ, γ.1 ∈ U → X ^ (N + 1) ∣ χ γ - 1 := by
  induction N with
  | zero => exact ⟨V, le_rfl, fun χ _ o γ _ => by simp [X_dvd_iff, o]⟩
  | succ N ih =>
    obtain ⟨U, u, i⟩ := ih
    have := h U
    let _ := ZMod.algebra k p
    refine ⟨⟨(⨅ l : {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l}, l.1.ker).map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ ?_⟩,
      fun _ m => u (Subgroup.map_subtype_le _ m), fun χ c o γ ⟨δ, d, e⟩ => ?_⟩
    · rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun l => l.2 {1}
    let j : U.toSubgroup →* V.toSubgroup := Subgroup.inclusion u
    obtain rfl : j δ = γ := Subtype.ext e
    have i := fun γ => i χ c o (j γ) γ.2
    refine X_pow_dvd_iff.2 fun n l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (X_pow_dvd_iff.1 (i δ) n) ?_
    rintro rfl
    refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun φ => ?_
    let t : U.toSubgroup →* Multiplicative (ZMod p) := .mk' (fun γ => .ofAdd (φ (coeff (N + 1) (χ (j γ) - 1)))) fun a b => by
      have := mul_dvd_mul (i a) (i b)
      rw [← pow_add] at this
      have := X_pow_dvd_iff.1 this (N + 1) (by omega)
      rw [← ofAdd_add, ← map_add, ← map_add, ← add_zero (coeff _ (_ + _)), ← this, ← map_add, map_mul, map_mul]
      congr 3
      ring
    have jc : Continuous j := continuous_subtype_val.subtype_mk _
    refine congrArg Multiplicative.toAdd (Subgroup.mem_iInf.1 d ⟨t, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩)
    refine (((jc.comp (continuous_const_mul g⁻¹)).tendsto' g 1 (by simp)).eventually (c (N + 2))).mono fun y e => ?_
    rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact congrArg Multiplicative.ofAdd ((congrArg φ (X_pow_dvd_iff.1 e _ (by omega))).trans φ.map_zero)
end ProPGrothendieck.CurveTowers.S
