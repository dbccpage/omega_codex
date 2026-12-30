import Gln.ForMathlib.CommutativeAlgebra.Affine.Domain
import Gln.ForMathlib.Elimination.Ideal.Cramer
import Gln.ForMathlib.Elimination.Variety.Noether
import Gln.ForMathlib.Field.Point.Specialization

open MvPolynomial Set

variable {k L ι κ τ : Type*} [Field k] [Field L] [Algebra k L] [Fintype κ]

namespace Size

variable {F : Set (MvPolynomial κ k)} {φ : ι → MvPolynomial κ k} {S : Set k} {σ : GrowthScale}
    {s g : ℕ}

theorem exists_mem_smallPolysOver_aeval_eq_zero [Fintype ι] (card : Fintype.card κ ≤ σ.dim s)
    (card_eq : Fintype.card ι = Fintype.card κ + 1) (hφ : ∀ i, φ i ∈ smallPolysOver (σ s) S κ) :
    ∃ R ∈ smallPolysOver (σ (s + 8)) S ι, R ≠ 0 ∧ aeval φ R = 0 := by
  obtain ⟨W, ne, degree, root⟩ :=
    perron_exists_relation_totalDegree_le (σ.one_le s) (totalDegree_le_of_mem_smallPolysOver <|
      hφ ·) card_eq
  have few : Fintype.card ι ≤ σ.dim (s + 1) :=
    card_eq ▸ σ.add_le_dim card (one_le_two.trans (σ.two_le_dim s))
  replace degree : W.totalDegree ≤ σ (s + 2) :=
    degree.trans (σ.mul_le (card_eq ▸ σ.le_size_of_le_dim few le_rfl)
      (σ.pow_le_size_succ_of_le_dim le_rfl card))
  replace few : Fintype.card ι ≤ σ.dim (s + 2) := σ.le_dim_of_level_le few (s + 1).le_succ
  have values (m) (hm : m ∈ W.support) :
      aeval φ (monomial m (1 : k)) ∈ smallPolysOver (σ (s + 4)) S κ :=
    mem_smallPolyValues_trans (aeval_monomial_mem_smallPolyValues subset_rfl degree hm)
      (range_subset_iff.2 fun i ↦ mem_smallPolyValues_of_le (hφ i) le_self_add)
  have cramer : HasSmallLinearRelations (σ (s + 4)) (smallPolyValues (σ (s + 6)) S)
      (smallPolysOver (σ (s + 4)) S κ) :=
    hasSmallLinearRelations_smallPolysOver (σ.two_mul_sq_le _)
  have spanned : W ∈ Submodule.span k
      {R ∈ smallPolysOver (σ (s + 8)) S ι | R.support ⊆ W.support ∧ aeval φ R = 0} :=
    cramer.mem_span_smallPolysOver (L := (aeval φ).toLinearMap) (by omega) few degree values root
  obtain ⟨R, ⟨small, -, zero⟩, R_ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span spanned .id ne
  exact ⟨R, small, R_ne, zero⟩

theorem finrank_span_le_pow (deg : ∀ f ∈ F, f.totalDegree ≤ g) :
    Module.Finite k (Submodule.span k F) ∧ Module.finrank k (Submodule.span k F) ≤
      (g + 1) ^ Fintype.card κ := by
  have le : Submodule.span k F ≤ restrictTotalDegree κ k g :=
    Submodule.span_le.2 fun f hf ↦ (mem_restrictTotalDegree ..).2 (deg f hf)
  refine ⟨Submodule.finiteDimensional_of_le le, ?_⟩
  grw [Submodule.finrank_mono le, finrank_restrictTotalDegree, Nat.choose_add_le_add_one_pow]

theorem exists_span_range_eq (deg : ∀ f ∈ F, f.totalDegree ≤ g) : ∃ r ≤ (g + 1) ^ Fintype.card κ,
    ∃ f : Fin r → MvPolynomial κ k, (∀ j, f j ∈ F) ∧ Ideal.span (range f) = Ideal.span F := by
  obtain ⟨_, few⟩ := finrank_span_le_pow deg
  obtain ⟨f, mem, spans, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k F
  refine ⟨_, few, f, mem, ?_⟩
  rw [Ideal.span, ← Submodule.span_span_of_tower k, spans, Submodule.span_span_of_tower, Ideal.span]

theorem exists_eq_X_pow_mul {R : Type*} [CommRing R] {S : Set R} {W : MvPolynomial (Option τ) R}
    (hW : W ∈ smallPolysOver g S (Option τ)) (ne : W ≠ 0) : ∃ Q ∈ smallPolysOver g S τ, Q ≠ 0 ∧
      ∃ n : ℕ, ∃ U, W = X none ^ n * (X none * U + rename some Q) := by
  let e := optionEquivLeft R τ
  have small : e W ∈ smallPolyValues g (insert .X (.C '' (C '' S ∪ range X))) := by
    refine map_mem_smallPolyValues _ ?_ hW
    rintro _ (⟨c, hc, rfl⟩ | ⟨_ | i, rfl⟩) <;> simp [e, *]
  obtain ⟨n, V, eq, V_ne⟩ : ∃ n : ℕ, ∃ V, e W = .X ^ n * V ∧ V.coeff 0 ≠ 0 :=
    ⟨_, by simpa [Polynomial.X_dvd_iff] using
      (e W).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (by simpa) 0⟩
  have coeff_mem : V.coeff 0 ∈ smallPolysOver g S τ := by
    simpa [eq, Polynomial.coeff_X_pow_mul'] using! polynomial_coeff_mem_smallPolyValues small n
  exact ⟨V.coeff 0, coeff_mem, V_ne, n, e.symm V.divX, calc W
    _ = e.symm (.X ^ n * (.X * V.divX + .C (V.coeff 0))) := by simp [← eq]
    _ = _ := by simp [e, optionEquivLeft_symm_apply, -Polynomial.X_mul_divX_add]⟩

section Relation

variable [Fintype τ] (card : Fintype.card κ ≤ σ.dim s) {l : List (MvPolynomial κ k)}
  (hl : ∀ f ∈ l, f ∈ smallPolysOver (σ s) S κ)
  (card_eq : Fintype.card τ + l.length = Fintype.card κ + 1)
include card hl card_eq

theorem exists_forall_isIteratedSection {t : τ → MvPolynomial κ k}
    (ht : ∀ i, t i ∈ smallPolysOver (σ s) S κ) : ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧
      ∀ q : Ideal _, q.IsIteratedSection l → aeval t Δ ∈ q := by
  induction l generalizing τ with
  | nil =>
    obtain ⟨W, small, ne, root⟩ := exists_mem_smallPolysOver_aeval_eq_zero card card_eq ht
    exact ⟨W, small, ne, fun q _ ↦ mem_of_eq_of_mem root q.zero_mem⟩
  | cons f l ih =>
  obtain ⟨hf, hl⟩ := List.forall_mem_cons.1 hl
  obtain ⟨W, small, ne, vanishes⟩ :=
    ih hl (by simpa [add_assoc, add_comm 1]) (t := (Option.elim · f t)) (Option.rec hf ht)
  obtain ⟨Q, Q_small, Q_ne, n, U, rfl⟩ := exists_eq_X_pow_mul small ne
  refine ⟨Q, Q_small, Q_ne, fun q (.cons (p := p) cut prime le notMem mem) ↦ ?_⟩
  let u := aeval (·.elim f t) U
  have product : f ^ n * (f * u + aeval t Q) ∈ p := by
    simpa [aeval_rename, -aeval_eq_bind₁] using! vanishes p cut
  have quotient : f * u + aeval t Q ∈ p :=
    (prime.mem_or_mem product).resolve_left (mt (prime.mem_of_pow_mem n) notMem)
  exact (q.add_mem_iff_right (q.mul_mem_right u mem)).1 (le quotient)

variable (L) in
theorem exists_forall_aeval_comp_eq_zero (e : τ → κ) : ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧
    ∀ w : κ → L, (RingHom.ker (aeval w)).IsIteratedSection l → aeval (w ∘ e) Δ = 0 := by
  obtain ⟨Δ, small, ne, vanishes⟩ := exists_forall_isIteratedSection card hl card_eq (t := X ∘ e)
    fun _ ↦ mem_smallPolyValues_of_mem (by simp)
  refine ⟨Δ, small, ne, fun w cut ↦ ?_⟩
  simpa [comp_aeval_apply, -aeval_eq_bind₁] using! vanishes _ cut

end Relation

omit [Fintype κ] in
theorem exists_isIteratedSection_of_mem_smallRoots {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] {w : κ → A} (ρ : κ → ℕ) (U : Finset κ)
    (roots : ∀ i ∈ U, w i ∈ smallRoots g (algebraMap k A '' S ∪ w '' {j | ρ j < ρ i})) :
    ∃ l : List (MvPolynomial κ k), l.length = U.card ∧ (∀ f ∈ l, f ∈ smallPolysOver g S κ) ∧
      (RingHom.ker (aeval w)).IsIteratedSection l := by
  classical
  induction U using Finset.induction_on_max_value ρ generalizing A with
  | empty => exact ⟨[], rfl, by simp, .nil _⟩
  | insert i U notMem largest ih =>
  let w' := Function.update (Polynomial.C ∘ w) i .X
  let S' := algebraMap k (Polynomial A) '' S
  have lower {j} (le : ρ j ≤ ρ i) :
      .C '' (algebraMap k A '' S ∪ w '' {m | ρ m < ρ j}) = S' ∪ w' '' {m | ρ m < ρ j} := by
    rw [image_union, image_image, image_image]
    exact congrArg _ (image_congr (by grind))
  have others (j) (hj : j ∈ U) : w' j ∈ smallRoots g (S' ∪ w' '' {m | ρ m < ρ j}) := by
    rw [← lower (largest j hj), show w' j = .C (w j) by grind]
    exact (map_mem_smallRoots_iff Polynomial.C_injective).2 (roots j (by simp [hj]))
  obtain ⟨l, length, small, cut : (RingHom.ker (aeval w')).IsIteratedSection l⟩ := ih others
  obtain ⟨P, hP, ne, root⟩ := roots i (by simp)
  have P_mem : P ∈ smallPolyValues g (S' ∪ range w') := by
    refine smallPolyValues_mono le_rfl (insert_subset ?_ ?_) hP
    · exact .inr ⟨i, by simp [w']⟩
    · grw [lower le_rfl, image_subset_range w']
  obtain ⟨f, hf, rfl : aeval w' f = P⟩ := mem_smallPolyValues_iff_exists_aeval.1 P_mem
  have value (Q : MvPolynomial κ k) : aeval w Q = (aeval w' Q).eval (w i) := by
    simpa [w', Function.apply_update fun _ ↦ Polynomial.eval (w i)] using
      (comp_aeval_apply w' ((Polynomial.aeval (R := A) (w i)).restrictScalars k) Q).symm
  have le : RingHom.ker (aeval (R := k) w') ≤ RingHom.ker (aeval w) := fun Q ↦ by
    simp +contextual [value]
  exact ⟨f :: l, by simp [length, notMem], List.forall_mem_cons.2 ⟨hf, small⟩,
    cut.cons (RingHom.ker_isPrime _) le ne ((value f).trans root)⟩

variable {w : κ → L} {T : Set κ} [Fintype T]
  (algebraic : ∀ i, IsAlgebraic (Algebra.adjoin k (range fun j : T ↦ w j)) (w i))
include algebraic

theorem _root_.MvPolynomial.card_le_card_add_height_ker :
    Fintype.card κ ≤ Fintype.card T + (RingHom.ker (aeval (R := k) w)).height := by
  classical
  let S' := algebraMap k L '' univ
  have equation (i) : ∃ g, w i ∈ smallRoots g (S' ∪ w '' T) := by
    refine exists_mem_smallRoots ?_
    rw [show S' = _ from image_univ, image_eq_range, ← Algebra.adjoin_eq_ring_closure]
    exact algebraic i
  choose g root using equation
  let ρ : κ → ℕ := Tᶜ.indicator 1
  have roots (i) (hi : i ∈ T.toFinsetᶜ) :
      w i ∈ smallRoots (Finset.univ.sup g) (S' ∪ w '' {j | ρ j < ρ i}) :=
    have lower : T ⊆ {j | ρ j < ρ i} := by simp_all [ρ]
    smallRoots_mono (Finset.le_sup (Finset.mem_univ i)) (by grw [← lower]) (root i)
  obtain ⟨l, length, -, cut⟩ := exists_isIteratedSection_of_mem_smallRoots ρ _ roots
  grw [← cut.length_le_height (RingHom.ker_isPrime _), length, ← toFinset_card, ← Nat.cast_add,
    Finset.card_add_card_compl]

theorem exists_isIteratedSection_of_mem_minimalPrimes {f : ι → MvPolynomial κ k}
    (minimal : RingHom.ker (aeval w) ∈ (Ideal.span (range f)).minimalPrimes) :
    ∃ l : List ι, Fintype.card T + l.length = Fintype.card κ ∧
      (RingHom.ker (aeval w)).IsIteratedSection (l.map f) := by
  let q : PrimeSpectrum (MvPolynomial κ k) := ⟨RingHom.ker (aeval w), RingHom.ker_isPrime _⟩
  have long : (Fintype.card κ - Fintype.card T : ℕ) ≤ Order.height q := by
    simpa [← q.height_eq_orderHeight, add_comm] using card_le_card_add_height_ker algebraic
  obtain ⟨p, last, length⟩ := Order.exists_series_of_le_height q long
  obtain ⟨l, same, cut⟩ := p.exists_isIteratedSection (l := []) (by rwa [last]) (.nil _)
  exact ⟨l, by grind [set_fintype_card_le_univ T], by rwa [last] at cut⟩

end Size

theorem krull_principal_ideal {k L Ω ι : Type} [Field k] [Field L] [Field Ω] [Algebra k L]
    [Algebra k Ω] [Fintype ι]
    {w : ι → Ω} {u : ι → L} {f : MvPolynomial ι k}
    (minimal : RingHom.ker (aeval u) ∈ (RingHom.ker (aeval w) ⊔ .span {f}).minimalPrimes) :
    pointDim k w ≤ pointDim k u + 1 := by
  classical
  have := RingHom.ker_isPrime (aeval (R := k) w)
  let A := MvPolynomial ι k ⧸ RingHom.ker (aeval (R := k) w)
  obtain ⟨n, g, injective, finite : g.toRingHom.Finite⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  algebraize [g.toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective R A).2 injective
  let χ : A →ₐ[k] L := Ideal.Quotient.liftₐ _ (aeval u) (le_sup_left.trans minimal.le)
  have height : (RingHom.ker χ).height ≤ 1 := by
    convert Ideal.map_height_le_one_of_mem_minimalPrimes minimal using 2
    exact Ideal.ker_quotient_lift ..
  let v := χ.comp g ∘ X
  obtain ⟨T, dim_v, -, algebraic⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := k) v
  simp only [IntermediateField.isAlgebraic_adjoin_iff] at algebraic
  have := RingHom.ker_isPrime χ
  have := RingHom.ker_isPrime (aeval (R := k) v)
  have : (RingHom.ker χ).LiesOver (RingHom.ker (aeval (R := k) v)) :=
    ⟨by rw [← aeval_unique]; rfl⟩
  have height_v : (RingHom.ker (aeval (R := k) v)).height ≤ 1 := by
    grw [← height, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (RingHom.ker (aeval (R := k) v)) (RingHom.ker χ), ← le_self_add]
  have codim : (n : ℕ∞) ≤ pointDim k v + 1 := by
    grw [← height_v]
    simpa [dim_v] using card_le_card_add_height_ker (w := v) (T := T) algebraic
  have dim_w : (pointDim k w : Cardinal) = n := by
    rw [← trdeg_algebraAdjoin_eq_pointDim, Algebra.adjoin_range_eq_range_aeval,
      ← (Ideal.quotientKerEquivRange _).trdeg_eq, ← trdeg_add_eq k R]
    simp [R, trdeg_eq_zero]
  have dim_u : pointDim k v ≤ pointDim k u := pointDim_le_of_isAlgebraic fun i ↦ by
    obtain ⟨P, eq⟩ := Ideal.Quotient.mk_surjective (g (X i))
    have value : v i = aeval u P := by simpa using! congr(χ $eq).symm
    have mem : v i ∈ IntermediateField.adjoin k (range u) :=
      (IntermediateField.mem_adjoin_range_iff ..).2 ⟨P, 1, by simpa⟩
    exact isAlgebraic_algebraMap (⟨v i, mem⟩ : IntermediateField.adjoin k (range u))
  calc pointDim k w = n := mod_cast dim_w
    _ ≤ pointDim k v + 1 := mod_cast codim
    _ ≤ pointDim k u + 1 := by grw [dim_u]
