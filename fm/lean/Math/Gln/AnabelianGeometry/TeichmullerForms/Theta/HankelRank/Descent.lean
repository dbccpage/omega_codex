import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Components

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Components
open MeasureTheory Filter Topology Nil

open Polynomial in
theorem exists_eq_of_finite_orbit (σ : Embedding) {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → τ z ∈ s) : ∃ x, σ x = z := by
  let _ := σ.hom.toAlgebra
  by_contra hz
  have inj {w : ℂ} (hw : ¬ ∃ x, σ x = w) : Function.Injective (aeval (R := Qbar) w) :=
    transcendental_iff_injective.1 fun ha => hw (minpoly.mem_range_of_degree_eq_one Qbar w
      (IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible ha.isIntegral)))
  have := Prym.Embeddings.countable_qbar
  have : Countable Qbar[X] :=
    Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  refine Set.infinite_of_injective_forall_mem ((add_right_injective z).comp Nat.cast_injective) (fun n => ?_) hs
  obtain ⟨τ, hτ⟩ := Prym.Embeddings.exists_conj (aeval (R := Qbar) z).toRingHom
    (aeval (R := Qbar) (z + n)).toRingHom (inj hz) (inj fun ⟨x, hx⟩ => hz ⟨x - n, by simp [hx]⟩)
  convert h τ fun x => show τ (algebraMap Qbar ℂ x) = algebraMap Qbar ℂ x by simpa using hτ (C x)
  simpa using (hτ X).symm

variable {p : ℕ} [Fact p.Prime] {U ι κ : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [Fintype ι]
  [Fintype κ] {h : U → Qbar} {ξ : κ → U → Qbar}

variable (p) in
def IsCentralRatio (P Q : U → ℂ) : Prop :=
  ∀ (ω : Curvature p U) y, Q y * component ω P y = P y * component ω Q y

theorem isCentralRatio_of_isNilsequence {ω : Curvature p U} {P Q : U → ℂ} (hP : IsNilsequence ω P)
    (hQ : IsNilsequence ω Q) : IsCentralRatio p P Q := fun η y => by
  obtain rfl | h := eq_or_ne η ω
  · rw [hP.component_self, hQ.component_self, mul_comm]
  · simp [hP.component_of_ne h, hQ.component_of_ne h]

theorem isCentralRatio_iff {X : κ → U → ℂ} {Y : ι → U → ℂ} {C₀ : U → ℂ} {C : ι → κ → U → ℂ}
    (hX : ∀ l, IsNil p (X l)) (hY : ∀ k, IsNil p (Y k))
    (hi : ∀ᶠ y in conull U, ∀ c : κ → ℂ, (∀ ω : Curvature p U, ∑ l, c l * component ω (X l) y = 0) → c = 0)
    (h0 : ∀ᶠ y in conull U, C₀ y ≠ 0)
    (hC : ∀ k (ω : Curvature p U) y, C₀ y * component ω (Y k) y = ∑ l, C k l y * component ω (X l) y)
    (a : ι → ℂ) (b : κ → ℂ) : IsCentralRatio p (fun y => ∑ k, a k * Y k y) (fun y => ∑ l, b l * X l y) ↔
      ∀ l, ∀ᶠ y in conull U,
        (∑ l, b l * X l y) * (∑ k, a k * C k l y) - C₀ y * (∑ k, a k * Y k y) * b l = 0 := by
  have key (ω : Curvature p U) (y) (P Q : ℂ) :
      ∑ l, (Q * (∑ k, a k * C k l y) - C₀ y * P * b l) * component ω (X l) y = C₀ y *
        (Q * component ω (fun y => ∑ k, a k * Y k y) y - P * component ω (fun y => ∑ l, b l * X l y) y) := by
    simp only [component_sum_mul hX, component_sum_mul hY, mul_sub, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm (C₀ y) Q, mul_left_comm (C₀ y) (a _), hC]
    rw [Finset.sum_comm]
  refine ⟨fun h => eventually_all.1 <| hi.mono fun y hi => congrFun <| hi _ fun ω => ?_, fun h ω => ?_⟩
  · rw [key, h ω y, sub_self, mul_zero]
  refine congrFun <| eq_of_tendsto_sub ((isNil_sum_mul hX _ _).mul (isNilsequence_component ω _).isNil)
    ((isNil_sum_mul hY _ _).mul (isNilsequence_component ω _).isNil) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [eventually_all.2 h, h0] with y h h0
  rw [← mul_eq_zero_iff_left h0, ← key]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (h l) _

theorem exists_equiv_of_sum_eq {σ : Embedding} {S : Finset (Curvature p U)} (hS : ∀ ω ∈ S, part h σ ω ≠ 0)
    (hι : Fintype.card ι ≤ S.card) {η : ι → Curvature p U} {F : ι → U → ℂ}
    (hF : ∀ i, IsNilsequence (η i) (F i)) (e : ∀ y, ∑ i, F i y = ∑ ω ∈ S, part h σ ω y) :
    ∃ e : ι ≃ S, ∀ i y, F i y = part h σ (e i).1 y := by
  classical
  have hω (ω : S) (y) : part h σ ω.1 y = ∑ i with η i = ω, F i y := by
    rw [← congrFun (isComponent_sum hF .univ ω).eq y, ← one_mul (part h σ ω.1 y),
      ← component_combination (a := fun _ => 1) ω.2]
    exact congrArg (component ω.1 · y) (funext fun y => by simp [combination, e])
  have (ω : S) : ∃ i, η i = ω := by
    by_contra! h
    exact hS ω ω.2 (funext fun y => by simp [hω, h])
  choose k hk using this
  have hb : k.Bijective := Function.Injective.bijective_of_nat_card_le
    (fun ω ω' h => Subtype.ext (by rw [← hk, h, hk])) (by simpa)
  refine ⟨(Equiv.ofBijective k hb).symm, hb.2.forall.2 fun ω y => ?_⟩
  rw [Equiv.ofBijective_symm_apply_apply, hω, Finset.sum_filter, ← hb.sum_comp]
  simp only [hk, Subtype.val_inj, Fintype.sum_ite_eq']

theorem tendsto_sum_mul_sub {σ : Embedding} {f : ι → U → Qbar} {G : ι → U → ℂ}
    (hG : ∀ i, HasNilLimit p σ (f i) (G i)) (c : ι → ℂ) :
    Tendsto (fun y => ∑ i, c i * σ (f i y) - ∑ i, c i * G i y) (conull U) (𝓝 0) := by
  simpa [mul_sub] using tendsto_finsetSum .univ fun i _ => Tendsto.const_mul (c i) (hG i).2

variable [FiniteDimensional ℚ_[p] U]

theorem exists_isNilsequence_of_isCentralRatio {F : U → ℂ} (hF : IsNil p F) (hc : Continuous F) {u : ℕ → U}
    (hu : DenseRange u) (h : ∀ n, IsCentralRatio p (fun y => F (y + u n)) F) :
    ∃ ω : Curvature p U, IsNilsequence ω F := by
  by_cases! h0 : ∀ (ω : Curvature p U) y, component ω F y = 0
  · exact ⟨0, hF.eq_of_component (isNilsequence_zero 0).isNil (fun ω =>
      (funext (h0 ω)).trans (isNilsequence_zero ω).component_self.symm) ▸ isNilsequence_zero 0⟩
  obtain ⟨ω, y, hy⟩ := h0
  have hω := isNilsequence_component ω F
  have := hω.uniformContinuous.continuous
  have e (a : U) : F y * component ω F (y + a) = F (y + a) * component ω F y :=
    hu.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun n => by
      simpa only [component_translate hF.isAlmostNil] using h n ω y
  refine ⟨ω, ?_⟩
  convert hω.const_mul (F y / component ω F y) with z
  rw [div_mul_eq_mul_div, eq_div_iff hy]
  simpa using (e (z - y)).symm

theorem ae_sum_eq_zero {f : ι → U → Qbar} (hf : ∀ i, IsFraction p (f i)) :
    ∀ᵐ σ : Embedding, ∀ {G : ι → U → ℂ} (c : ι → ℂ), (∀ i, HasNilLimit p σ (f i) (G i)) →
      (∃ᶠ y in conull U, ∑ i, c i * G i y = 0) → ∀ᶠ y in conull U, ∑ i, c i * σ (f i y) = 0 := by
  obtain ⟨J, k, hk, hs, hi⟩ := exists_linearIndependent' Qbar fun i => (f i : Germ (conull U) Qbar)
  have := Fintype.ofInjective k hk
  have hsum (q : J → Qbar) :
      ∑ j, q j • (f (k j) : Germ (conull U) Qbar) = .ofFun fun y => ∑ j, q j * f (k j) y :=
    (map_sum (Germ.coeAddHom (conull U)) (fun j => q j • f (k j)) _).symm.trans
      (congrArg _ (Finset.sum_fn _ _))
  choose m hm using fun i =>
    (Submodule.mem_span_range_iff_exists_fun Qbar).1 (hs.ge (Submodule.subset_span ⟨i, rfl⟩))
  filter_upwards [not_frequently.1 <| mt (IsFraction.exists_relation_of_complex fun j => hf (k j))
    fun ⟨q, hq, e⟩ => hq <| funext <| Fintype.linearIndependent_iff.1 hi q <| (hsum q).trans (Germ.coe_eq.2 e)]
    with σ hσ G c hG h0
  have e : ∀ᶠ y in conull U, ∑ j, (∑ i, c i * σ (m i j)) * σ (f (k j) y) = ∑ i, c i * σ (f i y) := by
    filter_upwards [eventually_all.2 fun i => Germ.coe_eq.1 ((hsum (m i)).symm.trans (hm i))] with y hy
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← map_mul, ← map_sum, hy]
  have this (j) : ∑ i, c i * σ (m i j) = 0 := by_contra fun h =>
    hσ ⟨fun j => ∑ i, c i * σ (m i j), _, Function.ne_iff.2 ⟨j, h⟩, tendsto_sum_mul_sub hG c,
      (h0.and_eventually e).mono fun y h => by rw [h.1, h.2, sub_zero]⟩
  exact e.mono fun y e => by simp [← e, this]

open MvPolynomial in
theorem ae_eval₂_eq_zero {f : ι → U → Qbar} (hf : ∀ i, IsFraction p (f i)) :
    ∀ᵐ σ : Embedding, ∀ (σ' : Embedding) (τ : ℂ ≃+* ℂ) (G G' : ι → U → ℂ), (∀ x, τ (σ x) = σ' x) →
      (∀ i, HasNilLimit p σ (f i) (G i)) → (∀ i, HasNilLimit p σ' (f i) (G' i)) → ∀ P : MvPolynomial ι ℂ,
        (∃ᶠ y in conull U, P.eval (G · y) = 0) → ∀ y, P.eval₂ (τ : ℂ →+* ℂ) (G' · y) = 0 := by
  filter_upwards [ae_all_iff.2 fun s : Finset (ι →₀ ℕ) =>
    ae_sum_eq_zero fun d : s => IsFraction.eval hf (monomial d.1 1)] with σ hσ σ' τ G G' hτ hG hG' P h0 y
  have e (τ : ℂ →+* ℂ) (σ : Embedding) (v : ι → ℂ) :
      P.eval₂ τ v = ∑ d : P.support, τ (P.coeff d) * (monomial d.1 1).eval₂ σ.hom v := by
    rw [eval₂_eq, ← Finset.sum_coe_sort]
    simp only [eval₂_monomial, map_one, one_mul, Finsupp.prod]
  have h0 := hσ P.support (P.coeff ·) (fun _ => .eval hG _) (h0.mono fun _ => (e (.id ℂ) σ _).symm.trans)
  have hG' (d : P.support) := HasNilLimit.eval hG' (monomial d.1 1)
  refine (e τ σ' _).trans <| (isNil_sum_mul (fun d => (hG' d).1) _ _).mem_of_tendsto
    (tendsto_sum_mul_sub hG' _) (isClosed_singleton (x := 0)) (h0.mono fun y h => ?_) y
  simpa only [map_sum, map_mul, map_zero, hτ] using! congrArg τ h

theorem exists_sum_component_eq_zero [DecidableEq ι] {f : ι → U → Qbar} (hr : HasRelation f fun _ => ())
    (hf : ∀ l, IsFraction p (f l)) {G : Embedding → ι → U → ℂ} (hG : ∀ᵐ σ, ∀ l, HasNilLimit p σ (f l) (G σ l)) :
    ∃ c : ι → U → Qbar, (∀ l, IsFraction p (c l)) ∧ ∀ᵐ σ, ∃ C : ι → U → ℂ,
      (∀ l, HasNilLimit p σ (c l) (C l)) ∧ (∃ l, ∀ᶠ y in conull U, C l y ≠ 0) ∧
        ∀ (ω : Curvature p U) y, ∑ l, C l y * component ω (G σ l) y = 0 := by
  obtain ⟨L, ⟨k, hk⟩, hL⟩ := hr.exists_expansion hf (hG.mono fun _ h => ⟨_, h⟩).frequently
  obtain ⟨s, c, hs, hc, h0, he⟩ := hL k hk 1 rfl
  refine ⟨fun l y => if l ∈ L then c l y else 0,
    fun l => by by_cases h : l ∈ L <;> simp [h, hc, isFraction_const], ?_⟩
  filter_upwards [hG, (hc k).ae_limit_ne_zero h0] with σ hG h0
  obtain ⟨C, hC, he⟩ := he σ _ hG
  refine ⟨fun l y => if l ∈ L then C l y else 0, fun l => by by_cases h : l ∈ L <;> simp [h, hC, HasNilLimit.zero],
    ⟨k, by simpa [hk] using h0 _ (hC k).2⟩, fun ω y => ?_⟩
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← L.add_sum_erase _ hk, he]
  simp [hs _ rfl]

section basis
variable {S : Embedding → Finset (Curvature p U)} {X : Embedding → κ → U → ℂ}
  (hξ : ∀ l, IsFraction p (ξ l)) (hX : ∀ᵐ σ, IsBasisAt h ξ σ (S σ) (X σ))
include hξ hX

theorem ae_independent : ∀ᵐ σ, ∀ᶠ y in conull U, ∀ c : κ → ℂ,
    (∀ ω : Curvature p U, ∑ l, c l * component ω (X σ l) y = 0) → c = 0 := by
  filter_upwards [hX, ae_eval₂_eq_zero hξ] with σ hX hσ
  refine ((S σ).eventually_all.2 fun ω hω => not_frequently.1 fun h0 => (hX.mem_iff ω).1 hω ?_).mono
    fun y hy c => hX.eq_zero_of_component hy
  obtain ⟨b, hb⟩ := hX.exists_eq_part hω
  simpa [hb, funext_iff] using hσ σ (.refl ℂ) _ _ (fun _ => rfl) hX.hasNilLimit hX.hasNilLimit
    (∑ l, .C (b l) * .X l) (by simpa [hb] using h0)

theorem exists_coefficients {f : U → Qbar} (hf : IsFraction p f) {Y : Embedding → U → ℂ}
    (hY : ∀ᵐ σ, HasNilLimit p σ f (Y σ) ∧ ∀ y, Y σ y = ∑ ω ∈ S σ, component ω (Y σ) y) :
    ∃ (c₀ : U → Qbar) (c : κ → U → Qbar), IsFraction p c₀ ∧ (∀ l, IsFraction p (c l)) ∧
      ∀ᵐ σ, ∃ (C₀ : U → ℂ) (C : κ → U → ℂ), HasNilLimit p σ c₀ C₀ ∧ (∀ l, HasNilLimit p σ (c l) (C l)) ∧
        (∀ᶠ y in conull U, C₀ y ≠ 0) ∧
          ∀ (ω : Curvature p U) y, C₀ y * component ω (Y σ) y = ∑ l, C l y * component ω (X σ l) y := by
  classical
  have hf : ∀ l : Option κ, IsFraction p (l.elim f ξ) := Option.forall.2 ⟨hf, hξ⟩
  have hr := hasRelation_of_card_lt hf (fun _ => ()) <| (hX.and hY).frequently.mono fun σ ⟨hX, hY, e⟩ =>
    ⟨S σ, fun ω l => component ω (l.elim (Y σ) (X σ)), by simp [hX.card_eq],
      fun ω _ _ => isNilsequence_component ω _,
      Option.forall.2 ⟨hY.congr e, fun l => (hX.hasNilLimit l).congr (hX.eq_sum_component l)⟩⟩
  obtain ⟨c, hc, hσ⟩ := exists_sum_component_eq_zero (G := fun σ l => l.elim (Y σ) (X σ)) hr hf <|
    (hX.and hY).mono fun σ h => Option.forall.2 ⟨h.2.1, h.1.hasNilLimit⟩
  refine ⟨_, _, (hc none).neg, fun l => hc (some l), ?_⟩
  filter_upwards [hσ, ae_independent hξ hX] with σ ⟨C, hC, ⟨l, hl⟩, e⟩ hi
  simp only [Fintype.sum_option, Option.elim] at e
  refine ⟨_, _, (hC none).neg, fun l => hC (some l), ?_, fun ω y => by linear_combination -e ω y⟩
  filter_upwards [hl, hi] with y hl hi h0
  rw [neg_eq_zero] at h0
  cases l with
  | none => exact hl h0
  | some l => exact hl (congrFun (hi (fun l => C (some l) y) fun ω => by simpa [h0] using e ω y) l)

theorem eventually_isCentralRatio {f : ι → U → Qbar} (hf : ∀ k, IsFraction p (f k)) {Y : Embedding → ι → U → ℂ}
    (hY : ∀ k, ∀ᵐ σ, HasNilLimit p σ (f k) (Y σ k) ∧ ∀ y, Y σ k y = ∑ ω ∈ S σ, component ω (Y σ k) y) :
    ∀ᶠ σ : Embedding × Embedding in ae volume ×ˢ ae volume, ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ.1 x) = σ.2 x) →
      ∀ (a : ι → ℂ) (b : κ → ℂ),
        IsCentralRatio p (fun y => ∑ k, a k * Y σ.1 k y) (fun y => ∑ l, b l * X σ.1 l y) →
        IsCentralRatio p (fun y => ∑ k, τ (a k) * Y σ.2 k y) fun y => ∑ l, τ (b l) * X σ.2 l y := by
  classical
  choose c₀ c hc₀ hc hσ using fun k => exists_coefficients hξ hX (hf k) (hY k)
  let g : (κ ⊕ ι) ⊕ ι ⊕ ι × κ → U → Qbar := Sum.elim (Sum.elim ξ f) (Sum.elim c₀ fun i => c i.1 i.2)
  let P (a : ι → ℂ) (b : κ → ℂ) (l : κ) : MvPolynomial ((κ ⊕ ι) ⊕ ι ⊕ ι × κ) ℂ :=
    (∑ l, .C (b l) * .X (.inl (.inl l))) *
      (∑ k, .C (a k) * ((∏ k' ∈ Finset.univ.erase k, .X (.inr (.inl k'))) * .X (.inr (.inr (k, l))))) -
        (∏ k, .X (.inr (.inl k))) * (∑ k, .C (a k) * .X (.inl (.inr k))) * .C (b l)
  have key : ∀ᵐ σ, ∃ G : _ → U → ℂ, (∀ i, HasNilLimit p σ (g i) (G i)) ∧ ∀ (a : ι → ℂ) (b : κ → ℂ),
      IsCentralRatio p (fun y => ∑ k, a k * Y σ k y) (fun y => ∑ l, b l * X σ l y) ↔
        ∀ l, ∀ᶠ y in conull U, (P a b l).eval (G · y) = 0 := by
    filter_upwards [hX, ae_independent hξ hX, eventually_all.2 hσ, eventually_all.2 hY] with σ hX hi hσ hY
    choose C₀ C hC₀ hC h0 e using hσ
    refine ⟨Sum.elim (Sum.elim (X σ) (Y σ)) (Sum.elim C₀ fun i => C i.1 i.2),
      by simp [g, hX.hasNilLimit, (hY _).1, hC₀, hC], fun a b => ?_⟩
    refine (isCentralRatio_iff (C₀ := fun y => ∏ k, C₀ k y)
      (C := fun k l y => (∏ k' ∈ Finset.univ.erase k, C₀ k' y) * C k l y) hX.isNil (fun k => (hY k).1.1) hi
      ((eventually_all.2 h0).mono fun _ h => Finset.prod_ne_zero_iff.2 fun k _ => h k)
      (fun k ω y => ?_) a b).trans (by simp [P])
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    simp only [mul_assoc, e, Finset.mul_sum]
  filter_upwards [(key.and (ae_eval₂_eq_zero (p := p) (f := g) (by simp [g, hξ, hf, hc₀, hc]))).prod_mk key]
    with σ ⟨⟨⟨G, hG, e⟩, hσ⟩, G', hG', e'⟩ τ hτ a b h
  refine (e' _ _).2 fun l => .of_forall fun y => ?_
  simpa [P, MvPolynomial.eval₂_prod] using hσ σ.2 τ G G' hτ hG hG' _ ((e a b).1 h l).frequently y

theorem eventually_exists_equiv (hh : IsFraction p h) :
    ∀ᶠ σ : Embedding × Embedding in ae volume ×ˢ ae volume, ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ.1 x) = σ.2 x) →
      ∀ b : S σ.1 → κ → ℂ, (∀ ω y, ∑ l, b ω l * X σ.1 l y = part h σ.1 ω.1 y) →
        ∃ e : S σ.1 ≃ S σ.2, ∀ ω y, ∑ l, τ (b ω l) * X σ.2 l y = part h σ.2 (e ω).1 y := by
  have := FiniteDimensional.proper ℚ_[p] U
  have : CountableInterFilter (ae volume ×ˢ ae volume : Filter (Embedding × Embedding)) :=
    inferInstanceAs (CountableInterFilter (comap _ _ ⊓ comap _ _))
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq U
  have hpure (n : ℕ) := eventually_isCentralRatio hξ hX (fun k => (hξ k).translate (u n))
    (Y := fun σ k y => X σ k (y + u n)) fun k => hX.mono fun σ hX => ⟨(hX.hasNilLimit k).translate _, fun y => by
      simp only [component_translate (hX.isNil k).isAlmostNil, ← hX.eq_sum_component]⟩
  have hf : ∀ l : Option κ, IsFraction p (l.elim h ξ) := Option.forall.2 ⟨hh, hξ⟩
  filter_upwards [eventually_countable_forall.2 hpure, (hX.and (ae_eval₂_eq_zero hf)).prod_mk hX]
    with ⟨σ, σ'⟩ hpure ⟨⟨hX, hσ⟩, hX'⟩ τ hτ b hb
  dsimp only at hpure hX hσ hX' hτ b hb ⊢
  have hc (l) : Continuous (X σ' l) := (continuous_finsetSum _ fun ω _ =>
    (isNilsequence_component ω _).uniformContinuous.continuous).congr fun y => (hX'.eq_sum_component l y).symm
  choose η hη using fun ω : S σ => exists_isNilsequence_of_isCentralRatio
    (isNil_sum_mul hX'.isNil .univ fun l => τ (b ω l)) (by fun_prop) hu fun n => hpure n τ hτ (b ω) (b ω) <| by
      have := isNilsequence_component ω.1 fun y => σ (h y)
      simpa only [hb] using isCentralRatio_of_isNilsequence (this.translate (u n)) this
  refine exists_equiv_of_sum_eq (fun ω => (hX'.mem_iff ω).1) (by simp [hX.card_eq, hX'.card_eq]) hη fun y => ?_
  let G (σ : Embedding) (l : Option κ) := l.elim (fun y => ∑ ω ∈ S σ, part h σ ω y) (X σ)
  have := hσ σ' τ (G σ) (G σ') hτ (Option.forall.2 ⟨hX.hasNilLimit_sum, hX.hasNilLimit⟩)
    (Option.forall.2 ⟨hX'.hasNilLimit_sum, hX'.hasNilLimit⟩) (∑ ω, ∑ l, .C (b ω l) * .X (some l) - .X none)
    (.of_forall fun y => by simp [G, hb, Finset.sum_attach _ (part h σ · y)]) y
  simpa [G, sub_eq_zero] using this

end basis

theorem exists_fractions (hh : IsMoment p h) : ∃ (r : ℕ) (F : Fin r → U → Qbar), (∀ i, IsFraction p (F i)) ∧
    ∀ᵐ σ, ∃ (S : Finset (Curvature p U)) (ω : Fin r ≃ S), (∀ η, η ∈ S ↔ part h σ η ≠ 0) ∧
      ∀ i, HasNilLimit p σ (F i) (part h σ (ω i).1) := by
  obtain ⟨κ, _, ξ, hξ, hX⟩ := exists_isBasisAt hh
  obtain ⟨S, hX⟩ := hX.choice
  obtain ⟨X, hX⟩ := hX.choice
  have he := eventually_exists_equiv hξ hX hh.isFraction
  obtain ⟨σ, hσ, hperm, he⟩ := (hX.and (he.diag_of_prod.and he.curry)).exists
  choose b hb using fun ω : S σ => hσ.exists_eq_part ω.2
  choose β hβ using fun ω l => exists_eq_of_finite_orbit σ (z := b ω l) (Set.finite_range (b · l)) fun τ hτ =>
    let ⟨e, he⟩ := hperm τ hτ b hb
    ⟨e ω, congrFun (hσ.eq_of_sum_eq fun y => (hb (e ω) y).trans (he ω y).symm) l⟩
  let k := (S σ).equivFin.symm
  refine ⟨_, fun i y => ∑ l, β (k i) l * ξ l y, fun i => .sum fun l _ => (isFraction_const p _).mul (hξ l), ?_⟩
  filter_upwards [he, hX] with σ' he hσ'
  have := Prym.Embeddings.countable_qbar
  obtain ⟨τ, hτ⟩ := Prym.Embeddings.exists_conj σ.hom σ'.hom σ.hom.injective σ'.hom.injective
  obtain ⟨e, he⟩ := he τ hτ b hb
  exact ⟨S σ', k.trans e, hσ'.mem_iff, fun i =>
    (HasNilLimit.sum .univ fun l => (HasNilLimit.const p σ' _).mul (hσ'.hasNilLimit l)).congr fun y => by
      simpa only [← hβ, hτ] using! he (k i) y⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Components
