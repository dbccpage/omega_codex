import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Projection.Data

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.I
variable {F σ : Type} [NormedField F] [IsUltrametricDist F] [Fintype σ]

section
open Polynomial
def ClosedUnitBallSubring₁₆ (F : Type) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := by rw [Set.mem_setOf, norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem mem_unitBall_iff_norm_le_one {x : F} : x ∈ ClosedUnitBallSubring₁₆ F ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem norm_add_lt {x y : F} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem apart [IsAlgClosed F] (c : Finset F) (h : ∀ x ∈ c, ‖x‖ ≤ 1) : ∃ t : F, ‖t‖ ≤ 1 ∧ ∀ x ∈ c, ‖t - x‖ = 1 := by
  classical
  rcases c.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, by simp, by simp⟩
  have d : 0 < (Lagrange.nodal c id).degree := by rw [Lagrange.degree_nodal]; exact_mod_cast ne.card_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (Lagrange.nodal c id - C 1) (by rw [degree_sub_C d]; exact d.ne')
  have e : ∏ x ∈ c, ‖t - x‖ = 1 := by
    rw [IsRoot, eval_sub, Lagrange.eval_nodal, eval_C, sub_eq_zero] at ht
    rw [← norm_prod]; exact (congrArg norm ht).trans norm_one
  have t1 : ‖t‖ ≤ 1 := by_contra fun n => by
    rw [Finset.prod_congr rfl fun x hx => show ‖t - x‖ = ‖t‖ by
      rw [sub_eq_add_neg, norm_add_lt (by rw [norm_neg]; exact (h x hx).trans_lt (not_le.1 n))], Finset.prod_const] at e
    exact (one_lt_pow₀ (not_le.1 n) ne.card_pos.ne').ne' e
  have le : ∀ x ∈ c, ‖t - x‖ ≤ 1 := fun x hx => (ClosedUnitBallSubring₁₆ F).sub_mem t1 (h x hx)
  refine ⟨t, t1, fun x hx => (le x hx).antisymm ?_⟩
  rw [← e, ← Finset.mul_prod_erase _ _ hx]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun y hy => le y (Finset.mem_of_mem_erase hy))

theorem nodes [IsAlgClosed F] (ι : Type) [Fintype ι] : ∃ v : ι → F, ∀ μ, ‖v μ‖ ≤ 1 ∧ ∀ ν ≠ μ, ‖v μ - v ν‖ = 1 := by
  classical
  have : ∀ n, ∃ c : Finset F, c.card = n ∧ ∀ x ∈ c, ‖x‖ ≤ 1 ∧ ∀ y ∈ c, y ≠ x → ‖x - y‖ = 1 := fun n => by
    induction n with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨c, rfl, h⟩ := ih
      obtain ⟨t, t1, t2⟩ := apart c fun x hx => (h x hx).1
      refine ⟨insert t c, Finset.card_insert_of_notMem fun e => by simpa using t2 t e, ?_⟩
      simp only [Finset.forall_mem_insert]
      exact ⟨⟨t1, by simp, fun y hy _ => t2 y hy⟩, fun x hx => ⟨(h x hx).1, fun _ => by rw [norm_sub_rev, t2 x hx], (h x hx).2⟩⟩
  obtain ⟨c, hc, h⟩ := this (Fintype.card ι)
  let e := (Finset.equivOfCardEq (s := c) (t := (Finset.univ : Finset ι)) hc).symm
  exact ⟨fun μ => e ⟨μ, Finset.mem_univ _⟩, fun μ => ⟨(h _ (e _).2).1, fun ν n => (h _ (e _).2).2 _ (e _).2 (by simpa using n)⟩⟩

theorem int_co {q : F[X]} (h : q ∈ (mapRingHom (ClosedUnitBallSubring₁₆ F).subtype).range) (k) : ‖q.coeff k‖ ≤ 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [coe_mapRingHom, coeff_map]; exact (q.coeff k).2
theorem int_C {x : F} (h : ‖x‖ ≤ 1) : C x ∈ (mapRingHom (ClosedUnitBallSubring₁₆ F).subtype).range := ⟨C ⟨x, h⟩, by simp⟩
theorem int_X {x : F} (h : ‖x‖ ≤ 1) : X - C x ∈ (mapRingHom (ClosedUnitBallSubring₁₆ F).subtype).range := sub_mem ⟨X, by simp⟩ (int_C h)
theorem lag {ι : Type} [Fintype ι] {v : ι → F} (hv : ∀ μ, ‖v μ‖ ≤ 1 ∧ ∀ ν ≠ μ, ‖v μ - v ν‖ = 1) (inj : Function.Injective v) {q : F[X]}
    (d : q.degree < Fintype.card ι) (h : ∀ μ, ‖q.eval (v μ)‖ ≤ 1) (k) : ‖q.coeff k‖ ≤ 1 := by
  classical
  refine int_co ?_ k
  rw [Lagrange.eq_interpolate (s := Finset.univ) inj.injOn d, Lagrange.interpolate_apply]
  refine sum_mem fun μ _ => mul_mem (int_C (h μ)) (prod_mem fun ν hν => mul_mem (int_C ?_) (int_X (hv ν).1))
  rw [norm_inv, (hv μ).2 ν (Finset.ne_of_mem_erase hν), inv_one]
end

theorem exists_lam [IsAlgClosed F] (V : Set (σ → F)) (hV : V.Finite) (h : ∀ v ∈ V, (∀ i, ‖v i‖ ≤ 1) ∧ ∃ i, v i = 1) :
    ∃ lam : σ → F, (∀ i, ‖lam i‖ ≤ 1) ∧ ∀ v ∈ V, ‖lam ⬝ᵥ v‖ = 1 := by
  classical
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert w V _ hV ih =>
    obtain ⟨lam, l1, l2⟩ := ih fun v hv => h v (.inr hv)
    obtain ⟨j, hj⟩ := (h w (.inl rfl)).2
    obtain ⟨t, t1, t2⟩ := apart ((((hV.insert w).toFinset).filter fun v => ‖v j‖ = 1).image fun v => -(lam ⬝ᵥ v) / v j) (by
      simp only [Finset.forall_mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
      intro v hv
      rw [norm_div, hv.2, div_one, norm_neg]
      exact (ClosedUnitBallSubring₁₆ F).sum_mem fun i _ => mul_mem (l1 i) ((h v hv.1).1 i))
    refine ⟨lam + Pi.single j t, fun i => (ClosedUnitBallSubring₁₆ F).add_mem (l1 i) (by rw [Pi.single_apply]; split_ifs; exacts [t1, zero_mem _]), fun v hv => ?_⟩
    rw [add_dotProduct, single_dotProduct]
    by_cases e : ‖v j‖ = 1
    · have n : v j ≠ 0 := by rintro z; simp [z] at e
      have := t2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(hV.insert w).mem_toFinset.2 hv, e⟩))
      rw [show lam ⬝ᵥ v + t * v j = (t - -(lam ⬝ᵥ v) / v j) * v j by field_simp; ring, norm_mul, this, e, mul_one]
    · have := l2 v (hv.resolve_left (by rintro rfl; simp [hj] at e))
      rw [norm_add_lt, this]
      rw [this, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right t1 (norm_nonneg _) (((h v hv).1 j).lt_of_ne e)

open MvPolynomial
theorem eval_smul {R σ : Type} [CommRing R] [Fintype σ] {Q : MP σ R} {e} (h : Q.IsHomogeneous e) (κ : R) (x : σ → R) :
    eval (κ • x) Q = κ ^ e * eval x Q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, d i = e := by rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; exact h (mem_support_iff.1 hd)
  rw [this]; ring

theorem zero_iff {F : Type} [Field F] (S : Set (MP σ F)) (lam x : σ → F) :
    (∀ f ∈ Ideal.span (insert (lf lam - 1) S), eval x f = 0) ↔ lam ⬝ᵥ x = 1 ∧ x ∈ Zs S := by
  refine (Ideal.span_le (I := RingHom.ker (eval x))).trans ?_
  simp only [Set.insert_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, eval_linearForm₂, map_one, sub_eq_zero]
  exact and_congr_right fun h => ⟨fun k => ⟨by rintro rfl; simp at h, k⟩, fun k => k.2⟩
theorem smul_mem_zeroSet_of_ne_zero {F : Type} [Field F] {S : Set (MP σ F)} (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) {x} (h : x ∈ Zs S) {c : F} (hc : c ≠ 0) : c • x ∈ Zs S :=
  ⟨smul_ne_zero hc h.1, fun f hf => by obtain ⟨e, he⟩ := hS f hf; rw [eval_smul he, h.2 f hf, mul_zero]⟩

theorem unit_lam [IsAlgClosed F] {S : Set (MP σ F)} (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) (hs : ∀ x ∈ Zs S, Smt S 0 x) :
    ∃ lam : σ → F, ∀ x ∈ Zs S, ‖lam ⬝ᵥ x‖ = ‖x‖ := by
  classical
  obtain ⟨lam, -, h⟩ := exists_lam (⋃ i, {x ∈ Zs S | x i = 1 ∧ ∀ i, ‖x i‖ ≤ 1}) (Set.finite_iUnion fun i =>
    (Set.finite_coe_iff.1 (red _ (gr_top hS (Pi.single i 1) hs)).1).subset fun x hx => (zero_iff _ _ _).2 ⟨by simpa using hx.2.1, hx.1⟩)
    (by simp only [Set.mem_iUnion]; exact fun v ⟨i, h⟩ => ⟨h.2.2, i, h.2.1⟩)
  refine ⟨lam, fun x hx => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 hx.1
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) ⟨i₀, Finset.mem_univ _⟩
  have e : ‖x‖ = ‖x i‖ := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ _)) (norm_le_pi_norm x i)
  have n : 0 < ‖x i‖ := e ▸ norm_pos_iff.2 hx.1
  have n' := norm_pos_iff.1 n
  have := h ((x i)⁻¹ • x) (Set.mem_iUnion.2 ⟨i, smul_mem_zeroSet_of_ne_zero hS hx (inv_ne_zero n'), by simp [n'], fun j => by
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ n, mul_one]; exact hi j (Finset.mem_univ _)⟩)
  rwa [dotProduct_smul, norm_smul, norm_inv, inv_mul_eq_one₀ n.ne', ← e, eq_comm] at this

theorem fibre [IsAlgClosed F] {n m e : ℕ} {S : Set (MP σ F)} (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) (s : Fin m → MP σ F)
    (h1 : Ideal.span S = Ideal.span (Set.range s)) {t : Fin n → MP σ F} (he : 0 < e) (ht : ∀ i, (t i).IsHomogeneous e) (π : σ → σ → σ)
    (hs : ∀ x ∈ Zs (S ∪ Set.range t), Smt (S ∪ Set.range t) 0 x ∧ (‖x‖ = 1 → ∀ β, ∃ δ, ‖x (π β δ)‖ = 1)) {x₀} (h0 : x₀ ∈ Zs (S ∪ Set.range t)) :
    ∃ D : ProjectionData₂ F σ n m, D.s = s ∧ D.Alg π ∧ D.IsNormalisedPoint (RingHom.id F) x₀ := by
  classical
  have hS' : ∀ f ∈ S ∪ Set.range t, ∃ e, f.IsHomogeneous e := by rintro f (h | ⟨i, rfl⟩); exacts [hS f h, ⟨e, ht i⟩]
  obtain ⟨lam, hl⟩ := unit_lam hS' fun x hx => (hs x hx).1
  have l0 : ∀ x ∈ Zs (S ∪ Set.range t), lam ⬝ᵥ x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (hl x hx ▸ norm_ne_zero_iff.2 hx.1)
  obtain ⟨fin, r1, r2⟩ := red _ (gr_top hS' lam fun x hx => (hs x hx).1)
  set Z := {x : σ → F // ∀ f ∈ Ideal.span (insert (lf lam - 1) (S ∪ Set.range t)), eval x f = 0}
  have := Fintype.ofFinite Z
  have z : ∀ x : Z, _ := fun x => (zero_iff _ _ _).1 x.2
  have z1 : ∀ x : Z, ‖x.1‖ = 1 := fun x => by rw [← hl _ (z x).2, (z x).1, norm_one]
  let ξ : Z := ⟨(lam ⬝ᵥ x₀)⁻¹ • x₀, (zero_iff _ _ _).2 ⟨by simp [l0 _ h0], smul_mem_zeroSet_of_ne_zero hS' h0 (inv_ne_zero (l0 _ h0))⟩⟩
  have : Nonempty Z := ⟨ξ⟩
  let I := Ideal.span (insert (lf lam - 1) S)
  let q := Ideal.Quotient.mk I
  letI : Algebra (MP (Fin n) F) (MP σ F ⧸ I) := (q.comp (aeval t).toRingHom).toAlgebra
  have q0 : ∀ f ∈ insert (lf lam - 1) S, q f = 0 := fun f hf => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hf)
  have := fin_alg hS (linearForm_isHomogeneous lam) he ht (fun x hx => eval_linearForm₂ lam x ▸ l0 x hx) q Ideal.Quotient.mk_surjective (fun _ => rfl)
    (fun f hf => q0 f (.inr hf)) (by simpa [sub_eq_zero] using q0 _ (.inl rfl))
  let ev : Z → MP σ F ⧸ I →+* F := fun x => Ideal.Quotient.lift I (eval x.1) fun f hf =>
    x.2 f (Ideal.span_mono (Set.insert_subset_insert Set.subset_union_left) hf)
  have yz : ∀ x : Z, (eval x.1).comp (aeval t).toRingHom = eval (0 : Fin n → F) := fun x =>
    ringHom_ext (by simp) fun i => by simpa using (z x).2.2 _ (.inr ⟨i, rfl⟩)
  obtain ⟨v, hv⟩ := nodes (F := F) Z
  have inj : Function.Injective v := fun μ ν h => by_contra fun n => by simpa [h] using (hv ν).2 μ n
  obtain ⟨a₀, ha⟩ := r2 v
  choose δ hδ using fun x : Z => (hs _ (z x).2).2 (z1 x)
  choose r hr using fun β γ => r2 fun x => if γ = δ x β then (x.1 (π β γ))⁻¹ else 0
  let ρ := fun β => ∑ γ, r β γ * X (π β γ)
  have hρ : ∀ (x : Z) β, eval x.1 (ρ β) = 1 := fun x β => by
    simp [ρ, hr, norm_ne_zero_iff.1 ((hδ x β).trans_ne one_ne_zero)]
  obtain ⟨a, u, d, A, U, W, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := core (eval (0 : Fin n → F)) C (by simp) ev (fun x f => by exact DFunLike.congr_fun (yz x) f) (fun f hf => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    refine Ideal.mem_comap.1 ((Ideal.span_le (I := Ideal.comap q _)).2 ?_ (r1 f hf))
    rintro f (h | h | ⟨i, rfl⟩)
    · simp [q0 f (.inl h)]
    · simp [q0 f (.inr h)]
    · have := Ideal.mem_map_of_mem (algebraMap _ (MP σ F ⧸ I)) (show X i ∈ RingHom.ker (eval (0 : Fin n → F)) by simp [RingHom.mem_ker])
      simpa [RingHom.algebraMap_toAlgebra] using this) v inj (q a₀) (q (∏ β, ρ β)) ha fun x => by
        show eval x.1 _ = _
        simp [hρ]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  choose B b1 b2 using fun f => c9 (q f)
  let D : ProjectionData₂ F σ n m := ⟨s, lam, t, a, d, A, U, W, fun i => B ((∏ β, ρ β) * X i), fun β γ => B ((∏ β' ∈ Finset.univ.erase β, ρ β') * r β γ)⟩
  have e1 : D.y (q.comp C) (q ∘ X) = algebraMap _ _ := by
    rw [← D.hom_y]; refine congrArg q.comp (ringHom_ext (by simp [ProjectionData₂.y]) fun i => by simp [ProjectionData₂.y, D])
  have e2 : ∀ B, D.ev (q.comp C) (q ∘ X) B = Polynomial.aeval (q a) B := fun B => by
    rw [ProjectionData₂.ev, e1, ← eval₂_comp_left, eval₂_eta]; rfl
  have e3 : D.y (RingHom.id F) (D.nz (RingHom.id F) x₀) = eval 0 := ringHom_ext (by simp [ProjectionData₂.y]) fun i => by
    rw [ProjectionData₂.y, eval₂Hom_X', eval_X]; exact (z ξ).2.2 _ (.inr ⟨i, rfl⟩)
  have e4 : ∀ x : Z, ev x u = 1 := fun x => by
    have := congrArg (ev x) c8
    rw [map_mul, show ev x (q _) = eval x.1 (∏ β, ρ β) from rfl, show ev x (algebraMap _ _ d) = _ from DFunLike.congr_fun (yz x) d, c1] at this
    simpa [hρ] using this
  have ip : ∀ B : PP n F, B.degree < Fintype.card Z → (∀ x, ‖(B.map (eval 0)).eval (v x)‖ ≤ 1) → D.PolynomialPointCondition (RingHom.id F) x₀ B := fun B h1 h2 k => by
    rw [e3, ← Polynomial.coeff_map]; exact lag hv inj (Polynomial.degree_map_le.trans_lt h1) h2 k
  have ip' : ∀ f, (∀ x : Z, ‖eval x.1 f‖ ≤ 1) → D.PolynomialPointCondition (RingHom.id F) x₀ (B f) := fun f h => ip _ (b1 f) fun x => by
    have := congrArg (ev x) (b2 f)
    rw [map_mul, e4, one_mul, Polynomial.aeval_def, Polynomial.hom_eval₂, c2, show (ev x).comp _ = _ from yz x] at this
    rw [Polynomial.eval_map, this]; exact h x
  refine ⟨D, rfl, ⟨c3, c6, fun o => ?_⟩, l0 _ h0, by rw [e3]; exact (congrArg norm c1).trans norm_one, fun k => ?_, ip _ c7 fun x => ?_,
    fun i => ip' _ fun x => ?_, fun β γ => ip' _ fun x => ?_⟩
  · have : Ideal.span (Set.range D.G) = I := by
      rw [Option.range_eq, Ideal.span_insert]
      exact ((Ideal.span_insert _ _).trans (congrArg _ h1)).symm
    rw [this, ← Ideal.Quotient.eq_zero_iff_mem, D.hom_E π C X q]
    rcases o with _ | i | β
    · exact (e2 _).trans c5
    · simp only [ProjectionData₂.E, e1, e2]
      rw [b2, ← c8, map_mul]; simp only [Function.comp]; ring
    · simp only [ProjectionData₂.E, e1, e2]
      rw [← c8, ← Finset.mul_prod_erase _ ρ (Finset.mem_univ β), map_mul, show q (ρ β) = ∑ γ, q (r β γ) * q (X (π β γ)) by simp [ρ],
        Finset.sum_mul, Finset.sum_mul, sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ => by rw [b2, map_mul, Function.comp]; ring
  · rw [e3, ← Polynomial.coeff_map, c4]
    exact int_co (prod_mem fun x _ => int_X (hv x).1) k
  · have := congrArg (fun f => ‖(Polynomial.map (eval 0) f).eval (v x)‖) c6
    simp only [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map, c4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.map_C, c1,
      Lagrange.eval_nodal_at_node (Finset.mem_univ x), Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ x), mul_zero, zero_add, norm_mul,
      Polynomial.eval_C, norm_one] at this
    rw [Lagrange.eval_nodal, norm_prod, Finset.prod_eq_one fun ν hν => (hv x).2 ν (Finset.ne_of_mem_erase hν), mul_one] at this
    exact this.le
  · simpa [hρ] using (norm_le_pi_norm x.1 i).trans (z1 x).le
  · simp only [map_mul, map_prod, hρ, hr, Finset.prod_const_one, one_mul]
    split_ifs with h
    · rw [h, norm_inv, hδ, inv_one]
    · simp

end MumfordTateTateForms.LG.LevelRing.I
