import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Point Module Finset Filter
open scoped Polynomial

variable {k E : Type} [Field k] [IsAlgClosed k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {s : Finset (Point k E)} {x f : E}

variable (k) in
theorem eventually_restrict_eq_zero (f : E) :
    ∀ᶠ P : Point k E in cofinite, P.eval f = 0 → P.component.restrict f = 0 := by
  refine eventually_of_components fun c => (eventually_cofinite.2 (Place.finite_ord_ne_zero k (c.restrict f))).mono ?_
  intro v hv h
  by_contra h₀
  exact coeff_ne_zero (P := ⟨c, v⟩) (m := 0) ((Point.valuation_eq_exp h₀).trans (by simp [hv])) h

theorem eventually_eval_ne (hf : IsNonconstant k f) (a : k) : ∀ᶠ P : Point k E in cofinite, P.eval f ≠ a := by
  filter_upwards [eventually_restrict_eq_zero k (f - algebraMap k E a)] with P hP h
  have := hP (by simp [h])
  rw [map_sub, sub_eq_zero, AlgHom.commutes] at this
  exact hf P.component (this ▸ isAlgebraic_algebraMap a)

omit [IsAlgClosed k] in
theorem isNonconstant_of_poles (hs : ∀ c : Component k E, (c.part s).Nonempty)
    (hf : ∀ P ∈ s, P.valuation f = exp 1) : IsNonconstant k f := fun c => by
  obtain ⟨v, hv⟩ := hs c
  have : v.valuation (c.restrict f) = exp 1 := hf ⟨c, v⟩ (Component.mem_part.1 hv)
  exact v.transcendental_of_ord_ne_zero (by simp [Place.ord, this])

def agreeing (P Q : Point k E) : Subalgebra k E where
  carrier := {f | f ∈ P.stalk 0 ∧ f ∈ Q.stalk 0 ∧ P.eval f = Q.eval f}
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, by simp [a.2.2, b.2.2]⟩
  mul_mem' a b := ⟨Point.mul_mem a.1 b.1, Point.mul_mem a.2.1 b.2.1, by
    rw [eval_mul a.1 b.1, eval_mul a.2.1 b.2.1, a.2.2, b.2.2]⟩
  algebraMap_mem' := by simp

theorem space_le_adjoin_sup (hx : x ∈ space s ∅ 1) (hf : f ∈ space s ∅ 1) (h₁ : ∀ P ∈ s, P.coeff 1 f ≠ 0)
    (h₂ : Set.InjOn (fun P : Point k E => P.coeff 1 x / P.coeff 1 f) s) (m : ℕ) :
    space s ∅ m ≤ (Algebra.adjoin k {x, f}).toSubmodule ⊔ space s ∅ #s := by
  classical
  induction m using Nat.strong_induction_on with | _ m ih =>
  rcases le_or_gt m #s with hm | hm
  · exact (space_le hm).trans le_sup_right
  intro h hh
  rw [mem_space_empty] at hx hf hh
  let r (P : Point k E) := P.coeff m h / P.coeff 1 f ^ m
  let p := Lagrange.interpolate s (fun P : Point k E => P.coeff 1 x / P.coeff 1 f) r
  have hp : p.natDegree < m := (Polynomial.natDegree_le_of_degree_le (Lagrange.degree_interpolate_lt r h₂).le).trans_lt hm
  rw [← sub_add_cancel h (∑ i ∈ range m, p.coeff i • (x ^ i * f ^ (m - i)))]
  refine add_mem (ih (m - 1) (by omega) (mem_space_empty.2 ⟨fun P hP => ?_, fun P hP => ?_⟩)) (Submodule.mem_sup_left ?_)
  · have a (i) := Point.pow_mem (hx.1 P hP) i
    have b (i) := Point.pow_mem (hf.1 P hP) i
    refine mem_of_coeff (m := m) (sub_mem (hh.1 P hP) (sum_mem fun i hi => Submodule.smul_mem _ _ ?_)) ?_
    · have := mem_range.1 hi
      exact Point.mul_mem (a _) (b _)
    have e : p.eval _ = r P := Lagrange.eval_interpolate_at_node r h₂ hP
    rw [Polynomial.eval_eq_sum_range' hp, eq_div_iff (pow_ne_zero _ (h₁ P hP)), sum_mul] at e
    rw [map_sub, map_sum, sub_eq_zero, ← e]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [map_smul, Point.coeff_mul (a _) (b _), coeff_pow (hx.1 P hP), coeff_pow (hf.1 P hP), Nat.cast_one,
      pow_sub₀ _ (h₁ P hP) hi.le, smul_eq_mul]
    ring
  · exact sub_mem (hh.2 P hP) (sum_mem fun i _ => Submodule.smul_mem _ _
      (Point.mul_mem (Point.pow_mem (hx.2 P hP) _) (Point.pow_mem (hf.2 P hP) _)))
  · exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _) (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)) _

variable [CharZero k]

theorem eventually_injective (hn : IsNonconstant k f) (hx : x ∈ space s ∅ 1) (hf : f ∈ space s ∅ 1)
    (h₁ : ∀ P ∈ s, P.coeff 1 f ≠ 0) (h₂ : Set.InjOn (fun P : Point k E => P.coeff 1 x / P.coeff 1 f) s) :
    ∀ᶠ P : Point k E in cofinite, ∀ Q, x ∈ agreeing P Q → f ∈ agreeing P Q → P = Q := by
  classical
  suffices H : {a | ∃ P Q : Point k E, x ∈ agreeing P Q ∧ f ∈ agreeing P Q ∧ P ≠ Q ∧ P.eval f = a}.Finite by
    filter_upwards [H.eventually_all.2 fun a _ => eventually_eval_ne hn a] with P hP Q a b
    exact by_contra fun h => hP _ ⟨P, Q, a, b, h, rfl⟩ rfl
  by_contra H
  obtain ⟨t, ht, card⟩ := Set.Infinite.exists_subset_card_eq H (finrank k (space s ∅ #s) + 1)
  choose P Q ax af ne val using fun a : t => ht a.2
  let Λ : space s ∅ #s →ₗ[k] t → k := .pi fun a => ((P a).eval - (Q a).eval) ∘ₗ Submodule.subtype _
  suffices Function.Surjective Λ by simpa [card] using Λ.finrank_le_finrank_of_surjective this
  intro c
  have inj : Function.Injective P := fun a b e => Subtype.ext (by rw [← val a, e, val])
  obtain ⟨h, hh⟩ := hn.exists_values (univ.image P ∪ univ.image Q) (Function.extend P c 0)
  obtain ⟨m, hm⟩ := exists_mem_space fun P hP => (hh P ((mem_space_empty.1 hf).2 P hP)).1
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (space_le_adjoin_sup hx hf h₁ h₂ m hm)
  refine ⟨⟨w, hw⟩, funext fun a => ?_⟩
  have e₀ := (Algebra.adjoin_le (S := agreeing (P a) (Q a)) (Set.pair_subset (ax a) (af a)) hu).2.2
  have e₁ := (hh _ (af a).1).2 (mem_union_left _ (mem_image_of_mem _ (mem_univ a)))
  have e₂ := (hh _ (af a).2.1).2 (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
  rw [inj.extend_apply, map_add] at e₁
  rw [Function.extend_apply', map_add, Pi.zero_apply] at e₂
  · change (P a).eval w - (Q a).eval w = c a
    linear_combination e₁ - e₂ - e₀
  · rintro ⟨b, hb⟩
    obtain rfl : b = a := Subtype.ext (by rw [← val b, hb, ← (af a).2.2, val])
    exact ne b hb

variable (k) in
omit [CharZero k] in
theorem eventually_eval_derivation (u h : E) :
    ∀ᶠ P : Point k E in cofinite, P.eval h = 0 → P.eval (derivation k u h) = 0 :=
  (eventually_restrict_eq_zero k h).mono fun P hP e =>
    coeff_eq_zero (m := -1) (mem_of_restrict_eq_zero (by simp [hP e]))

omit [IsAlgClosed k] [IsFunctionRing k E] [CharZero k] in
open Polynomial IntermediateField in
theorem exists_plane_equation {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] (π : E →ₐ[k] F) {u : E}
    (hu : Transcendental k (π u)) (w : E) : ∃ Φ : k[X][X], Φ ≠ 0 ∧ π (Φ.eval₂ (aeval u : k[X] →ₐ[k] E) w) = 0 := by
  have := IsFunctionField.finiteDimensional_adjoin hu
  obtain ⟨Ψ, h₀, h⟩ := isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite k⟮π u⟯ (π w))
  let e := algEquivOfTranscendental k _ hu
  obtain ⟨Φ, rfl⟩ := map_surjective e.toRingEquiv.toRingHom e.surjective Ψ
  refine ⟨Φ, fun h => h₀ (by simp [h]), .trans ?_ h⟩
  rw [aeval_def, eval₂_map]
  refine (hom_eval₂ Φ _ (π : E →+* F) w).trans ?_
  congr 1
  ext <;> simp [e]

open Polynomial in
theorem eventually_derivation_agreeing {u : E} (hu : IsNonconstant k u) (w : E) :
    ∀ᶠ p : Point k E × Point k E in cofinite ×ˢ cofinite,
      u ∈ agreeing p.1 p.2 → w ∈ agreeing p.1 p.2 → derivation k u w ∈ agreeing p.1 p.2 := by
  let ev : k[X][X] →+* E := eval₂RingHom (aeval u : k[X] →ₐ[k] E) w
  have hev (A : Subalgebra k E) (a : u ∈ A) (b : w ∈ A) (Φ) :
      ev Φ ∈ A ∧ derivation k u (ev Φ) - ev Φ.derivative * derivation k u w ∈ A := by
    have c (p : k[X]) : aeval u p ∈ A := Algebra.adjoin_le (by simpa) (aeval_mem_adjoin_singleton k u)
    induction Φ using Polynomial.induction_on' with
    | add p q hp hq => simpa [add_mul, add_sub_add_comm] using And.intro (add_mem hp.1 hq.1) (add_mem hp.2 hq.2)
    | monomial i p =>
      refine ⟨by simpa [ev] using A.mul_mem (c p) (A.pow_mem b i), ?_⟩
      convert A.mul_mem (c p.derivative) (A.pow_mem b i) using 1
      simp [ev, derivative_monomial, hu.derivation_self]
      ring
  have key (Φ : k[X][X]) (h₀ : Φ ≠ 0) : ∀ᶠ p : Point k E × Point k E in cofinite ×ˢ cofinite, p.1.eval (ev Φ) = 0 →
      u ∈ agreeing p.1 p.2 → w ∈ agreeing p.1 p.2 → derivation k u w ∈ agreeing p.1 p.2 := by
    induction hd : Φ.natDegree using Nat.strong_induction_on generalizing Φ with | _ d ih =>
    subst hd
    by_cases hd : Φ.natDegree = 0
    · obtain ⟨q, rfl⟩ := natDegree_eq_zero.1 hd
      filter_upwards [(eventually_restrict_eq_zero k (ev (C q))).prod_inl _] with p hp e
      exact (hu p.1.component ⟨q, by simpa using h₀, by simpa [ev, aeval_algHom_apply] using hp e⟩).elim
    have H := (eventually_eval_derivation k u (ev Φ)).and (eventually_mem_stalk k (derivation k u w))
    filter_upwards [ih _ (natDegree_derivative_lt hd) Φ.derivative (by simpa using hd) rfl, H.prod_inl _, H.prod_inr _]
      with p ih h₁ h₂ e a b
    by_cases e' : p.1.eval (ev Φ.derivative) = 0
    · exact ih e' a b
    obtain ⟨⟨-, -, e₁⟩, -, -, e₂⟩ := hev _ a b Φ
    obtain ⟨r₁, r₂, e₃⟩ := (hev _ a b Φ.derivative).1
    rw [map_sub, map_sub, h₁.1 e, h₂.1 (e₁ ▸ e), Point.eval_mul r₁ h₁.2, Point.eval_mul r₂ h₂.2, ← e₃] at e₂
    exact ⟨h₁.2, h₂.2, mul_left_cancel₀ e' (sub_right_injective e₂)⟩
  choose Φ h₀ hΦ using fun c : Component k E => exists_plane_equation c.restrict (hu c) w
  filter_upwards [eventually_all.2 fun c => key _ (h₀ c)] with p hp
  exact hp p.1.component (coeff_eq_zero (m := -1) (mem_of_restrict_eq_zero (hΦ _)))

theorem eventually_morse (hf : IsNonconstant k f) (hc : IsNonconstant k (-derivation k f x))
    (himm : ∀ P ∉ s, P.coeff (-1) f = 0 → P.coeff (-1) x ≠ 0)
    (hinj : ∀ᶠ P : Point k E in cofinite, ∀ Q, x ∈ agreeing P Q → f ∈ agreeing P Q → P = Q) (B : Finset (Point k E)) :
    ∀ᶠ a : k in cofinite, ∀ P ∉ s, P.coeff (-1) (x + a • f) = 0 →
      P.valuation (P.diff (x + a • f)) = exp (-1) ∧ (∀ Q ∈ B, P.eval (x + a • f) ≠ Q.eval (x + a • f)) ∧
        ∀ Q ∉ s, Q.coeff (-1) (x + a • f) = 0 → P.eval (x + a • f) = Q.eval (x + a • f) → P = Q := by
  set c := -derivation k f x with c_eq
  have general {p : Point k E → Prop} (hp : ∀ᶠ P in cofinite, p P) :
      ∀ᶠ a : k in cofinite, ∀ P ∉ s, P.coeff (-1) (x + a • f) = 0 → p P := by
    filter_upwards [((eventually_cofinite.1 hp).image
      fun P : Point k E => -P.coeff (-1) x / P.coeff (-1) f).eventually_cofinite_notMem] with a ha P hP e
    rw [map_add, map_smul, smul_eq_mul] at e
    refine by_contra fun h => ha ⟨P, h, (div_eq_iff fun h₀ => himm P hP h₀ (by simpa [h₀] using e)).2 ?_⟩
    linear_combination -e
  have legendre : derivation k c (x + c * f) = f := by
    have : derivation k f x * derivation k c f = derivation k c x :=
      ext_restrict k fun i => by simpa using derivative_mul_derivative (hf i) _ _
    simp only [map_add, Derivation.leibniz, hc.derivation_self, smul_eq_mul]
    linear_combination -this + derivation k c f * c_eq
  obtain ⟨t, ht, pairs⟩ := eventually_prod_self_iff'.1 (eventually_derivation_agreeing hc (x + c * f))
  have avoid (Q : Point k E) : ∀ᶠ P : Point k E in cofinite, P.eval (x + c * f) ≠ Q.eval x + P.eval c * Q.eval f := by
    filter_upwards [eventually_eval_derivation k c (x + c * f - algebraMap k E (Q.eval x) - Q.eval f • c),
      eventually_eval_ne hf (Q.eval f)] with P h₁ h₂ e
    simp [-map_add, legendre, e, hc.derivation_self, mul_comm (Q.eval f), sub_eq_zero, h₂] at h₁
  have crit : ∀ᶠ P : Point k E in cofinite, ∀ a : k, P.coeff (-1) (x + a • f) = 0 → P.eval c = a ∧
      P.eval (x + c * f) = P.eval (x + a • f) ∧ P.valuation (P.diff (x + a • f)) = exp (-1) := by
    filter_upwards [eventually_mem_stalk k c, eventually_mem_stalk k f, eventually_ordDiff k f, eventually_ordDiff k c]
      with P rc rf df dc a ha
    have e : P.diff (x + a • f) = -((c - algebraMap k E a) * P.diff f) := by
      rw [map_add, Derivation.map_smul, ← P.derivation_mul_diff hf x, Algebra.smul_def, c_eq]; ring
    have v : P.valuation (P.diff f) = exp 0 := by simpa [df] using P.valuation_diff hf
    obtain rfl : P.eval c = a := by
      have : P.eval (P.diff (x + a • f)) = 0 := by rw [coeff_diff]; simpa using ha
      rw [e, map_neg, eval_mul (sub_mem rc (Point.algebraMap_mem a)) v.le] at this
      simpa [coeff_ne_zero v, sub_eq_zero] using this
    refine ⟨rfl, by simp [eval_mul rc rf], ?_⟩
    rw [e, Valuation.map_neg]
    exact valuation_mul (valuation_sub_eval hc rc) v
  filter_upwards [general crit, general ht, general hinj, general (B.eventually_all.2 fun Q _ => avoid Q),
    general (eventually_mem_stalk k c), general (eventually_mem_stalk k (x + c * f))]
    with a crit ht hinj avoid rc rw P hP e
  obtain ⟨p₁, p₂, p₃⟩ := crit P hP e a e
  refine ⟨p₃, fun Q hQ h => avoid P hP e Q hQ (by rw [p₂, h, p₁]; simp), fun Q hQ e' h => ?_⟩
  obtain ⟨q₁, q₂, -⟩ := crit Q hQ e' a e'
  have a₁ : c ∈ agreeing P Q := ⟨rc P hP e, rc Q hQ e', p₁.trans q₁.symm⟩
  have a₂ : x + c * f ∈ agreeing P Q := ⟨rw P hP e, rw Q hQ e', by rw [p₂, q₂, h]⟩
  have a₃ : f ∈ agreeing P Q := legendre ▸ pairs P (ht P hP e) Q (ht Q hQ e') a₁ a₂
  exact hinj P hP e Q (by simpa using sub_mem a₂ (Subalgebra.mul_mem _ a₁ a₃)) a₃

section nodal
variable {X : Gluing k E} (hs : ∀ P ∈ X.branches, P ∉ s)
  (large : ∀ c : Component k E, 2 * genus k c.F + #(c.part X.branches) + 2 ≤ #(c.part s))
include hs large

theorem exists_nodal_vanishing [DecidableEq (Point k E)] (P Q : Point k E) : ∃ f ∈ nodalSpace X s 1,
    f ∈ space s (insert Q X.branches) 1 ∧ P.valuation f = exp (bound s (insert Q X.branches) 1 P) := by
  obtain ⟨f, hf, e⟩ := exists_mem_space_valuation (s := s) (Z := insert Q X.branches) P <| by
    have := large P.component
    have : #(P.component.part (insert Q X.branches)) ≤ #(P.component.part X.branches) + 1 := by
      classical
      rw [card_part, card_part, filter_insert]
      split_ifs
      exacts [card_insert_le .., Nat.le_succ _]
    omega
  refine ⟨f, mem_nodalSpace.2 ⟨space_le le_rfl hf, fun R => ?_⟩, hf, e⟩
  have (R) (h : R ∈ X.branches) := eval_eq_zero_of_mem_space hf (hs R h) (mem_insert_of_mem h)
  by_cases h : R ∈ X.branches
  · rw [this R h, this _ (partner_mem h)]
  · rw [partner_eq h]

theorem exists_nodal_separating {P Q : Point k E} (hP : P ∈ X.branches) (hQ : Q ∈ X.branches)
    (h : ¬(P = Q ∨ X.partner P = Q)) : ∃ f ∈ nodalSpace X s 1, P.eval f ≠ Q.eval f := by
  classical
  obtain ⟨f, h₁, h₂⟩ := exists_of_degree_lt (divisorOn s X.branches 1)
    (fun c => by have := large c; rw [degree_divisorOn]; omega) X.branches
    fun R => algebraMap k E (if P = R ∨ X.partner P = R then 1 else 0)
  simp only [divisorOn_apply] at h₁ h₂
  replace h₁ (R) (hR : R ∈ X.branches) := mem_of_le (m := -1) (h₁ R hR) (by simp [bound, hR, hs R hR])
  have val (R hR) := eval_eq_of_sub_mem (h₁ R hR)
  refine ⟨f, mem_nodalSpace.2 ⟨mem_space.2 fun R => ?_, fun R => ?_⟩, by rw [val P hP, val Q hQ]; simp [h]⟩ <;>
    by_cases hR : R ∈ X.branches
  · exact mem_of_le ((Submodule.sub_mem_iff_left _ (Point.algebraMap_mem _)).1 (mem_of_le (h₁ R hR)))
      (by simp [bound, hs R hR])
  · simpa [bound, hR] using h₂ R hR
  · rw [val R hR, val _ (partner_mem hR)]
    have := X.partner_partner
    grind
  · rw [partner_eq hR]

theorem exists_isSimplyBranched (G : Type) [Group G] [Subsingleton G] [MulSemiringAction G E] [SMulCommClass G k E] :
    ∃ y ∈ nodalSpace X s 1, (∀ P ∈ s, P.valuation y = exp 1) ∧ X.IsSimplyBranched G y := by
  classical
  have two (c : Component k E) : 1 < #(c.part s) := by have := large c; omega
  have some (c : Component k E) : (c.part s).Nonempty := card_pos.1 (one_pos.trans (two c))
  have pole {P Q} (hP : P ∈ s) (hQ : Q ∈ s) (h : P ≠ Q) :
      ∃ f ∈ nodalSpace X s 1, P.coeff 1 f ≠ 0 ∧ Q.coeff 1 f = 0 := by
    obtain ⟨f, h₁, h₂, h₃⟩ := exists_nodal_vanishing hs large P Q
    exact ⟨f, h₁, coeff_ne_zero (by simpa [bound, hP, h, mt (hs P) (not_not.2 hP)] using h₃),
      coeff_eq_zero (mem_space.1 h₂ Q) (by simp [bound, hQ])⟩
  have val {f} (hf : f ∈ nodalSpace X s 1) (h : ∀ P ∈ s, P.coeff 1 f ≠ 0) (P) (hP : P ∈ s) : P.valuation f = exp 1 :=
    valuation_eq ((mem_space_empty.1 hf.1).1 P hP) (h P hP)
  let N := {p ∈ X.branches ×ˢ X.branches | ¬(p.1 = p.2 ∨ X.partner p.1 = p.2)}
  obtain ⟨f, hf, Hf⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists (nodalSpace X s 1)
    (Sum.elim (fun P : s => P.1.coeff 1) fun p : N => p.1.1.eval - p.1.2.eval) <| by
      rintro (⟨⟨c, v⟩, hP⟩ | ⟨p, hp⟩)
      · obtain ⟨w, hw, h⟩ := exists_mem_ne (two c) v
        obtain ⟨f, h₁, h₂, -⟩ := pole hP (Component.mem_part.1 hw) (by simpa using h.symm)
        exact ⟨f, h₁, h₂⟩
      · obtain ⟨h₁, h₂⟩ := mem_filter.1 hp
        simpa [sub_eq_zero] using exists_nodal_separating hs large (mem_product.1 h₁).1 (mem_product.1 h₁).2 h₂
  have f₁ (P) (hP : P ∈ s) : P.coeff 1 f ≠ 0 := Hf (.inl ⟨P, hP⟩)
  have nf := isNonconstant_of_poles some (val hf f₁)
  obtain ⟨R, hR⟩ := exists_finset_of_eventually (eventually_ordDiff k f)
  obtain ⟨x, hx, Hx⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists (nodalSpace X s 1)
    (Sum.elim (fun P : (R \ s : Finset _) => P.1.coeff (-1))
      fun p : s.offDiag => (p.1.1.coeff 1 f)⁻¹ • p.1.1.coeff 1 - (p.1.2.coeff 1 f)⁻¹ • p.1.2.coeff 1) <| by
      rintro (⟨P, hP⟩ | ⟨p, hp⟩)
      · obtain ⟨u, h₁, -, h₂⟩ := exists_nodal_vanishing hs large P P
        exact ⟨u, h₁, coeff_ne_zero (by simpa [bound, (mem_sdiff.1 hP).2] using h₂)⟩
      · obtain ⟨a, b, c⟩ := mem_offDiag.1 hp
        obtain ⟨u, h₁, h₂, h₃⟩ := pole a b c
        exact ⟨u, h₁, by simp [h₂, h₃, f₁ _ a]⟩
  have sep : Set.InjOn (fun P : Point k E => P.coeff 1 x / P.coeff 1 f) s := fun P hP Q hQ e => by_contra fun h =>
    Hx (.inr ⟨(P, Q), mem_offDiag.2 ⟨hP, hQ, h⟩⟩) (by simpa [sub_eq_zero, inv_mul_eq_div] using e)
  have nc : IsNonconstant k (-derivation k f x) := fun c => transcendental_iff_notMem_range.2 fun ⟨a, ha⟩ => by
    have (v) (hv : v ∈ c.part s) : Point.coeff ⟨c, v⟩ 1 x / Point.coeff ⟨c, v⟩ 1 f = -a := by
      let P : Point k E := ⟨c, v⟩
      have : P.coeff 2 (P.diff x + a • P.diff f) = 0 := coeff_eq_zero (m := 0) <| mem_of_restrict_eq_zero <| by
        rw [← P.derivation_mul_diff nf x]; simp [P, Algebra.smul_def, ha]
      norm_num [coeff_diff] at this
      rw [div_eq_iff (f₁ _ (Component.mem_part.1 hv))]
      linear_combination -this
    obtain ⟨v, hv, w, hw, h⟩ := one_lt_card.1 (two c)
    exact h (by simpa using sep (Component.mem_part.1 hv) (Component.mem_part.1 hw) ((this v hv).trans (this w hw).symm))
  have imm (P) (hP : P ∉ s) (h : P.coeff (-1) f = 0) : P.coeff (-1) x ≠ 0 :=
    Hx (.inl ⟨P, mem_sdiff.2 ⟨by_contra fun hn => coeff_ne_zero (P.valuation_diff nf) (by simp [hR P hn, coeff_diff, h]), hP⟩⟩)
  have line (l : Dual k E) (hl : l f ≠ 0) : ∀ᶠ a : k in cofinite, l (x + a • f) ≠ 0 :=
    (eventually_cofinite_ne (-l x / l f)).mono fun a ha e => ha <| (eq_div_iff hl).2 <| by
      rw [map_add, map_smul, smul_eq_mul] at e; linear_combination e
  obtain ⟨a, Hy, morse⟩ := ((eventually_all.2 fun i => line _ (Hf i)).and
    (eventually_morse nf nc imm (eventually_injective nf hx.1 hf.1 f₁ sep) X.branches)).exists
  have hy := add_mem hx (Submodule.smul_mem _ a hf)
  generalize x + a • f = y at hy Hy morse
  have y₁ := val hy fun P hP => Hy (.inl ⟨P, hP⟩)
  have ny := isNonconstant_of_poles some y₁
  have reg := ((mem_nodalSpace_iff_regular hs).1 hy).2
  have crit {P : Point k E} (h : 0 < P.ordDiff y) : P ∉ s ∧ P.coeff (-1) y = 0 :=
    ⟨fun hP => by have := ordDiff_eq ny (y₁ P hP) one_ne_zero; omega,
      by simpa [coeff_diff] using coeff_eq_zero (l := 0) (P.valuation_diff ny).le⟩
  replace morse {P : Point k E} (h : 0 < P.ordDiff y) := morse P (crit h).1 (crit h).2
  refine ⟨y, hy, y₁, fun P hP => reg P (hs P hP), fun P hP => ?_, fun P _ => ?_, fun P Q hP hQ e => ⟨1, ?_⟩⟩
  · have := ordDiff_nonneg ny (reg P (hs P hP)).1
    have : ¬0 < P.ordDiff y := fun h => (morse h).2.1 P hP rfl
    rw [Nat.card_unique]; omega
  · by_contra! h
    have := exp_injective ((P.valuation_diff ny).symm.trans (morse (by omega)).1)
    omega
  · rw [one_smul, one_smul]
    by_cases bP : P ∈ X.branches <;> by_cases bQ : Q ∈ X.branches <;>
      simp only [Gluing.canonical, bP, bQ, ite_false, add_zero] at hP hQ
    · exact by_contra fun h => Hy (.inr ⟨(P, Q), mem_filter.2 ⟨mem_product.2 ⟨bP, bQ⟩, h⟩⟩) (sub_eq_zero.2 e)
    · exact ((morse hQ).2.1 P bP e.symm).elim
    · exact ((morse hP).2.1 Q bQ e).elim
    · exact .inl ((morse hP).2.2 Q (crit hQ).1 (crit hQ).2 e)

end nodal
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
