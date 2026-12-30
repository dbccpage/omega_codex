import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Basic
import Gln.ForMathlib.Field.Embedding
import Gln.ForMathlib.Field.Transcendence.RelationDegree
import Gln.ForMathlib.Valuation.IntegralClosure.Normalization
import Gln.ForMathlib.Polynomial.Norm.Growth
import Gln.ForMathlib.Polynomial.Norm.RootBound
import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.Elimination.Ideal.Relation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Set

variable {R S ι κ κ' : Type} [CommRing R] [CommRing S] {d d' e e' g k l : ℕ} {b : κ → R}
  {t : ι → R} {a a' : R} {ρ : ℝ}

namespace Size

section

open Polynomial

variable (b) in
noncomputable def reesClosure : Subring R[X] :=
  (integralClosure (Algebra.adjoin ℤ (range (monomial 1 ∘ b))) R[X]).toSubring

namespace reesClosure

variable (b) in
@[simps]
noncomputable def gen (i : κ) : reesClosure b where
  val := monomial 1 (b i)
  property := isIntegral_algebraMap (R := Algebra.adjoin ℤ (range (monomial 1 ∘ b)))
    (x := ⟨_, Algebra.subset_adjoin (mem_range_self i)⟩)

theorem mem_of_isIntegral {p : R[X]} (h : IsIntegral (reesClosure b) p) : p ∈ reesClosure b :=
  isIntegral_trans (A := integralClosure _ R[X]) p h

theorem isIntegral_map {A : Type*} [CommRing A] [Algebra A S] {p : R[X]} (hp : p ∈ reesClosure b)
    (φ : R[X] →+* S) (h : ∀ i, IsIntegral A (φ (monomial 1 (b i)))) : IsIntegral A (φ p) :=
  IsIntegral.map_of_generators hp φ (by simpa using isIntegral_intCast) (forall_mem_range.2 h)

end reesClosure

def IntegrallyDominates (e k : ℕ) (b : κ → R) (a : R) : Prop :=
  ∃ y : reesClosure b, y = monomial k a ∧
    ∀ χ : reesClosure b →+* ℂ, (∀ i, ‖χ (reesClosure.gen b i)‖ ≤ 1) → ‖χ y‖ ≤ 2 ^ e

abbrev IntegralGrowth (d e : ℕ) (t : ι → R) (a : R) : Prop :=
  IntegrallyDominates e d (Option.elim · 1 t) a

abbrev IsSmallInteger (e : ℕ) (a : R) : Prop := IntegralGrowth 0 e Empty.elim a

open IntermediateField FunctionField reesClosure

namespace IntegrallyDominates

theorem mono (h : IntegrallyDominates e k b a) (le : e ≤ e') : IntegrallyDominates e' k b a :=
  h.imp fun _ ⟨eq, bound⟩ ↦ ⟨eq, fun χ small ↦ (bound χ small).trans (by bound)⟩

theorem self (b : κ → R) (i : κ) : IntegrallyDominates e 1 b (b i) :=
  ⟨gen b i, rfl, fun _ small ↦ (small i).trans (by bound)⟩

theorem pow_mul_map (h : IntegrallyDominates e k b a) (f : R →+* S) (r : S) :
    IntegrallyDominates e k (fun i ↦ r * f (b i)) (r ^ k * f a) := by
  obtain ⟨y, eq, bound⟩ := h
  let φ := eval₂RingHom (C.comp f) (monomial 1 r)
  have value (m u) : φ (monomial m u) = monomial m (r ^ m * f u) := by simp [φ, mul_comm]
  let b' (i) := r * f (b i)
  have φ_gen (i) : φ (monomial 1 (b i)) = gen b' i := by simp [value, b']
  let ψ := φ.restrict (reesClosure b) (reesClosure b') fun p hp ↦
    isIntegral_map hp φ fun i ↦ φ_gen i ▸ (gen b' i).2
  have ψ_gen (i) : ψ (gen b i) = gen b' i := Subtype.ext (φ_gen i)
  refine ⟨ψ y, (congrArg φ eq).trans (value k a), fun χ small ↦ ?_⟩
  exact bound (χ.comp ψ) (by simpa [ψ_gen])

theorem map (h : IntegrallyDominates e k b a) (f : R →+* S) :
    IntegrallyDominates e k (f ∘ b) (f a) := by
  simpa using! h.pow_mul_map f 1

theorem of_map {f : R →+* S} (injective : Function.Injective f)
    (h : IntegrallyDominates e k (f ∘ b) (f a)) : IntegrallyDominates e k b a := by
  obtain ⟨y, eq, bound⟩ := h
  let := (mapRingHom f).toAlgebra
  let O := reesClosure b
  let O' := integralClosure O S[X]
  have embeds : Function.Injective (algebraMap R[X] S[X]) := map_injective f injective
  have image (m u) : monomial m (f u) = algebraMap R[X] S[X] (monomial m u) := (map_monomial f).symm
  have le : reesClosure (f ∘ b) ≤ O'.toSubring := fun p hp ↦
    isIntegral_map hp (.id _) fun i ↦ image 1 (b i) ▸ isIntegral_algebraMap (x := gen b i)
  rw [image] at eq
  have integral : IsIntegral O (algebraMap R[X] S[X] (monomial k a)) :=
    eq ▸ (le y.2 : IsIntegral O y.1)
  have mem : monomial k a ∈ O := mem_of_isIntegral <|
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom O R[X] S[X]) embeds).1 integral
  refine ⟨⟨_, mem⟩, rfl, fun χ small ↦ ?_⟩
  have extension : Function.Injective (algebraMap O O') := fun _ _ eq ↦
    Subtype.ext (embeds (congrArg Subtype.val eq))
  obtain ⟨χ', rfl, -⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral χ
    (Ideal.comap_bot_le_of_injective _ extension)
  have same_gen (i) : Subring.inclusion le (gen _ i) = algebraMap O O' (gen b i) :=
    Subtype.ext (image ..)
  have same : Subring.inclusion le y = algebraMap O O' ⟨_, mem⟩ := Subtype.ext eq
  simpa [same] using bound (χ'.comp (Subring.inclusion le)) (by simpa [same_gen] using small)

theorem isIntegral_of_forall_isIntegral {A : Type*} [CommRing A] [Algebra A R]
    (h : IntegrallyDominates e k b a) (hb : ∀ i, IsIntegral A (b i)) : IsIntegral A a := by
  obtain ⟨y, eq, -⟩ := h
  simpa [eq] using isIntegral_map (A := A) y.2 (evalRingHom 1) (by simpa)

theorem valuation_map_le_pow (h : IntegrallyDominates e k b a) {Ω : Type} {Γ : Type*} [Field Ω]
    [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation Ω Γ) (f : R →+* Ω) {r : Ω} (ne : r ≠ 0) (le : ∀ i, v (f (b i)) ≤ v r) :
    v (f a) ≤ v r ^ k := by
  have pos : 0 < v r := by simpa [zero_lt_iff]
  have scaled : IsIntegral v.integer (r⁻¹ ^ k * f a) :=
    (h.pow_mul_map f _).isIntegral_of_forall_isIntegral fun i ↦
    (Valuation.integer.integers v).isIntegral_iff_v_le_one.2
      (by simpa [inv_mul_le_one₀ pos] using le i)
  simpa [inv_mul_le_one₀ (pow_pos pos k)] using
    (Valuation.integer.integers v).isIntegral_iff_v_le_one.1 scaled

theorem norm_map_le_two_pow_mul_pow (h : IntegrallyDominates e k b a) (f : R →+* ℂ) (pos : 0 < ρ)
    (le : ∀ i, ‖f (b i)‖ ≤ ρ) :
    ‖f a‖ ≤ 2 ^ e * ρ ^ k := by
  obtain ⟨y, eq, bound⟩ := h
  simpa [eq, abs_of_pos pos, mul_inv_le_iff₀, pos, le] using
    bound ((eval₂RingHom f (ρ : ℂ)⁻¹).comp (Subring.subtype _))

theorem trans {b' : κ' → R} (h : IntegrallyDominates e k b a)
    (h' : ∀ i, IntegrallyDominates e' l b' (b i)) :
    IntegrallyDominates (e + k * e') (k * l) b' a := by
  choose y y_eq y_le using h'
  have scaled : IntegrallyDominates e k (fun i ↦ (y i).1) (monomial (k * l) a) := by
    simpa only [y_eq, ← pow_mul', X_pow_mul_C, C_mul_X_pow_eq_monomial] using
      h.pow_mul_map C (X ^ l)
  let z : reesClosure b' :=
    ⟨monomial (k * l) a, scaled.isIntegral_of_forall_isIntegral fun i ↦ (y i).2⟩
  have within : IntegrallyDominates e k y z := of_map (Subring.subtype_injective _) scaled
  refine ⟨z, rfl, fun χ small ↦ ?_⟩
  calc ‖χ z‖ ≤ 2 ^ e * (2 ^ e') ^ k :=
        within.norm_map_le_two_pow_mul_pow χ (by positivity) fun i ↦ y_le i χ small
    _ = 2 ^ (e + k * e') := by ring

theorem of_range_subset {b' : κ' → R} (h : IntegrallyDominates e k b a)
    (subset : range b ⊆ range b') :
    IntegrallyDominates e k b' a := by
  choose j eq using range_subset_iff.1 subset
  exact mul_one k ▸ h.trans (e' := 0) fun i ↦ eq i ▸ self b' (j i)

theorem integralGrowth (h : IntegrallyDominates e k b a) : IntegralGrowth k e b a :=
  h.of_range_subset (range_subset_iff.2 fun i ↦ ⟨some i, rfl⟩)

theorem intCast {n : ℤ} (le : n.natAbs ≤ 2 ^ e) : IntegrallyDominates e 0 b n :=
  ⟨n, by simp, fun _ _ ↦ by simpa using (Nat.cast_le (α := ℝ)).2 le⟩

theorem natCast {n : ℕ} (le : n ≤ 2 ^ e) : IntegrallyDominates e 0 b n := by
  simpa using intCast (n := n) le

theorem zero : IntegrallyDominates e k b 0 := ⟨0, by simp⟩

theorem one : IntegrallyDominates e 0 b 1 := by simpa using natCast Nat.one_le_two_pow

theorem mul (h : IntegrallyDominates e k b a) (h' : IntegrallyDominates e' l b a') :
    IntegrallyDominates (e + e') (k + l) b (a * a') := by
  obtain ⟨y, eq, le⟩ := h
  obtain ⟨y', eq', le'⟩ := h'
  exact ⟨y * y', by simp [eq, eq', monomial_mul_monomial], fun χ small ↦ by
    grw [map_mul, norm_mul, le χ small, le' χ small, pow_add]⟩

theorem neg (h : IntegrallyDominates e k b a) : IntegrallyDominates e k b (-a) := by
  simpa using h.mul (intCast (n := -1) (e := 0) le_rfl)

theorem prod {I : Finset ι} {u : ι → R} {e k : ι → ℕ}
    (hu : ∀ j ∈ I, IntegrallyDominates (e j) (k j) b (u j)) :
    IntegrallyDominates (∑ j ∈ I, e j) (∑ j ∈ I, k j) b (∏ j ∈ I, u j) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons j I _ ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons, Finset.prod_cons] using hu.1.mul (ih hu.2)

theorem pow (h : IntegrallyDominates e k b a) (m : ℕ) :
    IntegrallyDominates (m * e) (m * k) b (a ^ m) := by
  simpa using prod (I := .range m) fun _ _ ↦ h

theorem sum {I : Finset ι} {u : ι → R} (card_le : I.card ≤ 2 ^ e')
    (hu : ∀ j ∈ I, IntegrallyDominates e k b (u j)) :
    IntegrallyDominates (e + e') k b (∑ j ∈ I, u j) := by
  choose! y eq le using hu
  refine ⟨∑ j ∈ I, y j, by simp [Finset.sum_congr rfl eq], fun χ small ↦ ?_⟩
  grw [map_sum, norm_sum_le_of_le _ (le · · χ small), Finset.sum_const, nsmul_eq_mul, card_le]
  exact le_of_eq (by push_cast; ring)

theorem sub (h : IntegrallyDominates e k b a) (h' : IntegrallyDominates e k b a') :
    IntegrallyDominates (e + 1) k b (a - a') := by
  simpa [sub_eq_add_neg] using sum (I := .univ) (u := ![a, -a']) (e' := 1) le_rfl
    (by simpa [Fin.forall_fin_two] using ⟨h, h'.neg⟩)

theorem esymm [Fintype ι] {u : ι → R} (card_le : Fintype.card ι ≤ 2 ^ e')
    (hu : ∀ i, IntegrallyDominates e k b (u i)) (j : ℕ) :
    IntegrallyDominates (j * (e + e')) (j * k) b ((Finset.univ.val.map u).esymm j) := by
  rw [Finset.esymm_map_val, mul_add]
  refine sum ?_ fun I hI ↦ ?_
  · grw [Finset.card_powersetCard, Nat.choose_le_pow, Finset.card_univ, card_le, pow_mul']
  · simpa [Finset.mem_powersetCard_univ.1 hI] using prod (I := I) fun i _ ↦ hu i

theorem of_pow {m : ℕ} (pos : 0 < m) (h : IntegrallyDominates (m * e) (m * k) b (a ^ m)) :
    IntegrallyDominates e k b a := by
  obtain ⟨y, eq, le⟩ := h
  rw [mul_comm, ← monomial_pow] at eq
  have power : monomial k a ^ m ∈ reesClosure b := by simpa only [eq] using y.2
  have mem : monomial k a ∈ reesClosure b := IsIntegral.of_pow pos power
  obtain rfl : y = ⟨_, mem⟩ ^ m := Subtype.ext eq
  refine ⟨⟨_, mem⟩, rfl, fun χ small ↦ le_of_pow_le_pow_left₀ pos.ne' (by positivity) ?_⟩
  simpa only [map_pow, norm_pow, pow_mul'] using le χ small

theorem of_monic_of_isRoot {p : R[X]} (monic : p.Monic) (root : p.IsRoot a)
    (coeff : ∀ i < p.natDegree,
    IntegrallyDominates ((p.natDegree - i) * e) ((p.natDegree - i) * k) b (p.coeff i)) :
    IntegrallyDominates (e + 1) k b a := by
  nontriviality R using Subsingleton.eq_zero a, zero
  choose! y eq le using coeff
  set n := p.natDegree
  let q : (reesClosure b)[X] := X ^ n + ∑ i : Fin n, C (y i) * X ^ i.1
  have q_monic : q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have q_degree : q.natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt (by simpa using degree_sum_fin_lt _), natDegree_X_pow]
  have term (i : Fin n) (u) : y i * monomial (k * i) u = monomial (k * n) (p.coeff i * u) := by
    rw [eq i i.2, monomial_mul_monomial, mul_comm _ k, ← mul_add, Nat.sub_add_cancel i.2.le]
  have q_root : q.eval₂ (Subring.subtype _) (monomial k a) = 0 := by
    rw [monic.as_sum, Finset.sum_range] at root
    simpa [q, eval_finsetSum, eval₂_finsetSum, term] using congrArg (monomial (k * n)) root
  let z : reesClosure b := ⟨monomial k a, mem_of_isIntegral ⟨q, q_monic, q_root⟩⟩
  refine ⟨z, rfl, fun χ small ↦ ?_⟩
  have z_root : q.IsRoot z := Subtype.ext ((eval₂_at_apply _ z).symm.trans q_root)
  obtain ⟨j, lt, fujiwara⟩ := (q_monic.map χ).exists_norm_pow_le_of_isRoot (z_root.mapBy χ)
  rw [q_monic.natDegree_map, q_degree] at lt fujiwara
  have q_coeff : q.coeff j = y j := by
    simp [q, ← Finset.sum_range fun i : ℕ ↦ C (y i) * X ^ i, lt, lt.ne]
  refine le_of_pow_le_pow_left₀ (Nat.sub_ne_zero_of_lt lt) (by positivity) ?_
  grw [fujiwara, coeff_map, q_coeff, le j lt χ small]
  exact le_of_eq (by ring)

end IntegrallyDominates

theorem IsSmallInteger.mono (h : IsSmallInteger e a) (le : e ≤ e') : IsSmallInteger e' a :=
  IntegrallyDominates.mono h le

namespace IntegralGrowth

theorem mono (h : IntegralGrowth d e t a) (hd : d ≤ d') (he : e ≤ e') :
    IntegralGrowth d' e' t a := by
  simpa [hd] using (IntegrallyDominates.mono h he).mul
    ((IntegrallyDominates.self (e := 0) _ none).pow (d' - d))

theorem self (t : ι → R) (i : ι) : IntegralGrowth 1 0 t (t i) := IntegrallyDominates.self _ (some i)

theorem of_range_subset {u : κ → R} (h : IntegralGrowth d e t a) (subset : range t ⊆ range u) :
    IntegralGrowth d e u a :=
  IntegrallyDominates.of_range_subset h
    (by simpa only [Option.range_elim] using insert_subset_insert subset)

theorem isIntegral_of_forall_isIntegral {A : Type*} [CommRing A] [Algebra A R]
    (h : IntegralGrowth d e t a) (ht : ∀ i, IsIntegral A (t i)) : IsIntegral A a :=
  IntegrallyDominates.isIntegral_of_forall_isIntegral h (Option.rec isIntegral_one ht)

theorem isIntegral (h : IntegralGrowth d e t a) :
    IsIntegral (Algebra.adjoin ℤ (range t)) a :=
  h.isIntegral_of_forall_isIntegral fun i ↦
    isIntegral_algebraMap
      (x := (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℤ (range t)))

theorem comp_iff (f : R →+* S) {a : S} :
    IntegralGrowth d e (f ∘ t) a ↔ IntegrallyDominates e d (f ∘ (Option.elim · 1 t)) a := by
  rw [show f ∘ (Option.elim · 1 t) = (Option.elim · 1 (f ∘ t)) from funext (by simp [Option.forall])]

theorem map (h : IntegralGrowth d e t a) (f : R →+* S) : IntegralGrowth d e (f ∘ t) (f a) :=
  (comp_iff f).2 (IntegrallyDominates.map h f)

theorem map_of_empty (h : IntegralGrowth d e Empty.elim a) (f : R →+* S) {b : κ → S} :
    IntegrallyDominates e 0 b (f a) := by
  simpa using (IntegrallyDominates.map h f).trans (e' := 0) (l := 0)
    (Option.rec (by simpa using .one) Empty.rec)

theorem of_map {f : R →+* S} (injective : Function.Injective f)
    (h : IntegralGrowth d e (f ∘ t) (f a)) :
    IntegralGrowth d e t a :=
  IntegrallyDominates.of_map injective ((comp_iff f).1 h)

theorem subring (h : IntegralGrowth d e t a) {A : Subring R} (ht : ∀ i, t i ∈ A) (ha : a ∈ A) :
    IntegralGrowth d e (⟨t ·, ht _⟩ : ι → A) ⟨a, ha⟩ :=
  of_map A.subtype_injective h

theorem norm_map_le (h : IntegralGrowth d e t a) (f : R →+* ℂ) (one_le : 1 ≤ ρ)
    (le : ∀ i, ‖f (t i)‖ ≤ ρ) :
    ‖f a‖ ≤ 2 ^ e * ρ ^ d :=
  IntegrallyDominates.norm_map_le_two_pow_mul_pow h f (by positivity) (Option.rec (by simpa) le)

theorem integrallyDominates (h : IntegralGrowth d e (monomial 1 ∘ t) (monomial k a)) :
    IntegrallyDominates e k t a := by
  have mem : monomial k a ∈ reesClosure t := h.isIntegral
  have within : IntegralGrowth d e (gen t) ⟨_, mem⟩ := h.subring (fun i ↦ (gen t i).2) mem
  exact ⟨⟨_, mem⟩, rfl, fun χ small ↦ by simpa using within.norm_map_le χ le_rfl small⟩

theorem of_mem_smallPolyValues (ha : a ∈ smallPolyValues g (range t)) :
    IntegralGrowth g g t a := by
  let x := gen (Option.elim · 1 t)
  let j := (reesClosure (Option.elim · 1 t)).subtype
  have X_mem : X ∈ range (j ∘ x) := ⟨none, monomial_one_one_eq_X⟩
  have scaled (i) : X * C (t i) ∈ range (j ∘ x) :=
    ⟨some i, by simp [j, x, C_mul_X_eq_monomial]⟩
  have homogeneous : X ^ g * C a ∈ smallPolyValues g (range (j ∘ x)) :=
    pow_mul_mem_smallPolyValues_of_mul_mem X_mem
      (by simpa only [forall_mem_image, forall_mem_range])
      (map_mem_smallPolyValues C (mapsTo_image ..) ha)
  obtain ⟨y, small, eq⟩ : monomial g a ∈ j '' smallPolyValues g (range x) := by
    rwa [image_smallPolyValues, ← range_comp, ← C_mul_X_pow_eq_monomial, mul_comm]
  refine ⟨y, eq, fun χ le ↦ ?_⟩
  have value : χ y ∈ smallPolyValues g {w | ‖w‖ ≤ 1} :=
    map_mem_smallPolyValues χ (forall_mem_range.2 le) small
  simpa using! absoluteValue_le_of_mem_smallPolyValues (NormedField.toAbsoluteValue ℂ) le_rfl
    (fun _ ↦ id) value

theorem coeff_minpoly {E K : Type} [Field E] [Field K] [Algebra E K] {t : ι → E} {a : K} {n : ℕ}
    (h : IntegralGrowth d e (algebraMap E K ∘ t) a) (degree_le : (minpoly E a).natDegree ≤ n)
    (i : ℕ) : IntegralGrowth (n * d) (n * (e + n)) t ((minpoly E a).coeff i) := by
  classical
  have integral : IsIntegral E a := h.isIntegral_of_forall_isIntegral fun _ ↦ isIntegral_algebraMap
  let f := algebraMap E (AlgebraicClosure E)
  let p := (minpoly E a).map f
  have generic : IntegralGrowth d e (algebraMap E E⟮a⟯ ∘ t) (AdjoinSimple.gen E a) :=
    of_map (f := algebraMap E⟮a⟯ K) Subtype.val_injective h
  have conjugate (z : p.roots) : IntegralGrowth d e (f ∘ t) z.1 := by
    simpa [Function.comp_def, algHomAdjoinIntegralEquiv_symm_apply_gen] using generic.map
      ((algHomAdjoinIntegralEquiv E integral).symm ⟨z.1, Multiset.coe_mem⟩).toRingHom
  replace degree_le : p.natDegree ≤ n := natDegree_map_le.trans degree_le
  have card_le : Fintype.card p.roots ≤ 2 ^ n := by
    grw [Multiset.card_coe, p.card_roots', degree_le, ← n.lt_two_pow_self]
  have symmetric {j} (le : j ≤ n) :
      IntegralGrowth (n * d) (n * (e + n)) (f ∘ t) (p.roots.esymm j) :=
    Multiset.map_univ_coe p.roots ▸ mono (.esymm card_le conjugate j) (by gcongr) (by gcongr)
  refine of_map f.injective ?_
  rw [← coeff_map]
  obtain lt | le := lt_or_ge p.natDegree i
  · exact coeff_eq_zero_of_natDegree_lt lt ▸ .zero
  rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p) le]
  simpa [p, (minpoly.monic integral).leadingCoeff] using
    (IntegrallyDominates.intCast (n := (-1) ^ (p.natDegree - i)) (e := 0) (by simp)).mul
      (symmetric (tsub_le_self.trans degree_le))

end IntegralGrowth

end

namespace IntegralGrowth

open MvPolynomial IntermediateField

variable [Fintype ι]

theorem polySizeLE {P : MvPolynomial ι ℤ} (h : IntegralGrowth d e X P) :
    PolySizeLE (d + e + Fintype.card ι * d) P := by
  have eval_le (ρ : ℝ) (one_le : 1 ≤ ρ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = ρ) :
      ‖eval z (P.map (Int.castRingHom ℂ))‖ ≤ 2 ^ e * ρ ^ d := by
    simpa [eval_map] using h.norm_map_le (eval₂Hom (Int.castRingHom ℂ) z) one_le (by simp [hz])
  have degree_le : P.totalDegree ≤ d := by
    simpa only [totalDegree, support_map_of_injective P (Int.castRingHom ℂ).injective_int]
      using totalDegree_le_of_norm_eval_le eval_le
  have coeff_le (ν : ι →₀ ℕ) : ((P.coeff ν).natAbs : ℝ) ≤ 2 ^ e := by
    simpa [coeff_map] using norm_coeff_mul_pow_le zero_le_one (eval_le 1 le_rfl) ν
  refine ⟨by omega, ?_⟩
  calc ∑ ν ∈ P.support, (P.coeff ν).natAbs ≤ P.support.card * 2 ^ e :=
      Finset.sum_le_card_nsmul _ _ _ fun ν _ => mod_cast coeff_le ν
    _ ≤ (2 ^ d) ^ Fintype.card ι * 2 ^ e := by
      grw [card_support_le_pow_of_totalDegree_le degree_le, Nat.add_one_le_of_lt d.lt_two_pow_self]
    _ = 2 ^ (e + Fintype.card ι * d) := by ring
    _ ≤ 2 ^ (d + e + Fintype.card ι * d) := Nat.pow_le_pow_right two_pos (by omega)

variable {K : Type} [Field K] [CharZero K] {t : ι → K} {a : K}
    (independent : AlgebraicIndependent ℚ t)
include independent

omit [Fintype ι] in
theorem _root_.AlgebraicIndependent.exists_aeval_eq_of_isIntegral
    (integral : IsIntegral (Algebra.adjoin ℤ (range t)) a) (mem : a ∈ adjoin ℚ (range t)) :
    ∃ P : MvPolynomial ι ℤ, aeval t P = a := by
  let R := MvPolynomial ι ℤ
  algebraize [(aeval (R := ℤ) t).toRingHom]
  replace independent : AlgebraicIndependent ℤ t := independent.restrictScalars Int.cast_injective
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 independent
  replace integral : IsIntegral R a := isIntegral_adjoin_range_iff_isIntegralElem.1 integral
  let := FractionRing.liftAlgebra R K
  let E := (algebraMap (FractionRing R) K).fieldRange
  have generators (i) : t i ∈ E :=
    ⟨algebraMap R _ (X i), (IsScalarTower.algebraMap_apply ..).symm.trans (aeval_X t i)⟩
  obtain ⟨b, rfl⟩ : a ∈ E := adjoin_le_subfield ℚ _
    (range_subset_iff.2 (SubfieldClass.ratCast_mem E)) (range_subset_iff.2 generators) mem
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff_of_faithful.1 integral)
  exact ⟨P, IsScalarTower.algebraMap_apply R _ K P⟩

theorem mem_smallPolyValues (h : IntegralGrowth d e t a) (mem : a ∈ adjoin ℚ (range t)) :
    a ∈ smallPolyValues (d + e + Fintype.card ι * d) (range t) := by
  obtain ⟨P, rfl⟩ := independent.exists_aeval_eq_of_isIntegral h.isIntegral mem
  have growth : IntegralGrowth d e X P := of_map (f := (aeval t).toRingHom)
    (independent.restrictScalars Int.cast_injective) (by simpa [Function.comp_def] using h)
  exact mem_smallPolyValues_range.2 ⟨P, growth.polySizeLE, rfl⟩

theorem mem_smallRoots {σ : GrowthScale} {s : ℕ} (card_le : Fintype.card ι ≤ σ.dim s)
    (h : IntegralGrowth (σ s) (σ s) t a)
    (degree_le : (minpoly (adjoin ℚ (range t)) a).natDegree ≤ σ s) :
    a ∈ smallRoots (σ (s + 10)) (range t) := by
  set E := adjoin ℚ (range t)
  let t' (i) : E := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  replace h : IntegralGrowth (σ s) (σ s) (algebraMap E K ∘ t') a := h
  let p := (minpoly E a).map (algebraMap E K)
  have coeff (i) : p.coeff i ∈ smallPolyValues (σ (s + 8)) (range t) := by
    rw [Polynomial.coeff_map]
    exact smallPolyValues_mono (by small) subset_rfl
      (((h.coeff_minpoly degree_le i).map (algebraMap E K)).mem_smallPolyValues independent
        (Subtype.prop _))
  have small : p ∈ smallPolyValues (σ (s + 10)) (insert .X (Polynomial.C '' range t)) :=
    smallPolyValues_mono (by small) subset_rfl
    (polynomial_mem_smallPolyValues_of_coeff (Polynomial.natDegree_map_le.trans degree_le) coeff)
  have integral : IsIntegral E a := h.isIntegral_of_forall_isIntegral fun _ ↦ isIntegral_algebraMap
  exact ⟨p, small, Polynomial.map_ne_zero (minpoly.ne_zero integral), by simp [p]⟩

end IntegralGrowth

end Size
