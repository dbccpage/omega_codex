import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LimitMean

open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace Lim

variable {n : ℕ} (F : ℕ → Fam n) (𝒰 : Ultrafilter ℕ)

def LimitsOfDegree (k : ℤ) : Set (R F) := {r | ∃ z, Gd 𝒰 z ∧ r = img 𝒰 z k}
def LimitsOfDegreeMonoid (k : ℤ) : AddSubmonoid (R F) := AddSubmonoid.closure (LimitsOfDegree F 𝒰 k)
def X : R F := img 𝒰 (fun i => (F i).c : ListSequence F) 1
def O : Set (R F) := {o | ∃ a e : ℕ, o ∈ LimitsOfDegree F 𝒰 (a - e) ∧ ∃ r ∈ LimitsOfDegreeMonoid F 𝒰 (a - e), X F 𝒰 ^ a * bar (X F 𝒰) ^ e = o + r}
abbrev A : Subring (R F) := Subring.closure (O F 𝒰)

variable {F}
def H (a b : R F) (m : ℤ) : Prop := Has 𝒰 (fun q => tr q a * conj (tr q b)) m
variable {𝒰}

theorem degree_unique_of_mem_basis {o : R F} {k l : ℤ} (h : o ∈ LimitsOfDegree F 𝒰 k) (h' : o ∈ LimitsOfDegree F 𝒰 l) : k = l := by
  obtain ⟨z, h1, rfl⟩ := h
  obtain ⟨z', h2, e⟩ := h'
  exact (img_inj h1 h2 e).2

theorem H_pair {o o' : R F} {k l : ℤ} (h : o ∈ LimitsOfDegree F 𝒰 k) (h' : o' ∈ LimitsOfDegree F 𝒰 l) : H 𝒰 o o' (if o = o' then 1 else 0) := by
  obtain ⟨z, h1, rfl⟩ := h
  obtain ⟨z', h2, rfl⟩ := h'
  refine (has_pair h1 h2 k l).of_eq (fun _ => rfl) (congrArg _ (if_congr ⟨?_, img_inj h1 h2⟩ rfl rfl))
  rintro ⟨e, rfl⟩
  exact img_congr h1 e k

theorem H_self {o : R F} {k : ℤ} (h : o ∈ LimitsOfDegree F 𝒰 k) : H 𝒰 o o 1 := by simpa using H_pair h h

theorem H_zero (y : R F) : H 𝒰 0 y 0 := (has_const 0).of_eq (fun q => by simp) (by simp)
theorem H.add {a b y : R F} {m m' : ℤ} (h : H 𝒰 a y m) (h' : H 𝒰 b y m') : H 𝒰 (a + b) y (m + m') :=
  (Has.add h h').of_eq (fun q => by rw [map_add, add_mul]) (by simp)
theorem H.smul (c : ℤ) {a y : R F} {m : ℤ} (h : H 𝒰 a y m) : H 𝒰 (c • a) y (c * m) :=
  (Has.smul c h).of_eq (fun q => by rw [map_zsmul, zsmul_eq_mul, mul_assoc]) (by simp)
theorem H.neg {a y : R F} {m : ℤ} (h : H 𝒰 a y m) : H 𝒰 (-a) y (-m) := by simpa using h.smul (-1)
theorem H.of_eq {a b a' b' : R F} {m : ℤ} (h : H 𝒰 a b m) (e : ∀ q, tr q a * conj (tr q b) = tr q a' * conj (tr q b')) : H 𝒰 a' b' m :=
  Has.of_eq h e rfl

theorem H.small {e y : R F} {m l : ℤ} {c : ℝ} (h : H 𝒰 e y m) (hy : y ∈ LimitsOfDegree F 𝒰 l) (hc : c < 1) (he : ∀ q, ‖tr q e‖ ≤ c) : m ≤ 0 := by
  obtain ⟨q₀⟩ : Nonempty (Q F) := inferInstance
  have h0 : 0 ≤ c := (norm_nonneg _).trans (he q₀)
  have h1 := (Has.add h h).le ((has_const ((c ^ 2 : ℝ) : ℂ)).add (H_self hy)) fun q => by
    have h2 := Complex.re_le_norm (tr q e * conj (tr q y))
    rw [norm_mul, Complex.norm_conj] at h2
    have h3 : (tr q y * conj (tr q y)).re = ‖tr q y‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h4 := mul_le_mul_of_nonneg_right (he q) (norm_nonneg (tr q y))
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, h3]
    nlinarith [sq_nonneg (c - ‖tr q y‖)]
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.intCast_re, Complex.intCast_re, Int.cast_one] at h1
  have h5 : (m : ℝ) < 1 := by nlinarith
  have h6 : m < 1 := by exact_mod_cast h5
  omega

theorem mem_Nk_of_mem_Ok {o : R F} {k : ℤ} (h : o ∈ LimitsOfDegree F 𝒰 k) : o ∈ LimitsOfDegreeMonoid F 𝒰 k := AddSubmonoid.subset_closure h
theorem one_mem_degree_zero : (1 : R F) ∈ LimitsOfDegree F 𝒰 0 := ⟨_, eventuallyConstantLength_one, img_one.symm⟩
theorem X_mem_bounded_one : X F 𝒰 ∈ LimitsOfDegree F 𝒰 1 := ⟨_, eventuallyConstantLength_c, rfl⟩
theorem bar_mem_basis_neg_degree {o : R F} {k : ℤ} (h : o ∈ LimitsOfDegree F 𝒰 k) : bar o ∈ LimitsOfDegree F 𝒰 (-k) := by
  obtain ⟨z, h1, rfl⟩ := h
  exact ⟨_, h1.star, bar_img h1 k⟩

theorem bar_mem_cone_neg_degree {r : R F} {k : ℤ} (h : r ∈ LimitsOfDegreeMonoid F 𝒰 k) : bar r ∈ LimitsOfDegreeMonoid F 𝒰 (-k) := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact mem_Nk_of_mem_Ok (bar_mem_basis_neg_degree hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b

theorem basis_mul_basis_mem_cone {o o' : R F} {k l : ℤ} (h : o ∈ LimitsOfDegree F 𝒰 k) (h' : o' ∈ LimitsOfDegree F 𝒰 l) : o * o' ∈ LimitsOfDegreeMonoid F 𝒰 (k + l) := by
  obtain ⟨z, h1, rfl⟩ := h
  obtain ⟨z', h2, rfl⟩ := h'
  obtain ⟨V, h3, h4⟩ := exists_mul h1 h2
  rw [img_mul h1 h2 V h3 h4]
  refine multiset_sum_mem _ fun a ha => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  exact mem_Nk_of_mem_Ok ⟨y, h3 y hy, rfl⟩

theorem cone_mul_mem_add_degree {r r' : R F} {k l : ℤ} (h : r ∈ LimitsOfDegreeMonoid F 𝒰 k) (h' : r' ∈ LimitsOfDegreeMonoid F 𝒰 l) : r * r' ∈ LimitsOfDegreeMonoid F 𝒰 (k + l) := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    induction h' using AddSubmonoid.closure_induction with
    | mem y hy => exact basis_mul_basis_mem_cone hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ a b => rw [add_mul]; exact add_mem a b

theorem pow_mem_Nk_mul {r : R F} {k : ℤ} (h : r ∈ LimitsOfDegreeMonoid F 𝒰 k) (a : ℕ) : r ^ a ∈ LimitsOfDegreeMonoid F 𝒰 (a * k) := by
  induction a with
  | zero => simpa using mem_Nk_of_mem_Ok (one_mem_degree_zero (F := F) (𝒰 := 𝒰))
  | succ a ih =>
    have := cone_mul_mem_add_degree ih h
    rwa [← pow_succ, ← add_one_mul, ← Nat.cast_succ] at this

theorem pow_mul_bar_pow_mem_cone (a e : ℕ) : X F 𝒰 ^ a * bar (X F 𝒰) ^ e ∈ LimitsOfDegreeMonoid F 𝒰 (a - e) := by
  have := cone_mul_mem_add_degree (pow_mem_Nk_mul (mem_Nk_of_mem_Ok (X_mem_bounded_one (F := F) (𝒰 := 𝒰))) a) (pow_mem_Nk_mul (mem_Nk_of_mem_Ok (bar_mem_basis_neg_degree (X_mem_bounded_one (F := F) (𝒰 := 𝒰)))) e)
  rwa [mul_one, mul_neg_one, ← sub_eq_add_neg] at this

theorem exists_nonneg_multiplicity_of_mem_cone {r y : R F} {k l : ℤ} (h : r ∈ LimitsOfDegreeMonoid F 𝒰 k) (hy : y ∈ LimitsOfDegree F 𝒰 l) : ∃ m : ℤ, H 𝒰 r y m ∧ 0 ≤ m ∧ (m ≠ 0 → l = k) := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    refine ⟨_, H_pair hx hy, by split_ifs <;> simp, fun h => ?_⟩
    by_cases e : x = y
    · exact degree_unique_of_mem_basis hy (e ▸ hx)
    · simp [e] at h
  | zero => exact ⟨0, H_zero y, le_rfl, fun h => absurd rfl h⟩
  | add x x' _ _ a b =>
    obtain ⟨m, a1, a2, a3⟩ := a
    obtain ⟨m', b1, b2, b3⟩ := b
    refine ⟨m + m', a1.add b1, add_nonneg a2 b2, fun h => ?_⟩
    by_cases e : m = 0
    · exact b3 (by omega)
    · exact a3 e

theorem one_O : (1 : R F) ∈ O F 𝒰 := ⟨0, 0, by simpa using one_mem_degree_zero, 0, zero_mem _, by simp⟩
theorem X_O : X F 𝒰 ∈ O F 𝒰 := ⟨1, 0, by simpa using X_mem_bounded_one, 0, zero_mem _, by simp⟩
theorem bar_O {o : R F} (h : o ∈ O F 𝒰) : bar o ∈ O F 𝒰 := by
  obtain ⟨a, e, h1, r, h2, h3⟩ := h
  refine ⟨e, a, by simpa using bar_mem_basis_neg_degree h1, bar r, by simpa using bar_mem_cone_neg_degree h2, ?_⟩
  rw [← map_add, ← h3, map_mul, map_pow, map_pow, bar_bar, mul_comm]

theorem mul_O {o o' : R F} {k l : ℤ} (h : o ∈ O F 𝒰) (h' : o' ∈ O F 𝒰) (hk : o ∈ LimitsOfDegree F 𝒰 k) (hl : o' ∈ LimitsOfDegree F 𝒰 l) (V : Multiset (R F))
    (hV : ∀ y ∈ V, y ∈ LimitsOfDegree F 𝒰 (k + l)) (e : o * o' = V.sum) : ∀ y ∈ V, y ∈ O F 𝒰 := by
  intro y hy
  obtain ⟨a, c, h1, r, h2, h3⟩ := h
  obtain ⟨a', c', h1', r', h2', h3'⟩ := h'
  obtain rfl := degree_unique_of_mem_basis hk h1
  obtain rfl := degree_unique_of_mem_basis hl h1'
  obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hy
  have hd : ((a + a' : ℕ) : ℤ) - (c + c' : ℕ) = a - c + (a' - c') := by push_cast; ring
  refine ⟨a + a', c + c', hd ▸ hV y hy, U.sum + (o * r' + r * (o' + r')), ?_, ?_⟩
  · rw [hd]
    exact add_mem (multiset_sum_mem _ fun x hx => mem_Nk_of_mem_Ok (hV x (Multiset.mem_cons_of_mem hx)))
      (add_mem (cone_mul_mem_add_degree (mem_Nk_of_mem_Ok h1) h2') (cone_mul_mem_add_degree h2 (add_mem (mem_Nk_of_mem_Ok h1') h2')))
  · rw [Multiset.sum_cons] at e
    rw [pow_add, pow_add, mul_mul_mul_comm, h3, h3', ← add_assoc, ← e]
    ring

theorem exists_sequence_and_degree (o : O F 𝒰) : ∃ p : ListSequence F × ℤ, Gd 𝒰 p.1 ∧ o.1 = img 𝒰 p.1 p.2 := by
  obtain ⟨a, e, ⟨z, h1, h2⟩, -⟩ := o.2
  exact ⟨(z, a - e), h1, h2⟩

def chosenSequence (o : O F 𝒰) : ListSequence F := (exists_sequence_and_degree o).choose.1
def dg (o : O F 𝒰) : ℤ := (exists_sequence_and_degree o).choose.2
theorem Gd_zz_holds (o : O F 𝒰) : Gd 𝒰 (chosenSequence o) := (exists_sequence_and_degree o).choose_spec.1
theorem eq_img (o : O F 𝒰) : o.1 = img 𝒰 (chosenSequence o) (dg o) := (exists_sequence_and_degree o).choose_spec.2
theorem val_mem_Ok_dg (o : O F 𝒰) : o.1 ∈ LimitsOfDegree F 𝒰 (dg o) := ⟨_, Gd_zz_holds o, eq_img o⟩
theorem sequence_eventuallyEq_and_degree_eq {o : O F 𝒰} {z : ListSequence F} {k : ℤ} (h : Gd 𝒰 z) (e : o.1 = img 𝒰 z k) : (∀ᶠ i in (𝒰 : Filter ℕ), chosenSequence o i = z i) ∧ dg o = k :=
  img_inj (Gd_zz_holds o) h ((eq_img o).symm.trans e)
theorem wt_eq {o : O F 𝒰} {z : ListSequence F} {k : ℤ} (h : Gd 𝒰 z) (e : o.1 = img 𝒰 z k) (q : Q F) : wt 𝒰 (chosenSequence o) (dg o) q = wt 𝒰 z k q :=
  wt_of_img (Gd_zz_holds o) h ((eq_img o).symm.trans e) q

def bv (o : O F 𝒰) : A F 𝒰 := ⟨o.1, Subring.subset_closure o.2⟩

theorem basisVector_mul_eq_sum (o o' : O F 𝒰) : ∃ W : Multiset (O F 𝒰), bv o * bv o' = (W.map bv).sum ∧
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ v, tens (chosenSequence o i v) (chosenSequence o' i v) = (W.map (chosenSequence · i v)).sum := by
  obtain ⟨V, h1, h2⟩ := exists_mul (Gd_zz_holds o) (Gd_zz_holds o')
  have h3 := img_mul (Gd_zz_holds o) (Gd_zz_holds o') V h1 h2 (dg o) (dg o')
  rw [← eq_img, ← eq_img] at h3
  have h4 := mul_O o.2 o'.2 (val_mem_Ok_dg o) (val_mem_Ok_dg o') _ (fun a ha => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨y, h1 y hy, rfl⟩) h3
  obtain ⟨f, hf⟩ : ∃ f : ListSequence F → O F 𝒰, ∀ y ∈ V, (f y).1 = img 𝒰 y (dg o + dg o') :=
    ⟨fun y => if h : y ∈ V then ⟨_, h4 _ (Multiset.mem_map_of_mem _ h)⟩ else o, fun y hy => by simp [hy]⟩
  refine ⟨V.map f, Subtype.ext ?_, ?_⟩
  · refine h3.trans (Eq.trans ?_ (map_multiset_sum (A F 𝒰).subtype _).symm)
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun y hy => (hf y hy).symm
  · filter_upwards [h2, ev_all V _ fun y hy => (sequence_eventuallyEq_and_degree_eq (h1 y hy) (hf y hy)).1] with i a b v
    rw [a, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun y hy => (congrFun (b y hy) v).symm

theorem H_lc (f : O F 𝒰 →₀ ℤ) {y : R F} {l : ℤ} (hy : y ∈ LimitsOfDegree F 𝒰 l) :
    H 𝒰 (Finsupp.linearCombination ℤ bv f).1 y (if h : y ∈ O F 𝒰 then f ⟨y, h⟩ else 0) := by
  induction f using Finsupp.induction_linear with
  | zero => simpa using H_zero y
  | add f g a b =>
    rw [map_add]
    have e : (if h : y ∈ O F 𝒰 then (f + g) ⟨y, h⟩ else 0) =
        (if h : y ∈ O F 𝒰 then f ⟨y, h⟩ else 0) + if h : y ∈ O F 𝒰 then g ⟨y, h⟩ else 0 := by
      split_ifs <;> simp
    rw [e]
    exact a.add b
  | single o c =>
    rw [Finsupp.linearCombination_single]
    have e : (if h : y ∈ O F 𝒰 then (Finsupp.single o c) ⟨y, h⟩ else 0) = c * if o.1 = y then 1 else 0 := by
      by_cases h1 : o.1 = y
      · subst h1
        simp
      · by_cases h2 : y ∈ O F 𝒰
        · have h3 : o ≠ ⟨y, h2⟩ := fun e => h1 (congrArg Subtype.val e)
          simp [h1, h2, h3]
        · simp [h1, h2]
    rw [e]
    exact (H_pair (val_mem_Ok_dg o) hy).smul c

theorem linearIndependent_bv : LinearIndependent ℤ (bv (F := F) (𝒰 := 𝒰)) := by
  rw [linearIndependent_iff]
  intro f hf
  ext o
  have h1 := H_lc f (val_mem_Ok_dg o)
  rw [hf] at h1
  simpa using Has.uniq h1 (H_zero _)

theorem top_le_span_range_bv : ⊤ ≤ Submodule.span ℤ (Set.range (bv (F := F) (𝒰 := 𝒰))) := by
  have hm : ∀ x ∈ Submodule.span ℤ (Set.range (bv (F := F) (𝒰 := 𝒰))), ∀ y ∈ Submodule.span ℤ (Set.range (bv (F := F) (𝒰 := 𝒰))),
      x * y ∈ Submodule.span ℤ (Set.range (bv (F := F) (𝒰 := 𝒰))) := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨o, rfl⟩ := hx
        obtain ⟨o', rfl⟩ := hy
        obtain ⟨W, h1, -⟩ := basisVector_mul_eq_sum o o'
        rw [h1]
        refine multiset_sum_mem _ fun a ha => ?_
        obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 ha
        exact Submodule.subset_span ⟨w, rfl⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ a b => rw [mul_add]; exact add_mem a b
      | smul c x _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ a
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ a b => rw [add_mul]; exact add_mem a b
    | smul c x _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ a
  rintro ⟨a, ha⟩ -
  induction ha using Subring.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  | zero => exact zero_mem _
  | one => exact Submodule.subset_span ⟨⟨1, one_O⟩, rfl⟩
  | add x y _ _ a b => exact add_mem a b
  | neg x _ a => exact neg_mem a
  | mul x y hx hy a b =>
    have h1 := hm _ a _ b
    rwa [MulMemClass.mk_mul_mk] at h1

variable (F 𝒰) in
def bs : Module.Basis (O F 𝒰) ℤ (A F 𝒰) := Module.Basis.mk linearIndependent_bv top_le_span_range_bv

theorem bs_apply_eq_bv (o : O F 𝒰) : bs F 𝒰 o = bv o := Module.Basis.mk_apply _ _ o
theorem basis_apply_val (o : O F 𝒰) : (bs F 𝒰 o).1 = o.1 := congrArg Subtype.val (bs_apply_eq_bv o)

theorem H_A (a : A F 𝒰) {y : R F} {l : ℤ} (hy : y ∈ LimitsOfDegree F 𝒰 l) :
    H 𝒰 a.1 y (if h : y ∈ O F 𝒰 then (bs F 𝒰).repr a ⟨y, h⟩ else 0) := by
  have h1 := H_lc ((bs F 𝒰).repr a) hy
  rwa [← funext bs_apply_eq_bv, Module.Basis.linearCombination_repr] at h1

theorem H_repr (a : A F 𝒰) (o : O F 𝒰) : H 𝒰 a.1 o.1 ((bs F 𝒰).repr a o) := by simpa using H_A a (val_mem_Ok_dg o)

theorem repr_eq {a : A F 𝒰} {o : O F 𝒰} {m : ℤ} (h : H 𝒰 a.1 o.1 m) : (bs F 𝒰).repr a o = m := Has.uniq (H_repr a o) h

theorem mem_O (a : A F 𝒰) {y : R F} {l m : ℤ} (hy : y ∈ LimitsOfDegree F 𝒰 l) (h : H 𝒰 a.1 y m) (hm : m ≠ 0) : y ∈ O F 𝒰 := by
  by_contra hn
  have := Has.uniq h (H_A a hy)
  simp [hn, hm] at this

theorem repr_nonneg_and_degree_eq_of_mem_cone {a : A F 𝒰} {k : ℤ} (h : a.1 ∈ LimitsOfDegreeMonoid F 𝒰 k) (o : O F 𝒰) :
    0 ≤ (bs F 𝒰).repr a o ∧ ((bs F 𝒰).repr a o ≠ 0 → dg o = k) := by
  obtain ⟨m, h1, h2⟩ := exists_nonneg_multiplicity_of_mem_cone h (val_mem_Ok_dg o)
  rwa [repr_eq h1]

theorem val_basis_mul_mem_cone (o o' : O F 𝒰) : (bs F 𝒰 o * bs F 𝒰 o').1 ∈ LimitsOfDegreeMonoid F 𝒰 (dg o + dg o') := by
  rw [bs_apply_eq_bv, bs_apply_eq_bv]
  exact basis_mul_basis_mem_cone (val_mem_Ok_dg o) (val_mem_Ok_dg o')

def du (o : O F 𝒰) : O F 𝒰 := ⟨bar o.1, bar_O o.2⟩
theorem du_val_eq_img_conj (o : O F 𝒰) : (du o).1 = img 𝒰 (fun i v => (chosenSequence o i v).map conj : ListSequence F) (-dg o) :=
  (congrArg bar (eq_img o)).trans (bar_img (Gd_zz_holds o) _)

theorem word_val (a e : ℕ) : (bs F 𝒰 ⟨_, X_O⟩ ^ a * bs F 𝒰 (du ⟨_, X_O⟩) ^ e).1 = X F 𝒰 ^ a * bar (X F 𝒰) ^ e := by
  rw [bs_apply_eq_bv, bs_apply_eq_bv]
  rfl

theorem bar_A (a : A F 𝒰) : bar a.1 ∈ A F 𝒰 :=
  (Subring.closure_le (t := (A F 𝒰).comap bar)).2 (fun _ ho => Subring.subset_closure (bar_O ho)) a.2

variable (F 𝒰) in
def rk : A F 𝒰 →+* ℤ := (aug.comp (Pi.evalRingHom _ (Classical.arbitrary (Q F)))).comp (A F 𝒰).subtype

theorem rk_eq {o : O F 𝒰} {z : ListSequence F} {k : ℤ} {d : ℕ} (h : ∀ᶠ i in (𝒰 : Filter ℕ), z i ∈ (F i).C ∧ ∀ v, (z i v).card = d)
    (e : o.1 = img 𝒰 z k) : rk F 𝒰 (bs F 𝒰 o) = d := by
  change aug ((bs F 𝒰 o).1 _) = d
  rw [basis_apply_val, e, img, aug_S, card_wt h]

theorem degree_one_eq_zero : dg (⟨1, one_O⟩ : O F 𝒰) = 0 := degree_unique_of_mem_basis (val_mem_Ok_dg _) one_mem_degree_zero

variable (F 𝒰) in
abbrev D : Based n where
  A := A F 𝒰
  O := O F 𝒰
  b := bs F 𝒰
  one := ⟨1, one_O⟩
  b_one := bs_apply_eq_bv _
  du := du
  dualDual₃ o := Subtype.ext (bar_bar _)
  bar := (bar.comp (A F 𝒰).subtype).codRestrict (A F 𝒰) bar_A
  bar_b o := by rw [bs_apply_eq_bv, bs_apply_eq_bv]; rfl
  nonneg o o' y := (repr_nonneg_and_degree_eq_of_mem_cone (val_basis_mul_mem_cone o o') y).1
  adj o o' := by
    have h1 := H_pair (val_mem_Ok_dg o) (val_mem_Ok_dg o')
    refine (repr_eq (h1.of_eq fun q => ?_)).trans (by simp only [Subtype.ext_iff])
    rw [bs_apply_eq_bv, bs_apply_eq_bv]
    change _ = tr q (o.1 * bar o'.1) * conj (tr q 1)
    rw [map_mul, tr_bar, map_one, map_one, mul_one]
  rk := rk F 𝒰
  rk_pos o := by
    constructor
    · obtain ⟨d, hd⟩ := Gd_zz_holds o
      rw [rk_eq hd (eq_img o)]
      obtain ⟨i, h1, h2⟩ := hd.exists
      obtain ⟨j, h3, h4⟩ := ((F i).unit _ h1).1
      rw [← h2 (Classical.arbitrary _), h4]
      exact_mod_cast h3
    · rw [bs_apply_eq_bv, bs_apply_eq_bv]
      exact augmentation_negation _
  x := ⟨_, X_O⟩
  rk_x := rk_eq (z := fun i => (F i).c) ev_c rfl
  gen o := by
    obtain ⟨a, e, h1, r, h2, h3⟩ := o.2
    obtain ⟨m, h4, h5, -⟩ := exists_nonneg_multiplicity_of_mem_cone h2 h1
    have h6 := (H_self h1).add h4
    rw [← h3, ← word_val] at h6
    refine ⟨a, e, ?_⟩
    rw [repr_eq h6]
    omega
  graded a e h := by
    have h1 := (repr_nonneg_and_degree_eq_of_mem_cone (k := a - e) (by rw [word_val]; exact pow_mul_bar_pow_mem_cone a e) _).2 h
    rw [degree_one_eq_zero] at h1
    omega

variable (𝒰) in
def pt (q : Q F) : (D F 𝒰).Point where
  φ := (J.comp (Pi.evalRingHom _ q)).comp (A F 𝒰).subtype
  wt o := wt 𝒰 (chosenSequence o) (dg o) q
  φ_b o := (congrArg (fun r : R F => J (r q)) ((basis_apply_val o).trans (eq_img o))).trans (J_S _)
  card o := by
    obtain ⟨d, hd⟩ := Gd_zz_holds o
    rw [card_wt hd]
    exact (rk_eq hd (eq_img o)).symm
  dual o := (wt_eq (Gd_zz_holds o).star (du_val_eq_img_conj o) q).trans (wt_star (Gd_zz_holds o) _ q)

theorem pt_tr (q : Q F) (a : A F 𝒰) : (pt 𝒰 q).tr a = tr q a.1 := ev_J _

theorem points : Based.Points (Set.range (pt (F := F) 𝒰)) where
  nn r h := by
    have h1 := Has.pos (H_repr r ⟨1, one_O⟩) fun q => by
      have := h _ ⟨q, rfl⟩
      rw [pt_tr] at this
      simpa using this
    rw [Complex.intCast_re] at h1
    exact_mod_cast h1
  om r r' c hr hc h := by
    obtain ⟨v, hv⟩ : ∃ v : O F 𝒰, (bs F 𝒰).repr r v ≠ 0 := by
      by_contra hn
      refine hr ((bs F 𝒰).repr.map_eq_zero_iff.1 (Finsupp.ext fun v => ?_))
      by_contra h1
      exact hn ⟨v, h1⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : R F, δ = img 𝒰 (fun i v => {((F i).c v).prod} : ListSequence F) n := ⟨_, rfl⟩
    have hx : ∀ q : Q F, (pt 𝒰 q).wt (D F 𝒰).x = wt 𝒰 (fun i => (F i).c : ListSequence F) 1 q := fun q => wt_eq (o := ⟨_, X_O⟩) eventuallyConstantLength_c rfl q
    have h1 : ∀ q : Q F, tr q δ = circlePoint₂ ((pt 𝒰 q).wt (D F 𝒰).x).sum := fun q => by
      rw [hδ, hx]
      refine (E_S _).trans ?_
      rw [wt_det, Multiset.map_singleton, Multiset.sum_singleton]
    have h2 : ∀ q : Q F, tr q δ * conj (tr q δ) = 1 := fun q => by rw [h1, circlePoint_mul_conj]
    have h3 : δ * v.1 ∈ LimitsOfDegree F 𝒰 (n + dg v) := ⟨_, (Gd_zz_holds v).twist, by rw [← det_mul (Gd_zz_holds v), ← hδ, ← eq_img]⟩
    have h4 : H 𝒰 (δ * r.1) (δ * v.1) ((bs F 𝒰).repr r v) := (H_repr r v).of_eq fun q => by
      rw [map_mul, map_mul, map_mul, mul_mul_mul_comm, h2, one_mul]
    obtain ⟨m, h5⟩ : ∃ m, H 𝒰 r'.1 (δ * v.1) m := ⟨_, H_A r' h3⟩
    have h6 : ∀ q : Q F, ‖tr q (r'.1 + -(δ * r.1))‖ ≤ c := fun q => by
      have := h _ ⟨q, rfl⟩
      rwa [pt_tr, pt_tr, ← h1, ← map_mul, ← map_sub, sub_eq_add_neg] at this
    have h7 := (h5.add h4.neg).small h3 hc h6
    have h8 := (h5.add h4.neg).neg.small h3 hc fun q => by rw [map_neg, norm_neg]; exact h6 q
    have h9 : m ≠ 0 := by omega
    have hw := mem_O r' h3 h5 h9
    have h10 : H 𝒰 (bs F 𝒰 ⟨_, hw⟩ * bs F 𝒰 (du v)).1 δ 1 := (H_self (val_mem_Ok_dg v)).of_eq fun q => by
      rw [bs_apply_eq_bv, bs_apply_eq_bv]
      change _ = tr q (δ * v.1 * bar v.1) * _
      rw [map_mul, map_mul, tr_bar]
      linear_combination (-(tr q v.1 * conj (tr q v.1))) * h2 q
    have ho := mem_O _ ⟨_, admissible_det, hδ⟩ h10 one_ne_zero
    refine ⟨⟨δ, ho⟩, v, ⟨_, hw⟩, ?_, hv, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      rw [hx]
      exact (wt_eq (o := ⟨δ, ho⟩) admissible_det hδ q).trans (wt_det q)
    · exact (repr_eq (o := ⟨_, hw⟩) h5).trans_ne h9
    · exact (repr_eq (o := ⟨δ, ho⟩) h10).trans_ne one_ne_zero

theorem repr_sum (W : Multiset (O F 𝒰)) (y : O F 𝒰) : (bs F 𝒰).repr (W.map bv).sum y = W.count y := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, Finsupp.add_apply, ih, ← bs_apply_eq_bv, Module.Basis.repr_self, Multiset.count_cons,
      Finsupp.single_apply]
    by_cases h : a = y
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

theorem repr_sum' (W : Multiset (O F 𝒰)) (f : O F 𝒰 → Multiset ℂ) :
    (((bs F 𝒰).repr (W.map bv).sum).sum fun y k => k.toNat • f y) = (W.map f).sum := by
  have hs : ((bs F 𝒰).repr (W.map bv).sum).support ⊆ W.toFinset := by
    intro y hy
    rw [Finsupp.mem_support_iff, repr_sum] at hy
    exact Multiset.mem_toFinset.2 (Multiset.count_ne_zero.1 (by exact_mod_cast hy))
  refine (Finsupp.sum_of_support_subset _ hs (fun y (k : ℤ) => k.toNat • f y) (fun _ _ => by simp)).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Finset.sum_multiset_map_count W f).symm
  rw [repr_sum, Int.toNat_natCast]

variable (F 𝒰) in
def limit : Limit F 𝒰 (D F 𝒰) (Set.range (pt 𝒰)) where
  z := chosenSequence
  deg := dg
  mem o := by
    obtain ⟨d, hd⟩ := Gd_zz_holds o
    have h1 : (D F 𝒰).rk ((D F 𝒰).b o) = d := rk_eq hd (eq_img o)
    exact hd.mono fun i hi => ⟨hi.1, fun v => by rw [h1, hi.2]⟩
  inj o o' h e := Subtype.ext (by rw [eq_img o, eq_img o', h]; exact img_congr (Gd_zz_holds o) e _)
  one := (sequence_eventuallyEq_and_degree_eq (o := ⟨1, one_O⟩) eventuallyConstantLength_one img_one.symm).1
  x := (sequence_eventuallyEq_and_degree_eq (o := ⟨_, X_O⟩) eventuallyConstantLength_c rfl).1
  dual o := (sequence_eventuallyEq_and_degree_eq (Gd_zz_holds o).star (du_val_eq_img_conj o)).1
  mul o o' := by
    obtain ⟨W, h1, h2⟩ := basisVector_mul_eq_sum o o'
    filter_upwards [h2] with i hi v
    change _ = ((bs F 𝒰).repr (bs F 𝒰 o * bs F 𝒰 o')).sum _
    rw [bs_apply_eq_bv, bs_apply_eq_bv, h1, hi]
    exact (repr_sum' W _).symm
  occ o a e h := (repr_nonneg_and_degree_eq_of_mem_cone (k := a - e) ((word_val a e).symm ▸ pow_mul_bar_pow_mem_cone a e) o).2 h
  deg_mul o o' y h := (repr_nonneg_and_degree_eq_of_mem_cone (val_basis_mul_mem_cone o o') y).2 h
  deg_dual o := (sequence_eventuallyEq_and_degree_eq (Gd_zz_holds o).star (du_val_eq_img_conj o)).2
  point v u := by
    refine ⟨pt 𝒰 (v, u), ⟨_, rfl⟩, fun o => ?_⟩
    obtain ⟨W, h1⟩ := (Gd_zz_holds o).rep v
    obtain ⟨d, w, rfl⟩ := exists_enum W
    refine ⟨d, fun i l => circlePoint₂ (w l i), fun l => lm 𝒰 (w l), h1.mono fun i hi => ?_,
      fun l => (continuous_circlePoint₂.tendsto _).comp (tendsto_lm (w l)), ?_⟩
    · rw [Multiset.map_map] at hi
      exact hi
    · change wt 𝒰 (chosenSequence o) (dg o) (v, u) = _
      rw [wt, L_eq h1, Multiset.map_map, Multiset.map_map]
      rfl

end Lim

theorem s_limit : St_limit := fun _ _ F 𝒰 => ⟨Lim.D F 𝒰, _, Lim.points, ⟨Lim.limit F 𝒰⟩⟩

end UnramifiedPlaces.PotentialAutomorphy
