import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
section

open Matrix

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {k : Type} [Field k] [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

structure Good (L g : Set (Matrix ι ι k)) : Prop where
  gen : ∀ (P : Matrix ι ι k → Prop) (m : ℕ), m ≠ 0 → (∀ a b, P a → P b → P (a * b)) →
    (∀ a b, a * b = 1 → P a → P b) → (∀ x ∈ L, det x = 1 → P (x ^ m)) → ∀ x ∈ L, det x = 1 → P x
  irr : ∀ V : AddSubgroup (Matrix ι ι k), (∀ x, 2 • x ∈ V → x ∈ V) →
    (∀ a ∈ L, ∀ a', a * a' = 1 → ∀ y ∈ V, a * y * a' ∈ V) → ∀ Y ∈ g, Y ≠ 0 →
    (∀ a ∈ L, ∀ a', a * a' = 1 → a * Y * a' - Y ∈ V) → ∀ x ∈ g, x ∈ V

section
variable {R : Type} [Ring R] {V : AddSubgroup R} (h2 : ∀ x, 2 • x ∈ V → x ∈ V) {N Y : R}
include h2
theorem sq_mem (h : (1 + N) * Y * (1 - N) - Y ∈ V) (h' : (1 - N) * Y * (1 + N) - Y ∈ V) :
    N * Y * N ∈ V ∧ N * Y - Y * N ∈ V :=
  ⟨h2 _ (by convert neg_mem (add_mem h h') using 1; rw [two_smul]; noncomm_ring),
    h2 _ (by convert sub_mem h h' using 1; rw [two_smul]; noncomm_ring)⟩
theorem polar [Algebra k R] {s : k} (a : ((s + 1) * (s + 1)) • Y ∈ V) (b : (s * s) • Y ∈ V)
    (c : Y ∈ V) : s • Y ∈ V :=
  h2 _ (by convert sub_mem (sub_mem a b) c using 1; module)
omit h2 in
theorem nsq (h : N * N = 0) : (1 + N) * (1 - N) = 1 ∧ (1 - N) * (1 + N) = 1 := by
  constructor <;> simp [mul_add, add_mul, mul_sub, sub_mul, h]
end

theorem span_tr {V : AddSubgroup (Matrix ι ι k)} {x : Matrix ι ι k} (i₀ : ι) (hx : x.trace = 0)
    (h : ∀ i, single i i (x i i) - single i₀ i₀ (x i i) ∈ V)
    (h' : ∑ i, ∑ j, (if i = j then 0 else single i j (x i j)) ∈ V) : x ∈ V := by
  convert add_mem h' (sum_mem fun i (_ : i ∈ Finset.univ) => h i) using 1
  have : ∑ i, single i₀ i₀ (x i i) = 0 := by
    rw [← single_zero (α := k) i₀ i₀, ← hx]
    exact (map_sum (singleAddMonoidHom (α := k) i₀ i₀) _ _).symm
  rw [Finset.sum_sub_distrib, this, sub_zero, ← Finset.sum_add_distrib]
  conv_lhs => rw [matrix_eq_sum_single x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    if_pos rfl, zero_add, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.ne_of_mem_erase hj).symm).symm

theorem zero_of_tr {Y : Matrix ι ι k} (h0 : Y.trace = 0) (h : ∀ a b, a ≠ b → Y a b = 0 ∧ Y a a = Y b b) :
    Y = 0 := by
  ext a b
  by_cases e : a = b
  · subst e
    have : ∀ c, Y c c = Y a a := fun c => by
      by_cases e : c = a
      · rw [e]
      · exact (h c a e).2
    have : Nonempty ι := ⟨a⟩
    simpa [trace, *] using h0
  · exact (h a b e).1

theorem whitehead {i j : ι} (h : i ≠ j) {c : k} (hc : c ≠ 0) :
    transvection i j c * transvection j i (-c⁻¹) * transvection i j c *
      (transvection i j (-1) * transvection j i 1 * transvection i j (-1)) =
    diagonal fun l => if l = i then c else if l = j then c⁻¹ else 1 := by
  have : (diagonal fun l => if l = i then c else if l = j then c⁻¹ else 1) =
      1 + (c - 1) • single i i 1 + (c⁻¹ - 1) • single j j 1 := by
    ext a b
    simp only [diagonal_apply, Matrix.add_apply, one_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    grind
  have s : ∀ (a b : ι) (x : k), single a b x = x • single a b 1 := fun a b x => by simp
  rw [this]
  simp only [transvection]
  rw [s i j c, s j i (-c⁻¹), s i j (-1)]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, smul_zero, zero_mul, mul_zero,
    smul_add]
  match_scalars <;> field_simp <;> ring

theorem good_GL (h3 : 3 ≤ Fintype.card ι) :
    Good (Set.univ : Set (Matrix ι ι k)) {x | x.trace = 0} where
  gen P m m0 mul _ pw x _ hx := by
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have tv : ∀ i j, i ≠ j → ∀ c, P (transvection i j c) := fun i j h c => by
      have e : ∀ (c : k) (m : ℕ), transvection i j c ^ m = transvection i j (m * c) := fun c m => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, ih, transvection_mul_transvection_same _ _ h]; push_cast; ring_nf
      have := pw _ trivial (det_transvection_of_ne i j h (c / m))
      rwa [e, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m0)] at this
    exact SpecialLinearGroup.diagonal_transvection_induction' (fun g => P g.1) ⟨x, hx⟩
      (fun i j h c hc => by
        rw [SpecialLinearGroup.diag2n_coe, ← whitehead h hc]
        exact mul _ _ (mul _ _ (mul _ _ (tv _ _ h _) (tv _ _ h.symm _)) (tv _ _ h _))
          (mul _ _ (mul _ _ (tv _ _ h _) (tv _ _ h.symm _)) (tv _ _ h _)))
      (fun i j h a => tv i j h a) fun A B => mul _ _
  irr V h2 ad Y hY Y0 hV x hx := by
    have q : ∀ {a b : ι}, a ≠ b → ∀ c : k, single a b c * single a b c = 0 := fun h c =>
      single_mul_single_of_ne _ _ _ _ h.symm _
    have f1 : ∀ {a b : ι}, a ≠ b → ∀ c : k, _ := fun h c =>
      sq_mem h2 (hV _ trivial _ (nsq (q h c)).1) (hV _ trivial _ (nsq (q h c)).2)
    have f2 : ∀ {a b : ι}, a ≠ b → ∀ c : k, ∀ y ∈ V, single a b c * y - y * single a b c ∈ V :=
      fun h c y hy => (sq_mem h2 (sub_mem (ad _ trivial _ (nsq (q h c)).1 y hy) hy)
        (sub_mem (ad _ trivial _ (nsq (q h c)).2 y hy) hy)).2
    let R : ι → ι → Prop := fun a b => a ≠ b ∧ ∀ c : k, single a b c ∈ V
    obtain ⟨a, b, hab⟩ : ∃ a b, R a b := by
      by_cases h : ∃ a b, a ≠ b ∧ Y b a ≠ 0
      · obtain ⟨a, b, h, h'⟩ := h
        have : ∀ c : k, (c * c) • single a b (Y b a) ∈ V := fun c => by
          convert (f1 h c).1 using 1
          rw [single_mul_mul_single, smul_single]; congr 1; simp; ring
        refine ⟨a, b, h, fun c => ?_⟩
        simpa [h'] using polar h2 (this (c / Y b a + 1)) (this _) (by simpa using this 1)
      push Not at h
      obtain ⟨a, b, h', h''⟩ : ∃ a b, a ≠ b ∧ Y a a ≠ Y b b := by
        by_contra! e
        exact Y0 (zero_of_tr hY fun a b n => ⟨h b a n.symm, e a b n⟩)
      refine ⟨a, b, h', fun c => ?_⟩
      have hd : Y = diagonal fun i => Y i i := by
        ext i j; rw [diagonal_apply]; split_ifs with e
        · rw [e]
        · exact h j i (Ne.symm e)
      convert (f1 h' (c / (Y b b - Y a a))).2 using 1
      have := sub_ne_zero.2 h''.symm
      ext i j
      generalize hD : (fun i => Y i i) = D at hd
      have hD' : ∀ i, Y i i = D i := congrFun hD
      simp only [hD'] at this ⊢
      rw [hd, Matrix.sub_apply, mul_diagonal, diagonal_mul]
      simp only [single_apply]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; field_simp
      · simp
    have r1 : ∀ {a b} i, R a b → i ≠ b → R i b := fun {a b} i h n => ⟨n, fun c => by
      by_cases e : i = a
      · exact e ▸ h.2 c
      · simpa [single_mul_single_of_ne _ _ _ _ n.symm] using f2 e 1 _ (h.2 c)⟩
    have r2 : ∀ {a b} j, R a b → a ≠ j → R a j := fun {a b} j h n => ⟨n, fun c => by
      by_cases e : b = j
      · exact e ▸ h.2 c
      · simpa [single_mul_single_of_ne _ _ _ _ n.symm] using f2 e 1 _ (h.2 c)⟩
    have all : ∀ i j, i ≠ j → R i j := fun i j n => by
      by_cases e : i = b
      · by_cases e' : a = j
        · obtain ⟨l, hl⟩ : ∃ l, l ∉ ({a, b} : Finset ι) := by
            by_contra! z
            have := Finset.card_le_card (s := Finset.univ) (t := {a, b}) fun l _ => z l
            have := Finset.card_le_two (a := a) (b := b)
            simp only [Finset.card_univ] at *; omega
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          exact r1 i (r2 j (r1 l hab hl.2) (e' ▸ hl.1)) n
        · exact r1 i (r2 j hab e') n
      · exact r2 j (r1 i hab e) n
    refine span_tr a hx (fun i => ?_) (sum_mem fun i _ => sum_mem fun j _ => ?_)
    · by_cases e : i = a
      · simp [e]
      · simpa using f2 e 1 _ ((all a i (Ne.symm e)).2 (x i i))
    · split_ifs with e
      · exact zero_mem _
      · exact (all i j e).2 _
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open Matrix

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {k : Type} [Field k] [CharZero k] [StarRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

def hf (x y : ι → k) : k := star x ⬝ᵥ y
theorem hermitianForm_add_left₃ (x y z : ι → k) : hf (x + y) z = hf x z + hf y z := by simp [hf]
theorem hf_addr (x y z : ι → k) : hf z (x + y) = hf z x + hf z y := by simp [hf]
theorem hermitianForm_sub_left (x y z : ι → k) : hf (x - y) z = hf x z - hf y z := by simp [hf]
theorem hermitianForm_sub_right (x y z : ι → k) : hf z (x - y) = hf z x - hf z y := by simp [hf]
theorem hf_smull (c : k) (x y : ι → k) : hf (c • x) y = star c * hf x y := by simp [hf]
theorem hf_smulr (c : k) (x y : ι → k) : hf x (c • y) = c * hf x y := by simp [hf]
theorem hf_star (x y : ι → k) : star (hf x y) = hf y x := by simp [hf, dotProduct, mul_comm]
theorem hf_zero {x y : ι → k} (h : hf x y = 0) : hf y x = 0 := by rw [← hf_star, h, star_zero]
theorem hf_sl (i : ι) (y : ι → k) : hf (Pi.single i 1) y = y i := by simp [hf]
theorem hf_sr (i : ι) (y : ι → k) : hf y (Pi.single i 1) = star (y i) := by simp [hf]
theorem hf_uni {g : Matrix ι ι k} (h : gᴴ * g = 1) (x y : ι → k) : hf (g *ᵥ x) (g *ᵥ y) = hf x y := by
  rw [hf, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one, hf]

def ou (x y : ι → k) : Matrix ι ι k := vecMulVec x (star y)
theorem outerProduct_mulVec (x y z : ι → k) : ou x y *ᵥ z = hf y z • x := by
  ext i; simp [ou, hf, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
theorem mul_outerProduct (g : Matrix ι ι k) (x y : ι → k) : g * ou x y = ou (g *ᵥ x) y := mul_vecMulVec _ _ _
theorem outerProduct_conjTranspose (x y : ι → k) : (ou x y)ᴴ = ou y x := by ext; simp [ou, vecMulVec_apply, mul_comm]
theorem outerProduct_smul_left (c : k) (x y : ι → k) : ou (c • x) y = c • ou x y := by
  ext; simp [ou, vecMulVec_apply, mul_assoc]
theorem outerProduct_mul_outerProduct (x y z w : ι → k) : ou x y * ou z w = hf y z • ou x w := by rw [mul_outerProduct, outerProduct_mulVec, outerProduct_smul_left]
theorem mul_outerProduct_mul_conjTranspose (g : Matrix ι ι k) (x y : ι → k) : g * ou x y * gᴴ = ou (g *ᵥ x) (g *ᵥ y) := by
  rw [mul_outerProduct, ← outerProduct_conjTranspose (g *ᵥ y), ← mul_outerProduct g y, conjTranspose_mul, outerProduct_conjTranspose]

noncomputable def ex (X : Matrix ι ι k) (s : k) : Matrix ι ι k := 1 + s • X + (s * s / 2) • (X * X)
theorem ex_add {X : Matrix ι ι k} (h : X * (X * X) = 0) (s t : k) : ex X s * ex X t = ex X (s + t) := by
  simp only [ex, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, h, mul_zero,
    smul_zero, smul_add]
  match_scalars <;> ring
theorem ex_pow {X : Matrix ι ι k} (h : X * (X * X) = 0) (s : k) (m : ℕ) : ex X s ^ m = ex X (m * s) := by
  induction m with
  | zero => simp [ex]
  | succ m ih => rw [pow_succ, ih, ex_add h]; push_cast; ring_nf
theorem ex_uni {X : Matrix ι ι k} (h : X * (X * X) = 0) (hX : Xᴴ = -X) {s : k} (hs : star s = s) :
    (ex X s)ᴴ * ex X s = 1 := by
  have : (ex X s)ᴴ = ex X (-s) := by simp [ex, hX, hs]
  rw [this, ex_add h]; simp [ex]
theorem det_nil {N : Matrix ι ι k} (h : IsNilpotent N) : (1 - N).det = 1 := by
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (isUnit_charpolyRev_of_isNilpotent h)
  have a := eval_charpolyRev (M := N)
  have b : Polynomial.eval 1 N.charpolyRev = (1 - N).det := by
    rw [charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; simp [one_apply, apply_ite (Polynomial.eval (1 : k))]
  rw [← b, ← a, ← hc]; simp
theorem ex_det {X : Matrix ι ι k} (h : X * (X * X) = 0) (s : k) : (ex X s).det = 1 := by
  have := det_nil (N := 1 - ex X s) ⟨3, by
    simp only [ex, add_assoc, sub_add_cancel_left, pow_succ, pow_zero, neg_mul, mul_neg, mul_add, add_mul,
      one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, h, mul_zero, smul_zero, add_zero, neg_zero]⟩
  simpa using this

variable (P : Matrix ι ι k → Prop) (S : Finset ι)
def Gd (t : Matrix ι ι k) : Prop :=
  tᴴ * t = 1 ∧ t.det = 1 ∧ P t ∧ ∀ i ∈ S, t *ᵥ Pi.single i 1 = Pi.single i 1
def VanishesOnCoordinates (x : ι → k) : Prop := ∀ i ∈ S, x i = 0
def Rel (u v : ι → k) : Prop := ∃ t, Gd P S t ∧ t *ᵥ u = v
structure Cl : Prop where
  mul : ∀ a b, P a → P b → P (a * b)
  inv : ∀ a b, a * b = 1 → P a → P b
  ex : ∀ X : Matrix ι ι k, X * (X * X) = 0 → Xᴴ = -X → P (ex X 1)
variable {P S}
theorem uni_mul {a b : Matrix ι ι k} (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) : (a * b)ᴴ * (a * b) = 1 := by
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc aᴴ, ha, one_mul, hb]
theorem VanishesOnCoordinates.add {x y : ι → k} (h : VanishesOnCoordinates S x) (h' : VanishesOnCoordinates S y) : VanishesOnCoordinates S (x + y) := fun i hi => by simp [h i hi, h' i hi]
theorem VanishesOnCoordinates.sub {x y : ι → k} (h : VanishesOnCoordinates S x) (h' : VanishesOnCoordinates S y) : VanishesOnCoordinates S (x - y) := fun i hi => by simp [h i hi, h' i hi]
theorem VanishesOnCoordinates.smul {x : ι → k} (c : k) (h : VanishesOnCoordinates S x) : VanishesOnCoordinates S (c • x) := fun i hi => by simp [h i hi]
theorem VanishesOnCoordinates.single {a : ι} (h : a ∉ S) : VanishesOnCoordinates S (Pi.single a (1 : k)) := fun i hi =>
  Pi.single_eq_of_ne (fun e : i = a => h (e ▸ hi)) _
theorem VanishesOnCoordinates.map {g : Matrix ι ι k} (h : gᴴ * g = 1) (h' : ∀ i ∈ S, g *ᵥ Pi.single i 1 = Pi.single i 1)
    {x : ι → k} (hx : VanishesOnCoordinates S x) : VanishesOnCoordinates S (g *ᵥ x) := fun i hi => by
  rw [← hf_sl i (g *ᵥ x), ← h' i hi, hf_uni h, hf_sl, hx i hi]

variable (c : Cl P)
include c
theorem Gd.mul {a b} (ha : Gd P S a) (hb : Gd P S b) : Gd P S (a * b) :=
  ⟨uni_mul ha.1 hb.1, by rw [det_mul, ha.2.1, hb.2.1, one_mul], c.mul _ _ ha.2.2.1 hb.2.2.1,
    fun i hi => by rw [← mulVec_mulVec, hb.2.2.2 i hi, ha.2.2.2 i hi]⟩
theorem Gd.inv {a} (ha : Gd P S a) : Gd P S aᴴ := by
  have := mul_eq_one_comm.1 ha.1
  refine ⟨by simpa using this, by rw [det_conjTranspose, ha.2.1, star_one], c.inv _ _ this ha.2.2.1,
    fun i hi => ?_⟩
  conv_lhs => rw [← ha.2.2.2 i hi, mulVec_mulVec, ha.1, one_mulVec]
theorem Rel.trans {u v w : ι → k} (h : Rel P S u v) (h' : Rel P S v w) : Rel P S u w :=
  let ⟨a, ha, e⟩ := h; let ⟨b, hb, e'⟩ := h'; ⟨_, hb.mul c ha, by rw [← mulVec_mulVec, e, e']⟩
theorem Rel.symm {u v : ι → k} (h : Rel P S u v) : Rel P S v u :=
  let ⟨a, ha, e⟩ := h; ⟨_, ha.inv c, by rw [← e, mulVec_mulVec, ha.1, one_mulVec]⟩

theorem siegel {e w : ι → k} (he : VanishesOnCoordinates S e) (hw : VanishesOnCoordinates S w) (ee : hf e e = 0) (ew : hf e w = 0) :
    ∃ t, Gd P S t ∧ ∀ z, t *ᵥ z = z + hf e z • w - (hf w z + hf w w * hf e z / 2) • e := by
  have we := hf_zero ew
  have h2 : (ou w e - ou e w) * (ou w e - ou e w) = -hf w w • ou e e := by
    simp [mul_sub, sub_mul, outerProduct_mul_outerProduct, ee, ew, we]
  have h3 : (ou w e - ou e w) * ((ou w e - ou e w) * (ou w e - ou e w)) = 0 := by
    simp [h2, sub_mul, outerProduct_mul_outerProduct, ee, we]
  have hs : (ou w e - ou e w)ᴴ = -(ou w e - ou e w) := by simp [outerProduct_conjTranspose]
  have act : ∀ z, ex (ou w e - ou e w) 1 *ᵥ z = z + hf e z • w - (hf w z + hf w w * hf e z / 2) • e :=
    fun z => by
      simp only [ex, h2, add_mulVec, one_mulVec, smul_mulVec, sub_mulVec, outerProduct_mulVec]
      module
  refine ⟨_, ⟨ex_uni h3 hs (star_one _), ex_det h3 _, c.ex _ h3 hs, fun i hi => ?_⟩, act⟩
  simp [act, hf_sr, he i hi, hw i hi, -mulVec_single]

theorem exists_unitary_transvection {v : ι → k} (hv : VanishesOnCoordinates S v) (vv : hf v v = 0) {a : k} (ha : star a = -a) :
    ∃ t, Gd P S t ∧ ∀ z, t *ᵥ z = z + (a * hf v z) • v := by
  obtain ⟨t, h, e⟩ := siegel c hv (hv.smul (a / 2)) vv (by simp [hf_smulr, vv])
  refine ⟨t, h, fun z => ?_⟩
  simp only [e, hf_smull, hf_smulr, vv, star_div₀, ha, star_ofNat]
  module

theorem rel_of_isotropic_of_skew {u v : ι → k} (hu : VanishesOnCoordinates S u) (hv : VanishesOnCoordinates S v) (uu : hf u u = 0) (vv : hf v v = 0)
    (h0 : hf v u ≠ 0) (h : star (hf v u) = -hf v u) : Rel P S u v := by
  obtain ⟨t, a, e⟩ := exists_unitary_transvection c (hv.sub hu) (by
    rw [hf_star] at h; simp [hermitianForm_sub_left, hermitianForm_sub_right, uu, vv, h]) (a := (hf v u)⁻¹) (by simp [h])
  exact ⟨t, a, by simp [e, hermitianForm_sub_left, uu, h0]⟩

theorem exists_fixing_mapping_hyperbolic_partner {e f g : ι → k} (he : VanishesOnCoordinates S e) (hf' : VanishesOnCoordinates S f) (hg : VanishesOnCoordinates S g) (ee : hf e e = 0)
    (ff : hf f f = 0) (gg : hf g g = 0) (ef : hf e f = 1) (eg : hf e g = 1) :
    ∃ t, Gd P S t ∧ t *ᵥ e = e ∧ t *ᵥ f = g := by
  have fe : hf f e = 1 := by rw [← hf_star, ef, star_one]
  have ge : hf g e = 1 := by rw [← hf_star, eg, star_one]
  have ew : hf e (g - f + (hf g f / 2) • e) = 0 := by simp [hf_addr, hermitianForm_sub_right, hf_smulr, ee, ef, eg]
  obtain ⟨t, a, b⟩ := siegel c he ((hg.sub hf').add (he.smul (hf g f / 2))) ee ew
  refine ⟨t, a, by simp [b, ee, hf_zero ew], ?_⟩
  simp only [b, hermitianForm_add_left₃, hf_addr, hermitianForm_sub_left, hermitianForm_sub_right, hf_smull, hf_smulr, ee, ff, gg, ef, eg, fe, ge, star_div₀,
    star_ofNat, hf_star]
  module

variable {δ : k} (δ0 : δ ≠ 0) (hδ : star δ = -δ)
include δ0 hδ
theorem rel_of_isotropic_of_orthogonal_unit {u v m : ι → k} (hu : VanishesOnCoordinates S u) (hv : VanishesOnCoordinates S v) (hm : VanishesOnCoordinates S m) (uu : hf u u = 0) (vv : hf v v = 0)
    (h0 : hf u v ≠ 0) (mu : hf m u = 0) (mv : hf m v = 0) (mm : hf m m = 1) : Rel P S u v := by
  have h1 : hf v u ≠ 0 := fun e => h0 (hf_zero e)
  by_cases ht : hf u v + hf v u = 0
  · exact rel_of_isotropic_of_skew c hu hv uu vv h1 (by rw [hf_star]; linear_combination ht)
  have um := hf_zero mu
  have vm := hf_zero mv
  let s := hf u v * hf v u / (δ * δ * (hf u v + hf v u))
  have hs : star s = s := by simp [s, hf_star, hδ, add_comm, mul_comm]
  have s0 : s ≠ 0 := by simp [s, *]
  let z := (δ / hf v u) • u + (s * δ / hf u v) • v + m
  have hz : VanishesOnCoordinates S z := ((hu.smul _).add (hv.smul _)).add hm
  have zz : hf z z = 0 := by
    simp only [z, hermitianForm_add_left₃, hf_addr, hf_smull, hf_smulr, uu, vv, mu, mv, um, vm, mm, star_div₀, star_mul', hs,
      hδ, hf_star]
    simp only [s]
    field_simp
    ring
  have a : hf u z = s * δ := by simp [z, hf_addr, hf_smulr, uu, um, h0]
  have b : hf v z = δ := by simp [z, hf_addr, hf_smulr, vv, vm, h1]
  exact (rel_of_isotropic_of_skew c hz hu zz uu (by simp [a, s0, δ0]) (by simp [a, hs, hδ])).symm c |>.trans c
    (rel_of_isotropic_of_skew c hz hv zz vv (by simp [b, δ0]) (by simp [b, hδ]))

theorem rel_all {e f m u : ι → k} (he : VanishesOnCoordinates S e) (hf' : VanishesOnCoordinates S f) (hm : VanishesOnCoordinates S m) (ee : hf e e = 0)
    (ff : hf f f = 0) (ef : hf e f = 1) (me : hf m e = 0) (mf : hf m f = 0) (mm : hf m m = 1)
    (hu : VanishesOnCoordinates S u) (uu : hf u u = 0) (u0 : u ≠ 0) : Rel P S u e := by
  have fe : hf f e = 1 := by rw [← hf_star, ef, star_one]
  have key : ∀ u, VanishesOnCoordinates S u → hf u u = 0 → hf e u ≠ 0 → Rel P S u e := fun u hu uu h => by
    obtain ⟨t, a, -, b⟩ := exists_fixing_mapping_hyperbolic_partner c (he.smul (star (hf e u))⁻¹) hu (hf'.smul (hf e u))
      (by simp [hf_smull, hf_smulr, ee]) uu (by simp [hf_smull, hf_smulr, ff]) (by simp [hf_smull, h])
      (by simp [hf_smull, hf_smulr, h, ef])
    exact Rel.trans c ⟨t, a, b⟩ (rel_of_isotropic_of_orthogonal_unit c δ0 hδ (hf'.smul _) he hm (by simp [hf_smull, hf_smulr, ff]) ee
      (by simp [hf_smull, fe, h]) (by simp [hf_smulr, mf]) me mm)
  have key' : ∀ t, Gd P S t → hf e (t *ᵥ u) ≠ 0 → Rel P S u e := fun t a h =>
    Rel.trans c ⟨t, a, rfl⟩ (key _ (hu.map a.1 a.2.2.2) (by rw [hf_uni a.1, uu]) h)
  by_cases h1 : hf e u = 0
  swap
  · exact key u hu uu h1
  by_cases h2 : hf f u = 0
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
    obtain ⟨t, a, b⟩ := siegel c hf' ((VanishesOnCoordinates.single (a := i) fun h => hi (hu i h)).sub
      (he.smul (hf f (Pi.single i 1)))) ff (by simp [hermitianForm_sub_right, hf_smulr, fe])
    exact key' t a (by simpa [b, hermitianForm_sub_right, hf_smulr, hermitianForm_sub_left, hf_smull, h1, h2, ef, hf_sl] using hi)
  · obtain ⟨t, a, b⟩ := exists_unitary_transvection c hf' ff hδ
    exact key' t a (by simp [b, hf_addr, hf_smulr, h1, h2, ef, δ0])
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open Matrix

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {k : Type} [Field k] [CharZero k] [StarRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

noncomputable def iv (a b : ι) (θ : k) : ι → k := Pi.single a 1 + θ • Pi.single b 1
theorem hermitianForm_twoCoordinateVector (a b : ι) (θ : k) (y : ι → k) : hf (iv a b θ) y = y a + star θ * y b := by
  simp [iv, hermitianForm_add_left₃, hf_smull, hf_sl]
section
variable {a b : ι} (h : a ≠ b) (θ : k)
include h
theorem iv_apply_left : iv a b θ a = 1 := by simp [iv, h]
theorem iv_apply_right : iv a b θ b = θ := by simp [iv, h.symm]
theorem iv_ne_zero : iv a b θ ≠ 0 := fun e => by simpa [e] using iv_apply_left h θ
theorem hermitianForm_iv_self_eq_zero {θ : k} (hθ : star θ * θ = -1) : hf (iv a b θ) (iv a b θ) = 0 := by
  simp [hermitianForm_twoCoordinateVector, iv_apply_left h, iv_apply_right h, hθ]
omit h in
theorem smul_outerProduct_iv_eq_single {θ : k} (hθ : star θ * θ = -1) (s : k) : s • ou (iv a b θ) (iv a b θ) =
    (single a a s - single b b s) + (single a b (s * star θ) + single b a (s * θ)) := by
  have : ∀ a b : ι, vecMulVec (Pi.single a (1 : k)) (Pi.single b 1) = single a b 1 := fun a b => by
    ext i j; simp [vecMulVec_apply, Pi.single_apply, single_apply, ite_and, eq_comm]; grind
  have s1 : ∀ (a b : ι) (x : k), single a b x = x • single a b 1 := fun a b x => by simp
  rw [s1 a a, s1 b b, s1 a b, s1 b a]
  simp only [ou, iv, star_add, star_smul, Pi.star_single, star_one, add_vecMulVec, vecMulVec_add,
    smul_vecMulVec, vecMulVec_smul, this]
  match_scalars <;> first | ring1 | linear_combination s * hθ
end
theorem three {S : Finset ι} (h : 3 ≤ Sᶜ.card) : ∃ a b c : ι, a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simpa using Finset.two_lt_card_iff.1 h

variable {ε δ : k} (hε : star ε * ε = -1) (δ0 : δ ≠ 0) (hδ : star δ = -δ)
  {P : Matrix ι ι k → Prop} (c : Cl P) {S : Finset ι}
include hε δ0 hδ c
theorem rel_twoCoordinateVector_of_isotropic {a b d : ι} (ha : a ∉ S) (hb : b ∉ S) (hd : d ∉ S) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    {u : ι → k} (hu : VanishesOnCoordinates S u) (uu : hf u u = 0) (u0 : u ≠ 0) : Rel P S u (iv a b ε) :=
  rel_all c δ0 hδ (f := (2⁻¹ : k) • iv a b (-ε)) (m := Pi.single d 1)
    ((VanishesOnCoordinates.single ha).add ((VanishesOnCoordinates.single hb).smul _)) (((VanishesOnCoordinates.single ha).add ((VanishesOnCoordinates.single hb).smul _)).smul _)
    (VanishesOnCoordinates.single hd) (hermitianForm_iv_self_eq_zero ab hε) (by simp [hf_smull, hf_smulr, hermitianForm_iv_self_eq_zero ab (θ := -ε) (by simpa using hε)])
    (by simp [hf_smulr, hermitianForm_twoCoordinateVector, iv_apply_left ab, iv_apply_right ab, hε]; norm_num)
    (by simp [hf_sl, iv, ad.symm, bd.symm]) (by simp [hf_sl, iv, ad.symm, bd.symm]) (by simp [hf_sl])
    hu uu u0

theorem gen_U (r : ℕ) : ∀ S : Finset ι, Sᶜ.card = 2 * r + 1 → ∀ g : Matrix ι ι k, gᴴ * g = 1 → g.det = 1 →
    (∀ i ∈ S, g *ᵥ Pi.single i 1 = Pi.single i 1) → P g := by
  induction r with
  | zero =>
    intro S hS g h1 h2 h3
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hS
    have mS : ∀ i, i ∈ S ↔ i ≠ a := fun i => by rw [← Finset.notMem_compl, ha]; simp
    have col : ∀ i j, g i j = (g *ᵥ Pi.single j 1) i := fun i j => by simp
    have hd : g = diagonal (Function.update 1 a (g a a)) := by
      ext i j
      by_cases e : j = a
      · subst e
        by_cases e' : i = j
        · simp [e']
        · rw [col, (VanishesOnCoordinates.single (by simp [mS])).map h1 h3 i ((mS i).2 e'), diagonal_apply_ne _ e']
      · rw [col, h3 j ((mS j).2 e), diagonal_apply, Pi.single_apply]
        split_ifs with e'
        · simp [e', e]
        · rfl
    rw [hd, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)] at h2
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one] at h2
    rw [hd, h2]
    simpa [ex, ← Pi.one_def] using c.ex 0 (by simp) (by simp)
  | succ r ih =>
    intro S hS g h1 h2 h3
    obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := three (S := S) (by omega)
    have we : ∀ θ : k, VanishesOnCoordinates S (iv a b θ) := fun θ => (VanishesOnCoordinates.single ha).add ((VanishesOnCoordinates.single hb).smul _)
    have ff : hf ((2⁻¹ : k) • iv a b (-ε)) ((2⁻¹ : k) • iv a b (-ε)) = 0 := by
      simp [hf_smull, hf_smulr, hermitianForm_iv_self_eq_zero ab (θ := -ε) (by simpa using hε)]
    have ef : hf (iv a b ε) ((2⁻¹ : k) • iv a b (-ε)) = 1 := by
      simp [hf_smulr, hermitianForm_twoCoordinateVector, iv_apply_left ab, iv_apply_right ab, hε]; norm_num
    obtain ⟨t, ht, e⟩ := rel_twoCoordinateVector_of_isotropic hε δ0 hδ c ha hb hd ab ad bd ((we ε).map h1 h3)
      (by rw [hf_uni h1, hermitianForm_iv_self_eq_zero ab hε]) fun e => iv_ne_zero ab ε (by
        simpa [h1] using congrArg (gᴴ *ᵥ ·) e)
    rw [mulVec_mulVec] at e
    have u1 := uni_mul ht.1 h1
    have f1 : ∀ i ∈ S, (t * g) *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => by
      rw [← mulVec_mulVec, h3 i hi, ht.2.2.2 i hi]
    obtain ⟨t', ht', e1, e2⟩ := exists_fixing_mapping_hyperbolic_partner c (we ε) (((we (-ε)).smul 2⁻¹).map u1 f1) ((we (-ε)).smul 2⁻¹)
      (hermitianForm_iv_self_eq_zero ab hε) (by rw [hf_uni u1, ff]) ff (by conv_lhs => rw [← e, hf_uni u1, ef]) ef
    rw [← e, mulVec_mulVec, e] at e1
    rw [mulVec_mulVec] at e2
    have ε0 : ε ≠ 0 := by rintro rfl; simp at hε
    have := ih (insert a (insert b S)) (by
        rw [Finset.compl_insert, Finset.compl_insert, Finset.card_erase_of_mem (by simp [ab, ha]),
          Finset.card_erase_of_mem (by simp [hb])]; omega)
      (t' * (t * g)) (uni_mul ht'.1 u1) (by simp [ht.2.1, ht'.2.1, h2]) fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have : (Pi.single i 1 : ι → k) = (2⁻¹ : k) • iv i b ε + (2⁻¹ : k) • iv i b (-ε) := by
            simp only [iv]; module
          rw [this, mulVec_add, mulVec_smul, e1, e2]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have : (Pi.single i 1 : ι → k) = ε⁻¹ • ((2⁻¹ : k) • iv a i ε - (2⁻¹ : k) • iv a i (-ε)) := by
            simp only [iv]; match_scalars <;> field_simp <;> ring
          rw [this, mulVec_smul, mulVec_sub, mulVec_smul, e1, e2]
        · rw [← mulVec_mulVec, f1 i hi, ht'.2.2.2 i hi]
    have hT := (ht'.mul c ht).inv c
    have := c.mul _ _ hT.2.2.1 this
    rwa [← mul_assoc t', ← mul_assoc, (ht'.mul c ht).1, one_mul] at this

omit c hε in
theorem ex_u : ∃ u : k, star u * u = 1 ∧ star u ≠ u := by
  have a : 1 - δ ≠ 0 := fun e => by
    obtain rfl : δ = 1 := by linear_combination -e
    norm_num at hδ
  have b : 1 + δ ≠ 0 := fun e => a (by simpa [hδ, sub_eq_add_neg] using congrArg star e)
  have s : star ((1 + δ) / (1 - δ)) = (1 - δ) / (1 + δ) := by simp [hδ, sub_eq_add_neg]
  refine ⟨(1 + δ) / (1 - δ), by rw [s]; field_simp, fun e => δ0 ?_⟩
  rw [s, div_eq_div_iff b a] at e
  linear_combination -e / 4

omit c in
theorem good_U (ho : Odd (Fintype.card ι)) (h3 : 3 ≤ Fintype.card ι) :
    Good {x : Matrix ι ι k | xᴴ * x = 1} {x | x.trace = 0 ∧ xᴴ = -x} where
  gen P m m0 mul inv pw x hx hd := by
    obtain ⟨r, hr⟩ := ho
    refine gen_U hε δ0 hδ ⟨mul, inv, fun X a b => ?_⟩ r ∅ (by simpa using hr) x hx hd (by simp)
    have := pw _ (ex_uni a b (s := (m : k)⁻¹) (by simp)) (ex_det a _)
    rwa [ex_pow a, mul_inv_cancel₀ (Nat.cast_ne_zero.2 m0)] at this
  irr V h2 ad Y hY Y0 hV x hx := by
    obtain ⟨u, u1, u2⟩ := ex_u δ0 hδ
    have ε0 : ε ≠ 0 := by rintro rfl; simp at hε
    have hεu : star (ε * u) * (ε * u) = -1 := by rw [star_mul']; linear_combination hε + (star ε * ε) * u1
    have hε' : star (-ε) * (-ε) = -1 := by simpa using hε
    obtain ⟨v, v0, vv, hv⟩ : ∃ v : ι → k, v ≠ 0 ∧ hf v v = 0 ∧ hf v (Y *ᵥ v) ≠ 0 := by
      by_contra! z
      refine Y0 (zero_of_tr hY.1 fun a b n => ?_)
      have z : ∀ θ : k, star θ * θ = -1 → Y a a + θ * Y a b + star θ * Y b a - Y b b = 0 := fun θ h => by
        have := z _ (iv_ne_zero n θ) (hermitianForm_iv_self_eq_zero n h)
        rw [hermitianForm_twoCoordinateVector] at this
        simp only [iv, mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply, col_apply,
          smul_eq_mul] at this
        linear_combination this - Y b b * h
      have z1 := z _ hε
      have z2 := z _ hε'
      have z3 := z _ hεu
      rw [star_neg] at z2
      rw [star_mul'] at z3
      refine ⟨mul_left_cancel₀ (mul_ne_zero ε0 (sub_ne_zero.2 u2.symm)) ?_, by linear_combination (z1 + z2) / 2⟩
      linear_combination z3 - (z1 + z2) / 2 - star u * (z1 - z2) / 2
    have hc : star (hf v (Y *ᵥ v)) = -hf v (Y *ᵥ v) := by
      rw [hf_star, hf, star_mulVec, hY.2, hf, dotProduct_mulVec]; simp [vecMul_neg]
    have base : ∀ a : k, star a = -a → a • ou v v ∈ V := fun a ha => by
      have : ∀ s : k, star s = s → (s * s) • (δ * δ * hf v (Y *ᵥ v)) • ou v v ∈ V := fun s hs => by
        have q : ((s * δ) • ou v v) * ((s * δ) • ou v v) = 0 := by simp [outerProduct_mul_outerProduct, vv]
        have st : ((s * δ) • ou v v)ᴴ = -((s * δ) • ou v v) := by simp [outerProduct_conjTranspose, hs, hδ]
        convert (sq_mem h2 (hV _ (by simpa [st, sub_eq_add_neg] using (nsq q).2) _ (nsq q).1)
          (hV _ (by simpa [st] using (nsq q).1) _ (nsq q).2)).1 using 1
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, mul_outerProduct Y, outerProduct_mul_outerProduct]
        module
      have hs : star (a / (δ * δ * hf v (Y *ᵥ v))) = a / (δ * δ * hf v (Y *ᵥ v)) := by
        simp [ha, hc, hδ, neg_div_neg_eq]
      have := polar h2 (this (_ + 1) (by rw [star_add, hs, star_one])) (this _ hs) (by simpa using this 1)
      rwa [smul_smul, div_mul_cancel₀ _ (by simp [δ0, hv])] at this
    obtain ⟨a, b, d, ha, hb, hd, ab, ad', bd⟩ := three (S := (∅ : Finset ι)) (by simpa using h3)
    have cT : Cl fun _ : Matrix ι ι k => True := ⟨by simp, by simp, by simp⟩
    have all : ∀ i j : ι, i ≠ j → ∀ θ : k, star θ * θ = -1 → ∀ s : k, star s = -s →
        (single i i s - single j j s) + (single i j (s * star θ) + single j i (s * θ)) ∈ V :=
      fun i j n θ h s hs => by
        obtain ⟨t, ht, e⟩ := (rel_twoCoordinateVector_of_isotropic hε δ0 hδ cT ha hb hd ab ad' bd (by simp [VanishesOnCoordinates]) vv v0).trans cT
          ((rel_twoCoordinateVector_of_isotropic hε δ0 hδ cT ha hb hd ab ad' bd (by simp [VanishesOnCoordinates]) (hermitianForm_iv_self_eq_zero n h) (iv_ne_zero n θ)).symm cT)
        have := ad t ht.1 _ (mul_eq_one_comm.1 ht.1) _ (base s hs)
        rwa [mul_smul_comm, smul_mul_assoc, mul_outerProduct_mul_conjTranspose, e, smul_outerProduct_iv_eq_single h] at this
    have dg : ∀ i j : ι, i ≠ j → ∀ s : k, star s = -s → single i i s - single j j s ∈ V :=
      fun i j n s hs => h2 _ (by
        convert add_mem (all i j n _ hε s hs) (all i j n _ hε' s hs) using 1
        simp only [star_neg, mul_neg, ← single_neg, two_smul]; abel)
    have xs : ∀ i j, x j i = -star (x i j) := fun i j => by
      simpa [neg_eq_iff_eq_neg] using (congrFun (congrFun hx.2 j) i).symm
    refine span_tr a hx.1 (fun i => ?_) (h2 _ ?_)
    · by_cases e : i = a
      · simp [e]
      · exact dg i a e _ (by linear_combination xs i i)
    · rw [two_smul]
      conv => enter [2, 2]; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      by_cases n : i = j
      · simp [n]
      rw [if_neg n, if_neg (Ne.symm n)]
      have off : ∀ θ : k, star θ * θ = -1 → ∀ s : k, star s = -s →
          single i j (s * star θ) + single j i (s * θ) ∈ V := fun θ h s hs => by
        simpa using sub_mem (all i j n θ h s hs) (dg i j n s hs)
      have u3 := sub_ne_zero.2 u2
      have u4 := sub_ne_zero.2 u2.symm
      have ε1 : star ε ≠ 0 := by simpa using ε0
      let d := x i j / star ε
      let a2 := (d + star d) / (star u - u)
      have s2 : star a2 = -a2 := by
        simp only [a2, star_div₀, star_add, star_sub, star_star]; field_simp; ring
      have e2 : a2 * (star u - u) = d + star d := div_mul_cancel₀ _ u3
      have s1 : star (d - a2 * star u) = -(d - a2 * star u) := by
        simp only [star_sub, star_mul', star_star, s2]; linear_combination -e2
      have e3 : d * star ε = x i j := div_mul_cancel₀ _ ε1
      have e4 : star d * ε = star (x i j) := by rw [← e3]; simp
      convert add_mem (off _ hε _ s1) (off _ hεu _ s2) using 1
      rw [add_add_add_comm, ← single_add, ← single_add, xs i j, star_mul']
      congr 2
      · linear_combination -e3
      · linear_combination e4 + ε * e2
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open Filter Topology

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness

structure Fil (A : Type) [Ring A] [TopologicalSpace A] where
  Λ : Subring A
  m : ℕ
  m0 : m ≠ 0
  opn : IsOpen (Λ : Set A)
  cpt : IsCompact (Λ : Set A)
  sm : Tendsto (fun k : ℕ => (m : A) ^ k) atTop (𝓝 0)

variable {A : Type} [Ring A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  (F : Fil A)
set_option linter.unusedSectionVars false
namespace Fil

def q (k : ℕ) : ℚ := (F.m : ℚ) ^ k
theorem q0 (k) : F.q k ≠ 0 := pow_ne_zero _ (by exact_mod_cast F.m0)
theorem q_add (i j) : F.q (i + j) = F.q i * F.q j := pow_add _ _ _
theorem q_smul (k) (x : A) : F.q k • x = (F.m : A) ^ k * x := by simp [q, Algebra.smul_def]
theorem q_nsmul (k) (x : A) : F.q k • x = F.m ^ k • x := by simp [q_smul]
theorem cont (c : ℚ) : Continuous fun x : A => c • x := by
  simp only [Algebra.smul_def]; fun_prop

def L (k : ℕ) : AddSubgroup A where
  carrier := {x | (F.q k)⁻¹ • x ∈ F.Λ}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by simpa using add_mem ha hb
  neg_mem' {a} ha := by simpa using ha

theorem mem_L {k x} : x ∈ F.L k ↔ ∃ y ∈ F.Λ, x = F.q k • y :=
  ⟨fun h => ⟨_, h, by simp [smul_smul, F.q0]⟩, by
    rintro ⟨y, h, rfl⟩
    change _ • _ ∈ F.Λ
    simpa [smul_smul, F.q0] using h⟩
theorem L0 {x} : x ∈ F.L 0 ↔ x ∈ F.Λ := by simp [mem_L, q]
variable {F}
theorem mul {i j x y} (hx : x ∈ F.L i) (hy : y ∈ F.L j) : x * y ∈ F.L (i + j) := by
  obtain ⟨x, h, rfl⟩ := F.mem_L.1 hx
  obtain ⟨y, h', rfl⟩ := F.mem_L.1 hy
  exact F.mem_L.2 ⟨_, mul_mem h h', by simp [q_add, smul_smul, mul_comm]⟩
theorem filtration_mul_mem_right {i x y} (hx : x ∈ F.L i) (hy : y ∈ F.Λ) : x * y ∈ F.L i := mul hx (F.L0.2 hy)
theorem filtration_mul_mem_left {i x y} (hx : x ∈ F.Λ) (hy : y ∈ F.L i) : x * y ∈ F.L i := by
  simpa using mul (F.L0.2 hx) hy
theorem smul_iff {k j x} : F.q k • x ∈ F.L (k + j) ↔ x ∈ F.L j := by
  change _ • _ ∈ F.Λ ↔ _ • _ ∈ F.Λ
  rw [smul_smul, q_add, mul_inv, mul_right_comm, inv_mul_cancel₀ (F.q0 k), one_mul]
theorem anti {i j x} (h : i ≤ j) (hx : x ∈ F.L j) : x ∈ F.L i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨x, h, rfl⟩ := F.mem_L.1 hx
  exact F.mem_L.2 ⟨F.q d • x, by rw [q_nsmul]; exact nsmul_mem h _, by rw [q_add, mul_smul]⟩
theorem sub {j x} (hx : x ∈ F.L j) : x ∈ F.Λ := F.L0.1 (anti (Nat.zero_le _) hx)
variable (F)
theorem L_open (k) : IsOpen (F.L k : Set A) := F.opn.preimage (cont _)
theorem L_closed (k) : IsClosed (F.L k : Set A) := (F.L k).isClosed_of_isOpen (F.L_open k)
theorem L_cpt (k) : IsCompact (F.L k : Set A) := F.cpt.of_isClosed_subset (F.L_closed k) fun _ => sub
theorem absorb (x : A) : ∃ r, ∀ k, F.q (k + r) • x ∈ F.L k := by
  have : Tendsto (fun k : ℕ => (F.m : A) ^ k * x) atTop (𝓝 0) := by simpa using F.sm.mul_const x
  obtain ⟨r, hr⟩ := (this.eventually (F.opn.mem_nhds F.Λ.zero_mem)).exists
  exact ⟨r, fun k => F.mem_L.2 ⟨_, hr, by rw [q_add, mul_smul, F.q_smul r]⟩⟩
theorem basis {U : Set A} (hU : U ∈ 𝓝 (0 : A)) : ∃ k, (F.L k : Set A) ⊆ U := by
  have := F.cpt.eventually_forall_of_forall_eventually (x₀ := (0 : A)) (P := fun a y => a * y ∈ U)
    fun y _ => continuous_mul.continuousAt.eventually (by simpa using hU)
  obtain ⟨k, hk⟩ := (F.sm.eventually this).exists
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨x, h, rfl⟩ := F.mem_L.1 hx
  rw [q_smul]; exact hk x h
theorem mem_closed {S : Set A} (hS : IsClosed S) {y} (h : ∀ k, ∃ s ∈ S, y - s ∈ F.L k) : y ∈ S := by
  by_contra hy
  have : (fun z => y - z) ⁻¹' Sᶜ ∈ 𝓝 (0 : A) :=
    (hS.isOpen_compl.preimage (by fun_prop)).mem_nhds (by simpa using hy)
  obtain ⟨k, hk⟩ := F.basis this
  obtain ⟨s, a, b⟩ := h k
  exact hk b (by simpa using a)
theorem sep {x} (h : ∀ k, x ∈ F.L k) : x = 0 :=
  F.mem_closed isClosed_singleton fun k => ⟨0, rfl, by simpa using h k⟩
theorem of_closure {S : Set A} {y} (h : y ∈ closure S) (k) : ∃ s ∈ S, y - s ∈ F.L k :=
  let ⟨s, a, b⟩ := mem_closure_iff.1 h _ ((F.L_open k).preimage (f := fun z => y - z) (by fun_prop))
    (by simp); ⟨s, b, a⟩
theorem tendsto {z : ℕ → A} {y} (h : ∀ k, y - z k ∈ F.L k) : Tendsto z atTop (𝓝 y) := by
  have : Tendsto (fun k => y - z k) atTop (𝓝 0) := fun U hU => by
    obtain ⟨k, hk⟩ := F.basis hU
    exact mem_map.2 ((eventually_ge_atTop k).mono fun j hj => hk (anti hj (h j)))
  simpa using this.const_sub y
theorem lim {y : ℕ → A} (h : ∀ k, y (k + 1) - y k ∈ F.L k) : ∃ z, ∀ k, z - y k ∈ F.L k := by
  have cl : ∀ k, IsClosed {z | z - y k ∈ F.L k} := fun k => (F.L_closed k).preimage (by fun_prop)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => {z | z - y k ∈ F.L k})
    (fun k z hz => by simpa using add_mem (anti (Nat.le_succ k) hz) (h k))
    (fun k => ⟨y k, by simp⟩)
    (((F.L_cpt 0).image (f := (· + y 0)) (by fun_prop)).of_isClosed_subset (cl 0)
      fun z hz => ⟨_, hz, by simp⟩) cl
  exact ⟨z, Set.mem_iInter.1 hz⟩
theorem kill {z u : A} (hu : u - 1 ∈ F.L 1) (h : z * u = 0) : z = 0 := by
  obtain ⟨r, hr⟩ := F.absorb z
  have : F.q (0 + r) • z = 0 := F.sep fun k => by
    induction k with
    | zero => exact hr 0
    | succ k ih => simpa [mul_sub, h] using mul ih hu
  simpa [smul_smul, F.q0] using congrArg ((F.q (0 + r))⁻¹ • ·) this
theorem conj (d d' : A) : ∃ r, ∀ k, ∀ x ∈ F.L (k + r), d * x * d' ∈ F.L k := by
  obtain ⟨r, hr⟩ := F.absorb d
  obtain ⟨s, hs⟩ := F.absorb d'
  refine ⟨r + s, fun k x hx => (smul_iff (k := r + s)).1 ?_⟩
  have := mul (mul (hr 0) hx) (hs 0)
  simp only [zero_add, add_zero, smul_mul_assoc, mul_smul_comm, smul_smul] at this
  rwa [← q_add, add_comm s, add_comm k] at this
theorem pow_eq {a : A} (ha : a ∈ F.Λ) (N : ℕ) : ∃ l ∈ F.Λ, (1 + a) ^ N = 1 + N • a + a * a * l := by
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨l, h, e⟩ := ih
    refine ⟨l + N + l * a, add_mem (add_mem h (natCast_mem _ _)) (mul_mem h ha), ?_⟩
    rw [pow_succ, e, mul_add (a * a), mul_add (a * a), ← Nat.cast_comm, ← nsmul_eq_mul, succ_nsmul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_assoc, one_mul, mul_one]
    abel
theorem ev (X : A) (j : ℕ) : ∀ᶠ k in atTop, ∀ a, a - F.q k • X ∈ F.L k → ∃ i, k + j ≤ i + i ∧ a ∈ F.L i := by
  obtain ⟨r, hr⟩ := F.absorb X
  filter_upwards [eventually_ge_atTop (j + 2 * r)] with k hk a ha
  obtain ⟨i, rfl⟩ : ∃ i, k = i + r := ⟨k - r, by omega⟩
  exact ⟨i, by omega, by simpa using add_mem (anti (Nat.le_add_right _ _) ha) (hr i)⟩
theorem classes (k) : ∃ s : Finset A, ∀ x ∈ F.Λ, ∃ a ∈ s, x - a ∈ F.L k := by
  obtain ⟨s, hs⟩ := F.cpt.elim_finite_subcover (fun a : A => {x | x - a ∈ F.L k})
    (fun a => (F.L_open k).preimage (by fun_prop)) fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
  exact ⟨s, fun x hx => by simpa using hs hx⟩
end Fil
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open Filter Topology

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {A : Type} [Ring A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  (F : Fil A) {Γ : Type} [Group Γ] (ρ : Γ →* A)
set_option linter.unusedSectionVars false
namespace Fil

def Tan (H : Subgroup Γ) : AddSubmonoid A where
  carrier := {X | ∀ j, ∀ᶠ k in atTop, ∃ h ∈ H, ρ h - 1 - F.q k • X ∈ F.L (k + j)}
  zero_mem' j := .of_forall fun k => ⟨1, one_mem _, by simp⟩
  add_mem' {X Y} hX hY j := by
    filter_upwards [hX j, hY j, F.ev X j, F.ev Y j] with k ⟨g, hg, a⟩ ⟨h, hh, b⟩ c d
    obtain ⟨i, i1, i2⟩ := c _ (anti (Nat.le_add_right _ _) a)
    obtain ⟨i', i1', i2'⟩ := d _ (anti (Nat.le_add_right _ _) b)
    refine ⟨g * h, mul_mem hg hh, ?_⟩
    convert add_mem (add_mem a b) (anti (show k + j ≤ i + i' by omega) (mul i2 i2')) using 1
    simp only [map_mul, smul_add]; noncomm_ring

variable {F ρ} {H : Subgroup Γ}
theorem Tan_closed : IsClosed (F.Tan ρ H : Set A) := by
  refine isClosed_of_closure_subset fun X hX j => ?_
  obtain ⟨Y, a, b⟩ := F.of_closure hX j
  filter_upwards [a j] with k ⟨h, hh, c⟩
  refine ⟨h, hh, ?_⟩
  convert sub_mem c ((smul_iff (k := k)).2 b) using 1
  simp only [smul_sub]; abel

theorem Tan_neg {X} (h : X ∈ F.Tan ρ H) : -X ∈ F.Tan ρ H := by
  obtain ⟨r, hr⟩ := F.absorb X
  refine F.mem_closed Tan_closed fun k => ⟨(F.m ^ (k + r) - 1) • X, nsmul_mem h _, ?_⟩
  convert neg_mem (hr k) using 1
  obtain ⟨a, ha⟩ : ∃ a, F.m ^ (k + r) = a + 1 := ⟨_, (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ F.m0))).symm⟩
  rw [q_nsmul, ha, Nat.add_sub_cancel, succ_nsmul]; abel

theorem Tan_m {X} (h : F.m • X ∈ F.Tan ρ H) : X ∈ F.Tan ρ H := fun j => by
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (h (j + 1))
  filter_upwards [eventually_ge_atTop (k₀ + 1)] with k hk'
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  obtain ⟨g, hg, a⟩ := hk k (by omega)
  refine ⟨g, hg, ?_⟩
  rwa [q_nsmul, smul_smul, ← pow_succ, ← q_nsmul, ← add_assoc, add_right_comm] at a

theorem Tan_div {N : ℕ} (hN : N ≠ 0) : ∀ {X}, N • X ∈ F.Tan ρ H → X ∈ F.Tan ρ H := by
  induction N using induction_on_primes with
  | zero => exact absurd rfl hN
  | one => simp
  | prime_mul p a hp ih =>
    intro X h
    refine ih (right_ne_zero_of_mul hN) ?_
    rw [mul_smul] at h
    generalize a • X = X at h
    by_cases hd : p ∣ F.m
    · obtain ⟨c, hc⟩ := hd
      exact Tan_m (by rw [hc, mul_comm, mul_smul]; exact nsmul_mem h _)
    obtain ⟨r, hr⟩ := F.absorb X
    refine F.mem_closed Tan_closed fun k => ?_
    have : IsCoprime (p : ℤ) ((F.m ^ (k + r) : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hd).pow_right _)
    obtain ⟨u, v, e⟩ := this
    refine ⟨u • p • X, ?_, ?_⟩
    · obtain ⟨u, rfl | rfl⟩ := u.eq_nat_or_neg
      · simpa using nsmul_mem h u
      · simpa using Tan_neg (nsmul_mem h u)
    · convert zsmul_mem (hr k) v using 1
      rw [q_nsmul, sub_eq_iff_eq_add, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul,
        add_comm, e, one_smul]

theorem Tan_ad {δ : Γ} {N : ℕ} (hN : N ≠ 0) (h : ∀ g ∈ H, δ * g ^ N * δ⁻¹ ∈ H) {X}
    (hX : X ∈ F.Tan ρ H) : ρ δ * X * ρ δ⁻¹ ∈ F.Tan ρ H := by
  refine Tan_div hN fun j => ?_
  obtain ⟨r, hr⟩ := F.conj (ρ δ) (ρ δ⁻¹)
  filter_upwards [hX (j + r), F.ev X (j + r)] with k ⟨g, hg, a⟩ c
  obtain ⟨i, i1, i2⟩ := c _ (anti (Nat.le_add_right _ _) a)
  obtain ⟨l, hl, e⟩ := F.pow_eq (sub i2) N
  refine ⟨_, h g hg, ?_⟩
  have := hr (k + j) _ (add_mem (add_assoc k j r ▸ nsmul_mem a N)
    (anti (by omega) (filtration_mul_mem_right (mul i2 i2) hl)))
  convert this using 1
  rw [add_sub_cancel] at e
  have e1 : ρ δ * ρ δ⁻¹ = 1 := by rw [← map_mul]; simp
  rw [map_mul, map_mul, map_pow, e, smul_sub N (ρ g - 1), smul_comm N (F.q k)]
  simp only [mul_add, add_mul, mul_sub _ (N • _), sub_mul (_ * N • _), mul_one, e1, mul_smul_comm,
    smul_mul_assoc, mul_sub (ρ δ) (N • _), sub_mul (N • _)]
  abel

theorem Tan_ne {h : Γ} (hh : h ∈ H) (h2 : ρ h - 1 ∈ F.L 2) :
    ∃ u : A, u - 1 ∈ F.L 1 ∧ (ρ h - 1) * u ∈ F.Tan ρ H := by
  let y : ℕ → A := fun k => (F.q k)⁻¹ • (ρ (h ^ F.m ^ k) - 1)
  have hy : ∀ k, ρ (h ^ F.m ^ k) - 1 = F.q k • y k := fun k => by simp [y, smul_smul, F.q0]
  have st : ∀ k, y k ∈ F.L 2 → ∃ t ∈ F.L (k + 1), y (k + 1) = y k * (1 + t) := fun k hk => by
    obtain ⟨l, hl, e⟩ := F.pow_eq (sub ((smul_iff (k := k)).2 hk)) F.m
    obtain ⟨z, hz, ez⟩ := F.mem_L.1 hk
    refine ⟨F.q (k + 1) • z * l, filtration_mul_mem_right (F.mem_L.2 ⟨z, hz, rfl⟩) hl, ?_⟩
    rw [← hy, add_sub_cancel, ← map_pow, ← pow_mul, ← pow_succ, hy k] at e
    refine smul_right_injective A (F.q0 (k + 1)) ?_
    simp only []
    rw [← hy, e, ez, ← pow_one F.m, ← q_nsmul]
    simp only [mul_add, mul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← q_add, mul_assoc]
    rw [show 1 + (k + 2) = k + 1 + 2 by omega, show k + 2 + (k + 2) = k + 1 + (k + 1 + 2) by omega]
    abel
  have key : ∀ k, ∃ u, u - 1 ∈ F.L 1 ∧ y k = (ρ h - 1) * u := fun k => by
    induction k with
    | zero => exact ⟨1, by simp, by simp [y, q]⟩
    | succ k ih =>
      obtain ⟨u, a, b⟩ := ih
      have hu : u ∈ F.Λ := by simpa using add_mem (sub a) F.Λ.one_mem
      obtain ⟨t, c, d⟩ := st k (b ▸ filtration_mul_mem_right h2 hu)
      refine ⟨u * (1 + t), ?_, by rw [d, b, mul_assoc]⟩
      convert add_mem a (anti (Nat.le_add_left 1 k) (filtration_mul_mem_left hu c)) using 1
      noncomm_ring
  have y2 : ∀ k, y k ∈ F.L 2 := fun k => by
    obtain ⟨u, a, b⟩ := key k
    exact b ▸ filtration_mul_mem_right h2 (by simpa using add_mem (sub a) F.Λ.one_mem)
  obtain ⟨z, hz⟩ := F.lim (y := y) fun k => by
    obtain ⟨t, c, d⟩ := st k (y2 k)
    simpa [d, mul_add] using anti (Nat.le_succ k) (filtration_mul_mem_left (sub (y2 k)) c)
  obtain ⟨u, a, b⟩ := F.mem_closed ((F.L_cpt 1).image (f := fun u => (ρ h - 1) * (1 + u))
    (by fun_prop)).isClosed (y := z) fun k => by
      obtain ⟨u, a, b⟩ := key k
      exact ⟨y k, ⟨u - 1, a, by simp [b]⟩, hz k⟩
  refine ⟨1 + u, by simpa using a, fun j => (eventually_ge_atTop j).mono fun k hk =>
    ⟨_, pow_mem hh (F.m ^ k), ?_⟩⟩
  simp only [] at b
  rw [hy, b, ← smul_sub, smul_iff]
  simpa using anti hk (neg_mem (hz k))

def IsSequentialTangent (G : Subgroup Γ) (X : A) : Prop := ∃ (k : ℕ → ℕ) (z : ℕ → A), Tendsto z atTop (𝓝 X) ∧
  Tendsto k atTop atTop ∧ ∀ j, ∃ g ∈ G, ρ g = 1 + F.q (k j) • z j

theorem isSequentialTangent_of_mem_tangent {X} (h : X ∈ F.Tan ρ H) : IsSequentialTangent (F := F) (ρ := ρ) H X := by
  choose k hk g hg a using fun j => ((eventually_ge_atTop j).and (h j)).exists
  refine ⟨k, fun j => (F.q (k j))⁻¹ • (ρ (g j) - 1), F.tendsto fun j => (smul_iff (k := k j)).1 ?_,
    tendsto_atTop_mono hk tendsto_id, fun j => ⟨g j, hg j, by simp [smul_smul, F.q0]⟩⟩
  simpa [smul_sub, smul_smul, F.q0, ← mul_assoc] using neg_mem (a j)

theorem open_of {G : Subgroup Γ} (hH : H ≤ G) (inv : ∀ g ∈ G, ρ g ∈ F.Λ → ρ g⁻¹ ∈ F.Λ)
    (cl : ∀ g ∈ G, (∀ k, ∃ h ∈ H, ρ (g * h) - 1 ∈ F.L k) → g ∈ H)
    (tan : ∀ X, IsSequentialTangent (F := F) (ρ := ρ) G X → X ∈ F.Tan ρ H) :
    ∃ k, ∀ g ∈ G, ρ g - 1 ∈ F.L k → g ∈ H := by
  classical
  by_contra! hc
  let S : ℕ → Set A := fun k => {y ∈ F.Λ | ∃ i ≥ k, ∃ g ∈ G, ρ g = 1 + F.q i • y ∧
    ∀ h ∈ H, ρ (g * h) - 1 ∉ F.L (i + 1)}
  have ne : ∀ k, (S k).Nonempty := fun k => by
    obtain ⟨g, hg, a, b⟩ := hc k
    have ex : ∃ i, ∀ h ∈ H, ρ (g * h) - 1 ∉ F.L i := by
      by_contra! e; exact b (cl g hg e)
    have lt : k < Nat.find ex := by
      by_contra! e
      exact Nat.find_spec ex 1 (one_mem _) (anti e (by simpa using a))
    obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := ⟨Nat.find ex - 1, by omega⟩
    have := Nat.find_min ex (m := i) (by omega)
    push Not at this
    obtain ⟨h, hh, c⟩ := this
    obtain ⟨y, hy, e⟩ := F.mem_L.1 c
    refine ⟨y, hy, i, by omega, g * h, mul_mem hg (hH hh), by rw [← e]; simp, fun h' hh' => ?_⟩
    rw [mul_assoc, ← hi]
    exact Nat.find_spec ex _ (mul_mem hh hh')
  obtain ⟨X, hX⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => closure (S k)) (fun k => closure_mono fun y ⟨a, i, b, c⟩ => ⟨a, i, by omega, c⟩)
    (fun k => (ne k).closure) (F.cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ h => h.1) F.cpt.isClosed)) fun _ => isClosed_closure
  have hX := fun k j => F.of_closure (Set.mem_iInter.1 hX k) j
  have hT : X ∈ F.Tan ρ H := tan X (by
    choose z hz a using fun j => hX j j
    choose k hk g hg b _ using fun j => (hz j).2
    exact ⟨k, z, F.tendsto a, tendsto_atTop_mono hk tendsto_id, fun j => ⟨_, hg j, b j⟩⟩)
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((hT 1).and (F.ev X 0))
  obtain ⟨y, ⟨-, i, hi, g, hg, a, b⟩, c⟩ := hX k 1
  obtain ⟨⟨h, hh, d⟩, e⟩ := hk i hi
  obtain ⟨_, -, e⟩ := e _ (anti (Nat.le_succ _) d)
  refine b h⁻¹ (inv_mem hh) ?_
  have := filtration_mul_mem_right (add_mem d ((smul_iff (k := i)).2 c))
    (inv h (hH hh) (by simpa using add_mem (sub e) F.Λ.one_mem))
  convert neg_mem this using 1
  have e1 : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul]; simp
  rw [map_mul, a, ← e1, ← sub_mul, ← neg_mul, e1, smul_sub]
  congr 1; abel
end Fil
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open Filter Topology Pointwise

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {A : Type} [Ring A] [Algebra ℚ A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  {F : Fil A} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {ρ : Γ →* A}
  {G H K : Subgroup Γ}
set_option linter.unusedSectionVars false
namespace Fil

theorem cl_of (hρ : Continuous ρ) (hH : H ≤ G) (Hc : IsClosed (H : Set Γ)) (Kc : IsCompact (K : Set Γ))
    (hK : ∀ g ∈ G, g ∈ K ↔ ρ g ∈ F.Λ) (inj : ∀ g ∈ G, ρ g = 1 → g = 1) (g : Γ) (hg : g ∈ G)
    (h : ∀ k, ∃ h ∈ H, ρ (g * h) - 1 ∈ F.L k) : g ∈ H := by
  have cl : ∀ k, IsClosed {x : Γ | g⁻¹ * x ∈ H ∧ ρ x - 1 ∈ F.L k} := fun k =>
    (Hc.preimage (f := fun x => g⁻¹ * x) (by fun_prop)).inter
      ((F.L_closed k).preimage (f := fun x => ρ x - 1) (by fun_prop))
  have mG : ∀ x, g⁻¹ * x ∈ H → x ∈ G := fun x hx => by simpa using mul_mem hg (hH hx)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => {x : Γ | g⁻¹ * x ∈ H ∧ ρ x - 1 ∈ F.L k}) (fun k x hx => ⟨hx.1, anti (Nat.le_succ k) hx.2⟩)
    (fun k => let ⟨a, b, c⟩ := h k; ⟨g * a, by simpa using b, c⟩)
    (Kc.of_isClosed_subset (cl 0) fun x hx => (hK x (mG x hx.1)).2
      (by simpa using add_mem (sub hx.2) F.Λ.one_mem)) cl
  have hx := Set.mem_iInter.1 hx
  have := inj x (mG x (hx 0).1) (sub_eq_zero.1 (F.sep fun k => (hx k).2))
  simpa [this] using (hx 0).1

theorem near_of (hH : H ≤ G) (hK : ∀ g ∈ G, g ∈ K ↔ ρ g ∈ F.Λ) {D : Type} [Group D] (f : Γ →* D)
    (h : (f '' {h | h ∈ H ∧ h ∈ K}).Infinite) : ∃ h ∈ H, ρ h - 1 ∈ F.L 2 ∧ f h ≠ 1 := by
  obtain ⟨s, hs⟩ := F.classes 2
  have : ∀ y : f '' {h | h ∈ H ∧ h ∈ K}, ∃ a : s, ∃ x, (x ∈ H ∧ x ∈ K) ∧ f x = y ∧ ρ x - a ∈ F.L 2 := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨a, b, c⟩ := hs _ ((hK x (hH hx.1)).1 hx.2)
    exact ⟨⟨a, b⟩, x, hx, rfl, c⟩
  choose a x h1 h2 h3 using this
  have := h.to_subtype
  obtain ⟨y, y', ne, e⟩ := Finite.exists_ne_map_eq_of_infinite a
  refine ⟨x y * (x y')⁻¹, mul_mem (h1 y).1 (inv_mem (h1 y').1), ?_, fun e => ne (Subtype.ext ?_)⟩
  · have := filtration_mul_mem_right (sub_mem (h3 y) (h3 y')) ((hK _ (hH (inv_mem (h1 y').1))).1 (inv_mem (h1 y').2))
    rwa [e, sub_sub_sub_cancel_right, sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at this
  · rwa [map_mul, map_inv, mul_inv_eq_one, h2, h2] at e

theorem ad_of (hρ : Continuous ρ) {Δ : Subgroup Γ}
    (h : ∀ δ ∈ Δ, ∃ N : ℕ, 0 < N ∧ ∀ h ∈ H, δ * h ^ N * δ⁻¹ ∈ H) {g} (hg : g ∈ closure (Δ : Set Γ)) {X}
    (hX : X ∈ F.Tan ρ H) : ρ g * X * ρ g⁻¹ ∈ F.Tan ρ H :=
  closure_minimal (t := {g | ρ g * X * ρ g⁻¹ ∈ F.Tan ρ H})
    (fun δ hδ => let ⟨_, a, b⟩ := h δ hδ; Tan_ad a.ne' b hX)
    (Tan_closed.preimage (f := fun g => ρ g * X * ρ g⁻¹) (by fun_prop)) hg

theorem fin_of (hρ : Continuous ρ) (Gc : IsClosed (G : Set Γ)) (Kc : IsCompact (K : Set Γ))
    {k} (hk : ∀ g ∈ G, ρ g - 1 ∈ F.L k → g ∈ H)
    (hX : ∃ X : Finset Γ, ∀ x ∈ G, ∃ h ∈ H, ∃ a ∈ X, ∃ k ∈ K, x = h * a * k) (hH : H ≤ G) :
    ∃ m ≠ 0, ∀ g ∈ G, g ^ m ∈ H := by
  classical
  obtain ⟨X, hX⟩ := hX
  have hc : IsCompact ((⋃ a ∈ X, (a * ·) '' (K : Set Γ)) ∩ G) :=
    (X.isCompact_biUnion fun a _ => Kc.image (by fun_prop)).inter_right Gc
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun y : G => {x | ρ (x * y.1⁻¹) - 1 ∈ F.L k})
    (fun y => (F.L_open k).preimage (f := fun x => ρ (x * y.1⁻¹) - 1) (by fun_prop))
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx.2⟩, by simp [← map_mul]⟩
  have : (H.subgroupOf G).FiniteIndex := by
    refine Subgroup.finiteIndex_of_leftCoset_cover_const (s := s) (g := fun y => y⁻¹)
      (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨h, hh, a, ha, c, hc, e⟩ := hX _ (inv_mem x.2)
    have m : a * c ∈ G := by
      have := mul_mem (inv_mem (hH hh)) (inv_mem x.2)
      rwa [e, mul_assoc, inv_mul_cancel_left] at this
    obtain ⟨y, hy, b⟩ := Set.mem_iUnion₂.1 (hs ⟨Set.mem_iUnion₂.2 ⟨a, ha, c, hc, rfl⟩, m⟩)
    refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
    rw [mem_leftCoset_iff, inv_inv]
    have := inv_mem (mul_mem hh (hk _ (mul_mem m (inv_mem y.2)) b))
    rw [← mul_assoc, ← mul_assoc, ← e] at this
    simpa [Subgroup.mem_subgroupOf] using this
  refine ⟨(H.subgroupOf G).index.factorial, Nat.factorial_ne_zero _, fun g hg => ?_⟩
  exact Subgroup.mem_subgroupOf.1 (Subgroup.pow_mem_of_index_ne_zero_of_dvd this.1 ⟨g, hg⟩
    fun m a b => Nat.dvd_factorial a b)
end Fil

section mat
open Matrix
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] {ι : Type}
  [Fintype ι] [DecidableEq ι] {t : ℕ → k} {z : ℕ → Matrix ι ι k} {X : Matrix ι ι k}
theorem tr_lim (ht : Tendsto t atTop (𝓝 0)) (t0 : ∀ j, t j ≠ 0) (hz : Tendsto z atTop (𝓝 X))
    (h : ∀ j, (1 + t j • z j).det = 1) : X.trace = 0 := by
  let r : C(k × Matrix ι ι k, k) := ⟨Prod.fst, continuous_fst⟩
  let M : Matrix ι ι C(k × Matrix ι ι k, k) := fun a b => ⟨fun p => p.2 a b, by fun_prop⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, (1 + r • M).det = 1 + M.trace * r + Q * r ^ 2 := ⟨_, det_one_add_smul r M⟩
  have e : ∀ j, (z j).trace + Q (t j, z j) * t j = 0 := fun j => by
    let ev : C(k × Matrix ι ι k, k) →+* k := (Pi.evalRingHom _ (t j, z j)).comp ContinuousMap.coeFnRingHom
    have := congrArg ev hQ
    rw [RingHom.map_det, show ev.mapMatrix (1 + r • M) = 1 + t j • z j by
      rw [map_add, map_one]; rfl, h, map_add, map_add, map_one, map_mul, map_mul, map_pow,
      show ev M.trace = (z j).trace by simp only [trace, map_sum]; rfl] at this
    change 1 = 1 + _ * t j + Q (t j, z j) * t j ^ 2 at this
    exact mul_right_cancel₀ (t0 j) (by linear_combination -this)
  have l : Tendsto (fun j => (z j).trace + Q (t j, z j) * t j) atTop (𝓝 (X.trace + Q (0, X) * 0)) :=
    ((continuous_id.matrix_trace.tendsto X).comp hz).add
      (((Q.continuous.tendsto _).comp (ht.prodMk_nhds hz)).mul ht)
  simp only [e] at l
  simpa using (tendsto_nhds_unique tendsto_const_nhds l).symm

theorem skew_lim [StarRing k] [ContinuousStar k] (ht : Tendsto t atTop (𝓝 0)) (t0 : ∀ j, t j ≠ 0)
    (ts : ∀ j, star (t j) = t j) (hz : Tendsto z atTop (𝓝 X))
    (h : ∀ j, (1 + t j • z j)ᴴ * (1 + t j • z j) = 1) : Xᴴ = -X := by
  have e : ∀ j, (z j)ᴴ + z j + t j • ((z j)ᴴ * z j) = 0 := fun j => by
    have := h j
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, ts, add_mul, mul_add, one_mul,
      mul_one, smul_mul_assoc, mul_smul_comm] at this
    refine smul_right_injective _ (t0 j) ?_
    simp only [smul_add, smul_zero] at this ⊢
    linear_combination (norm := abel) this
  have hz' := (continuous_id.matrix_conjTranspose.tendsto X).comp hz
  have l := (hz'.add hz).add (ht.smul (hz'.mul hz))
  simp only [Function.comp, id, e] at l
  simpa [add_eq_zero_iff_eq_neg] using (tendsto_nhds_unique tendsto_const_nhds l).symm
end mat
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open Filter Topology Matrix

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {I : Type} [Fintype I] [DecidableEq I] {k : I → Type} [∀ i, Field (k i)] [∀ i, CharZero (k i)]
  [∀ i, TopologicalSpace (k i)] [∀ i, IsTopologicalRing (k i)] [∀ i, T2Space (k i)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

def mkFil (O : ∀ i, Subring (k i)) (ho : ∀ i, IsOpen (O i : Set (k i))) (hc : ∀ i, IsCompact (O i : Set (k i)))
    (m : ℕ) (m0 : m ≠ 0) (sm : ∀ i, Tendsto (fun j : ℕ => (m : k i) ^ j) atTop (𝓝 0)) :
    Fil (∀ i, Matrix ι ι (k i)) where
  Λ := { carrier := {x | ∀ i a b, x i a b ∈ O i}
         mul_mem' := fun {x y} hx hy i a b => sum_mem fun c _ => mul_mem (hx i a c) (hy i c b)
         one_mem' := fun i a b => by
           rw [Pi.one_apply, one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
         add_mem' := fun {x y} hx hy i a b => add_mem (hx i a b) (hy i a b)
         zero_mem' := fun i a b => zero_mem _
         neg_mem' := fun {x} hx i a b => neg_mem (hx i a b) }
  m := m
  m0 := m0
  opn := by
    change IsOpen {x : ∀ i, Matrix ι ι (k i) | ∀ i a b, x i a b ∈ O i}
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      (ho i).preimage (f := fun x : ∀ i, Matrix ι ι (k i) => x i a b) (by fun_prop)
  cpt := by
    have : IsCompact (X := ∀ i, Matrix ι ι (k i)) _ :=
      isCompact_univ_pi fun i => isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => hc i
    refine (congrArg IsCompact (Set.ext fun x => ?_)).mp this
    exact ⟨fun h i a b => h i trivial a trivial b trivial, fun h i _ a _ b _ => h i a b⟩
  sm := tendsto_pi_nhds.2 fun i => by
    have := (sm i).smul_const (1 : Matrix ι ι (k i))
    simp only [zero_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nsmul_one] at this
    simpa using this

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem platonov (O : ∀ i, Subring (k i)) (ho : ∀ i, IsOpen (O i : Set (k i)))
    (hc : ∀ i, IsCompact (O i : Set (k i))) (m : ℕ) (m0 : m ≠ 0)
    (sm : ∀ i, Tendsto (fun j : ℕ => (m : k i) ^ j) atTop (𝓝 0))
    (ρ : Γ →* ∀ i, Matrix ι ι (k i)) (hρ : Continuous ρ) (G H K Δ : Subgroup Γ) (hH : H ≤ G)
    (Gc : IsClosed (G : Set Γ)) (Hc : IsClosed (H : Set Γ)) (Kc : IsCompact (K : Set Γ))
    (hK : ∀ g ∈ G, g ∈ K ↔ ∀ i a b, ρ g i a b ∈ O i) (inj : ∀ g ∈ G, ρ g = 1 → g = 1)
    (L 𝔤 : ∀ i, Set (Matrix ι ι (k i))) (good : ∀ i, Good (L i) (𝔤 i))
    (memL : ∀ g i, ρ g i ∈ L i) (hdet : ∀ g ∈ G, ∀ i, (ρ g i).det = 1)
    (lift : ∀ i, ∀ x ∈ L i, IsUnit x → ∃ g ∈ closure (Δ : Set Γ), ρ g = Pi.mulSingle i x ∧
      (x.det = 1 → g ∈ G))
    (lie : ∀ i (t : ℕ → ℕ) (z : ℕ → Matrix ι ι (k i)) X, Tendsto (fun j => (t j : k i)) atTop (𝓝 0) →
      (∀ j, (t j : k i) ≠ 0) → Tendsto z atTop (𝓝 X) → (∀ j, 1 + (t j : k i) • z j ∈ L i) →
      (∀ j, (1 + (t j : k i) • z j).det = 1) → X ∈ 𝔤 i)
    (hΔ : ∀ δ ∈ Δ, ∃ N : ℕ, 0 < N ∧ ∀ h ∈ H, δ * h ^ N * δ⁻¹ ∈ H)
    {D : I → Type} [∀ i, Group (D i)] (f : ∀ i, Γ →* D i) (hf : ∀ i g, ρ g i = 1 → f i g = 1)
    (inf : ∀ i, (f i '' {h | h ∈ H ∧ h ∈ K}).Infinite)
    (hX : ∃ X : Finset Γ, ∀ x ∈ G, ∃ h ∈ H, ∃ a ∈ X, ∃ k ∈ K, x = h * a * k) : G ≤ H := by
  obtain ⟨F, rfl, hK'⟩ : ∃ F : Fil (∀ i, Matrix ι ι (k i)), F.m = m ∧ ∀ g ∈ G, g ∈ K ↔ ρ g ∈ F.Λ :=
    ⟨mkFil O ho hc m m0 sm, rfl, hK⟩
  have wk : ∀ {G' : Subgroup Γ}, G' ≤ G → ∀ X, Fil.IsSequentialTangent (F := F) (ρ := ρ) G' X → ∀ i, X i ∈ 𝔤 i := by
    rintro G' hG X ⟨j, z, h1, h2, h3⟩ i
    choose g hg e using h3
    have e' : ∀ l, 1 + ((F.m ^ j l : ℕ) : k i) • z l i = ρ (g l) i := fun l => by
      rw [e, F.q_nsmul, Nat.cast_smul_eq_nsmul]; rfl
    exact lie i (fun l => F.m ^ j l) (fun l => z l i) _ (by simpa [Function.comp_def] using (sm i).comp h2)
      (fun l => by simp [m0]) (tendsto_pi_nhds.1 h1 i) (fun l => e' l ▸ memL _ _)
      fun l => e' l ▸ hdet _ (hG (hg l)) _
  have inv : ∀ {g i a a'}, ρ g = Pi.mulSingle i a → a * a' = 1 → ρ g⁻¹ = Pi.mulSingle i a' :=
    fun {g i a a'} h e => by
      have : ρ g * Pi.mulSingle i a' = 1 := by rw [h, ← Pi.mulSingle_mul, e, Pi.mulSingle_one]
      rw [← mul_one (ρ g⁻¹), ← this, ← mul_assoc, ← map_mul]; simp
  obtain ⟨T, hT⟩ : ∃ T : AddSubgroup (∀ i, Matrix ι ι (k i)), ∀ x, x ∈ T ↔ x ∈ F.Tan ρ H :=
    ⟨{ F.Tan ρ H with neg_mem' := Fil.Tan_neg }, fun _ => Iff.rfl⟩
  have ad : ∀ i, ∀ a ∈ L i, ∀ a', a * a' = 1 → ∀ X ∈ T, Pi.mulSingle i a * X * Pi.mulSingle i a' ∈ T :=
    fun i a ha a' e X hX => by
      obtain ⟨g, hg, e', -⟩ := lift i a ha (IsUnit.of_mul_eq_one _ e)
      rw [← inv e' e, ← e']
      exact (hT _).2 (Fil.ad_of hρ hΔ hg ((hT _).1 hX))
  have full : ∀ i, ∀ x ∈ 𝔤 i, Pi.single i x ∈ T := fun i => by
    obtain ⟨h, hh, h2, h1⟩ := Fil.near_of hH hK' (f i) (inf i)
    obtain ⟨u, hu, hY⟩ := Fil.Tan_ne hh h2
    refine (good i).irr (T.comap (AddMonoidHom.single (fun i => Matrix ι ι (k i)) i))
      (fun x hx => (hT _).2 (Fil.Tan_div two_ne_zero ((hT _).1 (by rwa [AddSubgroup.mem_comap, map_nsmul] at hx)))) (fun a ha a' e y hy => ?_)
      _ (wk hH _ (Fil.isSequentialTangent_of_mem_tangent hY) i) (fun e => h1 (hf i h ?_)) fun a ha a' e => ?_
    · have := ad i a ha a' e _ hy
      rw [AddSubgroup.mem_comap]
      convert this using 1
      funext j
      by_cases n : j = i
      · subst n; simp
      · simp [n]
    · have := F.kill (z := Pi.single i 1 * (ρ h - 1)) hu (by
        rw [mul_assoc]
        funext j
        by_cases n : j = i
        · subst n; rw [Pi.mul_apply, e]; simp
        · simp [n])
      simpa [sub_eq_zero] using congrFun this i
    · have := sub_mem (ad i a ha a' e _ ((hT _).2 hY)) ((hT _).2 hY)
      rw [AddSubgroup.mem_comap]
      convert this using 1
      funext j
      by_cases n : j = i
      · subst n; simp
      · simp [n]
  obtain ⟨r, hr⟩ := Fil.open_of (F := F) (ρ := ρ) hH
    (fun g hg h => (hK' _ (inv_mem hg)).1 (inv_mem ((hK' g hg).2 h)))
    (Fil.cl_of hρ hH Hc Kc hK' inj) fun X hX => by
      rw [← Finset.univ_sum_single X, ← hT]
      exact sum_mem fun i _ => full i _ (wk le_rfl X hX i)
  obtain ⟨N, N0, hN⟩ := Fil.fin_of hρ Gc Kc hr hX hH
  have loc : ∀ i, ∀ x ∈ L i, x.det = 1 → ∃ h ∈ H, ρ h = Pi.mulSingle i x := fun i =>
    (good i).gen (fun x => ∃ h ∈ H, ρ h = Pi.mulSingle i x) N N0
      (fun a b ⟨g, hg, e⟩ ⟨h, hh, e'⟩ => ⟨g * h, mul_mem hg hh, by rw [map_mul, e, e', Pi.mulSingle_mul]⟩)
      (fun a b e ⟨g, hg, e'⟩ => ⟨g⁻¹, inv_mem hg, inv e' e⟩) fun x hx hd => by
        obtain ⟨g, -, e, hg⟩ := lift i x hx ((isUnit_iff_isUnit_det x).2 (hd ▸ isUnit_one))
        exact ⟨g ^ N, hN g (hg hd), by rw [map_pow, e, Pi.mulSingle_pow]⟩
  have key : ∀ s : Finset I, ∀ g ∈ G, (∀ i ∉ s, ρ g i = 1) → g ∈ H := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun g hg h => inj g hg (funext fun i => h i (by simp)) ▸ one_mem _
    | insert i s _ ih =>
      intro g hg h
      obtain ⟨a, ha, e⟩ := loc i _ (memL g⁻¹ i) (hdet _ (inv_mem hg) i)
      refine (H.mul_mem_cancel_right ha).1 (ih _ (mul_mem hg (hH ha)) fun j hj => ?_)
      rw [map_mul, e, Pi.mul_apply]
      by_cases n : j = i
      · subst n; rw [Pi.mulSingle_eq_same, ← Pi.mul_apply, ← map_mul]; simp
      · simp [n, h j (by simp [n, hj])]
  exact fun g hg => key Finset.univ g hg (by simp)
end DefiniteUnitaryGroup.UnitaryClosureOpenness
end
section

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero Filter Topology

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup.UnitaryClosureOpenness
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

theorem cz (w : Pl E) : CharZero (Ew E w) := (RingHom.charZero_iff (algebraMap E _).injective).1 inferInstance

theorem eps {w : Pl E} (hw : conjPlace E w = w) (hu : IsUnramifiedOverRat w) :
    (∃ ε : Ew E w, cw C hw ε * ε = -1) ∧ ∃ δ : Ew E w, δ ≠ 0 ∧ cw C hw δ = -δ := by
  let _ := placeCompletionStarRing C hw
  obtain ⟨p, -, hp⟩ := hu
  rw [← v_alg, map_natCast] at hp
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hps : star (p : Ew E w) = p := star_natCast p
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨a, ha, ha'⟩ := exists_moved C hw
  obtain ⟨b, hb, hb'⟩ := res_ne hv hps hp hf ha ha'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  exact ⟨hN (-1) (by simp) (by simp), star b - b, by rintro h; simp [h] at hb',
    show star (star b - b) = _ by simp⟩

variable (Z : Setup n B C S)
theorem loc_data (ho : Odd n) (h3 : 3 ≤ n) {w : Pl E} (hS : w ∉ S) :
    ∃ (ψ : Spl B n w) (L g : Set (Matrix (Fin n) (Fin n) (Ew E w))), (Z.F.O w : Set (LocalAlgebraAt B w)) = ordOf B ψ ∧
      Good L g ∧ (∀ x, (splitPlaceProjection C ψ x).val ∈ L) ∧ (∀ x ∈ L, IsUnit x → ∃ a ∈ LocalUnitarySubgroup₂ B C w, (splitPlaceProjection C ψ a).val = x) ∧
      ∀ (t : ℕ → ℕ) (z : ℕ → Matrix (Fin n) (Fin n) (Ew E w)) X,
        Tendsto (fun j => (t j : Ew E w)) atTop (𝓝 0) → (∀ j, (t j : Ew E w) ≠ 0) → Tendsto z atTop (𝓝 X) →
        (∀ j, 1 + (t j : Ew E w) • z j ∈ L) → (∀ j, (1 + (t j : Ew E w) • z j).det = 1) → X ∈ g := by
  have := cz w
  by_cases hw : conjPlace E w = w
  · obtain ⟨ψ, h1, h2⟩ := (loc_main C hw ho (Z.unr w hw)).2.1 (Z.F.ψ w hS) fun x hx => by
      rw [← Z.F.O_spl] at hx ⊢
      have := Z.F.stab w (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra])
      rw [hw] at this
      simpa [pr_dagger_eq_localDagger C hw] using this
    obtain ⟨⟨ε, hε⟩, δ, δ0, hδ⟩ := eps (C := C) hw (Z.unr w hw)
    let _ := placeCompletionStarRing C hw
    have : ContinuousStar (Ew E w) := ⟨continuous_localConj C hw⟩
    have h1' : ∀ x, ψ (localDagger C hw x) = (ψ x)ᴴ := h1
    refine ⟨ψ, _, _, by rw [h2, Z.F.O_spl w hS], good_U hε δ0 hδ (by simpa using ho) (by simpa using h3),
      fun x => ?_, fun x hx _ => ?_, fun t z X a b c d e =>
        ⟨tr_lim a b c e, skew_lim a b (fun j => star_natCast _) c d⟩⟩
    · change (ψ (pr B w x.1.1))ᴴ * ψ (pr B w x.1.1) = 1
      rw [← h1', ← map_mul, (G_loc C hw x).1, map_one]
    · obtain ⟨g, hg, e⟩ := exists_localUnitarySubgroup_component_eq C hw (ψ.symm x) (ψ.injective (by simpa [h1'] using hx))
        (ψ.injective (by simpa [h1'] using mul_eq_one_comm.1 hx))
      exact ⟨g, hg, show ψ (pr B w g.1.1) = x by rw [e]; simp⟩
  · refine ⟨Z.F.ψ w hS, _, _, Z.F.O_spl w hS, good_GL (by simpa using h3), fun _ => trivial, ?_,
      fun t z X a b c _ e => tr_lim a b c e⟩
    rintro _ - ⟨x, rfl⟩
    obtain ⟨a, ha, e⟩ := exists_mem_Gv_iw_eq Z.H hw (Z.F.ψ w hS) x
    exact ⟨a, ha, by rw [e]⟩

theorem unitaryComponent_conjPlace_eq_one {w : Pl E} {g : FiniteAdelicUnitaryGroup₄ B C} (h : prG C w g = 1) : prG C (conjPlace E w) g = 1 := by
  have := (G_loc C rfl g (w := w)).1
  rw [← coe_unitaryComponent, h, Units.val_one, localDagger_one, one_mul] at this
  exact Units.ext this

theorem splitMatrixComponent_eq_one_iff {w : Pl E} {ψ : Spl B n w} {g : FiniteAdelicUnitaryGroup₄ B C} : (splitPlaceProjection C ψ g).val = 1 ↔ prG C w g = 1 :=
  ⟨fun h => Units.ext (ψ.injective (h.trans (map_one ψ).symm)), fun h => by simp [splitPlaceProjection, h]⟩

theorem reducedNorm_eq_one_of_localUnitary {w : Pl E} {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) (h : (Z.Nrd g : Ad E) w = 1) : Z.Nrd g = 1 := by
  refine Units.ext (FiniteAdeleRing.ext _ fun u => ?_)
  change (Z.Nrd g : Ad E) u = 1
  by_cases a : u = w
  · exact a ▸ h
  by_cases b : u = conjPlace E w
  · subst b
    have := congrArg (fun z : (Ad E)ˣ => z.val (conjPlace E w)) (mem_U1.1 (Z.Nrd_mem g))
    change (Z.Nrd g : Ad E) _ * C.c (Z.Nrd g : Ad E) _ = 1 at this
    rwa [c_apply C rfl, h, map_one, mul_one] at this
  · rw [Z.Nrd_at, mem_Gv'.1 hg u a b]; exact Z.N.one _

theorem G_closed (T : Set (Pl E)) : IsClosed (Z.G1 T : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine IsClosed.inter (s₁ := (TrivialComponentsSubgroup B C Tᶜ : Set (FiniteAdelicUnitaryGroup₄ B C))) ?_ ?_
  · simp only [TrivialComponentsSubgroup, Subgroup.coe_iInf]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => Z.H.closed_ker u
  · convert isClosed_eq ((Z.N.cont (Ad E)).comp (emb_G (B := B) C).continuous) (continuous_const (y := 1))
      using 1
    ext g; exact Units.ext_iff

theorem inv_int {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] (O : Subring k) {x y : Matrix ι ι k}
    (h : ∀ a b, x a b ∈ O) (hd : x.det = 1) (e : y * x = 1) (a b) : y a b ∈ O := by
  have : y = x.adjugate := by rw [← mul_one y, ← one_smul k (1 : Matrix ι ι k), ← hd, ← mul_adjugate,
    ← mul_assoc, e, one_mul]
  rw [this, adjugate_apply, det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, h _ _]

theorem half (T : Finset (Pl E)) (hT : ∀ w ∈ T, conjPlace E w ∈ T) : ∃ T' ⊆ T,
    (∀ w ∈ T, w ∈ T' ∨ conjPlace E w ∈ T') ∧ ∀ w ∈ T', conjPlace E w ∈ T' → conjPlace E w = w := by
  classical
  let _ : LinearOrder (Pl E) := linearOrderOfSTO WellOrderingRel
  refine ⟨T.filter fun w => w ≤ conjPlace E w, Finset.filter_subset _ _, fun w hw => ?_, fun w a b => ?_⟩
  · simpa [hw, hT w hw, cPl_cPl] using le_total w (conjPlace E w)
  · exact le_antisymm (by simpa [cPl_cPl] using (Finset.mem_filter.1 b).2) (Finset.mem_filter.1 a).2

theorem ex_m (T : Finset (Pl E)) : ∃ m : ℕ, m ≠ 0 ∧
    ∀ w ∈ T, Tendsto (fun j : ℕ => (m : Ew E w) ^ j) atTop (𝓝 0) := by
  refine ⟨∏ w ∈ T, Ideal.absNorm w.asIdeal, Finset.prod_ne_zero_iff.2 fun w _ =>
    Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot, fun w hw => tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun w : Pl E => Ideal.absNorm w.asIdeal) hw
  rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap E _), v_alg,
    ← map_natCast (algebraMap (𝓞 E) E), HeightOneSpectrum.valuation_lt_one_iff_mem, hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

theorem openAt (ho : Odd n) (h3 : 3 ≤ n) : OpenAt Z := by
  classical
  intro T H Δ hT hH Hc hcl hΔ inf hX
  obtain ⟨T', sub, cov, dis⟩ := half T fun w hw => (hT w hw).2
  obtain ⟨m, m0, sm⟩ := ex_m T'
  choose ψ L 𝔤 hO good memL lift lie using fun w : T' => loc_data Z ho h3 (hT w (sub w.2)).1
  have := Z.H.top
  have := fun w : T' => cz w.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : FiniteAdelicUnitaryGroup₄ B C →* ∀ w : T', Matrix (Fin n) (Fin n) (Ew E w.1),
      ∀ g w, ρ g w = (splitPlaceProjection C (ψ w) g).val :=
    ⟨MonoidHom.pi fun w => (Units.coeHom _).comp (splitPlaceProjection C (ψ w)), fun _ _ => rfl⟩
  have hdet : ∀ g ∈ Z.G1 T, ∀ w, (ρ g w).det = 1 := fun g hg w => by
    rw [hρ, ← Z.reducedNorm_apply_eq_det_splitMatrixComponent, show Z.Nrd g = 1 from hg.2]; rfl
  have hO' : ∀ g (w : T'), (prG C w.1 g : LocalAlgebraAt B w.1) ∈ Z.F.O w ↔
      ∀ a b, ρ g w a b ∈ Valued.integer (Ew E w.1) := fun g w => by
    rw [hρ, ← SetLike.mem_coe, hO]; rfl
  refine platonov (fun w : T' => Valued.integer (Ew E w.1)) (fun w => int_open w.1) (fun w => int_cpt w.1)
    m m0 (fun w => sm w w.2) ρ (continuous_pi fun w => ?_) (Z.G1 T) H Z.F.K Δ hH (G_closed Z _) Hc
    Z.H.K_cpt (fun g hg => ⟨fun h w => (hO' g w).1 ((Z.H.mem_K g).1 h w), fun h => (Z.H.mem_K g).2 fun u => ?_⟩)
    (fun g hg h => Z.H.ext_unitaryComponent fun u => ?_) L 𝔤 good (fun g w => hρ g w ▸ memL w g) hdet (fun w x hx hu => ?_)
    lie hΔ (D := fun w => (LocalAlgebraAt B w.1)ˣ) (fun w => prG C w.1) (fun w g h => splitMatrixComponent_eq_one_iff.1 (hρ g w ▸ h))
    (fun w => inf w (sub w.2)) hX
  · simp only [hρ]
    exact Units.continuous_val.comp (Z.H.continuous_splitMatrixComponent _)
  · by_cases a : u ∈ T
    swap
    · rw [mem_trivialComponentsSubgroup_iff.1 hg.1 u a]; exact one_mem _
    rcases cov u a with b | b
    · exact (hO' g ⟨u, b⟩).2 (h _)
    · have := Z.F.stab (conjPlace E u) (g⁻¹).1.1 ((hO' g⁻¹ ⟨_, b⟩).2 (inv_int _ (h ⟨_, b⟩) (hdet g hg _)
        (by rw [← Pi.mul_apply, ← map_mul]; simp)))
      rw [dagger_eq_inv_of_unitary, inv_inv, cPl_cPl] at this
      exact this
  · rw [map_one]
    have h' : ∀ w : T', prG C w.1 g = 1 := fun w => splitMatrixComponent_eq_one_iff.1 (hρ g w ▸ congrFun h w)
    by_cases a : u ∈ T
    swap
    · exact mem_trivialComponentsSubgroup_iff.1 hg.1 u a
    rcases cov u a with b | b
    · exact h' ⟨u, b⟩
    · exact cPl_cPl u ▸ unitaryComponent_conjPlace_eq_one (h' ⟨_, b⟩)
  · obtain ⟨a, ha, e⟩ := lift w x hx hu
    have hA : a ∈ TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ := mem_trivialComponentsSubgroup_iff.2 fun u hu => mem_Gv'.1 ha u
      (fun e => hu (e ▸ sub w.2)) fun e => hu (e ▸ (hT _ (sub w.2)).2)
    refine ⟨a, hcl hA, funext fun u => ?_, fun hd => ⟨hA, reducedNorm_eq_one_of_localUnitary Z ha (by rw [Z.reducedNorm_apply_eq_det_splitMatrixComponent (ψ w), e, hd])⟩⟩
    by_cases c : u = w
    · subst c; rw [hρ, e, Pi.mulSingle_eq_same]
    · rw [hρ, Pi.mulSingle_eq_of_ne c]
      exact splitMatrixComponent_eq_one_iff.2 (mem_Gv'.1 ha u (fun e => c (Subtype.ext e)) fun e =>
        c (Subtype.ext (e.trans (dis w w.2 (e ▸ u.2)))))
end DefiniteUnitaryGroup.UnitaryClosureOpenness

theorem DefiniteUnitaryGroup.tOpen : DefiniteUnitaryGroup.OpenSubgroupProperties := fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z hn h2 =>
  DefiniteUnitaryGroup.UnitaryClosureOpenness.openAt Z (hn.odd_of_ne_two h2) (by have := hn.two_le; omega)
end
