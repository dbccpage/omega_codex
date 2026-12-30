import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
open ArtinAllFields.EF ArtinSoluble ArtinSoluble.L
open Polynomial (X monic_X_pow_sub degree_X mem_roots IsRoot card_roots' natDegree_sub_eq_left_of_natDegree_lt)
namespace ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic
variable {p : ℕ} [Fact p.Prime]

abbrev A (p : ℕ) [Fact p.Prime] : Type := PadicAlgCl p

theorem norm_gal (g : PadicHodge.Γ p) (x : A p) : ‖g x‖ = ‖x‖ := ComplementsTheory.InducedEmbeddings.B.norm_gal g x

theorem norm_add_le_max_cyclotomic (x y : A p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := PadicAlgCl.isNonarchimedean p x y

theorem norm_add_lt_one_of_lt_one₄ {x y : A p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 := (norm_add_le_max_cyclotomic x y).trans_lt (max_lt hx hy)

theorem norm_sub_lt_one_of_norm_lt_one₂ {x y : A p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x - y‖ < 1 := by
  rw [sub_eq_add_neg]; exact norm_add_lt_one_of_lt_one₄ hx (by rwa [norm_neg])

theorem smul {x y : A p} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx

def O1 (p : ℕ) [Fact p.Prime] : Subring (A p) where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by simp
  zero_mem' := by simp
  mul_mem' {x y} hx hy := by
    show ‖x * y‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  add_mem' {x y} hx hy := (norm_add_le_max_cyclotomic x y).trans (max_le hx hy)
  neg_mem' {x} hx := by show ‖-x‖ ≤ 1; rwa [norm_neg]

theorem int_le (n : ℤ) : ‖(n : A p)‖ ≤ 1 := intCast_mem (O1 p) n

theorem int_norm (n : ℤ) : ‖(n : A p)‖ = ‖(n : ℤ_[p])‖ := by
  rw [← PadicHodge.norm_algebraMap_padicInt₆ (n : ℤ_[p]), map_intCast]

theorem int_lt {n : ℤ} : ‖(n : A p)‖ < 1 ↔ (p : ℤ) ∣ n := by
  rw [int_norm]; exact PadicInt.norm_int_lt_one_iff_dvd n

theorem p_lt : ‖((p : A p))‖ < 1 := by
  have h := (int_lt (p := p) (n := (p : ℤ))).2 dvd_rfl
  simpa using h

theorem pow_sub_le (n : ℕ) {u v : A p} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : ‖u - v‖ < 1) : ‖u ^ n - v ^ n‖ < 1 := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (⟨u, hu⟩ : O1 p) ⟨v, hv⟩ n
  have e := congrArg (fun t : O1 p => (t : A p)) hc
  simp at e
  rw [e]; exact smul h c.2

theorem add_pow_p {x y : A p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(x + y) ^ p - x ^ p - y ^ p‖ < 1 := by
  obtain ⟨t, ht⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (⟨x, hx⟩ : O1 p) ⟨y, hy⟩
  have e := congrArg (fun t : O1 p => (t : A p)) ht
  simp at e
  have hm : ‖x * y * (t : A p)‖ ≤ 1 := (O1 p).mul_mem ((O1 p).mul_mem hx hy) t.2
  have e' : (x + y) ^ p - x ^ p - y ^ p = (p : A p) * (x * y * (t : A p)) := by rw [e]; ring
  rw [e']; exact smul p_lt hm

def Tm (x : A p) : Prop := x ^ p ^ 2 = x

theorem two_le : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem Tm.le {x : A p} (h : Tm x) : ‖x‖ ≤ 1 := by
  by_contra hc
  have h1 : 1 < ‖x‖ := not_le.1 hc
  have h2 : ‖x‖ ^ p ^ 2 = ‖x‖ := by rw [← norm_pow, h]
  have h4 := pow_lt_pow_right₀ h1 (show 1 < p ^ 2 from Nat.one_lt_pow (by norm_num) (two_le (p := p)))
  simp [h2] at h4

theorem Tm.eq {x y : A p} (hx : Tm x) (hy : Tm y) (h : ‖x - y‖ < 1) : x = y := by
  by_contra hne
  have hd : ‖x - y‖ ≠ 0 := by simpa [sub_eq_zero] using hne
  have e1 : ‖(x ^ p) ^ p - (y ^ p) ^ p‖ = ‖x - y‖ := by
    rw [← pow_mul, ← pow_mul, ← sq, hx, hy]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (⟨x, hx.le⟩ : O1 p) ⟨y, hy.le⟩ p
  have key : ∀ u v : A p, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ < 1 → ‖u ^ p - v ^ p‖ ≤ ‖u - v‖ ∧
      (u ≠ v → ‖u ^ p - v ^ p‖ < ‖u - v‖) := by
    intro u v hu hv huv
    set d := u - v
    obtain ⟨t, ht⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (⟨v, hv⟩ : O1 p) ⟨d, huv.le⟩
    have e := congrArg (fun t : O1 p => (t : A p)) ht
    simp at e
    have hu' : v + d = u := by ring
    rw [hu'] at e
    have e' : u ^ p - v ^ p = d * (d ^ (p - 1) + (p : A p) * (v * (t : A p))) := by
      rw [e, mul_add, ← pow_succ', Nat.sub_add_cancel (le_trans one_le_two two_le)]; ring
    have hs : ‖d ^ (p - 1) + (p : A p) * (v * (t : A p))‖ < 1 := by
      refine norm_add_lt_one_of_lt_one₄ ?_ (smul p_lt ((O1 p).mul_mem hv t.2))
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) huv (by have := two_le (p := p); omega)
    constructor
    · rw [e', norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hs.le
    · intro hne'
      rw [e', norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 (sub_ne_zero.2 hne')) hs
  have a1 := key x y hx.le hy.le h
  have a2 := key (x ^ p) (y ^ p) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx.le)
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy.le) (a1.1.trans_lt h)
  have := (a2.1.trans_lt (a1.2 hne))
  rw [e1] at this
  exact lt_irrefl _ this

variable (C : Const p)

abbrev rt : A p := C.B.j C.B.root

theorem sqrtNegD_mul_self : rt C * rt C = -(C.B.d₀ : A p) := by
  rw [← map_mul, ← sq, C.B.root_sq]; simp

theorem norm_sqrtNegD_le_one : ‖rt C‖ ≤ 1 := by
  have h : ‖rt C * rt C‖ ≤ 1 := by rw [sqrtNegD_mul_self]; simpa using int_le (p := p) (-(C.B.d₀ : ℤ))
  rw [norm_mul] at h
  nlinarith [norm_nonneg (rt C)]

theorem p_ne_two (C : Const p) : p ≠ 2 := by have := C.B.seven_le; omega

theorem d_ne : ((-(C.B.d₀ : ℤ) : ℤ) : ZMod p) ≠ 0 := by
  intro h
  apply C.B.inert
  simp at h
  simp [h]

theorem norm_sqrtNegD_pow_add_lt_one : ‖rt C ^ p + rt C‖ < 1 := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (p_ne_two C)
  have e : rt C ^ p + rt C = rt C * ((((-(C.B.d₀ : ℤ)) ^ m + 1 : ℤ)) : A p) := by
    rw [show rt C ^ p = rt C ^ (2 * m + 1) from congrArg (fun k => rt C ^ k) hm, pow_succ', pow_mul, sq, sqrtNegD_mul_self]; push_cast; ring
  rw [e, mul_comm]
  refine smul ?_ (norm_sqrtNegD_le_one C)
  rw [int_lt, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hh := ZMod.pow_div_two_eq_neg_one_or_one p (d_ne C)
  have hp2 : p / 2 = m := by omega
  rcases hh with h | h
  · exact absurd ((ZMod.euler_criterion p (d_ne C)).2 h) (by simpa using C.B.inert)
  · rw [hp2] at h
    push_cast at h ⊢
    rw [h]; ring

theorem fermat (a : ℤ) : ‖(a : A p) ^ p - (a : A p)‖ < 1 := by
  have : (p : ℤ) ∣ a ^ p - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card]; ring
  simpa using (int_lt (p := p)).2 this

def quadraticElement (a b : ℤ) : A p := (a : A p) + (b : A p) * rt C

theorem norm_quadraticInteger_le_one (a b : ℤ) : ‖quadraticElement C a b‖ ≤ 1 := (O1 p).add_mem (int_le a) ((O1 p).mul_mem (int_le b) (norm_sqrtNegD_le_one C))

theorem norm_quadraticInteger_pow_sub_conj_lt_one (a b : ℤ) : ‖quadraticElement C a b ^ p - quadraticElement C a (-b)‖ < 1 := by
  have hb : ‖(b : A p) * rt C‖ ≤ 1 := (O1 p).mul_mem (int_le b) (norm_sqrtNegD_le_one C)
  have hr : ‖rt C ^ p‖ ≤ 1 := (O1 p).pow_mem (norm_sqrtNegD_le_one C) p
  have e : quadraticElement C a b ^ p - quadraticElement C a (-b) = (((a : A p) + (b : A p) * rt C) ^ p - (a : A p) ^ p - ((b : A p) * rt C) ^ p) +
      ((((a : A p) ^ p - a) + ((b : A p) ^ p - b) * rt C ^ p) + (rt C ^ p + rt C) * b) := by
    simp only [quadraticElement, mul_pow]; push_cast; ring
  rw [e]
  exact norm_add_lt_one_of_lt_one₄ (add_pow_p (int_le a) hb) (norm_add_lt_one_of_lt_one₄ (norm_add_lt_one_of_lt_one₄ (fermat a) (smul (fermat b) hr)) (smul (norm_sqrtNegD_pow_add_lt_one C) (int_le b)))

theorem norm_quadraticInteger_pow_sq_sub_lt_one (a b : ℤ) : ‖quadraticElement C a b ^ p ^ 2 - quadraticElement C a b‖ < 1 := by
  have h1 := pow_sub_le p ((O1 p).pow_mem (norm_quadraticInteger_le_one C a b) p) (norm_quadraticInteger_le_one C a (-b)) (norm_quadraticInteger_pow_sub_conj_lt_one C a b)
  have h2 := norm_quadraticInteger_pow_sub_conj_lt_one C a (-b)
  rw [neg_neg] at h2
  have := norm_add_lt_one_of_lt_one₄ h1 h2
  rw [sq, pow_mul]
  simpa using this

theorem zmod_eq_of_norm_quadraticInteger_sub_lt_one {a b a' b' : ℤ} (h : ‖quadraticElement C a b - quadraticElement C a' b'‖ < 1) : (a : ZMod p) = a' ∧ (b : ZMod p) = b' := by
  have hc : ‖(((a - a') ^ 2 + (C.B.d₀ : ℤ) * (b - b') ^ 2 : ℤ) : A p)‖ < 1 := by
    have e : (((a - a') ^ 2 + (C.B.d₀ : ℤ) * (b - b') ^ 2 : ℤ) : A p) =
        (quadraticElement C a b - quadraticElement C a' b') * quadraticElement C (a - a') (-(b - b')) := by
      simp only [quadraticElement]; push_cast
      linear_combination ((b : A p) - b') * ((b : A p) - b') * sqrtNegD_mul_self C
    rw [e]; exact smul h (norm_quadraticInteger_le_one C _ _)
  rw [int_lt, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  push_cast at hc
  by_cases hb : (b : ZMod p) - b' = 0
  · rw [hb] at hc
    simp at hc
    exact ⟨sub_eq_zero.1 hc, sub_eq_zero.1 hb⟩
  · refine absurd ⟨((a : ZMod p) - a') / ((b : ZMod p) - b'), ?_⟩ C.B.inert
    field_simp
    linear_combination -hc

theorem near (a b : ℤ) : ∃ x : A p, Tm x ∧ ‖quadraticElement C a b - x‖ < 1 := by
  set P : (A p)[X] := X ^ p ^ 2 - X with hP
  have hd : (1 : ℕ) < p ^ 2 := Nat.one_lt_pow (by norm_num) (two_le (p := p))
  have hm : P.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hd)
  by_contra hne
  push Not at hne
  have h1 : (1 : ℝ) ≤ ‖P.eval (quadraticElement C a b)‖ := by
    have e := (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hm (quadraticElement C a b)
    rw [e]
    have hall : ∀ x ∈ P.roots, (1 : ℝ) ≤ ‖quadraticElement C a b - x‖ := fun x hx => by
      refine hne x ?_
      have := (mem_roots hm.ne_zero).1 hx
      simpa [hP, IsRoot, Tm, sub_eq_zero] using this
    revert hall
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      intro hall
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (hall x (Multiset.mem_cons_self _ _))
        (ih fun y hy => hall y (Multiset.mem_cons_of_mem hy))
  have h2 := norm_quadraticInteger_pow_sq_sub_lt_one C a b
  simp [hP] at h1
  linarith

theorem all_near {x : A p} (hx : Tm x) : ∃ a b : ℤ, ‖quadraticElement C a b - x‖ < 1 := by
  classical
  set P : (A p)[X] := X ^ p ^ 2 - X with hP
  have hd : (1 : ℕ) < p ^ 2 := Nat.one_lt_pow (by norm_num) (two_le (p := p))
  have hm : P.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hd)
  have hroot : ∀ y : A p, y ∈ P.roots.toFinset ↔ Tm y := fun y => by
    rw [Multiset.mem_toFinset, mem_roots hm.ne_zero]; simp [hP, IsRoot, Tm, sub_eq_zero]
  choose f hf using fun q : Fin p × Fin p => near C (q.1.val : ℤ) (q.2.val : ℤ)
  have inj : Function.Injective f := by
    intro q q' e
    have h := norm_sub_lt_one_of_norm_lt_one₂ (hf q).2 (hf q').2
    rw [e, sub_sub_sub_cancel_right] at h
    obtain ⟨ha, hb⟩ := zmod_eq_of_norm_quadraticInteger_sub_lt_one C h
    push_cast at ha hb
    rw [ZMod.natCast_eq_natCast_iff'] at ha hb
    rw [Nat.mod_eq_of_lt q.1.isLt, Nat.mod_eq_of_lt q'.1.isLt] at ha
    rw [Nat.mod_eq_of_lt q.2.isLt, Nat.mod_eq_of_lt q'.2.isLt] at hb
    exact Prod.ext (Fin.ext ha) (Fin.ext hb)
  have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hroot _).2 (hf q).1
  have hc : P.roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ inj]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' P).trans ?_)
    have : P.natDegree = p ^ 2 := by
      rw [hP, natDegree_sub_eq_left_of_natDegree_lt (by simpa using hd)]; simp
    simp [this, sq]
  have he := Finset.eq_of_subset_of_card_le hsub hc
  have := (hroot x).2 hx
  rw [← he] at this
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 this
  exact ⟨_, _, (hf q).2⟩

theorem apply_eq_self_of_fixes_sqrtNegD {g : PadicHodge.Γ p} (hg : g (rt C) = rt C) {x : A p} (hx : Tm x) : g x = x := by
  obtain ⟨a, b, h⟩ := all_near C hx
  have hgx : Tm (g x) := by show g x ^ p ^ 2 = g x; rw [← map_pow, hx]
  have hgz : g (quadraticElement C a b) = quadraticElement C a b := by simp [quadraticElement, hg]
  refine hgx.eq hx ?_
  have h2 : ‖quadraticElement C a b - g x‖ < 1 := by rw [← hgz, ← map_sub, norm_gal]; exact h
  have := norm_sub_lt_one_of_norm_lt_one₂ h h2
  rwa [sub_sub_sub_cancel_left] at this

theorem mem_fixingSubgroup_quadraticField_iff_fixes_sqrtNegD {g : PadicHodge.Γ p} : g ∈ (ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C).fixingSubgroup ↔ g (rt C) = rt C := by
  constructor
  · intro h
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (IntermediateField.mem_adjoin_simple_self _ _)
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hle : ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro y rfl ⟨s, hs⟩
      exact (Subgroup.zpowers_le.2 (show g ∈ MulAction.stabilizer (PadicHodge.Γ p) (rt C) from h) hs : _)
    exact hle hx ⟨g, Subgroup.mem_zpowers g⟩

theorem k0_eq : ArtinAllFieldsProofs.CrystallinePath.K0 p = ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · have hx' : x ^ (p ^ 2 - 1) = 1 := hx
    have hT : Tm x := by
      show x ^ p ^ 2 = x
      rw [← Nat.sub_add_cancel (Nat.one_le_pow 2 p (Fact.out : p.Prime).pos), pow_succ, hx', one_mul]
    rw [SetLike.mem_coe, ← InfiniteGalois.fixedField_fixingSubgroup (ArtinAllFieldsProofs.CrystallinePath.UnramifiedQuadraticBase C)]
    rintro ⟨g, hg⟩
    exact apply_eq_self_of_fixes_sqrtNegD C ((mem_fixingSubgroup_quadraticField_iff_fixes_sqrtNegD C).1 hg) hT
  · rintro r rfl
    rw [SetLike.mem_coe, ← InfiniteGalois.fixedField_fixingSubgroup (ArtinAllFieldsProofs.CrystallinePath.K0 p)]
    rintro ⟨g, hg⟩
    show g (rt C) = rt C
    obtain ⟨x, hx, h⟩ := near C 0 1
    simp only [quadraticElement, Int.cast_zero, Int.cast_one, one_mul, zero_add] at h
    have hgx : g x = x := by
      by_cases hx0 : x = 0
      · simp [hx0]
      refine (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (IntermediateField.subset_adjoin _ _ ?_)
      show x ^ (p ^ 2 - 1) = 1
      apply mul_right_cancel₀ hx0
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 p (Fact.out : p.Prime).pos), one_mul]
      exact hx
    have hsq : g (rt C) * g (rt C) = rt C * rt C := by rw [← map_mul, sqrtNegD_mul_self]; simp
    rcases mul_self_eq_mul_self_iff.1 hsq with e | e
    · exact e
    exfalso
    have h2 : ‖g (rt C) - x‖ < 1 := by
      calc ‖g (rt C) - x‖ = ‖g (rt C - x)‖ := by rw [map_sub, hgx]
        _ = _ := norm_gal g _
        _ < 1 := h
    rw [e] at h2
    have h3 := norm_sub_lt_one_of_norm_lt_one₂ h h2
    have h4 : ‖quadraticElement C 0 2 - quadraticElement C 0 0‖ < 1 := by
      have e2 : quadraticElement C 0 2 - quadraticElement C 0 0 = rt C - x - (-rt C - x) := by simp [quadraticElement]; ring
      rw [e2]; exact h3
    have h5 := (zmod_eq_of_norm_quadraticInteger_sub_lt_one C h4).2
    have h6 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simpa using h5)
    have := Int.le_of_dvd (by norm_num) h6
    have := C.B.seven_le
    omega

end ArtinAllFieldsProofs.BaseRepresentationDeRham.UnramifiedQuadraticCyclotomic
