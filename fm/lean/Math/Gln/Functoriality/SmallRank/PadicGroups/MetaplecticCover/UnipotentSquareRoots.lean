import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
section ring
theorem sq_step {R : Type*} [CommRing R] (N h : R) (hh : 2 * h = 1) (k : ℕ) :
    ∃ t q : R, (1 + N * t) * (1 + N * t) = 1 + N + N ^ (k + 1) * q := by
  induction k with
  | zero => exact ⟨0, -1, by ring⟩
  | succ k ih =>
    obtain ⟨t, q, e⟩ := ih
    refine ⟨t - N ^ k * q * h, -(t * q) + N ^ k * q ^ 2 * h ^ 2, ?_⟩
    linear_combination e - (N ^ (k + 1) * q * (1 + N * t)) * hh
variable {A : Type*} [Ring A]
theorem sq_exists {N h : A} (hN : IsNilpotent N) (hh : 2 * h = 1) (hc : ∀ x, h * x = x * h) :
    ∃ t ∈ Subring.closure {N, h}, (1 + N * t) * (1 + N * t) = 1 + N := by
  have := Subring.isMulCommutative_closure (s := {N, h}) (by
    rintro x (rfl | rfl) y (rfl | rfl) - <;> first | rfl | exact hc _ | exact (hc _).symm)
  let _ : CommRing (Subring.closure ({N, h} : Set A)) :=
    { (inferInstance : Ring _) with mul_comm := fun a b => this.is_comm.comm a b }
  obtain ⟨k, hk⟩ := hN
  obtain ⟨t, q, e⟩ := sq_step (R := Subring.closure ({N, h} : Set A))
    ⟨N, Subring.subset_closure (by simp)⟩ ⟨h, Subring.subset_closure (by simp)⟩ (Subtype.ext hh) k
  refine ⟨t.1, t.2, ?_⟩
  have := congrArg Subtype.val e
  simpa [pow_succ, hk] using this
theorem nil_sq {y : A} (hy : IsNilpotent (y - 1)) : IsNilpotent (y * y - 1) := by
  have : y * y - 1 = (y - 1) * (y + 1) := by noncomm_ring
  rw [this]
  exact Commute.isNilpotent_mul_right (by unfold Commute SemiconjBy; noncomm_ring) hy
theorem comm_closure {N h y t : A} (hc : ∀ x, h * x = x * h) (hy : y * N = N * y)
    (ht : t ∈ Subring.closure {N, h}) : y * t = t * y := by
  have : Subring.closure {N, h} ≤ Subring.centralizer {y} := Subring.closure_le.2 (by
    rintro x (rfl | rfl) z rfl
    · exact hy
    · exact (hc _).symm)
  exact this ht y rfl
theorem sq_eq {h y r : A} (hh : 2 * h = 1) (hc : ∀ x, h * x = x * h) (hy : IsNilpotent (y - 1))
    (hr : IsNilpotent (r - 1)) (c : y * r = r * y) (e : y * y = r * r) : y = r := by
  have c' : Commute (y - 1) (r - 1) := by
    unfold Commute SemiconjBy; rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, c]; simp only [mul_one, one_mul]; abel
  have n : IsNilpotent (h * ((y - 1) + (r - 1))) :=
    Commute.isNilpotent_mul_left (hc _) (c'.isNilpotent_add hy hr)
  have u := n.isUnit_one_add
  have e1 : 1 + h * ((y - 1) + (r - 1)) = h * (y + r) := by
    rw [two_mul] at hh
    simp only [mul_add, mul_sub, mul_one]; rw [← hh]; abel
  rw [e1] at u
  have : (y - r) * (h * (y + r)) = 0 := by
    rw [hc, ← mul_assoc, sub_mul, mul_add, mul_add, e, c, add_comm (r * y)]; simp
  exact sub_eq_zero.1 (u.mul_left_eq_zero.1 this)
theorem sq_root {u h : A} (hu : IsNilpotent (u - 1)) (hh : 2 * h = 1) (hc : ∀ x, h * x = x * h) :
    ∃ r, IsNilpotent (r - 1) ∧ r * r = u ∧ (∀ S : Subring A, u ∈ S → h ∈ S → r ∈ S) ∧
      ∀ y, IsNilpotent (y - 1) → y * y = u → y = r := by
  obtain ⟨t, ht, e⟩ := sq_exists hu hh hc
  have nr : IsNilpotent (1 + (u - 1) * t - 1) := by
    rw [add_sub_cancel_left]
    exact Commute.isNilpotent_mul_right (comm_closure hc rfl ht) hu
  refine ⟨1 + (u - 1) * t, nr, by rw [e]; simp, fun S h1 h2 => ?_, fun y hy ey => ?_⟩
  · have h3 := S.sub_mem h1 S.one_mem
    refine S.add_mem S.one_mem (S.mul_mem h3 (Subring.closure_le.2 ?_ ht))
    rintro x (rfl | rfl) <;> assumption
  · have c : y * (u - 1) = (u - 1) * y := by rw [← ey]; noncomm_ring
    refine sq_eq hh hc hy nr ?_ (by rw [e, ey]; simp)
    rw [mul_add, add_mul, ← mul_assoc, c, mul_assoc, comm_closure hc c ht]; simp [mul_assoc]
theorem nil_inv {y y' : A} (hy : IsNilpotent (y - 1)) (e : y' * y = 1) (e' : y * y' = 1) :
    IsNilpotent (y' - 1) := by
  have : y' - 1 = (-y') * (y - 1) := by rw [neg_mul, mul_sub, e]; simp
  rw [this]
  refine Commute.isNilpotent_mul_left ?_ hy
  unfold Commute SemiconjBy; simp [mul_sub, sub_mul, e, e']; abel
theorem nil_conj {y g g' : A} (hy : IsNilpotent (y - 1)) (e : g' * g = 1) (e' : g * g' = 1) :
    IsNilpotent (g * y * g' - 1) := by
  obtain ⟨k, hk⟩ := hy
  have h1 : g * y * g' - 1 = g * (y - 1) * g' := by simp [mul_sub, sub_mul, e']
  have : ∀ m : ℕ, (g * (y - 1) * g') ^ m = g * (y - 1) ^ m * g' := by
    intro m; induction m with
    | zero => simp [e']
    | succ m ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]; rw [← mul_assoc g' g, e, one_mul]
  exact ⟨k, by rw [h1, this, hk]; simp⟩
end ring
section mat
variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
theorem det_unip {a : Matrix ι ι k} (h : IsNilpotent (a - 1)) : a.det = 1 := by
  have u := Matrix.isUnit_charpolyRev_of_isNilpotent h.neg
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 u
  have h0 := congrArg (Polynomial.eval 0) hc
  have h1 := congrArg (Polynomial.eval 1) hc
  rw [Matrix.eval_charpolyRev] at h0
  rw [Polynomial.eval_C] at h0 h1
  rw [← h0, h1, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.one_apply]
theorem rad_nil {wt : ι → ℤ} {g : Matrix ι ι k} (h : Rad wt g) : IsNilpotent (g - 1) := by
  have : ∀ m : ℕ, ∀ a b, wt a < wt b + m → ((g - 1) ^ m) a b = 0 := by
    intro m; induction m with
    | zero => intro a b hab; rw [pow_zero, one_apply_ne]; rintro rfl; simp at hab
    | succ m ih =>
      intro a b hab
      rw [pow_succ, mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : wt c ≤ wt b
      · rw [Matrix.sub_apply, h c b hc]; simp
      · rw [ih a c (by push_cast at hab; omega), zero_mul]
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : ι × ι => wt p.1 - wt p.2).bddAbove
  refine ⟨B.toNat + 1, ?_⟩
  ext a b
  have h2 : wt a - wt b ≤ B := hB ⟨(a, b), rfl⟩
  exact this _ a b (by push_cast; omega)
theorem nil_blk {g : Matrix (ι ⊕ ι) (ι ⊕ ι) k} (h : g.toBlocks₂₁ = 0) (hn : IsNilpotent (g - 1)) :
    IsNilpotent (g.toBlocks₁₁ - 1) := by
  obtain ⟨m, hm⟩ := hn
  have e : g - 1 = fromBlocks (g.toBlocks₁₁ - 1) g.toBlocks₁₂ 0 (g.toBlocks₂₂ - 1) := by
    conv_lhs => rw [← fromBlocks_toBlocks g, h, ← fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have : ∀ m : ℕ, ∃ B D, (g - 1) ^ m = fromBlocks ((g.toBlocks₁₁ - 1) ^ m) B 0 D := by
    intro m; induction m with
    | zero => exact ⟨0, 1, by simp⟩
    | succ m ih =>
      obtain ⟨B, D, ih⟩ := ih
      rw [pow_succ, ih, e, fromBlocks_multiply]
      exact ⟨_, _, by rw [pow_succ]; congr 1 <;> simp⟩
  obtain ⟨B, D, e⟩ := this m
  exact ⟨m, by rw [hm] at e; exact (congrArg toBlocks₁₁ e).symm⟩
def sieg (ι k : Type) [Field k] [Fintype ι] [DecidableEq ι] : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) k) where
  carrier := {g | g.toBlocks₂₁ = 0}
  mul_mem' {a b} ha hb := by
    show (a * b).toBlocks₂₁ = 0
    rw [← fromBlocks_toBlocks a, ← fromBlocks_toBlocks b, ha, hb, fromBlocks_multiply]; simp
  one_mem' := by ext i j; simp [toBlocks₂₁]
  add_mem' {a b} ha hb := by
    ext i j; have := congrFun₂ ha i j; have := congrFun₂ hb i j; simp_all [toBlocks₂₁]
  zero_mem' := by ext i j; simp [toBlocks₂₁]
  neg_mem' {a} ha := by ext i j; have := congrFun₂ ha i j; simp_all [toBlocks₂₁]
variable [CharZero k]
def hf (ι k : Type) [Field k] [DecidableEq ι] : Matrix ι ι k := (2 : k)⁻¹ • 1
theorem hf_two : 2 * hf ι k = 1 := by
  rw [two_mul, hf, ← add_smul]; norm_num
theorem hf_comm (x : Matrix ι ι k) : hf ι k * x = x * hf ι k := by simp [hf]
theorem hf_sieg : hf (ι ⊕ ι) k ∈ sieg ι k := by ext i j; simp [toBlocks₂₁, hf]
theorem exists_unique_unipotent_sqrt_symplectic {u : Sp n k} (hu : IsNilpotent (u.val - 1)) :
    ∃ r : Sp n k, IsNilpotent (r.val - 1) ∧ r * r = u ∧ (∀ S : Subring _, u.val ∈ S → hf _ k ∈ S → r.val ∈ S) ∧
      ∀ y : Sp n k, IsNilpotent (y.val - 1) → y * y = u → y = r := by
  obtain ⟨r, h1, h2, h3, h4⟩ := sq_root hu hf_two hf_comm
  have JJ : Matrix.J (Fin n) k * -Matrix.J (Fin n) k = 1 := by simp [J_squared]
  have JJ' : -Matrix.J (Fin n) k * Matrix.J (Fin n) k = 1 := by simp [J_squared]
  have ui : (u⁻¹).val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
  have ui' : u.val * (u⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel u)
  obtain ⟨r', -, -, -, h5⟩ := sq_root (nil_inv hu ui ui') hf_two hf_comm
  have a1 : r * u.val = u.val * r := by rw [← h2, mul_assoc]
  have e1 : (u⁻¹).val * r * r = 1 := by rw [mul_assoc, h2, ui]
  have e2 : r * ((u⁻¹).val * r) = 1 := mul_eq_one_comm.1 e1
  have nT : IsNilpotent (rᵀ - 1) := by
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, by rw [← transpose_one, ← transpose_sub, ← transpose_pow, hm, transpose_zero]⟩
  have k1 := h5 _ (nil_inv h1 e1 e2) (by
    rw [mul_assoc, e2, mul_one])
  have k2 := h5 _ (nil_conj nT JJ JJ') (by
    rw [SymplecticGroup.coe_inv, ← h2, transpose_mul]
    simp only [mul_assoc]; rw [← mul_assoc (J _ _) (-J _ _), JJ, one_mul])
  have hr : r ∈ Sp n k := by
    rw [SymplecticGroup.mem_iff']
    have : -J (Fin n) k * rᵀ * J (Fin n) k * r = 1 := by rw [k2, ← k1, e1]
    have := congrArg (J (Fin n) k * ·) this
    simpa only [← mul_assoc, JJ, one_mul, mul_one] using this
  exact ⟨⟨r, hr⟩, h1, Subtype.ext h2, h3, fun y hy e => Subtype.ext (h4 _ hy (congrArg Subtype.val e))⟩
end mat
end G1
end SymplecticTransfer
