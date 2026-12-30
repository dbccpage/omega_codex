import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology

theorem e_ne_zero (z : ℂ) : e z ≠ 0 := Complex.exp_ne_zero _

theorem norm_e (z : ℂ) : ‖e z‖ = Real.exp (-(2 * Real.pi * z.im)) := by simp [e, Complex.norm_exp]

theorem conj_e (z : ℂ) : starRingEnd ℂ (e z) = e (-starRingEnd ℂ z) := by
  simp [e, ← Complex.exp_conj, map_ofNat]

theorem e_congr {z w : ℂ} (k : ℤ) (h : z = w + k) : e z = e w := by simp [h, e_add]

theorem e_eq_one_iff {z : ℂ} : e z = 1 ↔ ∃ k : ℤ, z = k := by
  rw [e, Complex.exp_eq_one_iff]
  exact exists_congr fun k => by rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero]

@[fun_prop] theorem continuous_e : Continuous e := by unfold e; fun_prop

section character
variable {p : ℕ} [Fact p.Prime]

@[simp] theorem norm_stdChar (x : ℚ_[p]) : ‖stdChar p x‖ = 1 := by simp [stdChar, norm_e]

theorem stdChar_ne_zero (x : ℚ_[p]) : stdChar p x ≠ 0 := e_ne_zero _

theorem stdChar_eq_one {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : stdChar p x = 1 := by
  simpa using stdChar_eq (x := x) (zero_mem _) (by simpa)

theorem stdChar_congr {x y : ℚ_[p]} (h : ‖x - y‖ ≤ 1) : stdChar p x = stdChar p y := by
  rw [← sub_add_cancel x y, AddChar.map_add_eq_mul, stdChar_eq_one h, one_mul]

theorem eventually_stdChar_eq (x : ℚ_[p]) : ∀ᶠ y in 𝓝 x, stdChar p y = stdChar p x :=
  mem_of_superset (Metric.closedBall_mem_nhds x one_pos) fun _ h =>
    stdChar_congr (mem_closedBall_iff_norm.1 h)

@[fun_prop] theorem continuous_stdChar : Continuous (stdChar p) :=
  ((IsLocallyConstant.iff_eventually_eq _).2 eventually_stdChar_eq).continuous

theorem norm_dotProduct_le {ι : Type*} [Fintype ι] (x y : ι → ℚ_[p]) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by
    rw [norm_mul]; gcongr <;> exact norm_le_pi_norm _ i

end character

variable {n : Type} [Fintype n] {R S : Type*} [CommRing R] [CommRing S]

theorem pairing_swap (y z : n ⊕ n → R) : pairing y z = -pairing z y := by
  simp [pairing, mul_comm]

@[simp] theorem pairing_self (y : n ⊕ n → R) : pairing y y = 0 := by simp [pairing, mul_comm]

theorem map_pairing (f : R →+* S) (y z : n ⊕ n → R) : f (pairing y z) = pairing (f ∘ y) (f ∘ z) := by
  simp [pairing]

theorem map_splitForm (f : R →+* S) (y : n ⊕ n → R) : f (splitForm y) = splitForm (f ∘ y) := by
  simp [splitForm]

theorem comp_mulVec {ι : Type*} [Fintype ι] (f : R →+* S) (u : Matrix ι ι R) (y : ι → R) :
    f ∘ (u *ᵥ y) = u.map f *ᵥ (f ∘ y) := funext (f.map_mulVec u y)

theorem splitForm_add (y z : n ⊕ n → R) :
    splitForm (y + z) = splitForm y + splitForm z + pairing y z + 2 * ∑ i, y (.inr i) * z (.inl i) := by
  simp only [splitForm, pairing, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem splitForm_smul (c : R) (y : n ⊕ n → R) : splitForm (c • y) = c ^ 2 * splitForm y := by
  simp only [splitForm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq n]

theorem J_mulVec (y : n ⊕ n → R) : J n R *ᵥ y = Sum.elim (-(y ∘ .inr)) (y ∘ .inl) := by
  simp [J, fromBlocks_mulVec, neg_mulVec]

theorem J_mulVec_J_mulVec (y : n ⊕ n → R) : J n R *ᵥ J n R *ᵥ y = -y := by
  simp [J_squared, neg_mulVec]

theorem pairing_eq_dotProduct (y z : n ⊕ n → R) : pairing y z = J n R *ᵥ y ⬝ᵥ z := by
  simp [J_mulVec, pairing, dotProduct, neg_add_eq_sub]

theorem pairing_add_left (x y z : n ⊕ n → R) : pairing (x + y) z = pairing x z + pairing y z := by
  simp [pairing_eq_dotProduct, mulVec_add]

theorem pairing_sub_left (x y z : n ⊕ n → R) : pairing (x - y) z = pairing x z - pairing y z := by
  simp [pairing_eq_dotProduct, mulVec_sub]

theorem pairing_add_right (x y z : n ⊕ n → R) : pairing x (y + z) = pairing x y + pairing x z := by
  simp [pairing_eq_dotProduct]

theorem pairing_injective {x y : n ⊕ n → R} (h : ∀ z, pairing x z = pairing y z) : x = y := by
  simp only [pairing_eq_dotProduct] at h
  rw [← neg_inj, ← J_mulVec_J_mulVec, dotProduct_eq _ _ h, J_mulVec_J_mulVec]

def adjoint (u : Matrix (n ⊕ n) (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R := -(J n R * uᵀ * J n R)

theorem pairing_adjoint (u : Matrix (n ⊕ n) (n ⊕ n) R) (y z : n ⊕ n → R) :
    pairing (adjoint u *ᵥ y) z = pairing y (u *ᵥ z) := by
  simp only [pairing_eq_dotProduct, adjoint, neg_mulVec, ← mulVec_mulVec, mulVec_neg,
    J_mulVec_J_mulVec, neg_neg, dotProduct_mulVec, mulVec_transpose]

@[simp] theorem adjoint_adjoint (u : Matrix (n ⊕ n) (n ⊕ n) R) : adjoint (adjoint u) = u :=
  ext_iff_mulVec.2 fun y => pairing_injective fun z => by
    rw [pairing_adjoint, pairing_swap, pairing_adjoint, ← pairing_swap]

theorem adjoint_map (f : R →+* S) (u : Matrix (n ⊕ n) (n ⊕ n) R) :
    adjoint (u.map f) = (adjoint u).map f := by
  simp [adjoint, Matrix.map_neg, transpose_map]

theorem adjoint_mul_self_iff {u : Matrix (n ⊕ n) (n ⊕ n) R} {ν : R} :
    adjoint u * u = ν • 1 ↔ ∀ y z, pairing (u *ᵥ y) (u *ᵥ z) = ν * pairing y z := by
  have (y z : n ⊕ n → R) : ν * pairing y z = pairing ((ν • 1 : Matrix _ _ R) *ᵥ y) z := by
    simp [pairing_eq_dotProduct, smul_mulVec, mulVec_smul]
  simp only [this, ← pairing_adjoint, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], fun h => ext_iff_mulVec.2 fun y => pairing_injective (h y)⟩

@[simp] theorem splitForm_single (i : n ⊕ n) : splitForm (Pi.single i (1 : R)) = 0 := by
  cases i <;> simp [splitForm]

theorem isSimilitude_iff {ν : Rˣ} {u : Matrix (n ⊕ n) (n ⊕ n) R} :
    IsSimilitude ν u ↔ adjoint u * u = (ν : R) • 1 ∧ ∀ i, 2 ∣ splitForm (u.col i) := by
  rw [adjoint_mul_self_iff]
  refine ⟨fun h => ⟨h.1, fun i => by simpa using h.2 (Pi.single i 1)⟩, fun h => ⟨h.1, fun y => ?_⟩⟩
  induction y using Pi.single_induction with
  | zero => simp [splitForm]
  | add y z hy hz =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hy hz
    rw [mulVec_add, splitForm_add, splitForm_add, h.1]
    exact ⟨a + b + ∑ i, (u *ᵥ y) (.inr i) * (u *ᵥ z) (.inl i) - ν * ∑ i, y (.inr i) * z (.inl i),
      by linear_combination ha + hb⟩
  | single i c =>
    rw [show Pi.single i c = c • Pi.single i (1 : R) by simp [← Pi.single_smul], mulVec_smul,
      splitForm_smul, splitForm_smul]
    simpa using (h.2 i).mul_left (c ^ 2)

theorem adjoint_mul_self {u : Matrix (n ⊕ n) (n ⊕ n) R} (h : IsSimilitude 1 u) : adjoint u * u = 1 := by
  simpa using (isSimilitude_iff.1 h).1

section padic
variable {p : ℕ} [Fact p.Prime]
omit [DecidableEq n]

theorem act_mul (u v : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y : n ⊕ n → ℚ_[p]) :
    act (u * v) y = act u (act v y) := by
  rw [act, act, act, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := PadicInt.Coe.ringHom))

theorem norm_act_le (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (y : n ⊕ n → ℚ_[p]) : ‖act u y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_dotProduct_le _ _).trans <|
    mul_le_of_le_one_left (norm_nonneg _) <| (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (u i j).2

theorem theta_eq_tsum (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ_[p]) (a : n → ℚ) (ha : ∀ i, a i ∈ awayInt p)
    (h : ∀ i, ‖y (.inr i) - a i‖ ≤ 1) :
    theta τ y = ∑' m : n → ℤ, e ((fun i => (m i - a i : ℂ)) ⬝ᵥ τ *ᵥ (fun i => (m i - a i : ℂ)) / 2) *
      stdChar p (∑ i, (m i - a i + y (.inr i) / 2) * y (.inl i)) := by
  rw [theta, ← (Equiv.subRight fun i => ⌊a i⌋).tsum_eq]
  simp only [fract_eq (ha _) (h _), Int.fract, Equiv.subRight_apply, Pi.sub_apply, Int.cast_sub,
    sub_sub_sub_cancel_right, Rat.cast_sub, Rat.cast_intCast]

end padic

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
