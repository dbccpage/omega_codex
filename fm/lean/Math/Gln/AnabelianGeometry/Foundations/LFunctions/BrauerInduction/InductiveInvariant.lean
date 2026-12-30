import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TensorProduct
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InductiveInvariant
open HE HR
open InductionInGroup BrauerInductionTensorProduct
variable {G R A : Type} [Group G] [CommRing R] [CommGroup A]
structure IsInductiveInvariant (N H₀ : Subgroup G) (Cn : Subgroup G → (G → R[X]) → Prop) (Φ : Subgroup G → (G → R[X]) → A → Prop) : Prop where
  uniq : ∀ {H κ x y}, Φ H κ x → Φ H κ y → x = y
  one : ∀ {H}, N ≤ H → H ≤ H₀ → Φ H 1 1
  mul : ∀ {H κ κ' x y}, Φ H κ x → Φ H κ' y → Φ H (κ * κ') (x * y)
  div : ∀ {H κ κ' x z}, Φ H κ x → Φ H (κ * κ') z → Cn H κ' → Φ H κ' (z / x)
  cg : ∀ {H κ κ' x}, Φ H κ x → (∀ g : H, κ' g = κ g) → Φ H κ' x
  ind : ∀ {H H' κ κ' x}, N ≤ H' → H' ≤ H → H ≤ H₀ → Φ H' κ' x → (∀ g : H, κ g = ik H' H κ' g) → Φ H κ x
variable {N H₀ H : Subgroup G} {Cn : Subgroup G → (G → R[X]) → Prop} {Φ : Subgroup G → (G → R[X]) → A → Prop} {ι : Type}
theorem IsInductiveInvariant.mono (T : IsInductiveInvariant N H₀ Cn Φ) (h : H ≤ H₀) : IsInductiveInvariant N H Cn Φ :=
  ⟨T.uniq, fun a b => T.one a (b.trans h), T.mul, T.div, T.cg, fun a b c => T.ind a b (c.trans h)⟩
theorem IsInductiveInvariant.prod (T : IsInductiveInvariant N H Cn Φ) (h : N ≤ H) (s : Finset ι) {κ : ι → G → R[X]} {x : ι → A} (hx : ∀ i, Φ H (κ i) (x i)) :
    Φ H (∏ i ∈ s, κ i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => exact T.one h le_rfl
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact T.mul (hx a) ih
theorem IsInductiveInvariant.sum (T : IsInductiveInvariant N H Cn Φ) (h : N ≤ H) (s : Finset ι) {Hs : ι → Subgroup G} (hs : ∀ i, N ≤ Hs i ∧ Hs i ≤ H)
    {κ : ι → G → R[X]} {x : ι → A} (hx : ∀ i, Φ (Hs i) (κ i) (x i)) {κ' : G → R[X]}
    (e : ∀ g : H, κ' g = ∏ i ∈ s, ik (Hs i) H (κ i) g) : Φ H κ' (∏ i ∈ s, x i) := by
  refine T.cg (T.prod h s (κ := fun i g => if h : g ∈ H then ik (Hs i) H (κ i) ⟨g, h⟩ else 1)
    fun i => T.ind (hs i).1 (hs i).2 le_rfl (hx i) fun g => dif_pos g.2) fun g => ?_
  rw [e, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [dif_pos g.2]
theorem IsInductiveInvariant.br [Fintype ι] [DecidableEq ι] (T : IsInductiveInvariant N H Cn Φ) (h : N ≤ H) (s : Finset ι) {Hs : ι → Subgroup G} (hs : ∀ i, N ≤ Hs i ∧ Hs i ≤ H)
    {κ : ι → G → R[X]} {x : ι → A} (hx : ∀ i, Φ (Hs i) (κ i) (x i)) {κ' : G → R[X]} (hc : Cn H κ')
    (e : ∀ g : H, ∏ i ∈ s, ik (Hs i) H (κ i) g = (∏ i ∈ sᶜ, ik (Hs i) H (κ i) g) * κ' g) :
    Φ H κ' (∏ i, x i ^ (if i ∈ s then 1 else -1 : ℤ)) := by
  have h1 := T.sum h sᶜ hs hx (κ' := fun g => if h : g ∈ H then ∏ i ∈ sᶜ, ik (Hs i) H (κ i) ⟨g, h⟩ else 1) fun g => dif_pos g.2
  have h2 := T.div h1 (T.sum h s hs hx fun g => by rw [e, Pi.mul_apply, dif_pos g.2]) hc
  convert h2 using 1
  rw [← Finset.prod_mul_prod_compl s, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1 <;> refine Finset.prod_congr rfl fun i hi => ?_
  · simp [hi]
  · simp [Finset.mem_compl.1 hi]
variable [Nontrivial R]
theorem leadingCoeff_natDegree_mul_of_isUnit {P Q : R[X]} (hP : IsUnit P.leadingCoeff) (hQ : Q ≠ 0) :
    (P * Q).leadingCoeff = P.leadingCoeff * Q.leadingCoeff ∧ (P * Q).natDegree = P.natDegree + Q.natDegree := by
  have : P.leadingCoeff * Q.leadingCoeff ≠ 0 := by rwa [Ne, hP.mul_right_eq_zero, leadingCoeff_eq_zero]
  exact ⟨leadingCoeff_mul' this, natDegree_mul' this⟩
theorem leadingCoeff_natDegree_prod_expand [Fintype ι] (P : ι → R[X]) (m : ι → ℕ) (hm : ∀ i, m i ≠ 0) (hP : ∀ i, IsUnit (P i).leadingCoeff) :
    (∏ i, expand R (m i) (P i)).leadingCoeff = ∏ i, (P i).leadingCoeff ∧
    (∏ i, expand R (m i) (P i)).natDegree = ∑ i, (P i).natDegree * m i := by
  have e : ∀ i, (expand R (m i) (P i)).leadingCoeff = (P i).leadingCoeff := fun i => leadingCoeff_expand (Nat.pos_of_ne_zero (hm i))
  have : ∏ i, (expand R (m i) (P i)).leadingCoeff ≠ 0 := (IsUnit.prod_univ_iff.2 fun i => e i ▸ hP i).ne_zero
  rw [leadingCoeff_prod' _ _ this, natDegree_prod' _ _ this]
  simp only [e, natDegree_expand, and_self]
theorem leadingCoeff_natDegree_charpolyRev [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (h : IsUnit M.det) :
    M.charpolyRev.leadingCoeff = (-1) ^ Fintype.card ι * M.det ∧ M.charpolyRev.natDegree = Fintype.card ι := by
  have e := M.det_eq_sign_charpoly_coeff
  have : M.charpoly.coeff 0 ≠ 0 := fun h0 => h.ne_zero (by rw [e, h0, mul_zero])
  rw [← Matrix.reverse_charpoly, reverse_leadingCoeff, reverse_natDegree, trailingCoeff_eq_coeff_zero this,
    natTrailingDegree_eq_zero.2 (Or.inr this), M.charpoly_natDegree_eq_dim, e, ← mul_assoc, ← mul_pow]
  simp
def IsRankTimesIndex (H₀ H : Subgroup G) (κ : G → R[X]) (x : Multiplicative ℤ) : Prop :=
  IsUnit (κ 1).leadingCoeff ∧ x = Multiplicative.ofAdd (((κ 1).natDegree * H.relIndex H₀ : ℕ) : ℤ)
theorem ty_dg_of_finiteIndex (N H₀ : Subgroup G) [N.FiniteIndex] : IsInductiveInvariant (R := R) N H₀ (fun _ _ => True) (IsRankTimesIndex H₀) where
  uniq a b := a.2.trans b.2.symm
  one _ _ := by simp [IsRankTimesIndex]
  mul a b := by
    have := leadingCoeff_natDegree_mul_of_isUnit a.1 (leadingCoeff_ne_zero.1 b.1.ne_zero)
    refine ⟨by rw [Pi.mul_apply, this.1]; exact a.1.mul b.1, ?_⟩
    rw [a.2, b.2, Pi.mul_apply, this.2, ← ofAdd_add, add_mul, Nat.cast_add]
  div a b _ := by
    have := leadingCoeff_natDegree_mul_of_isUnit a.1 (right_ne_zero_of_mul (leadingCoeff_ne_zero.1 b.1.ne_zero))
    have h := b.1
    rw [Pi.mul_apply, this.1] at h
    refine ⟨isUnit_of_mul_isUnit_right h, ?_⟩
    rw [div_eq_iff_eq_mul', a.2, b.2, Pi.mul_apply, this.2, ← ofAdd_add, add_mul, Nat.cast_add]
  cg a e := by have := e 1; rw [Subgroup.coe_one] at this; rw [IsRankTimesIndex, this]; exact a
  ind {H H' κ κ' x} h1 h2 h3 a e := by
    have := Subgroup.finiteIndex_of_le h1
    obtain ⟨j, _, y, m, -, hm, hs, h⟩ := exists_inducedFactor_eq_prod_expand (H'.subgroupOf H) 1
    have := e 1
    rw [Subgroup.coe_one, ik_eq_ig_subgroupOf, h] at this
    simp only [one_pow, mul_one, inv_mul_cancel, Subgroup.coe_one] at this
    have h4 := leadingCoeff_natDegree_prod_expand (fun _ => κ' 1) m hm fun _ => a.1
    rw [IsRankTimesIndex, this, h4.1, h4.2, ← Finset.mul_sum, hs, a.2, mul_assoc, ← Subgroup.relIndex_mul_relIndex H' H H₀ h2 h3]
    exact ⟨IsUnit.prod_univ_iff.2 fun _ => a.1, rfl⟩
theorem dg_k2_mul_relIndex (H₀ H : Subgroup G) {d : ℕ} {f : MatrixValuedFunction G R d} (h : f 1 = 1) :
    IsRankTimesIndex H₀ H (k2 f (o1 1)) (Multiplicative.ofAdd ((d * H.relIndex H₀ : ℕ) : ℤ)) := by
  have := leadingCoeff_natDegree_charpolyRev (1 : Matrix (Fin d) (Fin d) R) (by simp)
  rw [IsRankTimesIndex, k2_o1, k1, sc, h, Pi.one_apply, one_smul, this.1, this.2]
  simp [isUnit_neg_one.pow]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InductiveInvariant
