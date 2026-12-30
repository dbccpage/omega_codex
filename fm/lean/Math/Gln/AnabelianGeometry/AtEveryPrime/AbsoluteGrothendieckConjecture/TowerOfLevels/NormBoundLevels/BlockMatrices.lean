import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.NormBoundLevels.BlockMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FormDecomposition.Main


namespace AbsoluteGrothendieck.W77.NormBoundLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.W77.FormDecomposition

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem inl_cj_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) :
    (SemidirectProduct.inl (cjAtEveryPrime e v) : ArithSemidirectProduct₂AtEveryPrime A) = e * SemidirectProduct.inl v * e⁻¹ := by
  ext <;> simp [cjAtEveryPrime, mul_assoc]

theorem cj_mul₃_atEveryPrime (e e' : ArithSemidirectProduct₂AtEveryPrime A) (v : X.F) : cjAtEveryPrime (e * e') v = cjAtEveryPrime e (cjAtEveryPrime e' v) := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  simp only [inl_cj_atEveryPrime, _root_.mul_inv_rev, mul_assoc]

theorem cj_inl_atEveryPrime (v w : X.F) : cjAtEveryPrime (SemidirectProduct.inl v : ArithSemidirectProduct₂AtEveryPrime A) w = v * w * v⁻¹ := by simp [cjAtEveryPrime]

theorem gl_inl₂_atEveryPrime (v : X.F) : glAtEveryPrime (SemidirectProduct.inl v : ArithSemidirectProduct₂AtEveryPrime A) = 1 := rfl

theorem gl_mul₂_atEveryPrime (e e' : ArithSemidirectProduct₂AtEveryPrime A) : glAtEveryPrime (e * e') = glAtEveryPrime e * glAtEveryPrime e' := rfl

theorem ab_mul₂_atEveryPrime (M : L0.ModAtEveryPrime X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w :=
  funext fun i => (FormDecomposition.isHom_ab_coord₉_atEveryPrime M i).2 v hv w hw

theorem ab_one₂_atEveryPrime (M : L0.ModAtEveryPrime X) : M.ab 1 = 0 := by
  have := ab_mul₂_atEveryPrime M (one_mem _) (one_mem _)
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem ab_conj₂_atEveryPrime (M : L0.ModAtEveryPrime X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w * v⁻¹) = M.ab w := by
  have h1 := ab_mul₂_atEveryPrime M hv (inv_mem hv)
  rw [mul_inv_cancel, ab_one₂_atEveryPrime] at h1
  rw [ab_mul₂_atEveryPrime M (mul_mem hv hw) (inv_mem hv), ab_mul₂_atEveryPrime M hv hw, add_right_comm (M.ab v), ← h1, zero_add]

theorem row_unique_of_sum_smul_form_eq_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (σ : padicAbsGaloisGroup p) (r r' : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, r j * σ • form (z.c j) (M.ab v) = ∑ j, r' j * σ • form (z.c j) (M.ab v)) : r = r' := by
  have := FormDecomposition.coeff_eq_zero_of_sum_form_eq_zero_atEveryPrime z (fun j => σ⁻¹ • (r j - r' j)) fun v hv => by
    have h1 := congrArg (σ⁻¹ • ·) (sub_eq_zero.2 (h v hv))
    simp only [← Finset.sum_sub_distrib, ← sub_mul, galois_smul_sum₃, galois_smul_mul₂, galois_inv_smul_smul, galois_smul_zero] at h1
    exact h1
  funext j
  have h2 := congrArg (σ • ·) (congrFun this j)
  simp only [galois_smul_inv_smul₂, Pi.zero_apply, galois_smul_zero] at h2
  exact sub_eq_zero.1 h2
variable (S : ScAtEveryPrime A)

theorem levelMatrix_eq_of_form_cj₃_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (N : Matrix (S.J l) (S.J l) ℂ_[p])
    (h : ∀ v ∈ S.V l, ∀ i, form ((S.z l).c i) ((S.M l).ab (cjAtEveryPrime e v)) =
      chi p (glAtEveryPrime e) * ∑ j, N i j * glAtEveryPrime e • form ((S.z l).c j) ((S.M l).ab v)) : S.N l e = N := by
  ext i j
  exact congrFun (row_unique_of_sum_smul_form_eq_atEveryPrime (S.z l) (glAtEveryPrime e) (S.N l e i) (N i) fun v hv =>
    mul_left_cancel₀ (chi_ne_zero₅ _) (((S.N_eq l e he v hv).2 i).symm.trans (h v hv i))) j

theorem levelMatrix_cocycle_atEveryPrime (l : ℕ) {e e' : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (he' : e' ∈ S.E0) :
    S.N l (e * e') = S.N l e * (S.N l e').map fun c => glAtEveryPrime e • c := by
  refine levelMatrix_eq_of_form_cj₃_atEveryPrime S l (mul_mem he he') _ fun v hv i => ?_
  have h1 := S.N_eq l e' he' v hv
  rw [cj_mul₃_atEveryPrime, (S.N_eq l e he _ h1.1).2 i, gl_mul₂_atEveryPrime, chi_mul₃]
  simp only [h1.2, galois_smul_mul₂, galois_smul_chi, galois_smul_sum₃, Matrix.mul_apply, Matrix.map_apply, galois_mul_smul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem stepChain_subgroup_succ_le_atEveryPrime (l : ℕ) : S.V (l + 1) ≤ S.V l := fun v hv => (((S.s l).hV v).1 hv).1

theorem stepChain_subgroup_le_zero_atEveryPrime (l : ℕ) : S.V l ≤ S.V 0 := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact (stepChain_subgroup_succ_le_atEveryPrime S l).trans ih

theorem inl_mem_E0_iff₂_atEveryPrime (v : X.F) : SemidirectProduct.inl v ∈ S.E0 ↔ v ∈ S.V 0 := by
  rw [S.mem0, gl_inl₂_atEveryPrime]
  simp

theorem levelMatrix_inl₂_atEveryPrime (l : ℕ) {v : X.F} (hv : v ∈ S.V l) : S.N l (SemidirectProduct.inl v) = 1 := by
  classical
  refine levelMatrix_eq_of_form_cj₃_atEveryPrime S l ((inl_mem_E0_iff₂_atEveryPrime S v).2 (stepChain_subgroup_le_zero_atEveryPrime S l hv)) _ fun w hw i => ?_
  rw [cj_inl_atEveryPrime, ab_conj₂_atEveryPrime _ hv hw, gl_inl₂_atEveryPrime, chi_one₂]
  simp [Matrix.one_apply, galois_one_smul₂]

theorem sum_levelMatrix_row_iota_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (i : S.J l) {R : Type} [CommRing R] (f : ℂ_[p] →+* R)
    (y : S.J (l + 1) → R) : ∑ j, f (S.N (l + 1) e ((S.s l).ι i) j) * y j =
      ∑ j, f (S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j)) * y ((S.s l).ι j) := by
  classical
  rw [← Finset.sum_map Finset.univ (S.s l).ι fun j => f (S.N (l + 1) e ((S.s l).ι i) j) * y j]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  rw [S.N_blk l e he _ j (iff_of_true ⟨i, rfl⟩ fun ⟨j', h⟩ => hj (Finset.mem_map.2 ⟨j', Finset.mem_univ _, h⟩)),
    map_zero, zero_mul]

theorem levelMatrix_succ_iota_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (i j : S.J l) :
    S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j := by
  refine congrFun (row_unique_of_sum_smul_form_eq_atEveryPrime (S.z l) (glAtEveryPrime e) (fun j => S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j)) (S.N l e i)
    fun v hv => ?_) j
  have hab : ∀ n : ℕ, (S.M l).ab (v ^ n) = n • (S.M l).ab v := fun n => by
    induction n with
    | zero => simpa using ab_one₂_atEveryPrime _
    | succ n ih => rw [pow_succ, ab_mul₂_atEveryPrime _ (pow_mem hv n) hv, ih, succ_nsmul]
  have hw : v ^ p ^ S.k l ∈ S.V (l + 1) := ((S.s l).hV _).2 ⟨pow_mem hv _, fun i => by rw [hab]; simp⟩
  have h1 := S.N_eq (l + 1) e he _ hw
  have h2 := (S.N_eq l e he _ (pow_mem hv (p ^ S.k l))).2 i
  have h3 := h1.2 ((S.s l).ι i)
  have h4 := sum_levelMatrix_row_iota_atEveryPrime S l he i (RingHom.id _) fun j => glAtEveryPrime e • form ((S.z (l + 1)).c j) ((S.M (l + 1)).ab (v ^ p ^ S.k l))
  simp only [RingHom.id_apply] at h4
  rw [h4] at h3
  simp only [(S.s l).hc] at h3
  rw [← (S.s l).hπ _ h1.1, ← (S.s l).hπ _ hw, h2] at h3
  have h5 := mul_left_cancel₀ (chi_ne_zero₅ _) h3
  have h6 : ∀ j, glAtEveryPrime e • form ((S.z l).c j) ((S.M l).ab (v ^ p ^ S.k l)) =
      ((p ^ S.k l : ℕ) : ℂ_[p]) * glAtEveryPrime e • form ((S.z l).c j) ((S.M l).ab v) := fun j => by
    have : form ((S.z l).c j) (p ^ S.k l • (S.M l).ab v) = (p ^ S.k l) • form ((S.z l).c j) ((S.M l).ab v) := by
      simp only [form, Pi.smul_apply, map_nsmul, Finset.smul_sum, smul_mul_assoc]
    rw [hab, this, nsmul_eq_mul, galois_smul_mul₂, galois_smul_natCast]
  simp only [h6, mul_left_comm _ ((p ^ S.k l : ℕ) : ℂ_[p]), ← Finset.mul_sum] at h5
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) h5).symm

end

end AbsoluteGrothendieck.W77.NormBoundLevels
