import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.NormBoundLevels.NormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.NormBoundLevels.BlockMatrices


namespace AbsoluteGrothendieck.W77.NormBoundLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.W77.FormDecomposition

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (S : ScAtEveryPrime A)

theorem nv_succ_apply_iota_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (y : S.J (l + 1) → S.C 0) (j : S.J l) :
    S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j := by
  have h := sum_levelMatrix_row_iota_atEveryPrime S l he j (S.z 0).G.io y
  simp only [levelMatrix_succ_iota_atEveryPrime S l he] at h
  exact h

theorem nv_apply_iota0_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (y : S.J l → S.C 0) (b : S.J 0) :
    S.nv l e y (S.ι0 l b) = y (S.ι0 l b) := by
  induction l with
  | zero => simp [ScAtEveryPrime.nv, S.N_zero e he, ScAtEveryPrime.ι0]
  | succ l ih => exact (nv_succ_apply_iota_atEveryPrime S l he y _).trans (ih _)

theorem exists_open_levelMatrix_eq_one₃_atEveryPrime (l : ℕ) : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
    ∀ e : ArithSemidirectProduct₂AtEveryPrime A, e.left ∈ S.V l → glAtEveryPrime e ∈ U → e ∈ S.E0 ∧ S.N l e = 1 := by
  classical
  obtain ⟨U, hU, h⟩ := S.alg l
  refine ⟨U ⊓ S.U0, hU.inter S.U0_open, inf_le_right, fun e h1 h2 => ?_⟩
  have he : e ∈ S.E0 := (S.mem0 e).2 ⟨stepChain_subgroup_le_zero_atEveryPrime S l h1, h2.2⟩
  refine ⟨he, levelMatrix_eq_of_form_cj₃_atEveryPrime S l he _ fun v hv i => ?_⟩
  have h3 := h e.right h2.1 v hv
  rw [cjAtEveryPrime, ab_conj₂_atEveryPrime _ h1 h3.1, h3.2]
  simp [Matrix.one_apply]

theorem levelMatrix_entry_algebraic₄_atEveryPrime (l : ℕ) {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e ∈ S.E0) (i j : S.J l) :
    ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a := by
  obtain ⟨U, hU, -, h⟩ := exists_open_levelMatrix_eq_one₃_atEveryPrime S l
  have hO : IsOpen ((MulAction.stabilizer (padicAbsGaloisGroup p) (S.N l e i j) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    have c1 : Continuous fun u : A.G1 => (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct₂AtEveryPrime A).left := by
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr]
      exact continuous_const.mul (A.cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
    have c2 : Continuous fun u : A.G1 => glAtEveryPrime (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct₂AtEveryPrime A) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    have o : IsOpen {u : A.G1 | (u : padicAbsGaloisGroup p) ∈ U ∧ (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ S.V l ∧
        glAtEveryPrime (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct₂AtEveryPrime A) ∈ U} :=
      (hU.preimage continuous_subtype_val).inter (((S.M l).ex.1.preimage c1).inter (hU.preimage c2))
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
      ((A.G1_open.isOpenMap_subtype_val _ o).mem_nhds ⟨1, ⟨U.one_mem, ?_, ?_⟩, rfl⟩) ?_)
    · simp
    · simp [glAtEveryPrime]
    · rintro _ ⟨u, ⟨h1, h2, h3⟩, rfl⟩
      have a1 := h (SemidirectProduct.inr u) (one_mem _) h1
      have a2 := h _ h2 h3
      have e1 := levelMatrix_cocycle_atEveryPrime S l a1.1 he
      have e2 := levelMatrix_cocycle_atEveryPrime S l he a2.1
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, e1, a1.2, a2.2, one_mul,
        Matrix.map_one _ (galois_smul_zero _) (galois_smul_one _), mul_one] at e2
      exact congrFun (congrFun e2 i) j
  obtain ⟨K, -, hK⟩ := FormDecomposition.ax_sen_tate_fixed_mem_finite_ext _ hO
  obtain ⟨a, -, ha⟩ := hK (S.N l e i j) fun u hu => hu
  exact ⟨a, ha⟩

theorem relIndex_succ_eq_pow₃_atEveryPrime (l : ℕ) : (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) := by
  let f : S.V l →* Multiplicative (Fin (S.M l).h → ZMod (p ^ S.k l)) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd fun i => PadicInt.toZModPow (S.k l) ((S.M l).ab v i)) fun v w => by
      rw [← ofAdd_add]
      exact congrArg _ (funext fun i => by simp [ab_mul₂_atEveryPrime _ v.2 w.2])
  have hk : (S.V (l + 1)).subgroupOf (S.V l) = f.ker := by
    ext v
    rw [Subgroup.mem_subgroupOf, (S.s l).hV, MonoidHom.mem_ker]
    simp only [v.2, true_and, f, MonoidHom.mk'_apply, ofAdd_eq_one, funext_iff, Pi.zero_apply]
    refine forall_congr' fun i => ?_
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have hs : Function.Surjective f := fun y => by
    obtain ⟨v, hv, e⟩ := FormDecomposition.ab_surjOn₂_atEveryPrime (S.M l) fun i => ((y.toAdd i).val : ℤ_[p])
    refine ⟨⟨v, hv⟩, ?_⟩
    haveI : NeZero (p ^ S.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    simp only [f, MonoidHom.mk'_apply, e, map_natCast, ZMod.natCast_zmod_val]
    rfl
  haveI : NeZero (p ^ S.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [Subgroup.relIndex, hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top, pow_mul]
  simp

theorem relIndex_succ_zero_eq_pow_mul₃_atEveryPrime (l : ℕ) :
    (S.V (l + 1)).relIndex (S.V 0) = p ^ (S.k l * (S.M l).h) * (S.V l).relIndex (S.V 0) := by
  rw [← relIndex_succ_eq_pow₃_atEveryPrime, Subgroup.relIndex_mul_relIndex _ _ _ (stepChain_subgroup_succ_le_atEveryPrime S l) (stepChain_subgroup_le_zero_atEveryPrime S l)]

theorem pow_sum_le_relIndex₃_atEveryPrime (l : ℕ) : p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [relIndex_succ_zero_eq_pow_mul₃_atEveryPrime, Finset.sum_range_succ, pow_add, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.le_mul_of_pos_right _ (by simp [ModAtEveryPrime.h]))) ih

theorem levelMatricesCocycle_of_in₂_atEveryPrime (hI : InAtEveryPrime p) : LevelMatricesCocycleAtEveryPrime p := by
  intro X A S l
  refine ⟨fun e he e' he' => levelMatrix_cocycle_atEveryPrime S l he he', fun v hv => levelMatrix_inl₂_atEveryPrime S l hv,
    fun e he => ⟨levelMatrix_succ_iota_atEveryPrime S l he, levelMatrix_entry_algebraic₄_atEveryPrime S l he, nv_apply_iota0_atEveryPrime S l he, nv_succ_apply_iota_atEveryPrime S l he⟩, exists_open_levelMatrix_eq_one₃_atEveryPrime S l,
    inl_mem_E0_iff₂_atEveryPrime S, stepChain_subgroup_succ_le_atEveryPrime S l, stepChain_subgroup_le_zero_atEveryPrime S l, (S.M l).ex.1, fun v hv w hw => ?_, fun v hv v' hv' y => ?_,
    fun y => ?_, relIndex_succ_eq_pow₃_atEveryPrime S l, ?_, ?_, pow_sum_le_relIndex₃_atEveryPrime S l, ?_, ?_, ?_, ?_⟩
  · exact cj_inl_atEveryPrime (A := A) v w ▸ (S.N_eq l _ ((inl_mem_E0_iff₂_atEveryPrime S v).2 hv) w hw).1
  · simp only [ScAtEveryPrime.nF, ScAtEveryPrime.nv, map_mul, levelMatrix_cocycle_atEveryPrime S l ((inl_mem_E0_iff₂_atEveryPrime S v).2 hv) ((inl_mem_E0_iff₂_atEveryPrime S v').2 hv'), gl_inl₂_atEveryPrime,
      galois_one_smul₂, Matrix.mulVec_mulVec]
    rw [← Matrix.map_mul]
    rfl
  · simp only [ScAtEveryPrime.nF, ScAtEveryPrime.nv, levelMatrix_inl₂_atEveryPrime S l (one_mem _)]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  · have h1 := hI.rank X (S.M l)
    have h0 := hI.rank X (S.M 0)
    have h2 := Subgroup.relIndex_mul_index (stepChain_subgroup_le_zero_atEveryPrime S l)
    obtain ⟨t, ht⟩ : ∃ t, 2 * X.g + X.n = t + 2 := ⟨2 * X.g + X.n - 2, by have := X.hyp.2.1.2.1; omega⟩
    rw [ht, mul_add] at h1 h0
    have e1 : (S.M l).R - 1 = (S.M l).V.index * t := by omega
    have e0 : (S.M 0).R - 1 = (S.M 0).V.index * t := by omega
    rw [e1, e0, ← h2, mul_assoc]
  · refine le_trans ?_ (pow_sum_le_relIndex₃_atEveryPrime S l)
    have : l ≤ ∑ i ∈ Finset.range l, S.k i := by
      simpa using Finset.card_nsmul_le_sum (Finset.range l) S.k 1 fun i _ => S.kpos i
    exact this.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  · induction l with
    | zero => exact Function.injective_id
    | succ l ih => exact (S.s l).ι.injective.comp ih
  · induction l with
    | zero => exact fun _ => rfl
    | succ l ih => exact fun c => ((S.s l).φ_norm _).trans (ih c)
  · induction l with
    | zero => exact fun _ => rfl
    | succ l ih => exact fun c => (congrArg (S.s l).φ (ih c)).trans ((S.s l).mapCompEmbedding c)
  · induction l with
    | zero => exact fun _ => rfl
    | succ l ih => exact fun c => (congrArg (S.s l).φ (ih c)).trans ((S.s l).φ_θ _)

end

end AbsoluteGrothendieck.W77.NormBoundLevels
