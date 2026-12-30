import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Chains.FormRelations

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase}

theorem inl_cj_eq_conj (e : ArithSemidirectProduct A) (v : X.F) :
    (SemidirectProduct.inl (cj e v) : ArithSemidirectProduct A) = e * SemidirectProduct.inl v * e⁻¹ := by
  ext <;> simp [cj, mul_assoc]

theorem cj_mul_apply (e e' : ArithSemidirectProduct A) (v : X.F) : cj (e * e') v = cj e (cj e' v) := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  simp only [inl_cj_eq_conj, _root_.mul_inv_rev, mul_assoc]

theorem cj_inl_apply (v w : X.F) : cj (SemidirectProduct.inl v : ArithSemidirectProduct A) w = v * w * v⁻¹ := by simp [cj]

theorem gl_inl_eq_one (v : X.F) : gl (SemidirectProduct.inl v : ArithSemidirectProduct A) = 1 := rfl

theorem gl_map_mul (e e' : ArithSemidirectProduct A) : gl (e * e') = gl e * gl e' := rfl

theorem ab_mul_eq_add (M : L0.Mod X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w) = M.ab v + M.ab w :=
  funext fun i => (Dc.isHom_mod_ab_apply M i).2 v hv w hw

theorem ab_one_eq_zero₃ (M : L0.Mod X) : M.ab 1 = 0 := by
  have := ab_mul_eq_add M (one_mem _) (one_mem _)
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem ab_conj_eq (M : L0.Mod X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) : M.ab (v * w * v⁻¹) = M.ab w := by
  have h1 := ab_mul_eq_add M hv (inv_mem hv)
  rw [mul_inv_cancel, ab_one_eq_zero₃] at h1
  rw [ab_mul_eq_add M (mul_mem hv hw) (inv_mem hv), ab_mul_eq_add M hv hw, add_right_comm (M.ab v), ← h1, zero_add]

theorem coeff_eq_of_sum_smul_form_eq {M : L0.Mod X} (z : Pt M) (σ : padicAbsGaloisGroup p) (r r' : Fin (M.d + 1) → ℂ_[p])
    (h : ∀ v ∈ M.V, ∑ j, r j * σ • form (z.c j) (M.ab v) = ∑ j, r' j * σ • form (z.c j) (M.ab v)) : r = r' := by
  have := Dc.coeff_eq_zero_of_form_relation z (fun j => σ⁻¹ • (r j - r' j)) fun v hv => by
    have h1 := congrArg (σ⁻¹ • ·) (sub_eq_zero.2 (h v hv))
    simp only [← Finset.sum_sub_distrib, ← sub_mul, padicAbsGalois_smul_sum, padicAbsGalois_smul_mul₂, padicAbsGalois_inv_smul_smul, padicAbsGalois_smul_zero₂] at h1
    exact h1
  funext j
  have h2 := congrArg (σ • ·) (congrFun this j)
  simp only [padicAbsGalois_smul_inv_smul, Pi.zero_apply, padicAbsGalois_smul_zero₂] at h2
  exact sub_eq_zero.1 h2

variable (S : Sc A)

theorem levelMatrix_eq_of_form_cj (l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ S.E0) (N : Matrix (S.J l) (S.J l) ℂ_[p])
    (h : ∀ v ∈ S.V l, ∀ i, form ((S.z l).c i) ((S.M l).ab (cj e v)) =
      chi p (gl e) * ∑ j, N i j * gl e • form ((S.z l).c j) ((S.M l).ab v)) : S.N l e = N := by
  ext i j
  exact congrFun (coeff_eq_of_sum_smul_form_eq (S.z l) (gl e) (S.N l e i) (N i) fun v hv =>
    mul_left_cancel₀ (chi_absGalois_ne_zero _) (((S.N_eq l e he v hv).2 i).symm.trans (h v hv i))) j

theorem levelMatrix_mul_cocycle (l : ℕ) {e e' : ArithSemidirectProduct A} (he : e ∈ S.E0) (he' : e' ∈ S.E0) :
    S.N l (e * e') = S.N l e * (S.N l e').map fun c => gl e • c := by
  refine levelMatrix_eq_of_form_cj S l (mul_mem he he') _ fun v hv i => ?_
  have h1 := S.N_eq l e' he' v hv
  rw [cj_mul_apply, (S.N_eq l e he _ h1.1).2 i, gl_map_mul, chi_mul_absGalois]
  simp only [h1.2, padicAbsGalois_smul_mul₂, absGalois_smul_chi₂, padicAbsGalois_smul_sum, Matrix.mul_apply, Matrix.map_apply, padicAbsGalois_mul_smul₂,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem chain_V_succ_le (l : ℕ) : S.V (l + 1) ≤ S.V l := fun v hv => (((S.s l).hV v).1 hv).1

theorem chain_V_le_V_zero (l : ℕ) : S.V l ≤ S.V 0 := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact (chain_V_succ_le S l).trans ih

theorem inl_mem_E0_iff (v : X.F) : SemidirectProduct.inl v ∈ S.E0 ↔ v ∈ S.V 0 := by
  rw [S.mem0, gl_inl_eq_one]
  simp

theorem levelMatrix_inl_eq_one (l : ℕ) {v : X.F} (hv : v ∈ S.V l) : S.N l (SemidirectProduct.inl v) = 1 := by
  classical
  refine levelMatrix_eq_of_form_cj S l ((inl_mem_E0_iff S v).2 (chain_V_le_V_zero S l hv)) _ fun w hw i => ?_
  rw [cj_inl_apply, ab_conj_eq _ hv hw, gl_inl_eq_one, chi_one_eq_one]
  simp [Matrix.one_apply, padicAbsGalois_one_smul]

theorem sum_levelMatrix_succ_iota (l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ S.E0) (i : S.J l) {R : Type} [CommRing R] (f : ℂ_[p] →+* R)
    (y : S.J (l + 1) → R) : ∑ j, f (S.N (l + 1) e ((S.s l).ι i) j) * y j =
      ∑ j, f (S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j)) * y ((S.s l).ι j) := by
  classical
  rw [← Finset.sum_map Finset.univ (S.s l).ι fun j => f (S.N (l + 1) e ((S.s l).ι i) j) * y j]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
  rw [S.N_blk l e he _ j (iff_of_true ⟨i, rfl⟩ fun ⟨j', h⟩ => hj (Finset.mem_map.2 ⟨j', Finset.mem_univ _, h⟩)),
    map_zero, zero_mul]

theorem levelMatrix_succ_iota_iota (l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ S.E0) (i j : S.J l) :
    S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j := by
  refine congrFun (coeff_eq_of_sum_smul_form_eq (S.z l) (gl e) (fun j => S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j)) (S.N l e i)
    fun v hv => ?_) j
  have hab : ∀ n : ℕ, (S.M l).ab (v ^ n) = n • (S.M l).ab v := fun n => by
    induction n with
    | zero => simpa using ab_one_eq_zero₃ _
    | succ n ih => rw [pow_succ, ab_mul_eq_add _ (pow_mem hv n) hv, ih, succ_nsmul]
  have hw : v ^ p ^ S.k l ∈ S.V (l + 1) := ((S.s l).hV _).2 ⟨pow_mem hv _, fun i => by rw [hab]; simp⟩
  have h1 := S.N_eq (l + 1) e he _ hw
  have h2 := (S.N_eq l e he _ (pow_mem hv (p ^ S.k l))).2 i
  have h3 := h1.2 ((S.s l).ι i)
  have h4 := sum_levelMatrix_succ_iota S l he i (RingHom.id _) fun j => gl e • form ((S.z (l + 1)).c j) ((S.M (l + 1)).ab (v ^ p ^ S.k l))
  simp only [RingHom.id_apply] at h4
  rw [h4] at h3
  simp only [(S.s l).hc] at h3
  rw [← (S.s l).hπ _ h1.1, ← (S.s l).hπ _ hw, h2] at h3
  have h5 := mul_left_cancel₀ (chi_absGalois_ne_zero _) h3
  have h6 : ∀ j, gl e • form ((S.z l).c j) ((S.M l).ab (v ^ p ^ S.k l)) =
      ((p ^ S.k l : ℕ) : ℂ_[p]) * gl e • form ((S.z l).c j) ((S.M l).ab v) := fun j => by
    have : form ((S.z l).c j) (p ^ S.k l • (S.M l).ab v) = (p ^ S.k l) • form ((S.z l).c j) ((S.M l).ab v) := by
      simp only [form, Pi.smul_apply, map_nsmul, Finset.smul_sum, smul_mul_assoc]
    rw [hab, this, nsmul_eq_mul, padicAbsGalois_smul_mul₂, padicAbsGalois_smul_natCast]
  simp only [h6, mul_left_comm _ ((p ^ S.k l : ℕ) : ℂ_[p]), ← Finset.mul_sum] at h5
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) h5).symm

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Dc
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} (S : Sc A)

theorem nv_succ_iota (l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ S.E0) (y : S.J (l + 1) → S.C 0) (j : S.J l) :
    S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j := by
  have h := sum_levelMatrix_succ_iota S l he j (S.z 0).G.io y
  simp only [levelMatrix_succ_iota_iota S l he] at h
  exact h

theorem nv_iota0 (l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ S.E0) (y : S.J l → S.C 0) (b : S.J 0) :
    S.nv l e y (S.ι0 l b) = y (S.ι0 l b) := by
  induction l with
  | zero => simp [Sc.nv, S.N_zero e he, Sc.ι0]
  | succ l ih => exact (nv_succ_iota S l he y _).trans (ih _)

theorem exists_open_levelMatrix_eq_one (l : ℕ) : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
    ∀ e : ArithSemidirectProduct A, e.left ∈ S.V l → gl e ∈ U → e ∈ S.E0 ∧ S.N l e = 1 := by
  classical
  obtain ⟨U, hU, h⟩ := S.alg l
  refine ⟨U ⊓ S.U0, hU.inter S.U0_open, inf_le_right, fun e h1 h2 => ?_⟩
  have he : e ∈ S.E0 := (S.mem0 e).2 ⟨chain_V_le_V_zero S l h1, h2.2⟩
  refine ⟨he, levelMatrix_eq_of_form_cj S l he _ fun v hv i => ?_⟩
  have h3 := h e.right h2.1 v hv
  rw [cj, ab_conj_eq _ h1 h3.1, h3.2]
  simp [Matrix.one_apply]

theorem levelMatrix_entry_algebraic (l : ℕ) {e : ArithSemidirectProduct A} (he : e ∈ S.E0) (i j : S.J l) :
    ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a := by
  obtain ⟨U, hU, -, h⟩ := exists_open_levelMatrix_eq_one S l
  have hO : IsOpen ((MulAction.stabilizer (padicAbsGaloisGroup p) (S.N l e i j) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    have c1 : Continuous fun u : A.G1 => (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct A).left := by
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr]
      exact continuous_const.mul (A.cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
    have c2 : Continuous fun u : A.G1 => gl (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct A) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    have o : IsOpen {u : A.G1 | (u : padicAbsGaloisGroup p) ∈ U ∧ (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct A).left ∈ S.V l ∧
        gl (e⁻¹ * SemidirectProduct.inr u * e : ArithSemidirectProduct A) ∈ U} :=
      (hU.preimage continuous_subtype_val).inter (((exists_pair_foxDerivationMatrix (S.M l)).1.preimage c1).inter (hU.preimage c2))
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
      ((A.G1_open.isOpenMap_subtype_val _ o).mem_nhds ⟨1, ⟨U.one_mem, ?_, ?_⟩, rfl⟩) ?_)
    · simp
    · simp [gl]
    · rintro _ ⟨u, ⟨h1, h2, h3⟩, rfl⟩
      have a1 := h (SemidirectProduct.inr u) (one_mem _) h1
      have a2 := h _ h2 h3
      have e1 := levelMatrix_mul_cocycle S l a1.1 he
      have e2 := levelMatrix_mul_cocycle S l he a2.1
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, e1, a1.2, a2.2, one_mul,
        Matrix.map_one _ (padicAbsGalois_smul_zero₂ _) (padicAbsGalois_smul_one _), mul_one] at e2
      exact congrFun (congrFun e2 i) j
  obtain ⟨K, -, hK⟩ := Dc.axSenTate_open_subgroup_invariants _ hO
  obtain ⟨a, -, ha⟩ := hK (S.N l e i j) fun u hu => hu
  exact ⟨a, ha⟩

theorem relIndex_V_succ_eq_pow (l : ℕ) : (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) := by
  let f : S.V l →* Multiplicative (Fin (S.M l).h → ZMod (p ^ S.k l)) := MonoidHom.mk'
    (fun v => Multiplicative.ofAdd fun i => PadicInt.toZModPow (S.k l) ((S.M l).ab v i)) fun v w => by
      rw [← ofAdd_add]
      exact congrArg _ (funext fun i => by simp [ab_mul_eq_add _ v.2 w.2])
  have hk : (S.V (l + 1)).subgroupOf (S.V l) = f.ker := by
    ext v
    rw [Subgroup.mem_subgroupOf, (S.s l).hV, MonoidHom.mem_ker]
    simp only [v.2, true_and, f, MonoidHom.mk'_apply, ofAdd_eq_one, funext_iff, Pi.zero_apply]
    refine forall_congr' fun i => ?_
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have hs : Function.Surjective f := fun y => by
    obtain ⟨v, hv, e⟩ := Dc.exists_ab_eq_lattice_element (S.M l) fun i => ((y.toAdd i).val : ℤ_[p])
    refine ⟨⟨v, hv⟩, ?_⟩
    haveI : NeZero (p ^ S.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    simp only [f, MonoidHom.mk'_apply, e, map_natCast, ZMod.natCast_zmod_val]
    rfl
  haveI : NeZero (p ^ S.k l) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [Subgroup.relIndex, hk, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top, pow_mul]
  simp

theorem relIndex_V_succ_zero_eq_mul (l : ℕ) :
    (S.V (l + 1)).relIndex (S.V 0) = p ^ (S.k l * (S.M l).h) * (S.V l).relIndex (S.V 0) := by
  rw [← relIndex_V_succ_eq_pow, Subgroup.relIndex_mul_relIndex _ _ _ (chain_V_succ_le S l) (chain_V_le_V_zero S l)]

theorem pow_sum_le_relIndex_V (l : ℕ) : p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [relIndex_V_succ_zero_eq_mul, Finset.sum_range_succ, pow_add, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.le_mul_of_pos_right _ (by simp [Mod.h]))) ih

theorem levelMatricesCocycle_of_inputs (hI : In p) : LevelMatricesCocycle p := by
  intro X A S l
  refine ⟨fun e he e' he' => levelMatrix_mul_cocycle S l he he', fun v hv => levelMatrix_inl_eq_one S l hv,
    fun e he => ⟨levelMatrix_succ_iota_iota S l he, levelMatrix_entry_algebraic S l he, nv_iota0 S l he, nv_succ_iota S l he⟩, exists_open_levelMatrix_eq_one S l,
    inl_mem_E0_iff S, chain_V_succ_le S l, chain_V_le_V_zero S l, (exists_pair_foxDerivationMatrix (S.M l)).1, fun v hv w hw => ?_, fun v hv v' hv' y => ?_,
    fun y => ?_, relIndex_V_succ_eq_pow S l, ?_, ?_, pow_sum_le_relIndex_V S l, ?_, ?_, ?_, ?_⟩
  · exact cj_inl_apply (A := A) v w ▸ (S.N_eq l _ ((inl_mem_E0_iff S v).2 hv) w hw).1
  · simp only [Sc.nF, Sc.nv, map_mul, levelMatrix_mul_cocycle S l ((inl_mem_E0_iff S v).2 hv) ((inl_mem_E0_iff S v').2 hv'), gl_inl_eq_one,
      padicAbsGalois_one_smul, Matrix.mulVec_mulVec]
    rw [← Matrix.map_mul]
    rfl
  · simp only [Sc.nF, Sc.nv, levelMatrix_inl_eq_one S l (one_mem _)]
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  · have h1 := hI.rank X (S.M l)
    have h0 := hI.rank X (S.M 0)
    have h2 := Subgroup.relIndex_mul_index (chain_V_le_V_zero S l)
    obtain ⟨t, ht⟩ : ∃ t, 2 * X.g + X.n = t + 2 := ⟨2 * X.g + X.n - 2, by have := X.hyp.2.1.1; omega⟩
    rw [ht, mul_add] at h1 h0
    have e1 : (S.M l).R - 1 = (S.M l).V.index * t := by omega
    have e0 : (S.M 0).R - 1 = (S.M 0).V.index * t := by omega
    rw [e1, e0, ← h2, mul_assoc]
  · refine le_trans ?_ (pow_sum_le_relIndex_V S l)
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
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Nl
end
