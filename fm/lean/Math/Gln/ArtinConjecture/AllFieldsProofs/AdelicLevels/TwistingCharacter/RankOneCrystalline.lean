import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.Char1
open PadicHodge
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)}

def d1 (μ : Γ p → (Qp p)ˣ) : LRep p 1 := fun g => Matrix.GeneralLinearGroup.scalar (Fin 1) (μ g)

theorem d1_val (μ : Γ p → (Qp p)ˣ) (g : Γ p) (i j : Fin 1) : (d1 μ g).val i j = μ g := by
  simp [d1, Subsingleton.elim i j]

def dt (ρ : LRep p n) (g : Γ p) : (Qp p)ˣ := Matrix.GeneralLinearGroup.det (ρ g)

theorem isLocalRep_det {ρ : LRep p n} (h : IsRepL H ρ) : IsRepL H (d1 (dt ρ)) :=
  ⟨h.1, fun a ha b hb => by simp only [d1, dt, h.2.1 a ha b hb, map_mul], continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    (continuous_id.matrix_det.comp_continuousOn h.2.2).congr fun g _ => d1_val _ _ i j⟩

theorem isLocalRep_character_mul {μ ν : Γ p → (Qp p)ˣ} (h : IsRepL H (d1 μ)) (k : IsRepL H (d1 ν)) : IsRepL H (d1 (μ * ν)) :=
  ⟨h.1, fun a ha b hb => Units.ext (Matrix.ext fun i j => by
      have e1 := congrArg (fun M : GL (Fin 1) (Qp p) => M.val i j) (h.2.1 a ha b hb)
      have e2 := congrArg (fun M : GL (Fin 1) (Qp p) => M.val i j) (k.2.1 a ha b hb)
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, d1_val] at e1 e2
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, d1_val, Pi.mul_apply, e1, e2]; ring),
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      ((continuousOn_pi.1 (continuousOn_pi.1 h.2.2 i) j).mul (continuousOn_pi.1 (continuousOn_pi.1 k.2.2 i) j)).congr
        fun g _ => by simp [d1_val]⟩

theorem isLocalRep_character_inv {μ : Γ p → (Qp p)ˣ} (h : IsRepL H (d1 μ)) : IsRepL H (d1 μ⁻¹) :=
  ⟨h.1, fun a ha b hb => Units.ext (Matrix.ext fun i j => by
      have e1 := congrArg (fun M : GL (Fin 1) (Qp p) => M.val i j) (h.2.1 a ha b hb)
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, d1_val] at e1
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, d1_val, Pi.inv_apply, Units.val_inv_eq_inv_val, e1,
        mul_inv]),
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      ((continuousOn_pi.1 (continuousOn_pi.1 h.2.2 i) j).inv₀ fun g _ => by simp [d1_val]).congr
        fun g _ => by simp [d1_val]⟩

section Act
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B] {σ : Γ p → B →ₐ[R] B}

theorem act_one_apply (μ : Γ p → (Qp p)ˣ) (g : Γ p) (W : Matrix (Fin 1) (Fin 1) (Qp p ⊗[R] B)) (i j : Fin 1) :
    act σ (d1 μ) g W i j = algebraMap (Qp p) _ (μ g : Qp p) * algClosureTensorMap (σ g) (W i j) := by
  obtain rfl := Fin.fin_one_eq_zero i
  simp [act, Matrix.mul_apply, d1_val, Fin.fin_one_eq_zero j]

theorem act_det (ρ : LRep p n) (g : Γ p) (W : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B)) :
    (act σ ρ g W).det = algebraMap (Qp p) _ (dt ρ g : Qp p) * algClosureTensorMap (σ g) W.det := by
  rw [act, Matrix.det_mul]
  exact congrArg₂ (· * ·) (RingHom.map_det (algebraMap (Qp p) (Qp p ⊗[R] B)) (ρ g).val).symm
    (RingHom.map_det (algClosureTensorMap (σ g)).toRingHom W).symm

def sc {T : Type} [CommRing T] (u : Tˣ) : GL (Fin 1) T := Matrix.GeneralLinearGroup.scalar (Fin 1) u

theorem sc_val {T : Type} [CommRing T] (u : Tˣ) (i j : Fin 1) : (sc u).val i j = u := by
  simp [sc, Subsingleton.elim i j]

theorem adm_det {ρ : LRep p n} (h : Adm σ H ρ) : Adm σ H (d1 (dt ρ)) := by
  obtain ⟨W, hW⟩ := h
  refine ⟨sc (Matrix.GeneralLinearGroup.det W), fun g hg => Matrix.ext fun i j => ?_⟩
  rw [act_one_apply, sc_val]
  exact (act_det ρ g W.val).symm.trans (congrArg Matrix.det (hW g hg))

theorem adm_mul {μ ν : Γ p → (Qp p)ˣ} (h : Adm σ H (d1 μ)) (k : Adm σ H (d1 ν)) : Adm σ H (d1 (μ * ν)) := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨V, hV⟩ := k
  refine ⟨W * V, fun g hg => Matrix.ext fun i j => ?_⟩
  have e1 := congrFun (congrFun (hW g hg) i) j
  have e2 := congrFun (congrFun (hV g hg) i) j
  rw [act_one_apply] at e1 e2 ⊢
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, map_mul, Pi.mul_apply]
  linear_combination algebraMap (Qp p) _ (ν g : Qp p) * algClosureTensorMap (σ g) (V.val 0 0) * e1 + W.val 0 0 * e2

theorem adm_inv {μ : Γ p → (Qp p)ˣ} (h : Adm σ H (d1 μ)) : Adm σ H (d1 μ⁻¹) := by
  obtain ⟨W, hW⟩ := h
  refine ⟨W⁻¹, fun g hg => Matrix.ext fun i j => ?_⟩
  have e1 := congrFun (congrFun (hW g hg) i) j
  rw [act_one_apply] at e1 ⊢
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  have a : W.val 0 0 * (W⁻¹).val 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun W.mul_inv 0) 0
  have b : algClosureTensorMap (σ g) (W.val 0 0) * algClosureTensorMap (σ g) ((W⁻¹).val 0 0) = 1 := by rw [← map_mul, a, map_one]
  have c : algebraMap (Qp p) (Qp p ⊗[R] B) (μ g : Qp p) * algebraMap (Qp p) _ ((μ⁻¹ g : (Qp p)ˣ) : Qp p) = 1 := by
    rw [← map_mul, Pi.inv_apply, Units.mul_inv, map_one]
  linear_combination -(algebraMap (Qp p) (Qp p ⊗[R] B) ((μ⁻¹ g : (Qp p)ˣ) : Qp p) * algClosureTensorMap (σ g) ((W⁻¹).val 0 0)) * a
    - (W⁻¹).val 0 0 * algebraMap (Qp p) (Qp p ⊗[R] B) ((μ⁻¹ g : (Qp p)ˣ) : Qp p) * algClosureTensorMap (σ g) ((W⁻¹).val 0 0) * e1
    + (W⁻¹).val 0 0 * algebraMap (Qp p) (Qp p ⊗[R] B) (μ g : Qp p) * algebraMap (Qp p) (Qp p ⊗[R] B) ((μ⁻¹ g : (Qp p)ˣ) : Qp p) * b
    + (W⁻¹).val 0 0 * c

end Act

theorem crys_det {ρ : LRep p n} (h : Crys H ρ) : Crys H (d1 (dt ρ)) := ⟨isLocalRep_det h.1, adm_det h.2⟩

theorem crys_mul {μ ν : Γ p → (Qp p)ˣ} (h : Crys H (d1 μ)) (k : Crys H (d1 ν)) : Crys H (d1 (μ * ν)) :=
  ⟨isLocalRep_character_mul h.1 k.1, adm_mul h.2 k.2⟩

theorem crys_inv {μ : Γ p → (Qp p)ˣ} (h : Crys H (d1 μ)) : Crys H (d1 μ⁻¹) := ⟨isLocalRep_character_inv h.1, adm_inv h.2⟩

theorem crys_unr {μ : Γ p → (Qp p)ˣ} (h : Crys H (d1 μ)) {K : Subgroup (Γ p)} (o : IsOpen (K : Set (Γ p))) (le : K ≤ H)
    (tr : ∀ g ∈ K, μ g = 1) {g : Γ p} (hg : g ∈ H) (hd : Deg g 0 0) : μ g = 1 := by
  have act1 : ∀ s, act σS (d1 μ) s 1 = (d1 μ s).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) := fun s => by
    rw [act, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  have w : IsWeilDeligneRepOf H (d1 μ) (fun s => (d1 μ s).val) 0 := by
    refine ⟨h.1, K, 1, o, le, fun s m => ?_, ?_, fun s _ a b _ => ?_⟩
    · rw [Units.val_one, act1, d1, tr s m, map_one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    · ext i j
      simp [Matrix.one_apply]
      split <;> simp [Algebra.TensorProduct.one_def, BstMonodromy]
    · rw [Units.val_one, act1, Matrix.map_one _ (Function.iterate_fixed (map_zero _) a) (Function.iterate_fixed (map_one _) a), one_mul,
        Matrix.map_map]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply, Function.comp_apply]
      exact Function.iterate_fixed (AlgHom.commutes _ _) b
  refine Units.ext ?_
  have := congrFun (congrFun (PadicHodge.Z.isWD_eq_one_of_sSt_of_deg_zero w (PadicHodge.semistable_of_crystalline h) hg hd) 0) 0
  simpa [d1_val] using this

theorem N_mul (x y : Qp p ⊗[ℤ_[p]] Bst p) :
    BstMonodromy.baseChange (Qp p) (x * y) = BstMonodromy.baseChange (Qp p) x * y + x * BstMonodromy.baseChange (Qp p) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => simp [add_mul, h, h']; abel
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' h h' => simp only [mul_add, map_add, h, h']; abel
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        ← TensorProduct.tmul_add]
      simp [BstMonodromy, Polynomial.derivative_mul]; ring_nf

theorem N_det (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)) (h : ∀ i j, BstMonodromy.baseChange (Qp p) (M i j) = 0) :
    BstMonodromy.baseChange (Qp p) M.det = 0 := by
  have p1 : ∀ f : Fin n → Qp p ⊗[ℤ_[p]] Bst p, (∀ i, BstMonodromy.baseChange (Qp p) (f i) = 0) →
      ∀ s : Finset (Fin n), BstMonodromy.baseChange (Qp p) (∏ i ∈ s, f i) = 0 := fun f hf s => by
    induction s using Finset.induction_on with
    | empty => simp [Algebra.TensorProduct.one_def, BstMonodromy]
    | insert a s ha e => rw [Finset.prod_insert ha, N_mul, hf, e, zero_mul, mul_zero, add_zero]
  rw [Matrix.det_apply, map_sum]
  exact Finset.sum_eq_zero fun π _ => by rw [Units.smul_def, map_zsmul, p1 _ (fun i => h _ _), smul_zero]

theorem wd_det {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} (h : IsWeilDeligneRepOf H ρ r 0) :
    IsWeilDeligneRepOf H (d1 (dt ρ)) (fun g => Matrix.scalar (Fin 1) (r g).det) 0 := by
  obtain ⟨rp, K, W, o, le, fix', mon, eq'⟩ := h
  refine ⟨isLocalRep_det rp, K, sc (Matrix.GeneralLinearGroup.det W), o, le, fun g hg => Matrix.ext fun i j => ?_, ?_,
    fun g hg a b hd => Matrix.ext fun i j => ?_⟩
  · rw [act_one_apply, sc_val]
    exact (act_det ρ g W.val).symm.trans (congrArg Matrix.det (fix' g hg))
  · ext i j
    rw [Matrix.map_zero _ (map_zero _), mul_zero, Matrix.map_apply, Matrix.zero_apply, sc_val]
    refine N_det W.val fun k l => ?_
    have := congrFun (congrFun mon k) l
    simpa using this
  · obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    have it : ∀ (m : ℕ) (M : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)),
        (algClosureTensorMap (φS (p := p)))^[m] M.det = (M.map (algClosureTensorMap (φS (p := p)))^[m]).det := fun m M => by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ', ← Matrix.map_map]
                     exact RingHom.map_det (algClosureTensorMap (φS (p := p))).toRingHom _
    beta_reduce
    rw [Matrix.map_apply, act_one_apply, sc_val, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.map_apply,
      sc_val, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    refine ((congrArg _ (act_det ρ g W.val).symm).trans (it b _)).trans ?_
    rw [eq' g hg a b hd, Matrix.det_mul]
    exact congrArg₂ (· * ·) (it a _).symm (RingHom.map_det (algebraMap (Qp p) _) (r g)).symm

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.Char1
