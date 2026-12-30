import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.InertUnramifiedVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n : ℕ}

def θ : Q.x.K := (exists_trace Q).choose
theorem θ_le : ‖θ Q‖ ≤ 1 := (exists_trace Q).choose_spec.1
theorem θ_tr : θ Q + Q.σ (θ Q) = 1 := (exists_trace Q).choose_spec.2

theorem cAt_ex (z : Q.x.K) : ∃ b, Q.e.f b = (z - θ Q * (z + Q.σ z)) / (2 * Q.δv) :=
  anti Q _ (by rw [map_sub, map_mul, map_add, σσ]; linear_combination -(z + Q.σ z) * θ_tr Q)

def cAt (z : Q.x.K) : Q.y.K := (cAt_ex Q z).choose
theorem cAt_spec (z : Q.x.K) : Q.e.f (cAt Q z) = (z - θ Q * (z + Q.σ z)) / (2 * Q.δv) :=
  (cAt_ex Q z).choose_spec

def X (b : Tri n → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := adjugate (Q.unipotentQuotientRepresentative b) * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b)
def P (b : Tri n → Q.y.K) (p : Tri n) : Q.x.K := X Q b p.1.1 p.1.2 + 2 * Q.δv * Q.e.f (b p)
def c (b : Tri n → Q.y.K) (p : Tri n) : Q.y.K := cAt Q (P Q b p)
def len (p : Tri n) : ℕ := p.1.2.val - p.1.1.val

theorem deltaUnitriangular_apply (b : Tri n → Q.y.K) (i j : Fin n) : Q.unipotentQuotientRepresentative b i j =
    if i = j then 1 else if h : i < j then Q.δv * Q.e.f (b ⟨(i, j), h⟩) else 0 := rfl

theorem deltaUnitriangular_blockTriangular (b : Tri n → Q.y.K) : (Q.unipotentQuotientRepresentative b).BlockTriangular id := fun i j (h : j < i) => by
  rw [deltaUnitriangular_apply, if_neg h.ne', dif_neg h.not_gt]

theorem det_deltaUnitriangular (b : Tri n → Q.y.K) : (Q.unipotentQuotientRepresentative b).det = 1 := by
  rw [det_of_upperTriangular (deltaUnitriangular_blockTriangular Q b)]
  exact Finset.prod_eq_one fun i _ => by rw [deltaUnitriangular_apply, if_pos rfl]

theorem conjMatrix_apply (M : Matrix (Fin n) (Fin n) Q.x.K) (i j : Fin n) : Q.entrywiseConjugate M i j = Q.σ (M i j) := rfl
theorem conjMatrix_mul₄ (M N : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (M * N) = Q.entrywiseConjugate M * Q.entrywiseConjugate N :=
  map_mul (Q.σ.toRingHom.mapMatrix) M N
theorem conjMatrix_one₄ : Q.entrywiseConjugate (1 : Matrix (Fin n) (Fin n) Q.x.K) = 1 :=
  map_one (Q.σ.toRingHom.mapMatrix)
theorem conjMatrix_conjMatrix (M : Matrix (Fin n) (Fin n) Q.x.K) : Q.entrywiseConjugate (Q.entrywiseConjugate M) = M :=
  Matrix.ext fun i j => σσ Q _

theorem pU_mul_X_eq_barM_pU (b : Tri n → Q.y.K) : Q.unipotentQuotientRepresentative b * X Q b = Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b) := by
  rw [X, ← Matrix.mul_assoc, mul_adjugate, det_deltaUnitriangular, one_smul, Matrix.one_mul]

theorem X_inv (b : Tri n → Q.y.K) : X Q b = (Q.unipotentQuotientRepresentative b)⁻¹ * Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b) := by
  rw [X, inv_def, det_deltaUnitriangular, Ring.inverse_one, one_smul]

theorem X_tri (b : Tri n → Q.y.K) : (X Q b).BlockTriangular id := by
  have hi : IsUnit (Q.unipotentQuotientRepresentative b).det := by rw [det_deltaUnitriangular]; exact isUnit_one
  haveI := (Q.unipotentQuotientRepresentative b).invertibleOfIsUnitDet hi
  rw [X_inv]
  refine (blockTriangular_inv_of_blockTriangular (deltaUnitriangular_blockTriangular Q b)).mul fun i j h => ?_
  rw [conjMatrix_apply, deltaUnitriangular_blockTriangular Q b h, map_zero]

theorem unipotentOrbit_mul_conjMatrix_eq_one (b : Tri n → Q.y.K) : X Q b * Q.entrywiseConjugate (X Q b) = 1 := by
  have hb := congrArg Q.entrywiseConjugate (pU_mul_X_eq_barM_pU Q b)
  rw [conjMatrix_mul₄, conjMatrix_conjMatrix] at hb
  rw [X, Matrix.mul_assoc]
  change adjugate (Q.unipotentQuotientRepresentative b) * (Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b) * Q.entrywiseConjugate (X Q b)) = 1
  rw [hb, adjugate_mul, det_deltaUnitriangular, one_smul]

theorem X_diag (b : Tri n → Q.y.K) (i : Fin n) : X Q b i i = 1 := by
  have h := congrFun (congrFun (pU_mul_X_eq_barM_pU Q b) i) i
  rw [Matrix.mul_apply, Finset.sum_eq_single i, conjMatrix_apply, deltaUnitriangular_apply, if_pos rfl, map_one, one_mul] at h
  · exact h
  · intro t _ ht
    rcases lt_or_gt_of_ne ht with l | l
    · rw [deltaUnitriangular_blockTriangular Q b l, zero_mul]
    · rw [X_tri Q b l, mul_zero]
  · simp

theorem mul_split (A B : Matrix (Fin n) (Fin n) Q.x.K) (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (hA1 : ∀ i, A i i = 1) (hB1 : ∀ i, B i i = 1) (p : Tri n) :
    (A * B) p.1.1 p.1.2 = A p.1.1 p.1.2 + B p.1.1 p.1.2 +
      ∑ t ∈ Finset.Ioo p.1.1 p.1.2, A p.1.1 t * B t p.1.2 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij : i < j := hij
  have hs : ∑ t ∈ Finset.Icc i j, A i t * B t j = ∑ t, A i t * B t j :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with l | l
      · rw [hA (i := i) (j := t) l, zero_mul]
      · rw [hB (i := t) (j := j) l, mul_zero]
  rw [Matrix.mul_apply, ← hs, ← Finset.Ico_insert_right hij.le, Finset.sum_insert (by simp),
    ← Finset.Ioo_insert_left hij, Finset.sum_insert (by simp), hA1, hB1]
  ring

theorem X_rec (b : Tri n → Q.y.K) (p : Tri n) :
    P Q b p = -∑ t ∈ Finset.Ioo p.1.1 p.1.2, Q.unipotentQuotientRepresentative b p.1.1 t * X Q b t p.1.2 := by
  have h := congrFun (congrFun (pU_mul_X_eq_barM_pU Q b) p.1.1) p.1.2
  rw [mul_split Q _ _ (deltaUnitriangular_blockTriangular Q b) (X_tri Q b) (fun i => by rw [deltaUnitriangular_apply, if_pos rfl]) (X_diag Q b) p,
    conjMatrix_apply, deltaUnitriangular_apply, if_neg p.2.ne, dif_pos p.2, map_mul, σδ, σe] at h
  unfold P
  linear_combination h

theorem trace_rec (b : Tri n → Q.y.K) (p : Tri n) : P Q b p + Q.σ (P Q b p) =
    -∑ t ∈ Finset.Ioo p.1.1 p.1.2, X Q b p.1.1 t * Q.σ (X Q b t p.1.2) := by
  have h := congrFun (congrFun (unipotentOrbit_mul_conjMatrix_eq_one Q b) p.1.1) p.1.2
  rw [mul_split Q _ _ (X_tri Q b) (fun i j h => by rw [conjMatrix_apply, X_tri Q b h, map_zero]) (X_diag Q b)
      (fun i => by rw [conjMatrix_apply, X_diag, map_one]) p, Matrix.one_apply_ne p.2.ne] at h
  simp only [conjMatrix_apply] at h
  simp only [P, map_add, map_mul, map_ofNat, σδ, σe]
  linear_combination h

theorem X_loc : ∀ (L : ℕ) (a b : Tri n → Q.y.K) (p : Tri n), len p = L →
    (∀ q, len q < len p → a q = b q) → P Q a p = P Q b p := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro a b p hp h
    rw [X_rec, X_rec]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 ht
    have l1 : len (⟨(p.1.1, t), h1⟩ : Tri n) < len p := by
      simp only [len]; have := p.2; omega
    have l2 : len (⟨(t, p.1.2), h2⟩ : Tri n) < len p := by
      simp only [len]; have := p.2; omega
    have e := ih _ (hp ▸ l2) a b ⟨(t, p.1.2), h2⟩ rfl fun q hq => h q (hq.trans l2)
    simp only [P, h _ l2] at e
    rw [deltaUnitriangular_apply, deltaUnitriangular_apply, if_neg h1.ne, if_neg h1.ne, dif_pos h1, dif_pos h1, h _ l1, add_right_cancel e]

theorem c_loc (a b : Tri n → Q.y.K) (p : Tri n) (h : ∀ q, len q < len p → a q = b q) : c Q a p = c Q b p := by
  rw [c, c, X_loc Q _ a b p rfl h]

theorem c_adj (b : Tri n → Q.y.K) (p : Tri n) (h : p.1.1.val + 1 = p.1.2.val) : c Q b p = 0 := by
  have e : P Q b p = 0 := by
    rw [X_rec, Finset.sum_eq_zero, neg_zero]
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 ht
    omega
  apply Q.e.f.injective
  rw [c, cAt_spec, e]
  simp

theorem X_eq (b : Tri n → Q.y.K) (p : Tri n) : X Q b p.1.1 p.1.2 =
    -(2 * Q.δv * Q.e.f (b p - c Q b p)) + θ Q * (P Q b p + Q.σ (P Q b p)) := by
  rw [map_sub, mul_sub, c, cAt_spec, mul_div_cancel₀ _ (two_δ_ne Q), P]
  ring

theorem cont_cAt {T : Type} [TopologicalSpace T] (f : T → Q.x.K) (hf : Continuous f) :
    Continuous fun t => cAt Q (f t) := by
  have he : Continuous fun t => Q.e.f (cAt Q (f t)) := by
    simp only [cAt_spec]
    exact (hf.sub (continuous_const.mul (hf.add (Q.cont.comp hf)))).div_const _
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have e : ∀ s, ‖cAt Q (f s) - cAt Q (f t)‖ = Real.sqrt ‖Q.e.f (cAt Q (f s)) - Q.e.f (cAt Q (f t))‖ := fun s => by
    rw [← map_sub, norm_e, Real.sqrt_sq (norm_nonneg _)]
  simp only [e]
  have := (Real.continuous_sqrt.comp ((he.sub (continuous_const (y := Q.e.f (cAt Q (f t))))).norm)).tendsto t
  simpa [Function.comp_def, Pi.sub_apply] using this

theorem cont_c : Continuous (c Q (n := n)) := by
  refine continuous_pi fun p => ?_
  have hU : Continuous fun b : Tri n → Q.y.K => Q.unipotentQuotientRepresentative b := by
    refine continuous_matrix fun i j => ?_
    simp only [deltaUnitriangular_apply]
    split_ifs with h1 h2
    · exact continuous_const
    · exact continuous_const.mul (Q.e.cont.comp (continuous_apply _))
    · exact continuous_const
  have hB : Continuous fun b : Tri n → Q.y.K => Q.entrywiseConjugate (Q.unipotentQuotientRepresentative b) :=
    continuous_matrix fun i j => Q.cont.comp (hU.matrix_elem i j)
  have hX : Continuous fun b : Tri n → Q.y.K => X Q b := hU.matrix_adjugate.matrix_mul hB
  exact cont_cAt Q _ ((hX.matrix_elem _ _).add (continuous_const.mul (Q.e.cont.comp (continuous_apply p))))

end ArtinGaloisProofs.InertUnramifiedVector
