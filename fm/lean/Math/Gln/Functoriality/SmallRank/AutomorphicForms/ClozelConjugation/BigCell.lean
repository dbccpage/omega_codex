import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitaryBaseChange.UClH
variable {n d : ℕ}

theorem exists_lu_row_of_det_toBlock_ne_zero (g : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) (h : (g.toBlock (· < k) (· < k)).det ≠ 0) :
    ∃ y : Fin n → ℂ, (∀ i, k < i → y i = 0) ∧ y k = 1 ∧ ∀ j, j < k → ∑ i, y i * g i j = 0 := by
  let G := g.toBlock (· < k) (· < k)
  let r : {j // j < k} → ℂ := fun j => g k j.1
  let x := r ᵥ* G⁻¹
  have hx : x ᵥ* G = r := by
    simp only [x]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]
  refine ⟨fun i => if h : i < k then - x ⟨i, h⟩ else if i = k then 1 else 0, ?_, ?_, ?_⟩
  · intro i hi
    simp [not_lt.2 hi.le, hi.ne']
  · simp
  · intro j hj
    rw [← Fintype.sum_subtype_add_sum_subtype (· < k)]
    have h1 : ∑ i : {i // i < k}, (if h : i.1 < k then - x ⟨i.1, h⟩ else if i.1 = k then 1 else 0) * g i.1 j
        = - r ⟨j, hj⟩ := by
      rw [← hx]
      simp only [Matrix.vecMul, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2, G, Matrix.toBlock]
    have h2 : ∑ i : {i // ¬ i < k}, (if h : i.1 < k then - x ⟨i.1, h⟩ else if i.1 = k then 1 else 0) * g i.1 j
        = g k j := by
      rw [Finset.sum_eq_single (⟨k, lt_irrefl k⟩ : {i // ¬ i < k})]
      · simp
      · intro b _ hb
        have : b.1 ≠ k := fun e => hb (Subtype.ext e)
        simp [b.2, this]
      · simp
    rw [h1, h2]
    simp [r]

def Gd (g : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ k : Fin n, (g.toBlock (· < k) (· < k)).det ≠ 0

theorem lu (g : Matrix (Fin n) (Fin n) ℂ) (h : Gd g) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ, (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ (L * g).BlockTriangular id := by
  choose y h1 h2 h3 using fun k => exists_lu_row_of_det_toBlock_ne_zero g k (h k)
  refine ⟨Matrix.of y, fun i j hij => h1 i j hij, h2, fun i j hij => ?_⟩
  simpa [Matrix.mul_apply] using h3 i j hij

def genericPolynomialMatrix₂ (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) := Matrix.of fun i j => MvPolynomial.X (i, j)

theorem ev_det (g : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (fun p : Fin n × Fin n => g p.1 p.2) (genericPolynomialMatrix₂ n).det = g.det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [genericPolynomialMatrix₂]

theorem ev_min (g : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    MvPolynomial.eval (fun p : Fin n × Fin n => g p.1 p.2) ((genericPolynomialMatrix₂ n).toBlock (· < k) (· < k)).det =
      (g.toBlock (· < k) (· < k)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [genericPolynomialMatrix₂, Matrix.toBlock]

def dP (n : ℕ) : MvPolynomial (Fin n × Fin n) ℂ := (genericPolynomialMatrix₂ n).det * ∏ k : Fin n, ((genericPolynomialMatrix₂ n).toBlock (· < k) (· < k)).det

theorem ev_dP (g : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (fun p : Fin n × Fin n => g p.1 p.2) (dP n) = g.det * ∏ k : Fin n, (g.toBlock (· < k) (· < k)).det := by
  simp only [dP, map_mul, map_prod, ev_det, ev_min]

theorem dP_ne : dP n ≠ 0 := by
  intro h
  have h1 := ev_dP (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [h, map_zero] at h1
  simp at h1

theorem dens {φ : GL (Fin n) ℂ → ℂ} {N : ℕ} {P : MvPolynomial (Fin n × Fin n) ℂ}
    (hP : ∀ g : GL (Fin n) ℂ, φ g * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) P)
    (h0 : ∀ g : GL (Fin n) ℂ, Gd g.val → φ g = 0) (g : GL (Fin n) ℂ) : φ g = 0 := by
  have hz : P * dP n = 0 := by
    refine MvPolynomial.funext fun x => ?_
    let m : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x (i, j)
    have hx : x = fun p => m p.1 p.2 := by ext p; rfl
    rw [map_zero, map_mul, hx, ev_dP]
    by_cases hd : m.det = 0
    · simp [hd]
    by_cases hg : Gd m
    · let u : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero m hd
      have := hP u
      rw [h0 u hg, zero_mul] at this
      have e : (fun p : Fin n × Fin n => u.val p.1 p.2) = fun p => m p.1 p.2 := rfl
      rw [e] at this
      rw [← this, zero_mul]
    · obtain ⟨k, hk⟩ := not_forall.1 hg
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (not_not.1 hk)]
      simp
  have hP0 : P = 0 := (mul_eq_zero.1 hz).resolve_right dP_ne
  have := hP g
  rw [hP0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit)))

def gT (g : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

@[simp] theorem glTranspose_val₂ (g : GL (Fin n) ℂ) : (gT g).val = g.valᵀ := rfl

theorem glTranspose_mul₂ (g h : GL (Fin n) ℂ) : gT (g * h) = gT h * gT g := by
  ext1; simp [Matrix.transpose_mul]

theorem glTranspose_glTranspose₂ (g : GL (Fin n) ℂ) : gT (gT g) = g := by ext1; simp

def trR (ξ : GL (Fin n) ℂ →* Mat d ℂ) : GL (Fin n) ℂ →* Mat d ℂ where
  toFun g := (ξ (gT g))ᵀ
  map_one' := by
    have : gT (1 : GL (Fin n) ℂ) = 1 := by ext1; simp
    simp [this]
  map_mul' g h := by simp [glTranspose_mul₂, Matrix.transpose_mul]

theorem transposeRep_apply (ξ : GL (Fin n) ℂ →* Mat d ℂ) (g) : trR ξ g = (ξ (gT g))ᵀ := rfl

theorem transposeRep_algebraic {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : UnitaryTraceComparison.Wt.Alg ξ) : UnitaryTraceComparison.Wt.Alg (trR ξ) := by
  obtain ⟨N, P, hP⟩ := h
  refine ⟨N, fun i j => MvPolynomial.rename Prod.swap (P j i), fun g i j => ?_⟩
  have := hP (gT g) j i
  rw [MvPolynomial.eval_rename]
  simpa [transposeRep_apply, Function.comp_def, Matrix.det_transpose] using this

theorem transposeRep_irreducible {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : WeilDeligneTheory.Irred ξ) : WeilDeligneTheory.Irred (trR ξ) := by
  refine ⟨h.1, fun U hU => ?_⟩
  by_cases ht : U = ⊤
  · exact Or.inr ht
  left
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 ht)
  let x : Fin d → ℂ := fun i => f (Pi.single i 1)
  have hfx : ∀ u, f u = x ⬝ᵥ u := fun u => by
    conv_lhs => rw [← Finset.univ_sum_single u]
    simp only [map_sum, dotProduct, x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Pi.single i (u i) : Fin d → ℂ) = u i • Pi.single i (1 : ℂ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have hx0 : x ≠ 0 := fun e => hf0 (LinearMap.ext fun u => by simp [hfx, e])
  let R : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {y | ∀ u ∈ U, y ⬝ᵥ u = 0}
      add_mem' := fun ha hb u hu => by simp [add_dotProduct, ha u hu, hb u hu]
      zero_mem' := fun u _ => by simp
      smul_mem' := fun c y hy u hu => by simp [smul_dotProduct, hy u hu] }
  have hR := (h.2 R fun g y hy u hu => by
    have h1 := hy _ (hU (gT g) u hu)
    rw [transposeRep_apply, glTranspose_glTranspose₂, Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm] at h1
    exact h1)
  rcases hR with hR | hR
  · exfalso
    have : x ∈ R := fun u hu => by rw [← hfx]; exact hf hu
    rw [hR] at this
    exact hx0 (by simpa using this)
  · refine eq_bot_iff.2 fun u hu => ?_
    have h1 : ∀ y : Fin d → ℂ, y ⬝ᵥ u = 0 := fun y => (hR.ge Submodule.mem_top : y ∈ R) u hu
    have : u = 0 := dotProduct_eq_zero_iff.1 fun y => by rw [dotProduct_comm]; exact h1 y
    simp [this]

end UnitaryBaseChange.UClH
end
end
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
noncomputable section
namespace UnitaryBaseChange.UClH
variable {n d d' : ℕ}

def lowerUnitriangularGL (L : Matrix (Fin n) (Fin n) ℂ) (h1 : ∀ i j, i < j → L i j = 0) (h2 : ∀ i, L i i = 1) : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero L (by
    rw [Matrix.det_of_isLowerTriangular L (fun i j hij => h1 i j hij)]
    simp [h2])

theorem ex_w {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ w : Fin d → ℂ, w ≠ 0 ∧ ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) →
      w ᵥ* ξ L = w := by
  obtain ⟨c, -, -, -, w, hw0, hw⟩ := UnitaryTraceComparison.Wt.Alg.hw (transposeRep_algebraic h.1) (transposeRep_irreducible h.2.1)
  refine ⟨w, hw0, fun L h1 h2 => ?_⟩
  have := hw (gT L) (fun i j hij => h1 _ _ hij)
  rw [transposeRep_apply, glTranspose_glTranspose₂, Matrix.mulVec_transpose] at this
  simpa [h2] using this

def cf (ξ : GL (Fin n) ℂ →* Mat d ℂ) (w v : Fin d → ℂ) (g : GL (Fin n) ℂ) : ℂ := w ⬝ᵥ (ξ g *ᵥ v)

theorem matrixCoefficient_regular (ξ : GL (Fin n) ℂ →* Mat d ℂ) (h : UnitaryTraceComparison.Wt.Alg ξ) (w v : Fin d → ℂ) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin n × Fin n) ℂ), ∀ g : GL (Fin n) ℂ,
      cf ξ w v g * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) P := by
  obtain ⟨N, P, hP⟩ := h
  refine ⟨N, ∑ i, ∑ j, MvPolynomial.C (w i * v j) * P i j, fun g => ?_⟩
  simp only [cf, dotProduct, Matrix.mulVec, map_sum, map_mul, MvPolynomial.eval_C, ← hP, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matrixCoefficient_bigCell {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} {w v : Fin d → ℂ}
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (hw : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → w ᵥ* ξ L = w)
    (g L : GL (Fin n) ℂ) (h1 : ∀ i j, i < j → L.val i j = 0) (h2 : ∀ i, L.val i i = 1)
    (h3 : (L.val * g.val).BlockTriangular id) :
    cf ξ w v g = (∏ i, (L * g).val i i ^ a i) * (w ⬝ᵥ v) := by
  have e := hv (L * g) h3
  have : cf ξ w v g = w ⬝ᵥ (ξ (L * g) *ᵥ v) := by
    rw [map_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hw L h1 h2]; rfl
  rw [this, e, dotProduct_smul, smul_eq_mul]

theorem ex_L (g : GL (Fin n) ℂ) (h : Gd g.val) : ∃ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) ∧
    (∀ i, L.val i i = 1) ∧ (L.val * g.val).BlockTriangular id := by
  obtain ⟨L, h1, h2, h3⟩ := lu g.val h
  exact ⟨lowerUnitriangularGL L h1 h2, h1, h2, h3⟩

theorem orb_span {Γ : Type} [Group Γ] {ξ : Γ →* Mat d ℂ} (hi : WeilDeligneTheory.Irred ξ) {v : Fin d → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g => ξ g *ᵥ v) = ⊤ := by
  refine (hi.2 _ fun g y hy => ?_).resolve_left fun e => ?_
  · induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * h, by simp [Matrix.mulVec_mulVec]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx
  · have : (ξ 1 *ᵥ v) ∈ Submodule.span ℂ (Set.range fun g => ξ g *ᵥ v) := Submodule.subset_span ⟨1, rfl⟩
    rw [e] at this
    exact hv (by simpa using this)

theorem w_v {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (hA : UnitaryTraceComparison.Wt.Alg ξ) (hi : WeilDeligneTheory.Irred ξ) {w v : Fin d → ℂ}
    (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hv : ∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v)
    (hw : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → w ᵥ* ξ L = w) :
    w ⬝ᵥ v ≠ 0 := by
  intro h0
  obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA w v
  have hz := dens hP fun g hg => by
    obtain ⟨L, h1, h2, h3⟩ := ex_L g hg
    rw [matrixCoefficient_bigCell hv hw g L h1 h2 h3, h0, mul_zero]
  have ht : ∀ y ∈ Submodule.span ℂ (Set.range fun g => ξ g *ᵥ v), w ⬝ᵥ y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hz g
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  rw [orb_span hi hv0] at ht
  exact hw0 (dotProduct_eq_zero_iff.1 fun y => ht y Submodule.mem_top)

theorem ex_coef {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} {ξ' : GL (Fin n) ℂ →* Mat d' ℂ}
    (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a ξ') : ∃ (w v : Fin d → ℂ) (w' v' : Fin d' → ℂ), w ≠ 0 ∧ v ≠ 0 ∧ w' ≠ 0 ∧ v' ≠ 0 ∧
      ∀ g, cf ξ w v g = cf ξ' w' v' g := by
  obtain ⟨w, hw0, hw⟩ := ex_w h
  obtain ⟨w', hw0', hw'⟩ := ex_w h'
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  obtain ⟨hA', hi', v', hv0', hv'⟩ := h'
  have c := w_v hA hi hv0 hw0 hv hw
  have c' := w_v hA' hi' hv0' hw0' hv' hw'
  let u : Fin d → ℂ := (w' ⬝ᵥ v') • w
  let u' : Fin d' → ℂ := (w ⬝ᵥ v) • w'
  refine ⟨u, v, u', v', smul_ne_zero c' hw0, hv0, smul_ne_zero c hw0', hv0', fun g => ?_⟩
  obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA u v
  obtain ⟨N', P', hP'⟩ := matrixCoefficient_regular ξ' hA' u' v'
  have hz := dens (φ := fun g => cf ξ u v g - cf ξ' u' v' g) (N := N + N')
    (P := P * (genericPolynomialMatrix₂ n).det ^ N' - P' * (genericPolynomialMatrix₂ n).det ^ N) (fun g => by
      simp only [map_sub, map_mul, map_pow, ev_det (g.val), ← hP, ← hP']
      ring) (fun g hg => by
      obtain ⟨L, h1, h2, h3⟩ := ex_L g hg
      have hu : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → u ᵥ* ξ L = u :=
        fun L a b => by rw [Matrix.smul_vecMul, hw L a b]
      have hu' : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → (∀ i, L.val i i = 1) → u' ᵥ* ξ' L = u' :=
        fun L a b => by rw [Matrix.smul_vecMul, hw' L a b]
      rw [matrixCoefficient_bigCell hv hu g L h1 h2 h3, matrixCoefficient_bigCell hv' hu' g L h1 h2 h3]
      simp only [u, u', smul_dotProduct, smul_eq_mul]
      ring) g
  exact sub_eq_zero.1 hz

section inter
variable {Γ : Type} [Group Γ]

theorem lc_zero {ξ : Γ →* Mat d ℂ} {ξ' : Γ →* Mat d' ℂ} (hi' : WeilDeligneTheory.Irred ξ') {w v : Fin d → ℂ} {w' v' : Fin d' → ℂ}
    (hw' : w' ≠ 0) (hc : ∀ g, w ⬝ᵥ (ξ g *ᵥ v) = w' ⬝ᵥ (ξ' g *ᵥ v')) (c : Γ →₀ ℂ)
    (h0 : Finsupp.linearCombination ℂ (fun g => ξ g *ᵥ v) c = 0) :
    Finsupp.linearCombination ℂ (fun g => ξ' g *ᵥ v') c = 0 := by
  let R : Submodule ℂ (Fin d' → ℂ) :=
    { carrier := {y | ∀ h, w' ⬝ᵥ (ξ' h *ᵥ y) = 0}
      add_mem' := fun ha hb h => by simp [Matrix.mulVec_add, dotProduct_add, ha h, hb h]
      zero_mem' := fun h => by simp
      smul_mem' := fun c y hy h => by simp [Matrix.mulVec_smul, dotProduct_smul, hy h] }
  have hR : R = ⊥ := (hi'.2 R fun g y hy h => by
    rw [Matrix.mulVec_mulVec, ← map_mul]; exact hy _).resolve_right fun e => hw' (dotProduct_eq_zero_iff.1 fun y => by
      have := (e.ge Submodule.mem_top : y ∈ R) 1
      simpa using this)
  suffices h : Finsupp.linearCombination ℂ (fun g => ξ' g *ᵥ v') c ∈ R by
    rw [hR] at h; simpa using h
  intro h
  let l' : (Fin d' → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => w' ⬝ᵥ (ξ' h *ᵥ y)
      map_add' := by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := by simp [Matrix.mulVec_smul, dotProduct_smul] }
  let l : (Fin d → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => w ⬝ᵥ (ξ h *ᵥ y)
      map_add' := by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := by simp [Matrix.mulVec_smul, dotProduct_smul] }
  have e1 : l' (Finsupp.linearCombination ℂ (fun g => ξ' g *ᵥ v') c) = l (Finsupp.linearCombination ℂ (fun g => ξ g *ᵥ v) c) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    simp only [map_smul, l, l', LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, ← map_mul, hc]
  rw [h0, map_zero] at e1
  exact e1

theorem ex_T {ξ : Γ →* Mat d ℂ} {ξ' : Γ →* Mat d' ℂ} (hi : WeilDeligneTheory.Irred ξ) (hi' : WeilDeligneTheory.Irred ξ') {w v : Fin d → ℂ}
    {w' v' : Fin d' → ℂ} (hv : v ≠ 0) (hw' : w' ≠ 0)
    (hc : ∀ g, w ⬝ᵥ (ξ g *ᵥ v) = w' ⬝ᵥ (ξ' g *ᵥ v')) :
    ∃ T : (Fin d → ℂ) →ₗ[ℂ] (Fin d' → ℂ), ∀ g, T (ξ g *ᵥ v) = ξ' g *ᵥ v' := by
  have hsu : Function.Surjective (Finsupp.linearCombination ℂ (fun g => ξ g *ᵥ v)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact orb_span hi hv
  obtain ⟨s, hs⟩ := (Finsupp.linearCombination ℂ (fun g => ξ g *ᵥ v)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsu)
  refine ⟨(Finsupp.linearCombination ℂ (fun g => ξ' g *ᵥ v')) ∘ₗ s, fun g => ?_⟩
  have h1 := lc_zero hi' hw' hc (s (ξ g *ᵥ v) - Finsupp.single g 1) (by
    rw [map_sub, Finsupp.linearCombination_single, one_smul]
    have := LinearMap.congr_fun hs (ξ g *ᵥ v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this, sub_self])
  rw [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_zero] at h1
  exact h1

theorem iso_of_coef {ξ : Γ →* Mat d ℂ} {ξ' : Γ →* Mat d' ℂ} (hi : WeilDeligneTheory.Irred ξ) (hi' : WeilDeligneTheory.Irred ξ') {w v : Fin d → ℂ}
    {w' v' : Fin d' → ℂ} (hv : v ≠ 0) (hv' : v' ≠ 0) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hc : ∀ g, w ⬝ᵥ (ξ g *ᵥ v) = w' ⬝ᵥ (ξ' g *ᵥ v')) :
    ∃ (T : Matrix (Fin d') (Fin d) ℂ) (T' : Matrix (Fin d) (Fin d') ℂ),
      T * T' = 1 ∧ T' * T = 1 ∧ ∀ g, T * ξ g = ξ' g * T := by
  obtain ⟨A, hA⟩ := ex_T hi hi' hv hw' hc
  obtain ⟨B, hB⟩ := ex_T hi' hi hv' hw fun g => (hc g).symm
  have s1 := orb_span hi hv
  have s2 := orb_span hi' hv'
  have e1 : B ∘ₗ A = LinearMap.id := LinearMap.ext_on_range (v := fun g => ξ g *ᵥ v) s1 fun g => by simp [hA, hB]
  have e2 : A ∘ₗ B = LinearMap.id := LinearMap.ext_on_range (v := fun g => ξ' g *ᵥ v') s2 fun g => by simp [hA, hB]
  refine ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' B, ?_, ?_, fun g => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, e2, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, e1, LinearMap.toMatrix'_id]
  · have e3 : A ∘ₗ (ξ g).mulVecLin = (ξ' g).mulVecLin ∘ₗ A :=
      LinearMap.ext_on_range (v := fun h => ξ h *ᵥ v) s1 fun h => by
        simp [hA, Matrix.mulVec_mulVec, ← map_mul]
    have := congrArg LinearMap.toMatrix' e3
    have e4 : ∀ {m : ℕ} (M : Mat m ℂ), LinearMap.toMatrix' (Matrix.mulVecLin M) = M := fun M => by
      rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, e4, e4] at this

end inter

theorem iso_of_same_highestWeight {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} {ξ' : GL (Fin n) ℂ →* Mat d' ℂ}
    (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a ξ') : ∃ (T : Matrix (Fin d') (Fin d) ℂ) (T' : Matrix (Fin d) (Fin d') ℂ),
      T * T' = 1 ∧ T' * T = 1 ∧ ∀ g, T * ξ g = ξ' g * T := by
  obtain ⟨w, v, w', v', a1, a2, a3, a4, hc⟩ := ex_coef h h'
  exact iso_of_coef h.2.1 h'.2.1 a2 a4 a1 a3 hc

end UnitaryBaseChange.UClH
end
end
