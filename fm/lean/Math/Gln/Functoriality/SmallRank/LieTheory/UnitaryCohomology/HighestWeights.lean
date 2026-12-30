import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.CochainCoefficients
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsHighestWeight
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsPrincipalSeries
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.MatrixCoefficientDerivatives
import Gln.Functoriality.SmallRank.LieTheory.UnitaryCohomology.Statement
section
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : Type} [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
def rk (r : ι → ℝ) (a : ι) : ℕ := (Finset.univ.filter fun b => r b < r a).card
theorem rk_lt_of {r : ι → ℝ} {a b : ι} (h : r a < r b) : rk r a < rk r b := by
  refine Finset.card_lt_card ⟨fun c hc => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc.trans h
  · have := hs (show a ∈ _ by simp [h])
    simp at this
theorem rk_inj {r : ι → ℝ} (hr : Function.Injective r) : Function.Injective (rk r) := fun a b h => by
  rcases lt_trichotomy (r a) (r b) with e | e | e
  · exact absurd h (rk_lt_of e).ne
  · exact hr e
  · exact absurd h.symm (rk_lt_of e).ne
theorem rk_lt (r : ι → ℝ) (a : ι) : rk r a < Fintype.card ι :=
  Finset.card_lt_univ_of_notMem (x := a) (by simp)
def rkE {r : ι → ℝ} (hr : Function.Injective r) : ι ≃ Fin (Fintype.card ι) :=
  Equiv.ofBijective (fun a => ⟨rk r a, rk_lt r a⟩)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => rk_inj hr (by simpa using h), by simp⟩)
@[simp] theorem rankEquiv_val {r : ι → ℝ} (hr : Function.Injective r) (a : ι) : ((rkE hr a : Fin _) : ℕ) = rk r a := rfl
def rho (r : ι → ℝ) (a : ι) : ℝ := (rk r a : ℝ) - ((Fintype.card ι : ℝ) - 1) / 2
def em (w : Coef δ lam) : Matrix ι ι (Matrix δ δ ℂ) := Matrix.of fun a b => -(w.ξ (single a b 1))ᵀ
theorem glRelations_em (w : Coef δ lam) : UnitaryBaseChange.Wt.SatisfiesGlRelations (em w) := fun x y a b => by
  have h := w.br (single a b 1) (single x y 1)
  have e : (single a b 1 * single x y 1 - single x y 1 * single a b 1 : Matrix ι ι ℂ) =
      (if b = x then single a y 1 else 0) - (if y = a then single x b 1 else 0) := by
    by_cases f : b = x <;> by_cases g : y = a <;> simp [f, g, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
  rw [e, map_sub] at h
  have h' := congrArg Matrix.transpose h
  simp only [em, Matrix.of_apply, neg_mul_neg, ← Matrix.transpose_mul]
  rw [← Matrix.transpose_sub, ← h']
  have f' : x = b ↔ b = x := eq_comm
  by_cases f : b = x <;> by_cases g : y = a <;> simp [f, f', g, Matrix.transpose_sub] <;> abel
theorem em_adj (w : Coef δ lam) (a b : ι) : (em w a b)ᴴ = em w b a := by
  have := w.adj a b
  simp only [em, Matrix.of_apply, Matrix.conjTranspose_neg]
  rw [← this]; ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ : Type} [Fintype ν] [LinearOrder ν] [Fintype κ]
theorem ad_uniq (B : PB sg ν κ) {X : Matrix ι ι ℂ} {A A' : Matrix ν ν ℂ}
    (h : ∀ j, X * B.Y j - B.Y j * X = ∑ i, A i j • B.Y i) (h' : ∀ j, X * B.Y j - B.Y j * X = ∑ i, A' i j • B.Y i) :
    A = A' := by
  ext i j
  have := Fintype.linearIndependent_iff.1 B.indep (fun i => A i j - A' i j)
    (by simp only [sub_smul, Finset.sum_sub_distrib, ← h j, ← h' j, sub_self]) i
  exact sub_eq_zero.1 this
def cA (B : PB sg ν κ) (x : κ → ℂ) : Matrix ν ν ℂ := ∑ t, x t • (B.c t).map Complex.ofReal
theorem cA_apply₂ (B : PB sg ν κ) (x : κ → ℂ) (i j) : cA B x i j = ∑ t, x t * (B.c t i j : ℂ) := by
  simp [cA, Matrix.sum_apply]
theorem commutator_sum_X_Y_eq_sum_cA (B : PB sg ν κ) (x : κ → ℂ) (j) :
    (∑ t, x t • B.X t) * B.Y j - B.Y j * (∑ t, x t • B.X t) = ∑ i, cA B x i j • B.Y i := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub,
    B.brXY, cA_apply₂, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_smul]
theorem adY_eq_cA_choose (B : PB sg ν κ) {a b : ι} (h : sg a = sg b) :
    adY B a b = cA B (Classical.choose (B.spanX a b h)) := by
  simp [adY, h, cA]
theorem commutator_single_eq_sum_adY (B : PB sg ν κ) {a b : ι} (h : sg a = sg b) (j) :
    single a b 1 * B.Y j - B.Y j * single a b 1 = ∑ i, adY B a b i j • B.Y i := by
  have e := Classical.choose_spec (B.spanX a b h)
  rw [adY_eq_cA_choose B h, ← commutator_sum_X_Y_eq_sum_cA, ← e]
theorem adY_eq_cA_of_eq_sum (B : PB sg ν κ) {a b : ι} (h : sg a = sg b) {x : κ → ℂ} (hx : single a b 1 = ∑ t, x t • B.X t) :
    adY B a b = cA B x :=
  ad_uniq B (commutator_single_eq_sum_adY B h) (fun j => by rw [hx]; exact commutator_sum_X_Y_eq_sum_cA B x j)
theorem adY_commutator (B : PB sg ν κ) {a b c d : ι} (h : sg a = sg b) (h' : sg c = sg d) :
    adY B a b * adY B c d - adY B c d * adY B a b =
      (if b = c then adY B a d else 0) - (if d = a then adY B c b else 0) := by
  set X : Matrix ι ι ℂ := single a b 1
  set X' : Matrix ι ι ℂ := single c d 1
  have s1 : ∀ j, X * B.Y j - B.Y j * X = ∑ i, adY B a b i j • B.Y i := commutator_single_eq_sum_adY B h
  have s2 : ∀ j, X' * B.Y j - B.Y j * X' = ∑ i, adY B c d i j • B.Y i := commutator_single_eq_sum_adY B h'
  have e : X * X' - X' * X = (if b = c then single a d 1 else 0) - (if d = a then single c b 1 else 0) := by
    have f' : c = b ↔ b = c := eq_comm
    by_cases f : b = c <;> by_cases g : d = a <;> simp [X, X', f, g, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
  refine ad_uniq B (X := X * X' - X' * X) (fun j => ?_) (fun j => ?_)
  · have t : (X * X' - X' * X) * B.Y j - B.Y j * (X * X' - X' * X) =
        X * (X' * B.Y j - B.Y j * X') - (X' * B.Y j - B.Y j * X') * X -
          (X' * (X * B.Y j - B.Y j * X) - (X * B.Y j - B.Y j * X) * X') := by noncomm_ring
    rw [t, s2 j, s1 j]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, s1, s2]
    simp only [Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1 <;> (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm])
  · rw [e]
    have hb : b = c → sg a = sg d := fun f => by rw [h, f, h']
    have hd : d = a → sg c = sg b := fun f => by rw [h', f, h]
    by_cases f : b = c <;> by_cases g : d = a
    · simp only [f, g, if_true, sub_mul, mul_sub, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
      subst f g
      rw [← commutator_single_eq_sum_adY B (hb rfl) j, ← commutator_single_eq_sum_adY B (hd rfl) j]
      abel
    · simp only [f, g, if_true, if_false, sub_zero, Matrix.zero_apply]
      subst f
      exact commutator_single_eq_sum_adY B (hb rfl) j
    · simp only [f, g, if_true, if_false, zero_sub, mul_neg, neg_mul, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
      subst g
      rw [← commutator_single_eq_sum_adY B (hd rfl) j]
      abel
    · simp [f, g]
theorem adY_conjTranspose (B : PB sg ν κ) {a b : ι} (h : sg a = sg b) : (adY B a b)ᴴ = adY B b a := by
  obtain ⟨x, hx⟩ := B.spanX a b h
  have e : (single b a 1 : Matrix ι ι ℂ) = ∑ t, (-starRingEnd ℂ (x t)) • B.X t := by
    have := congrArg Matrix.conjTranspose hx
    rw [Matrix.conjTranspose_single, star_one, Matrix.conjTranspose_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.conjTranspose_smul, B.X_skew]; simp
  rw [adY_eq_cA_of_eq_sum B h hx, adY_eq_cA_of_eq_sum B h.symm e]
  ext i j
  have anti : ∀ t, B.c t j i = -B.c t i j := fun t => by
    have := congrFun (congrFun (B.c_anti t) i) j
    simpa using this
  simp only [Matrix.conjTranspose_apply, cA_apply₂, star_sum, star_mul', anti]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp
theorem X_exp (B : PB sg ν κ) (t : κ) :
    B.X t = ∑ a, ∑ b, if sg a = sg b then B.X t a b • (single a b 1 : Matrix ι ι ℂ) else 0 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (B.X t)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · ext i j; simp [Matrix.single_apply]
  · rw [B.X_k t a b h]; simp
theorem c_exp (B : PB sg ν κ) (t : κ) :
    (B.c t).map Complex.ofReal = ∑ a, ∑ b, if sg a = sg b then B.X t a b • adY B a b else 0 := by
  refine ad_uniq B (X := B.X t) (fun j => ?_) (fun j => ?_)
  · simpa using B.brXY t j
  · conv_lhs => rw [X_exp B t]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_apply, Finset.sum_smul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, commutator_single_eq_sum_adY B h, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    · simp
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ δ : Type} [Fintype ν] [LinearOrder ν]
  [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem dLam_add (a b : Matrix ν ν ℂ) : dLam (a + b) = dLam a + dLam b := by
  simp [dLam, add_smul, Finset.sum_add_distrib]
theorem dLam_smul (c : ℂ) (a : Matrix ν ν ℂ) : dLam (c • a) = c • dLam a := by
  simp [dLam, Finset.smul_sum, mul_smul]
theorem dLam_map (f : ℂ →+* ℂ) (a : Matrix ν ν ℂ) : (dLam a).map f = dLam (a.map f) := by
  ext P Q
  simp only [dLam, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := congrFun (congrFun (Matrix.map_mul (L := eps ℂ i) (M := (eps ℂ j)ᵀ) (f := f)) P) Q
  rw [Matrix.map_apply] at this
  rw [this, Matrix.transpose_map, eps_map, eps_map]
theorem dLam_star (a : Matrix ν ν ℂ) : (dLam a)ᴴ = dLam aᴴ := by
  have : ∀ b : Matrix (Finset ν) (Finset ν) ℂ, bᴴ = bᵀ.map (starRingEnd ℂ) := fun b => by ext; simp [Matrix.conjTranspose_apply]
  have h2 : aᴴ = aᵀ.map (starRingEnd ℂ) := by ext; simp [Matrix.conjTranspose_apply]
  rw [this, ← dLam_transpose, dLam_map, h2]
def kL (ν δ : Type) [Fintype ν] [LinearOrder ν] [Fintype δ] [DecidableEq δ] :
    Matrix δ δ ℂ →ₗ[ℂ] Matrix (Finset ν × δ) (Finset ν × δ) ℂ where
  toFun y := (1 : Matrix (Finset ν) (Finset ν) ℂ) ⊗ₖ y
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_smul' _ _ := by simp [Matrix.kronecker_smul]
def kR (ν δ : Type) [Fintype ν] [LinearOrder ν] [Fintype δ] [DecidableEq δ] :
    Matrix ν ν ℂ →ₗ[ℂ] Matrix (Finset ν × δ) (Finset ν × δ) ℂ where
  toFun a := dLam a ⊗ₖ (1 : Matrix δ δ ℂ)
  map_add' _ _ := by rw [dLam_add, Matrix.add_kronecker]
  map_smul' _ _ := by simp [dLam_smul, Matrix.smul_kronecker]
def ExteriorTensorActionMatrix (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) : Matrix (Finset ν × δ) (Finset ν × δ) ℂ :=
  kL ν δ (w.ξ (single a b 1)) + kR ν δ (adY B a b)
def ExteriorTensorActionMatrix₂ (B : PB sg ν κ) (w : Coef δ lam) (t : κ) : Matrix (Finset ν × δ) (Finset ν × δ) ℂ :=
  kL ν δ (w.ξ (B.X t)) + kR ν δ ((B.c t).map Complex.ofReal)
theorem NU_eq_toLin_neg_transpose (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) : CochainCoefficientAction B w a b = Matrix.toLin' (-(ExteriorTensorActionMatrix B w a b)ᵀ) := rfl
theorem k_comm (x : Matrix δ δ ℂ) (A : Matrix ν ν ℂ) : kL ν δ x * kR ν δ A = kR ν δ A * kL ν δ x := by
  simp only [kL, kR, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
theorem kL_mul_kL (x y : Matrix δ δ ℂ) : kL ν δ x * kL ν δ y = kL ν δ (x * y) := by
  simp only [kL, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, one_mul]
theorem kR_commutator (A A' : Matrix ν ν ℂ) : kR ν δ A * kR ν δ A' - kR ν δ A' * kR ν δ A = kR ν δ (A * A' - A' * A) := by
  simp only [kR, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, one_mul, ← dLam_commutator]
  ext p q; simp [Matrix.sub_apply, Matrix.kroneckerMap_apply, sub_mul]
theorem xi_single_commutator (w : Coef δ lam) (a b c d : ι) :
    w.ξ (single a b 1) * w.ξ (single c d 1) - w.ξ (single c d 1) * w.ξ (single a b 1) =
      (if b = c then w.ξ (single a d 1) else 0) - (if d = a then w.ξ (single c b 1) else 0) := by
  rw [← w.br]
  have f' : c = b ↔ b = c := eq_comm
  by_cases f : b = c <;> by_cases g : d = a <;>
    simp [f, g, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
theorem exteriorTensorActionMatrix_commutator (B : PB sg ν κ) (w : Coef δ lam) {a b c d : ι} (h : sg a = sg b) (h' : sg c = sg d) :
    ExteriorTensorActionMatrix B w a b * ExteriorTensorActionMatrix B w c d - ExteriorTensorActionMatrix B w c d * ExteriorTensorActionMatrix B w a b =
      (if b = c then ExteriorTensorActionMatrix B w a d else 0) - (if d = a then ExteriorTensorActionMatrix B w c b else 0) := by
  have e : ExteriorTensorActionMatrix B w a b * ExteriorTensorActionMatrix B w c d - ExteriorTensorActionMatrix B w c d * ExteriorTensorActionMatrix B w a b =
      kL ν δ (w.ξ (single a b 1) * w.ξ (single c d 1) - w.ξ (single c d 1) * w.ξ (single a b 1)) +
      kR ν δ (adY B a b * adY B c d - adY B c d * adY B a b) := by
    rw [← kR_commutator, map_sub, ← kL_mul_kL, ← kL_mul_kL]
    simp only [ExteriorTensorActionMatrix, add_mul, mul_add, k_comm]
    abel
  rw [e, xi_single_commutator, adY_commutator B h h']
  by_cases f : b = c <;> by_cases g : d = a <;> simp [f, g, ExteriorTensorActionMatrix] <;> abel
theorem Gm_star (B : PB sg ν κ) (w : Coef δ lam) {a b : ι} (h : sg a = sg b) : (ExteriorTensorActionMatrix B w a b)ᴴ = ExteriorTensorActionMatrix B w b a := by
  simp only [ExteriorTensorActionMatrix, kL, kR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, w.adj, dLam_star, adY_conjTranspose B h]
theorem X_xi (B : PB sg ν κ) (w : Coef δ lam) (t : κ) : w.ξ (B.X t) =
    ∑ a, ∑ b, if sg a = sg b then B.X t a b • w.ξ (single a b 1) else 0 := by
  conv_lhs => rw [X_exp B t]
  simp only [map_sum, apply_ite, map_smul, map_zero]
theorem Gt_exp (B : PB sg ν κ) (w : Coef δ lam) (t : κ) :
    ExteriorTensorActionMatrix₂ B w t = ∑ a, ∑ b, if sg a = sg b then B.X t a b • ExteriorTensorActionMatrix B w a b else 0 := by
  rw [ExteriorTensorActionMatrix₂, X_xi, c_exp]
  simp only [map_sum, apply_ite (kL ν δ), apply_ite (kR ν δ), map_smul, map_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [ExteriorTensorActionMatrix, smul_add]
theorem Gm_of (B : PB sg ν κ) (w : Coef δ lam) {a b : ι} (h : sg a = sg b) {x : κ → ℂ}
    (hx : single a b 1 = ∑ t, x t • B.X t) : ExteriorTensorActionMatrix B w a b = ∑ t, x t • ExteriorTensorActionMatrix₂ B w t := by
  have e1 : w.ξ (single a b 1) = ∑ t, x t • w.ξ (B.X t) := by rw [hx, map_sum]; simp
  rw [ExteriorTensorActionMatrix, adY_eq_cA_of_eq_sum B h hx, e1, cA]
  simp only [map_sum, map_smul, ExteriorTensorActionMatrix₂, smul_add, Finset.sum_add_distrib]
theorem isCompactInvariantCochain_iff {V : Type} [AddCommGroup V] [Module ℂ V] (M : UnitaryGKModule sg V) (B : PB sg ν κ) (w : Coef δ lam)
    (c : Finset ν × δ → V) :
    IsCompactInvariantCochain M B w c ↔ ∀ t p, M.L (B.X t) (c p) + ∑ q, ExteriorTensorActionMatrix₂ B w t p q • c q = 0 := by
  have e : ∀ t p, (matrixTensorOperator (1 : Matrix (Finset ν × δ) (Finset ν × δ) ℂ) (M.L (B.X t)) c +
      matrixTensorOperator ((1 : Matrix (Finset ν) (Finset ν) ℂ) ⊗ₖ w.ξ (B.X t) +
        dLam ((B.c t).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 c) p =
      M.L (B.X t) (c p) + ∑ q, ExteriorTensorActionMatrix₂ B w t p q • c q := fun t p => by
    simp [matrixTensorOperator, Matrix.one_apply, ExteriorTensorActionMatrix₂, kL, kR]
  constructor
  · intro h t p
    rw [← e, h t]; rfl
  · intro h t
    funext p
    rw [e, h t p]; rfl
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {V ν κ δ : Type} [AddCommGroup V] [Module ℂ V]
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem NU_apply (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) (x : Finset ν × δ → ℂ) (q) :
    CochainCoefficientAction B w a b x q = -∑ p, ExteriorTensorActionMatrix B w a b p q * x p := by
  simp [NU_eq_toLin_neg_transpose, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
theorem compact_relations_NU (B : PB sg ν κ) (w : Coef δ lam) : CompactGlRelations sg (CochainCoefficientAction B w) := fun a b c d h h' => by
  have key : ∀ M M' : Matrix (Finset ν × δ) (Finset ν × δ) ℂ,
      (Matrix.toLin' M : End ℂ _) * Matrix.toLin' M' = Matrix.toLin' (M * M') := fun M M' => (Matrix.toLin'_mul M M').symm
  have e : ∀ G G' : Matrix (Finset ν × δ) (Finset ν × δ) ℂ, (-Gᵀ) * (-G'ᵀ) - (-G'ᵀ) * (-Gᵀ) = -(G * G' - G' * G)ᵀ :=
    fun G G' => by simp [Matrix.transpose_sub, Matrix.transpose_mul]
  simp only [NU_eq_toLin_neg_transpose, key]
  rw [← map_sub, e, exteriorTensorActionMatrix_commutator B w h h']
  by_cases f : b = c <;> by_cases g : d = a <;> simp [f, g, Matrix.transpose_sub, map_sub, map_neg]
  abel
theorem ipU_apply₂ {J : Type} [Fintype J] (x y : J → ℂ) : ipU J x y = star x ⬝ᵥ y := rfl
theorem posDef_ipU (J : Type) [Fintype J] : LocalHarmonicAnalysis.PD (ipU J) := by
  refine ⟨fun x hx => ?_, fun x y => ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
    rw [ipU_apply₂]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    have t : ∀ q, 0 ≤ (star (x q) * x q).re := fun q => by
      simp [Complex.mul_re]; nlinarith [sq_nonneg (x q).re, sq_nonneg (x q).im]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun q _ => t q) (Finset.mem_univ p))
    have : 0 < Complex.normSq (x p) := Complex.normSq_pos.2 hp
    simp only [Complex.normSq_apply] at this
    simp [Complex.mul_re]; nlinarith
  · simp only [ipU_apply₂, dotProduct, Pi.star_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [mul_comm]
theorem c1_ad (B : PB sg ν κ) (w : Coef δ lam) : IsCompactAdjoint sg (ipU _) (CochainCoefficientAction B w) := fun a b h x y => by
  have e : (-(ExteriorTensorActionMatrix B w a b)ᵀ)ᴴ = -(ExteriorTensorActionMatrix B w b a)ᵀ := by
    rw [← Gm_star B w h]; ext p q; simp [Matrix.conjTranspose_apply]
  simp only [NU_eq_toLin_neg_transpose, ipU_apply₂, Matrix.toLin'_apply]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, e]
theorem c1_of {M : UnitaryGKModule sg V} {B : PB sg ν κ} {w : Coef δ lam} {c : Finset ν × δ → V} (hc : IsCompactInvariantCochain M B w c) {a b : ι}
    (h : sg a = sg b) (x : Finset ν × δ → ℂ) :
    ∑ p, CochainCoefficientAction B w a b x p • c p = M.L (single a b 1) (∑ p, x p • c p) := by
  obtain ⟨f, hf⟩ := B.spanX a b h
  have hc' := (isCompactInvariantCochain_iff M B w c).1 hc
  have key : ∀ q, ∑ p, ExteriorTensorActionMatrix B w a b q p • c p = -M.L (single a b 1) (c q) := fun q => by
    rw [hf, map_sum, Gm_of B w h hf]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mul_smul, ← Finset.smul_sum, ← smul_neg]
    rw [eq_neg_of_add_eq_zero_right (hc' t q)]
  simp only [NU_apply, neg_smul, Finset.sum_smul, Finset.sum_neg_distrib, map_sum, map_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [smul_comm (ExteriorTensorActionMatrix B w a b _ _), ← Finset.smul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [key q]; simp
theorem c1_map {M : UnitaryGKModule sg V} {B : PB sg ν κ} {w : Coef δ lam} (φ : (Finset ν × δ → ℂ) →ₗ[ℂ] V)
    (hφ : ∀ a b, sg a = sg b → ∀ x, φ (CochainCoefficientAction B w a b x) = M.L (single a b 1) (φ x)) :
    IsCompactInvariantCochain M B w fun p => φ (Pi.single p 1) := by
  rw [isCompactInvariantCochain_iff]
  intro t p
  have e : ∀ a b, sg a = sg b → M.L (single a b 1) (φ (Pi.single p 1)) = -∑ q, ExteriorTensorActionMatrix B w a b p q • φ (Pi.single q 1) := fun a b h => by
    rw [← hφ a b h]
    have : CochainCoefficientAction B w a b (Pi.single p 1) = -∑ q, ExteriorTensorActionMatrix B w a b p q • (Pi.single q 1 : Finset ν × δ → ℂ) := by
      funext q
      rw [NU_apply]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this]; simp [map_sum]
  have eX : M.L (B.X t) = ∑ a, ∑ b, if sg a = sg b then B.X t a b • M.L (single a b 1) else 0 := by
    conv_lhs => rw [X_exp B t]
    simp only [map_sum, apply_ite, map_smul, map_zero]
  have h1 : M.L (B.X t) (φ (Pi.single p 1)) = ∑ a, ∑ b, if sg a = sg b then
      -(B.X t a b • ∑ q, ExteriorTensorActionMatrix B w a b p q • φ (Pi.single q 1)) else 0 := by
    rw [eX]; simp only [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [LinearMap.smul_apply, e a b h, smul_neg]
    · rfl
  have h2 : ∑ q, ExteriorTensorActionMatrix₂ B w t p q • φ (Pi.single q 1) = ∑ a, ∑ b, if sg a = sg b then
      B.X t a b • ∑ q, ExteriorTensorActionMatrix B w a b p q • φ (Pi.single q 1) else 0 := by
    rw [Gt_exp]; simp only [Matrix.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    · simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs <;> simp
theorem cochainCoefficientsUnitaryModule_holds : CochainCoefficientsUnitaryModule := fun ι _ _ sg V ν κ δ _ _ _ _ _ _ _ lam M B w =>
  ⟨compact_relations_NU B w, c1_ad B w, fun φ h => c1_map φ h, fun _ hc _ _ h x => c1_of hc h x⟩
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ δ : Type}
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
def fq (B : PB sg ν κ) : ν ≃ {p : ι × ι // sg p.1 ≠ sg p.2} := Fintype.equivOfCardEq B.card
def qq (B : PB sg ν κ) (j : ν) : ι × ι := (fq B j).1
theorem sg_qq_fst_ne_snd (B : PB sg ν κ) (j : ν) : sg (qq B j).1 ≠ sg (qq B j).2 := (fq B j).2
theorem qq_injective (B : PB sg ν κ) : Function.Injective (qq B) := fun i j h => (fq B).injective (Subtype.ext h)
theorem exists_qq_eq_of_noncompact (B : PB sg ν κ) {a b : ι} (h : sg a ≠ sg b) : ∃ j, qq B j = (a, b) :=
  ⟨(fq B).symm ⟨(a, b), h⟩, by simp [qq]⟩
def RootVectorMatrix (B : PB sg ν κ) (j : ν) : Matrix ι ι ℂ := single (qq B j).1 (qq B j).2 1
def RootVectorCoordinates (B : PB sg ν κ) : Matrix ν ν ℂ := Matrix.of fun i j => Classical.choose (B.spanY _ _ (sg_qq_fst_ne_snd B j)) i
def CoordinatesInRootVectors (B : PB sg ν κ) : Matrix ν ν ℂ := Matrix.of fun j i => B.Y i (qq B j).1 (qq B j).2
theorem Rt_eq_sum_Zm_smul (B : PB sg ν κ) (j) : RootVectorMatrix B j = ∑ i, RootVectorCoordinates B i j • B.Y i :=
  Classical.choose_spec (B.spanY _ _ (sg_qq_fst_ne_snd B j))
theorem Y_exp (B : PB sg ν κ) (i) : B.Y i = ∑ j, CoordinatesInRootVectors B j i • RootVectorMatrix B j := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RootVectorMatrix, CoordinatesInRootVectors, Matrix.of_apply, Matrix.single_apply]
  by_cases h : sg a = sg b
  · rw [B.Y_p i a b h]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases e : (qq B j).1 = a ∧ (qq B j).2 = b
    · exact absurd (by rw [e.1, e.2]; exact h) (sg_qq_fst_ne_snd B j)
    · simp [e]
  · obtain ⟨j, hj⟩ := exists_qq_eq_of_noncompact B h
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro j' _ hne
      have : ¬((qq B j').1 = a ∧ (qq B j').2 = b) := fun e => hne (qq_injective B (by rw [hj]; exact Prod.ext e.1 e.2))
      simp [this]
    · simp
theorem rootBasisChange_inv_mul_self (B : PB sg ν κ) : RootVectorCoordinates B * CoordinatesInRootVectors B = 1 := by
  ext l i
  have h : ∑ l, ((RootVectorCoordinates B * CoordinatesInRootVectors B) l i - (1 : Matrix ν ν ℂ) l i) • B.Y l = 0 := by
    have e : B.Y i = ∑ l, (RootVectorCoordinates B * CoordinatesInRootVectors B) l i • B.Y l := by
      conv_lhs => rw [Y_exp B i]
      simp only [Rt_eq_sum_Zm_smul, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    simp only [sub_smul, Finset.sum_sub_distrib, ← e, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 B.indep _ h l)
theorem coordinatesInRoot_mul_rootCoordinates_eq_one (B : PB sg ν κ) : CoordinatesInRootVectors B * RootVectorCoordinates B = 1 := mul_eq_one_comm.1 (rootBasisChange_inv_mul_self B)
def AdjointRootBasisMatrix (B : PB sg ν κ) (a b : ι) : Matrix ν ν ℂ := Matrix.of fun m j =>
  (single a b 1 * RootVectorMatrix B j - RootVectorMatrix B j * single a b 1 : Matrix ι ι ℂ) (qq B m).1 (qq B m).2
theorem adjoint_change_of_basis_eq (B : PB sg ν κ) {a b : ι} (h : sg a = sg b) : CoordinatesInRootVectors B * adY B a b * RootVectorCoordinates B = AdjointRootBasisMatrix B a b := by
  ext m j
  have e : (single a b 1 * RootVectorMatrix B j - RootVectorMatrix B j * single a b 1 : Matrix ι ι ℂ) = ∑ i, (adY B a b * RootVectorCoordinates B) i j • B.Y i := by
    rw [Rt_eq_sum_Zm_smul]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, commutator_single_eq_sum_adY B h,
      Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  simp only [AdjointRootBasisMatrix, Matrix.of_apply]
  rw [e, Matrix.mul_assoc]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := CoordinatesInRootVectors B), CoordinatesInRootVectors, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]; rfl
theorem rootBasisChange_mul_adjointAction (B : PB sg ν κ) {a b : ι} (h : sg a = sg b) : CoordinatesInRootVectors B * adY B a b = AdjointRootBasisMatrix B a b * CoordinatesInRootVectors B := by
  rw [← adjoint_change_of_basis_eq B h, Matrix.mul_assoc _ (RootVectorCoordinates B), rootBasisChange_inv_mul_self, Matrix.mul_one]
def transformedExteriorMul (Z : Matrix ν ν ℂ) (j : ν) : Matrix (Finset ν) (Finset ν) ℂ := ∑ i, Z i j • eps ℂ i
theorem dLam_conj {A Z D : Matrix ν ν ℂ} (h : A * Z = Z * D) : dLam A * Lam Z = Lam Z * dLam D := by
  have e1 : ∀ j, Lam Z * eps ℂ j = transformedExteriorMul Z j * Lam Z := fun j => Lam_eps Z j
  have e3 : ∀ j, dLam D * eps ℂ j = eps ℂ j * dLam D + ∑ i, D i j • eps ℂ i := fun j =>
    eq_add_of_sub_eq' (dLam_eps D j)
  have e3' : ∀ k, dLam A * eps ℂ k = eps ℂ k * dLam A + ∑ i, A i k • eps ℂ i := fun j =>
    eq_add_of_sub_eq' (dLam_eps A j)
  have e4 : ∀ j, ∑ k, Z k j • ∑ i, A i k • eps ℂ i = ∑ m, D m j • transformedExteriorMul Z m := fun j => by
    have t : ∀ i, ∑ k, A i k * Z k j = ∑ m, Z i m * D m j := fun i => congrFun (congrFun h i) j
    have l : ∑ k, Z k j • ∑ i, A i k • eps ℂ i = ∑ i, (∑ k, A i k * Z k j) • eps ℂ i := by
      simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [l]
    simp only [t, transformedExteriorMul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have e2 : ∀ j, dLam A * transformedExteriorMul Z j = transformedExteriorMul Z j * dLam A + ∑ m, D m j • transformedExteriorMul Z m := fun j => by
    rw [← e4 j]
    simp only [transformedExteriorMul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, e3', smul_add, Finset.sum_add_distrib]
  have key := ext_eps (dLam A * Lam Z - Lam Z * dLam D) 0 (transformedExteriorMul Z) (fun j => ?_) (by simp) (fun P => ?_)
  · exact sub_eq_zero.1 key
  · have e5 : Lam Z * (dLam D * eps ℂ j) = transformedExteriorMul Z j * Lam Z * dLam D + (∑ m, D m j • transformedExteriorMul Z m) * Lam Z := by
      rw [e3, mul_add, ← mul_assoc, e1]
      congr 1
      simp only [Finset.mul_sum, mul_smul_comm, e1, Finset.sum_mul, smul_mul_assoc]
    have e6 : (dLam A * Lam Z - Lam Z * dLam D) * eps ℂ j = dLam A * (Lam Z * eps ℂ j) - Lam Z * (dLam D * eps ℂ j) := by
      noncomm_ring
    rw [e6, e5, e1, ← mul_assoc, e2]
    noncomm_ring
  · have a1 : (dLam A * Lam Z) P ∅ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun Q _ => ?_
      by_cases q : Q = ∅
      · subst q; rw [ExteriorMultiplicationMatrices.dLam_col]; simp
      · rw [Lam_deg Z Q ∅ (by simpa using q)]; simp
    simp [Matrix.sub_apply, a1, ExteriorMultiplicationMatrices.mul_dLam_col]
def DualActionRootBasisMatrix (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) : Matrix (Finset ν × δ) (Finset ν × δ) ℂ :=
  kL ν δ (-(w.ξ (single a b 1))ᵀ) - kR ν δ (AdjointRootBasisMatrix B a b)ᵀ
def Th (B : PB sg ν κ) (δ : Type) [Fintype δ] [DecidableEq δ] : Matrix (Finset ν × δ) (Finset ν × δ) ℂ :=
  Lam (CoordinatesInRootVectors B)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)
def Th' (B : PB sg ν κ) (δ : Type) [Fintype δ] [DecidableEq δ] : Matrix (Finset ν × δ) (Finset ν × δ) ℂ :=
  Lam (RootVectorCoordinates B)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)
theorem Th_Th' (B : PB sg ν κ) : Th B δ * Th' B δ = 1 := by
  rw [Th, Th', ← Matrix.mul_kronecker_mul, ← Lam_mul, ← Matrix.transpose_mul, rootBasisChange_inv_mul_self, Matrix.transpose_one, Lam_one]
  simp
theorem Th'_Th (B : PB sg ν κ) : Th' B δ * Th B δ = 1 := by
  rw [Th, Th', ← Matrix.mul_kronecker_mul, ← Lam_mul, ← Matrix.transpose_mul, coordinatesInRoot_mul_rootCoordinates_eq_one, Matrix.transpose_one, Lam_one]
  simp
theorem Gm_neg_T (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) :
    -(ExteriorTensorActionMatrix B w a b)ᵀ = kL ν δ (-(w.ξ (single a b 1))ᵀ) - kR ν δ (adY B a b)ᵀ := by
  ext p q
  simp [ExteriorTensorActionMatrix, kL, kR, Matrix.kroneckerMap_apply, dLam_transpose, Matrix.one_apply, eq_comm, sub_eq_add_neg, add_comm]
theorem neg_transpose_mul_rootBasisChange (B : PB sg ν κ) (w : Coef δ lam) {a b : ι} (h : sg a = sg b) :
    -(ExteriorTensorActionMatrix B w a b)ᵀ * Th B δ = Th B δ * DualActionRootBasisMatrix B w a b := by
  have c : (adY B a b)ᵀ * (CoordinatesInRootVectors B)ᵀ = (CoordinatesInRootVectors B)ᵀ * (AdjointRootBasisMatrix B a b)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, rootBasisChange_mul_adjointAction B h]
  have d := dLam_conj c
  rw [Gm_neg_T, DualActionRootBasisMatrix, sub_mul, mul_sub]
  congr 1
  · simp only [kL, Th, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  · simp only [kR, Th, LinearMap.coe_mk, AddHom.coe_mk, ← Matrix.mul_kronecker_mul, one_mul, mul_one, d]
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : Type} [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem dualCoefficientAction_apply (w : Coef δ lam) (a b : ι) (v : δ → ℂ) : dualCoefficientAction w a b v = em w a b *ᵥ v := by
  simp [dualCoefficientAction, em, Matrix.toLin'_apply, Matrix.neg_mulVec]
theorem tr_reindex {ι' B : Type} [Fintype ι'] [DecidableEq ι'] [Ring B] (M : Matrix ι ι B) (e : ι' ≃ ι) (k : ℕ) :
    ((M.submatrix e e) ^ k).trace = (M ^ k).trace := by
  have : ∀ k, (M.submatrix e e) ^ k = (M ^ k).submatrix e e := fun k => by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
    | succ k ih => rw [pow_succ, ih, pow_succ, submatrix_mul_equiv]
  rw [this]
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact e.sum_comp fun i => (M ^ k) i i
def rowFunctional₂ (u : δ → ℂ) : Matrix δ δ ℂ →ₗ[ℂ] (δ → ℂ) where
  toFun X := star u ᵥ* X
  map_add' X Y := Matrix.vecMul_add _ _ _
  map_smul' c X := by simp [Matrix.vecMul_smul]
theorem rowFunctional_apply₂ (u : δ → ℂ) (X) : rowFunctional₂ u X = star u ᵥ* X := rfl
theorem star_em (w : Coef δ lam) (u : δ → ℂ) (a b : ι) : star u ᵥ* em w a b = star (em w b a *ᵥ u) := by
  rw [Matrix.star_mulVec, em_adj]
theorem highestWeight_add_rho_arrangement (w : Coef δ lam) {r : ι → ℝ} (hr : Function.Injective r) {μ : ι → ℝ} {u : δ → ℂ} (u0 : u ≠ 0)
    (hw : Wt (dualCoefficientAction w) μ u) (hh : IsCompactHighestWeight (fun _ => true) r (dualCoefficientAction w) u) :
    (∀ a, ∃ i, ((μ a + rho r a : ℝ) : ℂ) = lam i) ∧ ∑ a, ((μ a + rho r a : ℝ) : ℂ) ^ 2 = ∑ i, lam i ^ 2 := by
  set n := Fintype.card ι with hn
  set e : Fin n ≃ ι := (rkE hr).symm with he
  set l : ι → ℂ := fun a => ((μ a + rho r a : ℝ) : ℂ) with hl
  have rke : ∀ i, rk r (e i) = (i : ℕ) := fun i => by
    have := rankEquiv_val hr (e i); rw [he, Equiv.apply_symm_apply] at this; exact this.symm
  have mono : ∀ i j : Fin n, i < j → r (e i) < r (e j) := fun i j h => by
    by_contra c
    rcases (not_lt.1 c).lt_or_eq with c | c
    · have := rk_lt_of c; rw [rke, rke] at this; exact absurd h (not_lt.2 this.le)
    · have := e.injective (hr c); exact absurd this.symm h.ne
  have gr : UnitaryBaseChange.Wt.SatisfiesGlRelations ((em w).submatrix e e) := fun x y a b => by
    simpa [e.injective.eq_iff] using glRelations_em w (e x) (e y) (e a) (e b)
  have su : star u ≠ 0 := fun h => u0 (by simpa using congrArg star h)
  have key : ∀ k, UnitaryWhittaker.pp lam k = UnitaryWhittaker.pp l k := fun k => by
    have := UnitaryBaseChange.Wt.highestWeight_trace_pow_eq_pp_smul gr (rowFunctional₂ u) (fun i => (μ (e i) : ℂ)) (fun a b x h => ?_) (fun a x => ?_) k 1
    · rw [tr_reindex] at this
      have t := w.inf k
      have t' : ((em w) ^ k).trace = UnitaryWhittaker.pp lam k • (1 : Matrix δ δ ℂ) := t
      rw [t', mul_one, map_smul] at this
      have e2 : (fun a : Fin n => (μ (e a) : ℂ) - AutomorphicRepresentationsGL.rhoB n a) = fun a => l (e a) := by
        funext i
        simp only [AutomorphicRepresentationsGL.rhoB, hl, rho, rke]; push_cast; ring
      rw [e2, UnitaryWhittaker.Hs.perelomovPopov_comp_equiv e l k] at this
      have z : (UnitaryWhittaker.pp lam k - UnitaryWhittaker.pp l k) • rowFunctional₂ u 1 = 0 := by rw [sub_smul, this, sub_self]
      have t1 : rowFunctional₂ u 1 ≠ 0 := by rw [rowFunctional_apply₂, Matrix.vecMul_one]; exact su
      exact sub_eq_zero.1 ((smul_eq_zero.1 z).resolve_right t1)
    · have := hh (e b) (e a) rfl (mono a b h)
      rw [dualCoefficientAction_apply] at this
      simp only [rowFunctional_apply₂, submatrix_apply, ← Matrix.vecMul_vecMul, star_em, this, star_zero, Matrix.zero_vecMul]
    · have := hw (e a)
      rw [dualCoefficientAction_apply] at this
      simp only [rowFunctional_apply₂, submatrix_apply, ← Matrix.vecMul_vecMul, star_em, this]
      simp [Matrix.smul_vecMul]
  have ms := UnitaryBaseChange.Wt.multiset_eq_of_powerSum_eq₃ (fun m => (key m).symm)
  refine ⟨fun a => ?_, ?_⟩
  · have : l a ∈ Finset.univ.val.map lam := by rw [← ms]; exact Multiset.mem_map_of_mem l (Finset.mem_univ a)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    exact ⟨i, hi.symm⟩
  · have e2 := key 2
    rw [pp2, pp2] at e2
    exact (sub_left_inj.1 e2).symm
def IsRaisingStep (T : ι → ℝ) (x z : ι → ℝ) : Prop := ∃ a b, T b < T a ∧ z = x + (Pi.single a 1 - Pi.single b 1)
section raise
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {E : ι → ι → End ℂ W}
theorem wt_step (hE : GlRelations E) {x : ι → ℝ} {u : W} (hu : Wt E x u) {a b : ι} (hab : a ≠ b) :
    Wt E (x + (Pi.single a 1 - Pi.single b 1)) (E a b u) := fun c => by
  have h := LinearMap.congr_fun (hE c c a b) u
  simp only [LinearMap.sub_apply, End.mul_apply, hu c] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  by_cases f : c = a
  · subst f
    have : b ≠ c := hab.symm
    simp [this, hab, add_smul, add_comm]
  · by_cases g : c = b
    · subst g
      simp [f]
      rw [add_smul, Complex.coe_smul, neg_smul, one_smul, add_comm]
    · have f' : a ≠ c := fun h => f h.symm
      have g' : b ≠ c := fun h => g h.symm
      simp [f, g, f', g']
theorem weights_finite (E : ι → ι → End ℂ W) : {z : ι → ℝ | ∃ u : W, u ≠ 0 ∧ Wt E z u}.Finite := by
  refine (Set.Finite.pi (t := fun a => {t : ℝ | (E a a).HasEigenvalue (t : ℂ)}) fun a => ?_).subset fun z ⟨u, u0, hu⟩ => ?_
  · exact (Module.End.finite_hasEigenvalue (E a a)).preimage Complex.ofReal_injective.injOn
  · exact fun a _ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hu a), u0⟩
theorem raise (hE : GlRelations E) (T : ι → ℝ) {x : ι → ℝ} {u : W} (u0 : u ≠ 0) (hu : Wt E x u) :
    ∃ z v, v ≠ 0 ∧ Wt E z v ∧ IsCompactHighestWeight (fun _ => true) T E v ∧ Relation.ReflTransGen (IsRaisingStep T) x z := by
  set R : Set (ι → ℝ) := {z | (∃ v : W, v ≠ 0 ∧ Wt E z v) ∧ Relation.ReflTransGen (IsRaisingStep T) x z}
  have hf : R.Finite := (weights_finite E).subset fun z h => h.1
  obtain ⟨z, ⟨⟨v, v0, hv⟩, hz⟩, hm⟩ := Set.exists_max_image R (fun z => ∑ a, z a * T a) hf ⟨x, ⟨u, u0, hu⟩, .refl⟩
  refine ⟨z, v, v0, hv, fun a b _ hab => ?_, hz⟩
  by_contra c
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
  have := hm (z + (Pi.single a 1 - Pi.single b 1)) ⟨⟨_, c, wt_step hE hv hne⟩, hz.tail ⟨a, b, hab, rfl⟩⟩
  simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  linarith
end raise
theorem sum_mul_le_of_raisingSteps {T f x z : ι → ℝ} (hf : ∀ a b, T b < T a → 0 ≤ f a - f b) (h : Relation.ReflTransGen (IsRaisingStep T) x z) :
    ∑ a, x a * f a ≤ ∑ a, z a * f a := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih =>
    obtain ⟨a, b, hab, rfl⟩ := s
    have := hf a b hab
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
theorem eq_or_sum_mul_add_le_of_raisingSteps {T f x z : ι → ℝ} {k : ℝ} (hk : 0 ≤ k) (hf : ∀ a b, T b < T a → k ≤ f a - f b)
    (h : Relation.ReflTransGen (IsRaisingStep T) x z) : x = z ∨ ∑ a, x a * f a + k ≤ ∑ a, z a * f a := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ s ih =>
    obtain ⟨a, b, hab, rfl⟩ := s
    have := hf a b hab
    right
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rcases ih with rfl | ih <;> linarith
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ δ : Type}
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem single_one_mul_apply₂ (a b : ι) (M : Matrix ι ι ℂ) (x y : ι) :
    ((single a b 1 : Matrix ι ι ℂ) * M) x y = if x = a then M b y else 0 := by
  by_cases h : x = a
  · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]
theorem mul_single_one_apply₂ (a b : ι) (M : Matrix ι ι ℂ) (x y : ι) :
    (M * (single a b 1 : Matrix ι ι ℂ)) x y = if y = b then M x a else 0 := by
  by_cases h : y = b
  · subst h; simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]
theorem Dm_apply₂ (B : PB sg ν κ) (a b : ι) (m j : ν) : AdjointRootBasisMatrix B a b m j =
    (if (qq B m).1 = a ∧ b = (qq B j).1 ∧ (qq B m).2 = (qq B j).2 then 1 else 0) -
    (if (qq B m).2 = b ∧ (qq B m).1 = (qq B j).1 ∧ a = (qq B j).2 then 1 else 0) := by
  simp only [AdjointRootBasisMatrix, Matrix.of_apply, Matrix.sub_apply, single_one_mul_apply₂, mul_single_one_apply₂, RootVectorMatrix, Matrix.single_apply]
  congr 1 <;> (simp only [ite_and]; split_ifs <;> simp_all)
def er (a : ι) (q : ι × ι) : ℝ := (if q.1 = a then 1 else 0) - (if q.2 = a then 1 else 0)
theorem transpose_Dm_self_eq_diagonal (B : PB sg ν κ) (a : ι) : (AdjointRootBasisMatrix B a a)ᵀ = diagonal fun j => ((er a (qq B j) : ℝ) : ℂ) := by
  ext m j
  rw [Matrix.transpose_apply, Dm_apply₂, Matrix.diagonal_apply]
  by_cases h : m = j
  · subst h
    simp only [er, if_true]
    simp [eq_comm (a := a)]
    split_ifs <;> simp
  · have h1 : ¬((qq B j).1 = a ∧ a = (qq B m).1 ∧ (qq B j).2 = (qq B m).2) := fun e =>
      h (qq_injective B (Prod.ext (e.2.1.symm.trans e.1.symm) e.2.2.symm))
    have h2 : ¬((qq B j).2 = a ∧ (qq B j).1 = (qq B m).1 ∧ a = (qq B m).2) := fun e =>
      h (qq_injective B (Prod.ext e.2.1.symm (e.2.2.symm.trans e.1.symm)))
    simp [h, h1, h2]
theorem dLam_diag (e : ν → ℂ) : dLam (diagonal e) = diagonal fun P => ∑ m ∈ P, e m := by
  ext P Q
  simp only [dLam, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, eps_mul_transpose_apply]
  by_cases h : P = Q
  · subst h; simp [Finset.sum_ite_mem, Finset.inter_comm]
  · simp [h]
theorem kron_deg {L : Matrix (Finset ν) (Finset ν) ℂ} (hL : ∀ P Q, P.card ≠ Q.card → L P Q = 0)
    {y : Finset ν × δ → ℂ} {d : ℕ} (hy : ∀ p, p.1.card ≠ d → y p = 0) (p) (hp : p.1.card ≠ d) :
    ((L ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ y) p = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : q.1.card = d
  · simp [Matrix.kroneckerMap_apply, hL p.1 q.1 (by rw [h]; exact hp)]
  · simp [hy q h]
theorem kL_mulVec_apply (x : Matrix δ δ ℂ) (y : Finset ν × δ → ℂ) (P i) :
    (kL ν δ x *ᵥ y) (P, i) = (x *ᵥ fun j => y (P, j)) i := by
  simp only [kL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [ite_mul, Finset.sum_ite_eq]
theorem kR_mulVec_apply (A : Matrix ν ν ℂ) (y : Finset ν × δ → ℂ) (P i) :
    (kR ν δ A *ᵥ y) (P, i) = ∑ Q, dLam A P Q * y (Q, i) := by
  simp only [kR, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp [Finset.sum_ite_eq]
theorem dualActionRootBasisMatrix_eq_conj (B : PB sg ν κ) (w : Coef δ lam) {a b : ι} (h : sg a = sg b) :
    DualActionRootBasisMatrix B w a b = Th' B δ * (-(ExteriorTensorActionMatrix B w a b)ᵀ * Th B δ) := by
  rw [neg_transpose_mul_rootBasisChange B w h, ← Matrix.mul_assoc, Th'_Th, Matrix.one_mul]
theorem cochainCoefficientsWeights_holds : CochainCoefficientsWeights := fun ι _ _ sg ν κ δ _ _ _ _ _ lam B w d y σ y0 hd hw => by
  set y' := Th' B δ *ᵥ y with hy'
  have back : Th B δ *ᵥ y' = y := by rw [hy', Matrix.mulVec_mulVec, Th_Th', Matrix.one_mulVec]
  have nd : ∀ a, DualActionRootBasisMatrix B w a a *ᵥ y' = (σ a : ℂ) • y' := fun a => by
    rw [dualActionRootBasisMatrix_eq_conj B w rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back]
    have : (-(ExteriorTensorActionMatrix B w a a)ᵀ) *ᵥ y = (σ a : ℂ) • y := hw a
    rw [this, Matrix.mulVec_smul]
  have y'0 : y' ≠ 0 := fun h => y0 (by rw [← back, h, Matrix.mulVec_zero])
  have deg : ∀ p, p.1.card ≠ d → y' p = 0 := fun p hp =>
    kron_deg (fun P Q h => Lam_deg _ P Q h) hd p hp
  obtain ⟨⟨P, i0⟩, hp⟩ := Function.ne_iff.1 y'0
  have hP : P.card = d := by
    by_contra c
    exact hp (deg _ c)
  set u : δ → ℂ := fun i => y' (P, i) with hu
  set μ : ι → ℝ := fun a => σ a + ∑ m ∈ P, er a (qq B m) with hμ
  refine ⟨u, μ, P.image fun m => ((qq B m).2, (qq B m).1), Function.ne_iff.2 ⟨i0, hp⟩, fun a => ?_, ?_, ?_, ?_⟩
  · funext i
    have e := congrFun (nd a) (P, i)
    rw [DualActionRootBasisMatrix, Matrix.sub_mulVec, Pi.sub_apply, kL_mulVec_apply, kR_mulVec_apply, transpose_Dm_self_eq_diagonal, dLam_diag] at e
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at e
    rw [dualCoefficientAction_apply]
    have e2 : (em w a a *ᵥ u) i = ((σ a : ℂ) + ∑ m ∈ P, ((er a (qq B m) : ℝ) : ℂ)) * u i := by
      have t : (em w a a *ᵥ u) i = (-(w.ξ (single a a 1))ᵀ *ᵥ fun j => y' (P, j)) i := rfl
      rw [t]
      simp only [hu]
      linear_combination e
    rw [e2]; simp [hμ]
  · rw [Finset.card_image_of_injective _ (fun m m' h => qq_injective B (by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)), hP]
  · intro q hq
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hq
    exact fun h => sg_qq_fst_ne_snd B m h.symm
  · funext a
    have inj : Set.InjOn (fun m => ((qq B m).2, (qq B m).1)) (P : Set ν) := fun m _ m' _ h => qq_injective B (by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
    simp only [Pi.add_apply, hμ, Finset.sum_image inj, er]
    simp only [Finset.sum_sub_distrib]
    ring
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem two_mul_sum_lt_eq_sum_ne_of_symm {r : ι → ℝ} (hr : Function.Injective r) (S : ι → ι → Prop) [DecidableRel S] (hS : ∀ a b, S a b ↔ S b a)
    (h : ι → ι → ℝ) (hh : ∀ a b, h a b = h b a) :
    2 * ∑ a, ∑ b, (if S a b ∧ r b < r a then h a b else 0) = ∑ a, ∑ b, if S a b ∧ a ≠ b then h a b else 0 := by
  have e : ∑ a, ∑ b, (if S a b ∧ r b < r a then h a b else 0) = ∑ a, ∑ b, if S a b ∧ r a < r b then h a b else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hS b a, hh b a]
  rw [two_mul]
  nth_rw 2 [e]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases s : S a b
  · by_cases ab : a = b
    · subst ab; simp
    · rcases lt_or_gt_of_ne (fun e => ab (hr e)) with c | c
      · simp [s, ab, c, c.le, not_lt.2 c.le]
      · simp [s, ab, c, not_lt.2 c.le]
  · simp [s]
theorem tsum_eq {r T : ι → ℝ} (hr : Function.Injective r) (hT : Function.Injective T) (S : ι → ι → Prop) [DecidableRel S]
    (hS : ∀ a b, S a b ↔ S b a) (h : ι → ι → ℝ) (hh : ∀ a b, h a b = h b a) :
    ∑ a, ∑ b, (if S a b ∧ r b < r a then h a b else 0) = ∑ a, ∑ b, if S a b ∧ T b < T a then h a b else 0 := by
  have := two_mul_sum_lt_eq_sum_ne_of_symm hr S hS h hh
  have := two_mul_sum_lt_eq_sum_ne_of_symm hT S hS h hh
  linarith
theorem fk_le_sum_sq_add_sum_abs {r T : ι → ℝ} (hr : Function.Injective r) (hT : Function.Injective T) (sg : ι → Bool) (ν : ι → ℝ) :
    fk sg r ν ≤ ∑ a, ν a ^ 2 + ∑ a, ∑ b, if sg a = sg b ∧ T b < T a then |ν a - ν b| else 0 := by
  rw [fk, ← tsum_eq hr hT (fun a b => sg a = sg b) (fun a b => eq_comm) _ (fun a b => abs_sub_comm _ _)]
  gcongr with a _ b _
  split_ifs
  · exact le_abs_self _
  · exact le_rfl
theorem rk_add (T : ι → ℝ) (hT : Function.Injective T) (a : ι) :
    rk T a + (univ.filter fun b => T a < T b).card + 1 = Fintype.card ι := by
  have : (univ.filter fun b => T b < T a) ∪ (univ.filter fun b => T a < T b) ∪ {a} = univ := by
    ext b
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, iff_true]
    rcases lt_trichotomy (T b) (T a) with c | c | c
    · exact Or.inl (Or.inl c)
    · exact Or.inr (hT c)
    · exact Or.inl (Or.inr c)
  have d1 : Disjoint (univ.filter fun b => T b < T a) (univ.filter fun b => T a < T b) :=
    disjoint_left.2 fun b h1 h2 => by
      simp only [mem_filter, mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
  have d2 : Disjoint ((univ.filter fun b => T b < T a) ∪ (univ.filter fun b => T a < T b)) {a} := by
    refine disjoint_left.2 fun b h1 h2 => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at h1 h2
    subst h2; rcases h1 with h | h <;> exact lt_irrefl _ h
  have c := congrArg Finset.card this
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_singleton, card_univ] at c
  simpa [rk] using c
theorem rho_sum {T : ι → ℝ} (hT : Function.Injective T) (f : ι → ℝ) :
    ∑ a, ∑ b, (if T b < T a then f a - f b else 0) = ∑ a, f a * (2 * rho T a) := by
  have e1 : ∀ a, ∑ b, (if T b < T a then f a else 0) = f a * rk T a := fun a => by
    simp [← Finset.sum_filter, rk, mul_comm]
  have e2 : ∑ a, ∑ b, (if T b < T a then f b else 0) = ∑ b, f b * ((Fintype.card ι : ℝ) - 1 - rk T b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := rk_add T hT b
    have c : ((univ.filter fun a => T b < T a).card : ℝ) = (Fintype.card ι : ℝ) - 1 - rk T b := by
      rw [← this]; push_cast; ring
    simp [← Finset.sum_filter, c, mul_comm]
  have : ∀ a b, (if T b < T a then f a - f b else 0) = (if T b < T a then f a else 0) - (if T b < T a then f b else 0) :=
    fun a b => by split_ifs <;> simp
  have e3 : ∑ a, ∑ b, (if T b < T a then f a - f b else 0) =
      ∑ a, ∑ b, (if T b < T a then f a else 0) - ∑ a, ∑ b, (if T b < T a then f b else 0) := by
    simp only [this, Finset.sum_sub_distrib]
  rw [e3, e2]
  simp only [e1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rho]; ring
theorem rho_gap {T : ι → ℝ} {a b : ι} (h : T b < T a) : 0 < rho T a - rho T b ∧ rho T a - rho T b ≤ Fintype.card ι := by
  have c := rk_lt_of h
  have d := rk_lt T a
  simp only [rho]
  have c' : (rk T b : ℝ) + 1 ≤ rk T a := by exact_mod_cast c
  have d' : (rk T a : ℝ) ≤ Fintype.card ι := by exact_mod_cast d.le
  have e' : (0 : ℝ) ≤ rk T b := by positivity
  constructor <;> linarith
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Pn (sg : ι → Bool) (T : ι → ℝ) : Finset (ι × ι) := univ.filter fun q => sg q.1 ≠ sg q.2 ∧ T q.2 < T q.1
theorem sum_Pn_eq_sum_ite (sg : ι → Bool) (T : ι → ℝ) (f : ι → ι → ℝ) :
    ∑ q ∈ Pn sg T, f q.1 q.2 = ∑ a, ∑ b, if sg a ≠ sg b ∧ T b < T a then f a b else 0 := by
  rw [Pn, Finset.sum_filter, Fintype.sum_prod_type]
theorem split_pos (sg : ι → Bool) (T : ι → ℝ) (f : ι → ι → ℝ) :
    ∑ a, ∑ b, (if T b < T a then f a b else 0) = ∑ a, ∑ b, (if sg a = sg b ∧ T b < T a then f a b else 0) +
      ∑ a, ∑ b, if sg a ≠ sg b ∧ T b < T a then f a b else 0 := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : T b < T a <;> by_cases s : sg a = sg b <;> simp [h, s]
theorem sum_mul_sum_roots_eq_sum_sub (x : ι → ℝ) (S : Finset (ι × ι)) :
    ∑ a, x a * ∑ q ∈ S, ((if q.1 = a then (1 : ℝ) else 0) - (if q.2 = a then 1 else 0)) = ∑ q ∈ S, (x q.1 - x q.2) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [mul_sub, Finset.sum_sub_distrib]
theorem D_dec (P S : Finset (ι × ι)) (g : ι × ι → ℝ) :
    ∑ q ∈ P, g q - ∑ q ∈ S, g q = ∑ q ∈ P \ S, g q + ∑ q ∈ S \ P, -g q := by
  have e1 := Finset.sum_sdiff (f := g) (Finset.inter_subset_left (s₁ := P) (s₂ := S))
  have e2 := Finset.sum_sdiff (f := g) (Finset.inter_subset_left (s₁ := S) (s₂ := P))
  rw [Finset.sdiff_inter_self_left] at e1 e2
  rw [Finset.inter_comm] at e2
  rw [Finset.sum_neg_distrib]
  linarith
theorem sq_bound {f : ι → ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ a b, |f a b| ≤ c) :
    |∑ a, ∑ b, f a b| ≤ (Fintype.card ι : ℝ) ^ 2 * c := by
  calc |∑ a, ∑ b, f a b| ≤ ∑ a : ι, ∑ b : ι, c :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h a b))
    _ = _ := by simp; ring
theorem casimir_inequality_rearranged {sg : ι → Bool} {T r x ww : ι → ℝ} {Λ Wb c0 : ℝ} (hT : Function.Injective T) (hr : Function.Injective r)
    (hx : ∀ a b, T b < T a → x b ≤ x a)
    (hC : Λ - c0 ≤ fk sg r (x + ww) + ∑ a, ∑ b, if sg a ≠ sg b ∧ T a < T b then (x + ww) a - (x + ww) b else 0)
    (hW0 : 0 ≤ Wb) (hW : ∀ a, |ww a| ≤ Wb) :
    Λ ≤ ∑ a, (x a + rho T a) ^ 2 - 2 * (∑ q ∈ Pn sg T, (x q.1 - x q.2) - ∑ a, x a * ww a) + c0 +
      (Fintype.card ι : ℝ) * Wb ^ 2 + 4 * (Fintype.card ι : ℝ) ^ 2 * Wb := by
  set N := (Fintype.card ι : ℝ)
  set ν := x + ww with hν
  have h1 := fk_le_sum_sq_add_sum_abs hr hT sg ν
  set Ac := ∑ a, ∑ b, (if sg a = sg b ∧ T b < T a then x a - x b else 0)
  set Wc := ∑ a, ∑ b, (if sg a = sg b ∧ T b < T a then |ww a - ww b| else 0)
  set An := ∑ a, ∑ b, (if sg a ≠ sg b ∧ T b < T a then x a - x b else 0)
  set Wn := ∑ a, ∑ b, (if sg a ≠ sg b ∧ T b < T a then ww a - ww b else 0)
  have h2 : ∑ a, ∑ b, (if sg a = sg b ∧ T b < T a then |ν a - ν b| else 0) ≤ Ac + Wc := by
    simp only [Ac, Wc, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with h
    · have e : ν a - ν b = (x a - x b) + (ww a - ww b) := by simp [hν]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.2 (hx a b h.2))]
    · simp
  have h3 : ∑ a, ∑ b, (if sg a ≠ sg b ∧ T a < T b then ν a - ν b else 0) = -(An + Wn) := by
    simp only [An, Wn, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : sg a ≠ sg b ∧ T b < T a
    · have h' : sg b ≠ sg a ∧ T b < T a := ⟨h.1.symm, h.2⟩
      simp only [if_pos h, if_pos h', hν, Pi.add_apply]; ring
    · have h' : ¬(sg b ≠ sg a ∧ T b < T a) := fun c => h ⟨c.1.symm, c.2⟩
      simp only [if_neg h, if_neg h']; simp
  have h5 : Ac + An = ∑ a, x a * (2 * rho T a) := by
    rw [← rho_sum hT x, split_pos sg T fun a b => x a - x b]
  have h6 : Wc ≤ N ^ 2 * (2 * Wb) := by
    refine (le_abs_self _).trans (sq_bound (by positivity) fun a b => ?_)
    split_ifs
    · rw [abs_abs]
      refine (abs_sub _ _).trans ?_
      linarith [hW a, hW b]
    · simp; positivity
  have h7 : |Wn| ≤ N ^ 2 * (2 * Wb) := by
    refine sq_bound (by positivity) fun a b => ?_
    split_ifs
    · refine (abs_sub _ _).trans ?_
      linarith [hW a, hW b]
    · simp; positivity
  have h8 : ∑ a, ww a ^ 2 ≤ N * Wb ^ 2 := by
    calc ∑ a, ww a ^ 2 ≤ ∑ a : ι, Wb ^ 2 := Finset.sum_le_sum fun a _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hW a) 2
      _ = _ := by simp [N]
  have h9 : ∑ a, ν a ^ 2 = ∑ a, x a ^ 2 + 2 * ∑ a, x a * ww a + ∑ a, ww a ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp [hν]; ring
  have h10 : ∑ a, (x a + rho T a) ^ 2 = ∑ a, x a ^ 2 + ∑ a, x a * (2 * rho T a) + ∑ a, rho T a ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h11 : 0 ≤ ∑ a, rho T a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h12 : ∑ q ∈ Pn sg T, (x q.1 - x q.2) = An := sum_Pn_eq_sum_ite sg T fun a b => x a - x b
  have h13 := (abs_le.1 h7).1
  rw [h12]
  rw [h3] at hC
  nlinarith
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ δ : Type}
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem two_mul_card_Pn (B : PB sg ν κ) {T : ι → ℝ} (hT : Function.Injective T) : 2 * (Pn sg T).card = Fintype.card ν := by
  have ne : ∀ q : ι × ι, sg q.1 ≠ sg q.2 → T q.1 ≠ T q.2 := fun q h e => h (by rw [hT e])
  have e : Finset.univ.filter (fun q : ι × ι => sg q.1 ≠ sg q.2) = Pn sg T ∪ (Pn sg T).image Prod.swap := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Pn, Prod.exists]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (ne q h) with c | c
      · exact Or.inr ⟨q.2, q.1, ⟨h.symm, c⟩, rfl⟩
      · exact Or.inl ⟨h, c⟩
    · rintro (h | ⟨a, b, h, rfl⟩)
      · exact h.1
      · exact h.1.symm
  have d : Disjoint (Pn sg T) ((Pn sg T).image Prod.swap) := by
    refine Finset.disjoint_left.2 fun q h1 h2 => ?_
    obtain ⟨q', h', rfl⟩ := Finset.mem_image.1 h2
    simp only [Pn, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at h1 h'
    exact lt_asymm h1.2 h'.2
  rw [B.card, Fintype.card_subtype, e, Finset.card_union_of_disjoint d,
    Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
theorem dLam_column_eq_zero {M : Matrix ν ν ℂ} {P0 : Finset ν} (h : ∀ i j, j ∈ P0 → M i j ≠ 0 → i ∈ P0 ∧ i ≠ j) (P : Finset ν) :
    dLam M P P0 = 0 := by
  simp only [dLam, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases m0 : M i j = 0
  · simp [m0]
  rw [Matrix.mul_apply]
  convert mul_zero (M i j)
  refine Finset.sum_eq_zero fun Q _ => ?_
  rw [Matrix.transpose_apply]
  by_cases c : j ∉ Q ∧ P0 = insert j Q
  · have hj : j ∈ P0 := by rw [c.2]; simp
    obtain ⟨hi, ne⟩ := h i j hj m0
    have iQ : i ∈ Q := by
      rw [c.2] at hi
      exact (Finset.mem_insert.1 hi).resolve_left ne
    rw [eps_ap, if_neg (fun e => e.1 iQ)]; simp
  · rw [eps_ap j P0 Q, if_neg c]; simp
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {ν κ δ : Type}
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem neg_sum_noncompactPositivePairs_eq_rn {r : ι → ℝ} (hr : Function.Injective r) (a : ι) : -∑ q ∈ Pn sg (-r), er a q = rn sg r a := by
  have e := sum_Pn_eq_sum_ite sg (-r) fun c d => er a (c, d)
  simp only [Prod.mk.eta] at e
  have F : ∀ c d, (if sg c ≠ sg d ∧ (-r) d < (-r) c then er a (c, d) else 0) =
      (if c = a then (if sg a ≠ sg d ∧ r a < r d then (1 : ℝ) else 0) else 0) -
      (if d = a then (if sg c ≠ sg a ∧ r c < r a then (1 : ℝ) else 0) else 0) := fun c d => by
    simp only [Pi.neg_apply, neg_lt_neg_iff, er]
    by_cases f : c = a <;> by_cases g : d = a
    · subst f; subst g; simp
    · subst f
      have g' : ¬ d = c := g
      by_cases h : sg c ≠ sg d ∧ r c < r d <;> simp [h, g']
    · subst g
      by_cases h : sg c ≠ sg d ∧ r c < r d <;> simp [h, f]
    · simp [f, g]
  have e1 : ∑ c, ∑ d, (if c = a then (if sg a ≠ sg d ∧ r a < r d then (1 : ℝ) else 0) else 0) =
      ∑ d, if sg a ≠ sg d ∧ r a < r d then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]; simp
  have e2 : ∑ c, ∑ d, (if d = a then (if sg c ≠ sg a ∧ r c < r a then (1 : ℝ) else 0) else 0) =
      ∑ c, if sg c ≠ sg a ∧ r c < r a then (1 : ℝ) else 0 := by simp
  rw [e]
  simp only [F, Finset.sum_sub_distrib, e1, e2]
  rw [neg_sub, rn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases s : sg a = sg b
  · simp [s]
  · have s' : sg b ≠ sg a := fun h => s h.symm
    have ne : r a ≠ r b := fun h => s (by rw [hr h])
    rcases lt_or_gt_of_ne ne with c | c
    · simp [s, s', c, not_lt.2 c.le]
    · simp [s, s', c, not_lt.2 c.le]
theorem cochainCoefficientsTopVector_holds : CochainCoefficientsTopVector := fun ι _ _ sg ν κ δ _ _ _ _ _ lam B w r hr u μ u0 hw hh => by
  set P0 := Finset.univ.filter fun m => r (qq B m).1 < r (qq B m).2 with hP0
  set y' : Finset ν × δ → ℂ := fun p => if p.1 = P0 then u p.2 else 0 with hy'
  have hnr : Function.Injective (-r) := fun a b h => hr (neg_injective (by simpa using h))
  have img : P0.image (qq B) = Pn sg (-r) := by
    ext q
    simp only [Finset.mem_image, hP0, Finset.mem_filter, Finset.mem_univ, true_and, Pn, Pi.neg_apply, neg_lt_neg_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨sg_qq_fst_ne_snd B m, hm⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := exists_qq_eq_of_noncompact B h1
      exact ⟨j, by rw [hj]; exact h2, by rw [hj]⟩
  have cardP : 2 * P0.card = Fintype.card ν := by
    rw [← Finset.card_image_of_injective P0 (qq_injective B), img]; exact two_mul_card_Pn B hnr
  have sumP : ∀ a, ∑ m ∈ P0, er a (qq B m) = ∑ q ∈ Pn sg (-r), er a q := fun a => by
    rw [← img, Finset.sum_image fun _ _ _ _ h => qq_injective B h]
  have act : ∀ {a b}, sg a = sg b → CochainCoefficientAction B w a b (Th B δ *ᵥ y') = Th B δ *ᵥ (DualActionRootBasisMatrix B w a b *ᵥ y') := fun {a b} h => by
    rw [NU_eq_toLin_neg_transpose, Matrix.toLin'_apply, Matrix.mulVec_mulVec, neg_transpose_mul_rootBasisChange B w h, ← Matrix.mulVec_mulVec]
  have yP : ∀ P, P = P0 → (fun j => y' (P, j)) = u := fun P h => by funext j; simp [hy', h]
  have yN : ∀ P, P ≠ P0 → (fun j => y' (P, j)) = 0 := fun P h => by funext j; simp [hy', h]
  have nd : ∀ a, DualActionRootBasisMatrix B w a a *ᵥ y' = ((μ + rn sg r) a : ℂ) • y' := fun a => by
    funext ⟨P, i⟩
    rw [DualActionRootBasisMatrix, Matrix.sub_mulVec, Pi.sub_apply, kL_mulVec_apply, kR_mulVec_apply, transpose_Dm_self_eq_diagonal, dLam_diag]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
    by_cases h : P = P0
    · rw [yP P h]
      have e : (-(w.ξ (single a a 1))ᵀ *ᵥ u) = (μ a : ℂ) • u := by
        have := hw a
        rwa [dualCoefficientAction_apply] at this
      have s : ∑ m ∈ P, ((er a (qq B m) : ℝ) : ℂ) = -((rn sg r a : ℝ) : ℂ) := by
        rw [h, ← neg_sum_noncompactPositivePairs_eq_rn hr, ← sumP]; push_cast; simp
      have yv : y' (P, i) = u i := by simp [hy', h]
      rw [e, s, yv]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast; ring
    · have := yN P h
      rw [this]
      have yv : y' (P, i) = 0 := by simp [hy', h]
      simp [yv]
  have back : Th' B δ *ᵥ (Th B δ *ᵥ y') = y' := by rw [Matrix.mulVec_mulVec, Th'_Th, Matrix.one_mulVec]
  refine ⟨Th B δ *ᵥ y', fun e => u0 ?_, fun p hp => ?_, fun a => ?_, fun a b h hlt => ?_⟩
  · rw [e, Matrix.mulVec_zero] at back
    funext i
    have := congrFun back (P0, i)
    simpa [hy'] using this.symm
  · refine kron_deg (d := P0.card) (fun P Q h => Lam_deg _ P Q h) (fun q hq => ?_) p (fun c => hp (by rw [c, cardP]))
    have : q.1 ≠ P0 := fun c => hq (by rw [c])
    simp [hy', this]
  · rw [act rfl, nd, Matrix.mulVec_smul]
  · rw [act h]
    have z : DualActionRootBasisMatrix B w a b *ᵥ y' = 0 := by
      funext ⟨P, i⟩
      rw [DualActionRootBasisMatrix, Matrix.sub_mulVec, Pi.sub_apply, kL_mulVec_apply, kR_mulVec_apply]
      have s1 : (-(w.ξ (single a b 1))ᵀ *ᵥ fun j => y' (P, j)) i = 0 := by
        by_cases hP : P = P0
        · rw [yP P hP]
          have := hh a b h hlt
          rw [dualCoefficientAction_apply] at this
          exact congrFun this i
        · rw [yN P hP]; simp
      have cz : ∀ Q, dLam (AdjointRootBasisMatrix B a b)ᵀ Q P0 = 0 := dLam_column_eq_zero fun i j hj hne => by
        rw [Matrix.transpose_apply, Dm_apply₂] at hne
        have hj' : r (qq B j).1 < r (qq B j).2 := (Finset.mem_filter.1 hj).2
        by_cases c1 : (qq B j).1 = a ∧ b = (qq B i).1 ∧ (qq B j).2 = (qq B i).2
        · refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, fun e => ?_⟩
          · rw [← c1.2.1, ← c1.2.2]
            rw [c1.1] at hj'
            exact hlt.trans hj'
          · subst e
            have : a = b := c1.1.symm.trans c1.2.1.symm
            rw [this] at hlt; exact lt_irrefl _ hlt
        · by_cases c2 : (qq B j).2 = b ∧ (qq B j).1 = (qq B i).1 ∧ a = (qq B i).2
          · refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, fun e => ?_⟩
            · rw [← c2.2.1, ← c2.2.2]
              rw [c2.1] at hj'
              exact hj'.trans hlt
            · subst e
              have : a = b := c2.2.2.trans c2.1
              rw [this] at hlt; exact lt_irrefl _ hlt
          · simp [c1, c2] at hne
      have s2 : ∑ Q, dLam (AdjointRootBasisMatrix B a b)ᵀ P Q * y' (Q, i) = 0 := Finset.sum_eq_zero fun Q _ => by
        by_cases hQ : Q = P0
        · rw [hQ, cz]; simp
        · simp [hy', hQ]
      rw [s1, s2]; simp
    rw [z, Matrix.mulVec_zero]
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {V ν κ δ : Type} [AddCommGroup V] [Module ℂ V]
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
def UnitaryModuleOperator (M : UnitaryGKModule sg V) (a b : ι) : End ℂ V := M.L (single a b 1)
theorem gl_ME (M : UnitaryGKModule sg V) : GlRelations (UnitaryModuleOperator M) := fun a b c d => by
  simp only [UnitaryModuleOperator]
  rw [← M.br]
  have f' : d = a ↔ d = a := Iff.rfl
  have g' : c = b ↔ b = c := eq_comm
  by_cases f : b = c <;> by_cases g : d = a <;>
    simp [f, g, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
theorem casimir_eigenvalue_le (M : UnitaryGKModule sg V) {v : V} (v0 : v ≠ 0) {r : ι → ℝ} (hr : Function.Injective r) {ν' : ι → ℝ}
    (hw : Wt (UnitaryModuleOperator M) ν' v) (hh : IsCompactHighestWeight sg r (UnitaryModuleOperator M) v) {C : ℝ} (hC : CasimirOperator₂ (UnitaryModuleOperator M) v = (C : ℂ) • v) {T : ι → ℝ}
    (hT : Function.Injective T) :
    C ≤ fk sg r ν' + ∑ a, ∑ b, if sg a ≠ sg b ∧ T b < T a then ν' a - ν' b else 0 := by
  set E := UnitaryModuleOperator M with hE
  have gl : GlRelations E := gl_ME M
  have hK : CompactGlRelations sg E := fun a b c d _ _ => gl a b c d
  have n0 : 0 < (M.ip v v).re := M.pd.1 v v0
  have sp : CasimirOperator₂ E v = Om sg E v + ∑ a, ∑ b, if sg a ≠ sg b ∧ a ≠ b then E a b (E b a v) else 0 := by
    simp only [CasimirOperator₂, Om, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases s : sg a = sg b
    · simp [s]
    · have : a ≠ b := fun e => s (by rw [e])
      simp [s, this]
  have hp := sum_pair (E := E) (fun a b => sg a ≠ sg b) (fun a b h => h.symm) hT (fun a b _ ab => by
    simpa using gl a b b a) hw
  rw [hp, Om_eq_smul_of_highestWeight hK hr hw hh] at sp
  have key := congrArg (fun y => (M.ip v y).re) (hC.symm.trans sp)
  simp only [map_add, map_smul, map_sum, Complex.add_re, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul] at key
  have term : ∀ a b, (M.ip v (if sg a ≠ sg b ∧ T b < T a then ((ν' a - ν' b : ℝ) : ℂ) • v + (2 : ℂ) • E b a (E a b v) else 0)).re ≤
      (if sg a ≠ sg b ∧ T b < T a then ν' a - ν' b else 0) * (M.ip v v).re := fun a b => by
    split_ifs with h
    · have e := M.adj a b v (E a b v)
      rw [if_neg h.1, neg_one_mul] at e
      have e' : M.ip v (E b a (E a b v)) = -M.ip (E a b v) (E a b v) := by
        have : M.ip (M.L (single a b 1) v) (E a b v) = -M.ip v (E b a (E a b v)) := e
        rw [show E a b v = M.L (single a b 1) v from rfl] at this ⊢
        rw [this, neg_neg]
      by_cases c : E a b v = 0
      · simp [c]
      · have := M.pd.1 _ c
        simp only [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, e']
        have t : ((2 : ℂ) * -M.ip (E a b v) (E a b v)).re = -2 * (M.ip (E a b v) (E a b v)).re := by simp
        rw [t]; linarith
    · simp
  have b2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => term a b
  simp only [← Finset.sum_mul] at b2
  refine le_of_mul_le_mul_right ?_ n0
  rw [add_mul]
  linarith
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {V ν κ δ : Type} [AddCommGroup V] [Module ℂ V]
  [Fintype ν] [LinearOrder ν] [Fintype κ] [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem perp_ex {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (ip : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (K D : Submodule ℂ U) (hKD : K ≤ D) (hne : K ≠ D) : ∃ y ∈ D, y ≠ 0 ∧ ∀ z ∈ K, ip z y = 0 := by
  by_contra hcon
  push_neg at hcon
  set b := Module.finBasis ℂ K
  set f : D →ₗ[ℂ] (Fin (Module.finrank ℂ K) → ℂ) := LinearMap.pi fun i => (ip (b i : U)) ∘ₗ D.subtype with hf
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun y hy => ?_
    by_contra y0
    obtain ⟨z, hz, c⟩ := hcon y y.2 (fun e => y0 (Subtype.ext e))
    apply c
    have e' : z = ∑ i, b.repr ⟨z, hz⟩ i • (b i : U) := by
      calc z = ((⟨z, hz⟩ : K) : U) := rfl
        _ = ((∑ i, b.repr ⟨z, hz⟩ i • b i : K) : U) := by rw [b.sum_repr]
        _ = _ := by simp only [AddSubmonoidClass.coe_finset_sum, Submodule.coe_smul]
    rw [e']
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hy i
    simp only [hf, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply, Pi.zero_apply] at this
    rw [this]; simp
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_fin_fun] at le
  exact hne (Submodule.eq_of_le_of_finrank_le hKD le)
theorem Gm_deg (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) {p q : Finset ν × δ} (h : p.1.card ≠ q.1.card) :
    ExteriorTensorActionMatrix B w a b p q = 0 := by
  have ne : p.1 ≠ q.1 := fun e => h (by rw [e])
  simp [ExteriorTensorActionMatrix, kL, kR, Matrix.kroneckerMap_apply, Matrix.one_apply, ne, dLam_deg _ _ _ h]
theorem nu_deg (B : PB sg ν κ) (w : Coef δ lam) (a b : ι) {y : Finset ν × δ → ℂ} {d : ℕ}
    (hy : ∀ p, p.1.card ≠ d → y p = 0) (q) (hq : q.1.card ≠ d) : CochainCoefficientAction B w a b y q = 0 := by
  rw [NU_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h : p.1.card = d
  · rw [Gm_deg B w a b (by rw [h]; exact hq.symm)]; simp
  · rw [hy p h]; simp
theorem ex_y {M : UnitaryGKModule sg V} {B : PB sg ν κ} {w : Coef δ lam} {c : Finset ν × δ → V} (hc : IsCompactInvariantCochain M B w c)
    (p0 : Finset ν × δ) (hp : c p0 ≠ 0) {r : ι → ℝ} (hr : Function.Injective r) :
    ∃ (y : Finset ν × δ → ℂ) (v : V) (σ : ι → ℝ), y ≠ 0 ∧ (∀ p, p.1.card ≠ p0.1.card → y p = 0) ∧ Wt (CochainCoefficientAction B w) σ y ∧
      v ≠ 0 ∧ Wt (UnitaryModuleOperator M) σ v ∧ IsCompactHighestWeight sg r (UnitaryModuleOperator M) v := by
  set d := p0.1.card
  set φ := Fintype.linearCombination ℂ c with hφ'
  have φap : ∀ x, φ x = ∑ p, x p • c p := fun x => Fintype.linearCombination_apply ℂ c x
  have hφ : ∀ a b, sg a = sg b → ∀ x, φ (CochainCoefficientAction B w a b x) = UnitaryModuleOperator M a b (φ x) := fun a b h x => by
    rw [φap, φap]; exact c1_of hc h x
  let D : Submodule ℂ (Finset ν × δ → ℂ) :=
    { carrier := {y | ∀ p, p.1.card ≠ d → y p = 0}
      add_mem' := fun {a b} ha hb p hp => by simp [ha p hp, hb p hp]
      zero_mem' := fun p _ => rfl
      smul_mem' := fun s a ha p hp => by simp [ha p hp] }
  let K : Submodule ℂ (Finset ν × δ → ℂ) := D ⊓ LinearMap.ker φ
  have hne : K ≠ D := fun e => by
    have m : (Pi.single p0 1 : Finset ν × δ → ℂ) ∈ D := fun p hq => by
      have : p ≠ p0 := fun c => hq (by rw [c])
      simp [this]
    rw [← e] at m
    have := LinearMap.mem_ker.1 m.2
    rw [φap] at this
    simp [Pi.single_apply] at this
    exact hp this
  let S : Submodule ℂ (Finset ν × δ → ℂ) :=
    { carrier := {y | y ∈ D ∧ ∀ z ∈ K, ipU _ z y = 0}
      add_mem' := fun {a b} ha hb => ⟨D.add_mem ha.1 hb.1, fun z hz => by simp [ha.2 z hz, hb.2 z hz]⟩
      zero_mem' := ⟨D.zero_mem, fun z _ => by simp⟩
      smul_mem' := fun s a ha => ⟨D.smul_mem s ha.1, fun z hz => by simp [ha.2 z hz]⟩ }
  have h0 : S ≠ ⊥ := fun e => by
    obtain ⟨y, hy, y0, hz⟩ := perp_ex (ipU _) K D inf_le_left hne
    have : y ∈ S := ⟨hy, hz⟩
    rw [e] at this
    exact y0 (by simpa using this)
  have hS : ∀ a b, sg a = sg b → ∀ v ∈ S, CochainCoefficientAction B w a b v ∈ S := fun a b h v hv => by
    refine ⟨fun q hq => nu_deg B w a b hv.1 q hq, fun z hz => ?_⟩
    rw [← c1_ad B w b a h.symm z v]
    refine hv.2 _ ⟨fun q hq => nu_deg B w b a hz.1 q hq, ?_⟩
    have e : φ z = 0 := hz.2
    show φ _ = 0
    rw [hφ b a h.symm, e, map_zero]
  obtain ⟨y, hyS, y0, σ, hw, hh⟩ := ex_hi (posDef_ipU _) (compact_relations_NU B w) (c1_ad B w) hr hS h0
  refine ⟨y, φ y, σ, y0, hyS.1, hw, fun e => ?_, fun a => ?_, fun a b h hlt => ?_⟩
  · have := hyS.2 y ⟨hyS.1, e⟩
    have pos := (posDef_ipU _).1 y y0
    rw [this] at pos
    simp at pos
  · rw [← hφ a a rfl, hw a, map_smul]
  · rw [← hφ a b h, hh a b h hlt, map_zero]
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem core {sg : ι → Bool} {T r x ww z l : ι → ℝ} {S : Finset (ι × ι)} {k Λ Wb c0 : ℝ}
    (hT : Function.Injective T) (hr : Function.Injective r) (hx : ∀ a b, T b < T a → x b ≤ x a)
    (hw : ∀ a, ww a = ∑ q ∈ S, ((if q.1 = a then (1 : ℝ) else 0) - (if q.2 = a then 1 else 0)))
    (hS : ∀ q ∈ S, sg q.1 ≠ sg q.2) (hz : Relation.ReflTransGen (IsRaisingStep T) x z) (hl : ∀ a, l a = z a + rho T a)
    (hgap : ∀ a b, T b < T a → k ≤ l a - l b) (hsq : ∑ a, l a ^ 2 = Λ)
    (hC : Λ - c0 ≤ fk sg r (x + ww) + ∑ a, ∑ b, if sg a ≠ sg b ∧ T a < T b then (x + ww) a - (x + ww) b else 0)
    (hW0 : 0 ≤ Wb) (hW : ∀ a, |ww a| ≤ Wb) (hc0 : 0 ≤ c0)
    (hk : c0 + (Fintype.card ι : ℝ) * Wb ^ 2 + 4 * (Fintype.card ι : ℝ) ^ 2 * Wb + (Fintype.card ι : ℝ) < k) :
    S = Pn sg T := by
  set N := (Fintype.card ι : ℝ) with hN
  have N0 : 0 ≤ N := by positivity
  have i1 := casimir_inequality_rearranged hT hr hx hC hW0 hW
  have hxw : ∑ a, x a * ww a = ∑ q ∈ S, (x q.1 - x q.2) := by simp only [hw]; exact sum_mul_sum_roots_eq_sum_sub x S
  set g : ι × ι → ℝ := fun q => x q.1 - x q.2 with hg
  rw [hxw, D_dec (Pn sg T) S g] at i1
  have mP : ∀ q, q ∈ Pn sg T ↔ sg q.1 ≠ sg q.2 ∧ T q.2 < T q.1 := fun q => by simp [Pn]
  have swp : ∀ q ∈ S \ Pn sg T, T q.1 < T q.2 := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hq
    have ne := hS q h1
    have n2 : ¬T q.2 < T q.1 := fun c => h2 ((mP q).2 ⟨ne, c⟩)
    refine lt_of_le_of_ne (not_lt.1 n2) fun e => ne ?_
    rw [hT e]
  have gP : ∀ q ∈ Pn sg T \ S, 0 ≤ g q := fun q hq =>
    sub_nonneg.2 (hx _ _ ((mP q).1 (Finset.mem_sdiff.1 hq).1).2)
  have gS : ∀ q ∈ S \ Pn sg T, 0 ≤ -g q := fun q hq => by
    have := hx _ _ (swp q hq)
    simp only [hg]; linarith
  have D1 : 0 ≤ ∑ q ∈ Pn sg T \ S, g q := Finset.sum_nonneg gP
  have D2 : 0 ≤ ∑ q ∈ S \ Pn sg T, -g q := Finset.sum_nonneg gS
  set y : ι → ℝ := fun a => x a + rho T a with hy
  have ymono : ∀ a b, T b < T a → 0 ≤ y a - y b := fun a b h => by
    have := hx a b h
    have := (rho_gap h).1
    simp only [hy]; linarith
  have lgap : ∀ a b, T b < T a → k ≤ l a - l b := hgap
  have k0 : 0 ≤ k := by
    have : 0 ≤ c0 + N * Wb ^ 2 + 4 * N ^ 2 * Wb + N := by positivity
    linarith
  have M1 := sum_mul_le_of_raisingSteps ymono hz
  have M2 := eq_or_sum_mul_add_le_of_raisingSteps k0 lgap hz
  have dd : ∑ a, l a ^ 2 - ∑ a, y a ^ 2 = (∑ a, z a * l a - ∑ a, x a * l a) + (∑ a, z a * y a - ∑ a, x a * y a) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hl a]; simp only [hy]; ring
  have pK : 0 ≤ N * Wb ^ 2 + 4 * N ^ 2 * Wb := by positivity
  rcases M2 with e | M2
  ·
    subst e
    have lx : ∀ a, l a = y a := hl
    have sq : Λ = ∑ a, y a ^ 2 := by rw [← hsq]; exact Finset.sum_congr rfl fun a _ => by rw [lx]
    have gk : ∀ a b, T b < T a → k - N ≤ x a - x b := fun a b h => by
      have := hgap a b h
      rw [lx, lx] at this
      have := (rho_gap h).2
      simp only [hy] at *
      linarith
    by_contra hne
    have two : 2 * (k - N) ≤ 2 * (∑ q ∈ Pn sg T \ S, g q + ∑ q ∈ S \ Pn sg T, -g q) := by
      have : (Pn sg T \ S).Nonempty ∨ (S \ Pn sg T).Nonempty := by
        by_contra c
        push_neg at c
        simp only [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at c
        exact hne (Finset.Subset.antisymm c.2 c.1)
      rcases this with ⟨q, hq⟩ | ⟨q, hq⟩
      · have := Finset.single_le_sum gP hq
        have := gk _ _ ((mP q).1 (Finset.mem_sdiff.1 hq).1).2
        simp only [hg] at *
        linarith
      · have := Finset.single_le_sum gS hq
        have := gk _ _ (swp q hq)
        simp only [hg] at *
        linarith
    simp only [hy] at sq
    nlinarith
  · simp only [hy] at *
    linarith
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : Type} [Fintype δ] [DecidableEq δ] {lam : ι → ℂ}
theorem eta_gl (w : Coef δ lam) : GlRelations (dualCoefficientAction w) := fun a b c d => by
  have key : ∀ M M' : Matrix δ δ ℂ, (Matrix.toLin' M : End ℂ (δ → ℂ)) * Matrix.toLin' M' = Matrix.toLin' (M * M') :=
    fun M M' => (Matrix.toLin'_mul M M').symm
  have e : ∀ a b, dualCoefficientAction w a b = Matrix.toLin' (em w a b) := fun _ _ => rfl
  simp only [e, key]
  rw [← map_sub, glRelations_em w a b c d]
  have f' : a = d ↔ d = a := eq_comm
  by_cases f : b = c <;> by_cases g : d = a <;> simp [f, f', g]
theorem eta_ad (w : Coef δ lam) (a b : ι) (x y : δ → ℂ) : ipU δ (dualCoefficientAction w a b x) y = ipU δ x (dualCoefficientAction w b a y) := by
  simp only [ipU_apply₂, dualCoefficientAction_apply]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, em_adj]
theorem highestWeight_etaE_dominant (w : Coef δ lam) {T z : ι → ℝ} {u : δ → ℂ} (u0 : u ≠ 0) (hw : Wt (dualCoefficientAction w) z u)
    (hh : IsCompactHighestWeight (fun _ => true) T (dualCoefficientAction w) u) {a b : ι} (h : T b < T a) : z b ≤ z a := by
  have g := LinearMap.congr_fun (eta_gl w a b b a) u
  simp only [LinearMap.sub_apply, End.mul_apply, hh a b rfl h, map_zero, sub_zero, if_true, hw a, hw b] at g
  have e := eta_ad w b a u (dualCoefficientAction w b a u)
  rw [g] at e
  have p1 := (posDef_ipU δ).1 u u0
  have e2 : (ipU δ (dualCoefficientAction w b a u) (dualCoefficientAction w b a u)).re = (z a - z b) * (ipU δ u u).re := by
    rw [e, ← sub_smul, map_smul]
    simp [Complex.mul_re]
  have p2 : 0 ≤ (ipU δ (dualCoefficientAction w b a u) (dualCoefficientAction w b a u)).re := by
    by_cases c : dualCoefficientAction w b a u = 0
    · simp [c]
    · exact ((posDef_ipU δ).1 _ c).le
  rw [e2] at p2
  have := nonneg_of_mul_nonneg_left p2 p1
  linarith
theorem ex_order (x : ι → ℝ) : ∃ T : ι → ℝ, Function.Injective T ∧ ∀ a b, T b < T a → x b ≤ x a := by
  set e := Fintype.equivFin ι
  set f : Fin (Fintype.card ι) → ℝ := fun i => x (e.symm i)
  set σ := Tuple.sort f
  refine ⟨fun a => (((σ⁻¹ (e a) : Fin _) : ℕ) : ℝ), fun a b h => ?_, fun a b h => ?_⟩
  · beta_reduce at h
    have : (σ⁻¹ (e a) : Fin _) = σ⁻¹ (e b) := Fin.ext (by exact_mod_cast h)
    exact e.injective (σ⁻¹.injective this)
  · beta_reduce at h
    have h' : (σ⁻¹ (e b) : Fin _) ≤ σ⁻¹ (e a) := by
      have : ((σ⁻¹ (e b) : Fin _) : ℕ) < ((σ⁻¹ (e a) : Fin _) : ℕ) := by exact_mod_cast h
      exact this.le
    have := Tuple.monotone_sort f h'
    simpa [f, σ] using this
end UnitaryBaseChange.CoefficientHighestWeights
end
end
section
open Matrix Module
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.CoefficientHighestWeights
open UnitaryBaseChange.UnitaryModuleCohomology
theorem abs_sum_roots_le_card_sq {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (ι × ι)) (a : ι) :
    |∑ q ∈ S, ((if q.1 = a then (1 : ℝ) else 0) - (if q.2 = a then 1 else 0))| ≤ (Fintype.card ι : ℝ) ^ 2 := by
  have h1 : |∑ q ∈ S, ((if q.1 = a then (1 : ℝ) else 0) - (if q.2 = a then 1 else 0))| ≤ ∑ q ∈ S, (1 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => by
      split_ifs <;> norm_num)
  have h2 : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have := Finset.card_le_univ S
    rw [Fintype.card_prod] at this
    have t : (S.card : ℝ) ≤ ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast this
    rw [pow_two]; push_cast at t; exact t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  linarith
theorem casimir_ME_eq_smul_of_trace_sq {ι : Type} [Fintype ι] [DecidableEq ι] {sg : ι → Bool} {V : Type} [AddCommGroup V] [Module ℂ V]
    (M : UnitaryGKModule sg V) (v : V) {c : ℂ} (h : (UnitaryWhittaker.ElementaryImageMatrix M.L ^ 2).trace v = c • v) : CasimirOperator₂ (UnitaryModuleOperator M) v = c • v := by
  have e : CasimirOperator₂ (UnitaryModuleOperator M) = (UnitaryWhittaker.ElementaryImageMatrix M.L ^ 2).trace := by
    simp [CasimirOperator₂, Om, pow_two, Matrix.trace, Matrix.mul_apply, UnitaryModuleOperator, UnitaryWhittaker.ElementaryImageMatrix]
  rw [e]; exact h
theorem pp_two_eq_sum_sq_sub {ι : Type} [Fintype ι] [DecidableEq ι] {lam : ι → ℂ} {lr : ι → ℝ} (h : ∀ i, lam i = (lr i : ℂ)) :
    UnitaryWhittaker.pp lam 2 = ((∑ i, lr i ^ 2 - (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) ^ 2 - 1) / 12 : ℝ) : ℂ) := by
  rw [pp2]
  simp only [h]
  push_cast; ring
theorem stV : StV := by
  intro N
  refine ⟨N ^ 5 + 4 * N ^ 4 + N ^ 3 + N + 1, ?_⟩
  intro k hk ι _ _ sg V ν κ δ _ _ _ _ _ _ _ lam hN hAP M B w hM c hc p hp
  by_contra hcp
  obtain ⟨a0, e, hlam⟩ := hAP
  set Nr := (Fintype.card ι : ℝ) with hNr
  have N0 : 0 ≤ Nr := by positivity
  have hkR : Nr ^ 5 + 4 * Nr ^ 4 + Nr ^ 3 + Nr + 1 ≤ (k : ℝ) := by
    have : ((N ^ 5 + 4 * N ^ 4 + N ^ 3 + N + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    rw [hNr, hN]; push_cast at this; exact this
  have k1 : (1 : ℝ) ≤ k := by
    have : 0 ≤ Nr ^ 5 + 4 * Nr ^ 4 + Nr ^ 3 + Nr := by positivity
    linarith
  set r : ι → ℝ := fun a => ((Fintype.equivFin ι a : ℕ) : ℝ) with hr'
  have hr : Function.Injective r := fun a b h => by
    have h' : ((Fintype.equivFin ι a : ℕ) : ℝ) = ((Fintype.equivFin ι b : ℕ) : ℝ) := h
    exact (Fintype.equivFin ι).injective (Fin.ext (by exact_mod_cast h'))
  obtain ⟨y, v, σ, y0, ydeg, yw, v0, vw, vh⟩ := ex_y hc p hcp hr
  obtain ⟨u, μ, S, u0, uw, Scard, Snc, hσ⟩ := cochainCoefficientsWeights_holds ι sg ν κ δ lam B w p.1.card y σ y0 ydeg yw
  obtain ⟨T, hT, hTx⟩ := ex_order μ
  obtain ⟨z, u', u'0, zw, zh, hz⟩ := raise (eta_gl w) T u0 uw
  obtain ⟨harr, hsq⟩ := highestWeight_add_rho_arrangement w hT u'0 zw zh
  set l : ι → ℝ := fun a => z a + rho T a with hl
  set lr : ι → ℝ := fun i => a0 + k * (e i : ℕ) with hlr
  have lamr : ∀ i, lam i = (lr i : ℂ) := fun i => by rw [hlam i]; simp [hlr]
  have hsq' : ∑ a, l a ^ 2 = ∑ i, lr i ^ 2 := by
    simp only [lamr] at hsq
    exact_mod_cast hsq
  have hgap : ∀ a b, T b < T a → (k : ℝ) ≤ l a - l b := fun a b h => by
    have d := highestWeight_etaE_dominant w u'0 zw zh h
    have g := (rho_gap h).1
    obtain ⟨i, hi⟩ := harr a
    obtain ⟨j, hj⟩ := harr b
    have ei : l a = lr i := by rw [lamr] at hi; exact_mod_cast hi
    have ej : l b = lr j := by rw [lamr] at hj; exact_mod_cast hj
    have pos : 0 < l a - l b := by simp only [hl]; linarith
    rw [ei, ej] at pos ⊢
    simp only [hlr] at pos ⊢
    have p2 : (0 : ℝ) < k * (((e i : ℕ) : ℝ) - ((e j : ℕ) : ℝ)) := by linarith
    have p3 : (0 : ℝ) < ((e i : ℕ) : ℝ) - ((e j : ℕ) : ℝ) := by
      by_contra c
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ k by linarith) (not_lt.1 c)
      linarith
    have p4 : (e j : ℕ) < (e i : ℕ) := by
      have : ((e j : ℕ) : ℝ) < ((e i : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have p5 : ((e j : ℕ) : ℝ) + 1 ≤ ((e i : ℕ) : ℝ) := by exact_mod_cast p4
    nlinarith
  set c0 : ℝ := Nr * (Nr ^ 2 - 1) / 12 with hc0
  have c0n : 0 ≤ c0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [hc0, hNr, h]
    · have h1 : 1 ≤ Fintype.card ι := h
      have : (1 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast h1
      have : 0 ≤ Nr ^ 2 - 1 := by nlinarith
      positivity
  have c0u : c0 ≤ Nr ^ 3 := by
    have : 0 ≤ Nr ^ 3 := by positivity
    simp only [hc0]
    nlinarith
  have hC : CasimirOperator₂ (UnitaryModuleOperator M) v = ((∑ i, lr i ^ 2 - c0 : ℝ) : ℂ) • v := by
    have e1 : CasimirOperator₂ (UnitaryModuleOperator M) v = UnitaryWhittaker.pp lam 2 • v := casimir_ME_eq_smul_of_trace_sq M v (hM v 2 (Set.mem_insert_of_mem _ rfl))
    rw [e1, pp_two_eq_sum_sq_sub lamr]
  have hnT : Function.Injective (-T) := fun a b h => hT (neg_injective (by simpa using h))
  have cl := casimir_eigenvalue_le M v0 hr vw vh hC hnT
  simp only [Pi.neg_apply, neg_lt_neg_iff] at cl
  set ww : ι → ℝ := fun a => ∑ q ∈ S, ((if q.1 = a then (1 : ℝ) else 0) - (if q.2 = a then 1 else 0)) with hww
  have hσ' : σ = μ + ww := hσ
  rw [hσ'] at cl
  have fin := core (Wb := Nr ^ 2) hT hr hTx (fun a => rfl) Snc hz (fun a => rfl) hgap hsq' cl (by positivity)
    (fun a => abs_sum_roots_le_card_sq S a) c0n (by nlinarith)
  have := two_mul_card_Pn B hT
  rw [← fin, Scard] at this
  exact hp this
end UnitaryBaseChange.CoefficientHighestWeights
namespace UnitaryBaseChange
theorem stV : StV := CoefficientHighestWeights.stV
end UnitaryBaseChange
end
end
