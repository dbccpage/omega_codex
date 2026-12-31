import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.SimpleRoots

open MvPowerSeries Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {L : Type} [NormedCommRing L] {n : ℕ} {y : Fin n → L} {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {m : Type} [Fintype m] [DecidableEq m]

def bg : BoundedPowerSeries F n →+* SlowGrowthSeriesRing F n := (BoundedPowerSeries F n).val.toRingHom.codRestrict (SlowGrowthSeriesRing F n) boundedSeries_hasPolynomialGrowthCoeff

section
variable {B : Type} [NormedCommRing B] [NormedAlgebra F B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] {b : Fin n → B}
omit [CompleteSpace F] [DecidableEq m] in
theorem mat_chain (δ : Derivation F B B) (hδ : Continuous δ) (hb : ‖b‖ < 1) (J : Matrix m m (SlowGrowthSeriesRing F n)) (c : Fin n → Matrix m m (BoundedPowerSeries F n))
    (hJ : ∀ ν i j, pderiv (R := F) ν (J i j).1 = (((c ν).map bg * J) i j).1) :
    (J.map (evH hb)).map δ = ∑ μ, δ (b μ) • ((c μ).map (evB hb) * J.map (evH hb)) := by
  ext i j
  rw [Matrix.sum_apply]
  refine (ev_chain δ hδ hb (J i j).2).trans (Finset.sum_congr rfl fun μ _ => ?_)
  rw [hJ, mul_comm, Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun (Matrix.map_mul (f := evH hb) (L := (c μ).map bg) (M := J)) i) j)

def pt (τ : L →+* BoundedPowerSeries F n) (hb : ‖b‖ < 1) : L →+* B := (evB hb).toRingHom.comp τ
omit [CompleteSpace F] in
theorem pt_apply (τ : L →+* BoundedPowerSeries F n) (hb : ‖b‖ < 1) (x) : pt τ hb x = evB hb (τ x) := rfl

structure Tau (q : ℕ) (y : Fin n → L) (y₀ : Fin n → F) (τ : L →+* BoundedPowerSeries F n) : Prop where
  et : IsBuiltBySimpleRoots y
  cont : Continuous τ
  le : ∀ x, ‖τ x‖ ≤ 1
  lt : ∀ x, ‖x‖ < 1 → ‖τ x‖ < 1
  y_eq : ∀ ν, τ (y ν) = algebraMap F _ (y₀ ν) + BoundedSeriesVariable ν
  res : ∀ x, ‖coeff 0 (τ x).1 ^ q - coeff 0 (τ x).1‖ < 1

variable {q : ℕ} {y₀ : Fin n → F} {τ : L →+* BoundedPowerSeries F n}
omit [CompleteSpace F]
theorem Tau.pt_y (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) (ν) : pt τ hb (y ν) = algebraMap F B (y₀ ν) + b ν := by
  rw [pt_apply, h.y_eq, map_add, AlgHom.commutes, evB_X]
theorem Tau.pt_le (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) (x) : ‖pt τ hb x‖ ≤ 1 := (norm_boundedSeriesEval_le hb _).trans (h.le x)
theorem Tau.pt_cont (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) : Continuous (pt τ hb) := (continuous_boundedSeriesEval hb).comp h.cont
theorem Tau.pt_near (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) (x) : ‖pt τ hb x - algebraMap F B (coeff 0 (τ x).1)‖ < 1 :=
  (ev_near hb fun d => (le_norm _ d).trans (h.le x)).trans_lt hb
theorem Tau.pt_pow (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) (x) : ‖pt τ hb x ^ q - algebraMap F B (coeff 0 (τ x).1)‖ < 1 := by
  refine tri ((pow_near (h.pt_le hb x) ?_ q).trans_lt (h.pt_near hb x)) ?_
  · rw [norm_algebraMap']; exact (le_norm _ 0).trans (h.le x)
  · rw [← map_pow, ← map_sub, norm_algebraMap']; exact h.res x
theorem Tau.pt_chain (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) (D : Fin n → Derivation ℤ L L) (cD : ∀ ν, Continuous (D ν))
    (hD : ∀ ν μ, D ν (y μ) = if ν = μ then 1 else 0) (δ : Derivation F B B) (hδ : Continuous δ) (x) :
    δ (pt τ hb x) = ∑ μ, δ (b μ) * pt τ hb (D μ x) :=
  (ev_chain δ hδ hb (boundedSeries_hasPolynomialGrowthCoeff (τ x))).trans (Finset.sum_congr rfl fun μ _ => by
    rw [mul_comm, pt_apply, tau_der h.et (D μ) (cD μ) (hD μ) τ h.cont h.y_eq]; rfl)
theorem pointEval_eq_slowGrowthEval (hb : ‖b‖ < 1) (x) : pt τ hb x = evH hb (bg (τ x)) := rfl
theorem map_slowGrowthEval {B' : Type} [NormedCommRing B'] [NormedAlgebra F B'] [NormOneClass B'] [IsUltrametricDist B'] [CompleteSpace B'] (φ : B →ₐ[F] B')
    (hφ : Continuous φ) (hb : ‖b‖ < 1) {b' : Fin n → B'} (hb' : ‖b'‖ < 1) (e : φ ∘ b = b') (f : SlowGrowthSeriesRing F n) : φ (evH hb f) = evH hb' f := by
  subst e; exact ev_map φ hφ hb f.2
omit [DecidableEq m] in
theorem mat_chain' (δ : Derivation F B B) (hδ : Continuous δ) (hb : ‖b‖ < 1) (J : Matrix m m (SlowGrowthSeriesRing F n)) (c : Fin n → Matrix m m L)
    (hJ : ∀ ν i j, pderiv (R := F) ν (J i j).1 = ((((c ν).map τ).map bg * J) i j).1) :
    (J.map (evH hb)).map δ = ∑ μ, δ (b μ) • ((c μ).map (pt τ hb) * J.map (evH hb)) := mat_chain δ hδ hb J (fun ν => (c ν).map τ) hJ
def fr (q : ℕ) (y₀ : Fin n → F) (b : Fin n → B) : Fin n → B := fun i => (algebraMap F B (y₀ i) + b i) ^ q - algebraMap F B (y₀ i)
theorem Tau.fr_lt (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) : ‖fr q y₀ b‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
  have := h.pt_pow hb (y i)
  have e : coeff 0 (τ (y i)).1 = y₀ i := by
    rw [h.y_eq]
    show coeff 0 (C (y₀ i) + X i) = _
    simp
  rwa [h.pt_y, e] at this
theorem Tau.pt_fr (h : Tau q y y₀ τ) (hb : ‖b‖ < 1) (σ : L →+* L) (cσ : Continuous σ) (σy : ∀ ν, σ (y ν) = y ν ^ q) (σn : ∀ x, ‖σ x - x ^ q‖ < 1) (x) :
    pt τ hb (σ x) = pt τ (h.fr_lt hb) x := by
  refine h.et.hom (f := (pt τ hb).comp σ) ((h.pt_cont hb).comp cσ) (h.pt_cont _) (fun x => h.pt_le hb _) (h.pt_le _) (fun x => ?_) (fun ν => ?_) x
  · refine tri (tri ?_ (h.pt_pow hb x)) (by rw [norm_sub_rev]; exact h.pt_near _ x)
    rw [RingHom.comp_apply, ← map_pow, ← map_sub]
    exact (norm_boundedSeriesEval_le hb _).trans_lt (h.lt _ (σn x))
  · rw [RingHom.comp_apply, σy, map_pow, h.pt_y, h.pt_y, fr]; ring

def Tau.U (h : Tau q y y₀ τ) (J : Matrix m m (SlowGrowthSeriesRing F n)) (T : Matrix m m L) (T₀ : Matrix m m F) (hb : ‖b‖ < 1) : Matrix m m B :=
  T.map (pt τ hb) * J.map (evH hb) - J.map (evH (h.fr_lt hb)) * T₀.map (algebraMap F B)
omit [DecidableEq m] in
theorem Tau.U_map (h : Tau q y y₀ τ) (J : Matrix m m (SlowGrowthSeriesRing F n)) (T : Matrix m m L) (T₀ : Matrix m m F) {B' : Type} [NormedCommRing B'] [NormedAlgebra F B']
    [NormOneClass B'] [IsUltrametricDist B'] [CompleteSpace B'] (φ : B →ₐ[F] B') (hφ : Continuous φ) (hb : ‖b‖ < 1) {b' : Fin n → B'} (hb' : ‖b'‖ < 1)
    (e : φ ∘ b = b') (i j) : φ (h.U J T T₀ hb i j) = h.U J T T₀ hb' i j := by
  have e2 : φ ∘ fr q y₀ b = fr q y₀ b' := funext fun i => by subst e; simp [fr]
  simp [Tau.U, Matrix.mul_apply, pointEval_eq_slowGrowthEval, map_slowGrowthEval φ hφ hb hb' e, map_slowGrowthEval φ hφ (h.fr_lt hb) (h.fr_lt hb') e2]

variable (h : Tau q y y₀ τ) (D : Fin n → Derivation ℤ L L) (cD : ∀ ν, Continuous (D ν))
    (hD : ∀ ν μ, D ν (y μ) = if ν = μ then 1 else 0) (σ : L →+* L) (cσ : Continuous σ) (σy : ∀ ν, σ (y ν) = y ν ^ q) (σn : ∀ x, ‖σ x - x ^ q‖ < 1)
    (c : Fin n → Matrix m m L) (J : Matrix m m (SlowGrowthSeriesRing F n)) (hJ : ∀ ν i j, pderiv (R := F) ν (J i j).1 = ((((c ν).map τ).map bg * J) i j).1)
    (T : Matrix m m L) (hT : ∀ ν, T.map (D ν) + T * c ν = ∑ μ, D ν (σ (y μ)) • ((c μ).map σ * T)) (T₀ : Matrix m m F)
include cD hD cσ σy σn hJ hT
theorem Tau.U_der (hb : ‖b‖ < 1) (δ : Derivation F B B) (hδ : Continuous δ) : ∃ C : Matrix m m B, ∀ i j,
    δ (h.U J T T₀ hb i j) = ∑ s, C i s * h.U J T T₀ hb s j := by
  have hb' := h.fr_lt hb
  suffices (h.U J T T₀ hb).map δ = (∑ κ, δ (fr q y₀ b κ) • (c κ).map (pt τ hb')) * h.U J T T₀ hb from ⟨_, fun i j => congrFun (congrFun this i) j⟩
  have ch := h.pt_chain hb D cD hD δ hδ
  have t1 : (T.map (pt τ hb)).map δ = ∑ μ, δ (b μ) • (T.map (D μ)).map (pt τ hb) := by
    ext1 i j; simp [ch, Matrix.sum_apply]
  have t2 : (T₀.map (algebraMap F B)).map δ = 0 := by ext1 i j; simp
  have t3 : ∀ μ, (T.map (D μ)).map (pt τ hb) + T.map (pt τ hb) * (c μ).map (pt τ hb) =
      ∑ κ, pt τ hb (D μ (σ (y κ))) • ((c κ).map (pt τ hb') * T.map (pt τ hb)) := fun μ => by
    rw [← Matrix.map_mul, ← Matrix.map_add _ (map_add _), hT]
    ext1 i j
    simp [Matrix.sum_apply, Matrix.mul_apply, h.pt_fr hb σ cσ σy σn]
  have t4 : ∀ κ, δ (fr q y₀ b κ) = ∑ μ, δ (b μ) * pt τ hb (D μ (σ (y κ))) := fun κ => by
    rw [← ch, h.pt_fr hb σ cσ σy σn, h.pt_y]; simp
  rw [Tau.U, Matrix.map_sub _ (map_sub _), map_der_mul, map_der_mul, t1, t2, mat_chain' δ hδ hb J c hJ, mat_chain' δ hδ hb' J c hJ,
    mul_zero, add_zero, mul_sub]
  congr 1
  · simp only [t4, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_smul, smul_mul_assoc, mul_smul_comm, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_add, ← mul_assoc, ← add_mul, t3, Finset.sum_mul, Finset.smul_sum]
    simp only [smul_mul_assoc, mul_assoc]
  · simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]

set_option maxHeartbeats 800000 in
theorem disc [CompleteSpace F] [CharZero F] (h0 : ∀ hw : ‖(0 : Fin n → F)‖ < 1, h.U J T T₀ hw = 0)
    {w : Fin n → F} (hw : ‖w‖ < 1) (a : F) (a1 : ‖w‖ < ‖a‖) (a2 : ‖a‖ < 1) : h.U J T T₀ hw = 0 := by
  have hb : ‖fun i => a • (BoundedSeriesVariable i : BoundedPowerSeries F n)‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => by
    rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_boundedSeriesVariable_le_one i)).trans_lt a2
  have val : ∀ (η : Fin n → F) (hη : ‖η‖ < 1) (w : Fin n → F) (hw : ‖w‖ < 1), w = a • η → ∀ i j,
      ev η (h.U J T T₀ hb i j).1 = h.U J T T₀ hw i j := fun η hη w hw e =>
    h.U_map J T T₀ (evB (F := F) hη) (continuous_boundedSeriesEval (F := F) hη) hb hw (funext fun i => by
      rw [Function.comp_apply, map_smul, evB_X, e]; rfl)
  choose C hC using fun ν => h.U_der D cD hD σ cσ σy σn c J hJ T hT T₀ hb (boundedSeriesPartialDeriv ν) (continuous_boundedSeriesPartialDeriv ν)
  generalize h.U J T T₀ hb = U at val hC
  have z : ‖(0 : Fin n → F)‖ < 1 := by simp
  have U0 : ∀ i j, (U i j).1 = 0 := fun i j => ode (fun i => (U i j).1) (fun ν i s => (C ν i s).1) (fun ν i => by
      have := congrArg Subtype.val (hC ν i j)
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this) (fun i => by rw [← ev_zero, val 0 z 0 z (by simp), h0]; rfl) i
  have a0 : 0 < ‖a‖ := (norm_nonneg _).trans_lt a1
  ext i j
  rw [← val (a⁻¹ • w) (by rw [norm_smul, norm_inv, inv_mul_lt_iff₀ a0, mul_one]; exact a1) w hw (by rw [smul_inv_smul₀ (norm_pos_iff.1 a0)]), U0]
  simp [ev]
end

end MumfordTateTateForms.LG.LevelRing.S
