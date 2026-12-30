import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.TaylorFrobenius
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Mean
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.LinesAsModules


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ν m p : ℕ} [NeZero m]
def io (ν m s : ℕ) [NeZero m] (z : ℕ → W.M.F) : IndexedFiltrationSpace W (Fin (ν + 1) × Fin m) := op (intCastMatrix₂ K (jt ν m s))⁻¹ (ds fun x => z (s + x.1))
def dz (ν m p : ℕ) [NeZero m] (z : ℕ → W.M.F) : ℝ := dist (io ν m 0 z) (io ν m p z)
variable (T : OneLevelFiltrationLaws W) (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0)
include T hK
theorem lipschitz_interpDist_le_add_two_mul {z z' : ℕ → W.M.F} {e : ℝ} (h : ∀ s ≤ p + ν, dist (z s) (z' s) ≤ e) : dz ν m p z ≤ dz ν m p z' + 2 * e := by
  have : ∀ s ≤ p, dist (io ν m s z) (io ν m s z') ≤ e := fun s l =>
    ((T.op_iso _ (bijective_jetMatrix hK).nv).1.dist_eq _ _).trans_le (T.ds_le _ _ _ fun x => h _ (by omega))
  have a := dist_triangle4_right (io ν m 0 z) (io ν m p z) (io ν m 0 z') (io ν m p z')
  rw [dz, dz]; linarith [this 0 p.zero_le, this p le_rfl]
theorem interpDist_boxAdd_le (c : W.M.F) (z : ℕ → W.M.F) : dz ν m p (fun s => c ⊞₂ z s) ≤ dz ν m p z := by
  have : ∀ s, io ν m s (fun s => c ⊞₂ z s) = ds (fun _ => c) ⊞₂ io ν m s z := fun s => by
    rw [io, T.ds_box, (T.op_iso _ (bijective_jetMatrix hK).nv).2.2, T.operator_directSum _ _ (fun _ => c) (bijective_jetMatrix hK).nv fun _ _ _ => rfl]; rfl
  rw [dz, this, this]
  exact (dist_box _ _ _ _).trans_eq (by rw [dist_self, zero_add]; rfl)
theorem interpDist_le_of_curveBound {z : ℤ → W.M.F} {e : ℕ} {ε R : ℝ} (h : Vb.Cv1 z e m ε R) :
    dz ν m p (fun s => z s) ≤ ε + R * √(e / ((ν + 1) * m : ℕ)) := by
  have b : ∀ s, Bij (intCastMatrix₂ K (jt ν m s)) := fun _ => bijective_jetMatrix hK
  have x : ∀ s, (jm K ν m s).φ (.X ()) = am K ν m s := fun s => by
    change Polynomial.aeval (am K ν m s) (cv K (.X ())) = _; simp [cv]
  have nb : ∀ s, Vb.IsPointPlusNilpotent m (fun x : Fin (ν + 1) × Fin m => ((s + x.1 : ℕ) : ℤ)) (am K ν m s) := fun s =>
    ⟨fun a b n => (jm K ν m s).blk () a b (x s ▸ n) (), x s ▸ (jm K ν m s).nil ()⟩
  have n0 : (((ν + 1) * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero ν.succ_ne_zero (NeZero.ne m))
  have cd : card (Fin (ν + 1) × Fin m) = (ν + 1) * m := by simp
  refine le_trans (le_of_eq ?_) (h _ _ _ _ _ _ _ _ (nb 0) (nb p) ((b p).ml (b 0).nv) ?_)
  swap
  · obtain ⟨U, a, c⟩ := jetMatrix_intertwine (m := m) (s := p) hK 1
    generalize intCastMatrix₂ K (jt ν m p) * _ = θ at *
    have d := LinearMap.finrank_range_add_finrank_ker (θ * am K ν m 0 - am K ν m p * θ).mulVecLin
    have f : Module.finrank K U ≤ _ := Submodule.finrank_mono (t := LinearMap.ker (θ * am K ν m 0 - am K ν m p * θ).mulVecLin) fun u hu => by
      have := c (.X ()) (fun v => by simp [MvPolynomial.degreeOf_X]) u hu
      rw [x, x] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_eq_zero.2 this
    change _ * (card (Fin (ν + 1) × Fin m) : ℝ) ≤ _ at a
    rw [Module.finrank_fintype_fun_eq_card, cd] at d
    rw [cd, sub_mul, one_mul, div_mul_cancel₀ _ n0, sub_le_iff_le_add] at a
    rw [cd, div_mul_cancel₀ _ n0]
    refine mul_le_of_le_one_right e.cast_nonneg (Nat.cast_le_one.2 ?_)
    have a' : (ν + 1) * m ≤ Module.finrank K U + 1 := by exact_mod_cast a
    rw [rank]; omega
  rw [dz, ← (T.op_iso _ (b p)).1.dist_eq, io, io, (op_inv_cancel T (b p) _).1, ← T.op_mul _ _ (b p) (b 0).nv]
theorem interp_frobenius_eq_vandermonde_inv (q l s : ℕ) [Fact q.Prime] [CharP K q] [NeZero (q ^ l)] (z : ℕ → W.M.F) :
    io ν (q ^ l) s z = pi fun _ => op (intCastMatrix₂ K (vd ν s))⁻¹ (ds fun c => z (s + c)) := by
  have u := isUnit_det_blockVandermonde (s := s) hK
  obtain ⟨a, e⟩ := T.pi_op (fun _ : Fin (q ^ l) => (intCastMatrix₂ K (vd ν s))⁻¹) (fun _ => ds fun c => z (s + c)) fun _ => (bij_unit u).nv
  rw [← e, T.pi_directSum fun x : Fin (ν + 1) × Fin (q ^ l) => z (s + x.1), io, ← (op_inv_cancel T (bijective_jetMatrix hK (s := s)) (op (blockDiagonal _) _)).2,
    ← T.op_mul _ _ (bijective_jetMatrix hK) a]
  refine congrArg _ (T.operator_directSum _ _ _ ((bijective_jetMatrix hK).ml a) fun x y n => ?_).symm
  have k := congrFun (congrFun (mul_nonsing_inv _ u) x.1) y.1
  refine by_contra fun d => n ?_
  rw [one_apply_ne fun e => d (by rw [e]), mul_apply] at k
  simp only [mul_apply, Fintype.sum_prod_type, cast_jetMatrix_frobenius, blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc,
    ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ (Eq.trans (Finset.sum_congr rfl fun c _ => ?_) k)
  simp [intCastMatrix₂, vd]
theorem interpDist_frobenius (q l : ℕ) [Fact q.Prime] [CharP K q] [NeZero (q ^ l)] (g : ℕ → Ren) (u : W.M.F) :
    dv ν p g u = dz ν (q ^ l) p fun s => g s • u := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
  rw [interp_frobenius_eq_vandermonde_inv T hK, interp_frobenius_eq_vandermonde_inv T hK, T.pi_dist, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 card_ne_zero)]
  simp only [zero_add]
end
variable {A : Arith} {dg : Degree A} {C : ℕ} (hT : BasicLawsStatement) (k : HeightReductionLaws dg C) {ν m p : ℕ} [NeZero m]
theorem nzQ (c : ℕ) (h : 0 < c) (_ : c ≤ ν) : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
theorem nzP {q : Nat.Primes} (l : ν < q.1) (c : ℕ) (h : 0 < c) (h' : c ≤ ν) : (c : Kbar q) ≠ 0 :=
  fun e => absurd (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff _ q.1 c).1 e)) (by omega)
include hT k
theorem reduction_interp {q : Nat.Primes} (l : ν < q.1) (s) (z : ℕ → A.M.F) : rd q (io ν m s z) = io ν m s fun s => A.reduceFiltration q (z s) := by
  have b := bijective_jetMatrix (m := m) (s := s) (nzP l)
  have := (k.rd_op q _ b).2 (io ν m s z)
  rw [io, (op_inv_cancel (hT _ _) (bijective_jetMatrix nzQ) _).1, k.reduction_directSum₂] at this
  rw [io, io, this, (op_inv_cancel (hT _ _) b _).2]
theorem interpDist_reduction_le {q : Nat.Primes} (l : ν < q.1) (z : ℕ → A.M.F) : dz ν m p (fun s => A.reduceFiltration q (z s)) ≤ dz ν m p z := by
  obtain ⟨e, -, h⟩ := k.reduction_eq_filtrationMap q (Fin (ν + 1) × Fin m)
  rw [dz, ← reduction_interp hT k l, ← reduction_interp hT k l, h]
  exact (e.lip.dist_le_mul _ _).trans_eq (one_mul _)
theorem interpDist_le_reduction_add_sqrt {I H R} {g : ℕ → Ren} {u} (hg : ∀ s, Renaming (g s).1 I) (h : Lo dg I H R u) (R2 : 2 ≤ R) (l : ν < p) (C1 : 1 ≤ C)
    (hH : ((ν + 1) * m : ℕ) * (1 + Real.log (2 * p)) ≤ H) : ∃ f : Nat.Primes → ℝ, (∀ q, 0 ≤ f q) ∧ HasTotalWeightAtMost (R ^ C * (C * H)) f ∧
    ∀ q : Nat.Primes, ν < q.1 → dz ν m p (fun s => g s • u) ≤ dz ν m p (fun s => g s • A.reduceFiltration q u) + √(f q) := by
  have n1 : (1 : ℝ) ≤ ((ν + 1) * m : ℕ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mul_ne_zero ν.succ_ne_zero (NeZero.ne m)))
  have p0 : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * p))
  have p1 := mul_nonneg (zero_le_one.trans n1) p0
  have H1 : 1 ≤ H := by linarith
  have lc : Real.log (card (Fin (ν + 1) × Fin m)) ≤ H := by
    rw [card_prod, Fintype.card_fin, Fintype.card_fin]; linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le n1)]
  have CH : H ≤ C * H := le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.2 C1)
  have lo : ∀ s ≤ p, IsLowFamily dg I (C * H) R (io ν m s fun s => g s • u) := fun s a =>
    (k.lo_op I H R (jt ν m s) _ lc H1 (fun x y => (entries_jetMatrix_le (p := p) (by omega) x y).trans (Real.exp_le_exp.2 (by linarith))) (bijective_jetMatrix nzQ)).2 (by
      rw [io, (op_inv_cancel (hT _ _) (bijective_jetMatrix nzQ) _).1]; exact k.low_directSum _ _ _ _ _ (fun _ => hg _) h)
  refine ⟨_, fun q => ?_, (k.lowFamily_box I _ R _ _ R2 (lc.trans CH) (H1.trans CH) (lo 0 p.zero_le) (lo p le_rfl)).2.2, fun q a => ?_⟩
  · obtain ⟨e, -, h⟩ := k.reduction_eq_filtrationMap q (Fin (ν + 1) × Fin m)
    rw [h]; exact sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg ((e.lip.dist_le_mul _ _).trans_eq (one_mul _)) 2)
  · rw [reduction_interp hT k a, reduction_interp hT k a]
    simp only [Sh.red_g, dz]
    generalize hx : dist (io ν m 0 fun s => g s • u) _ = x
    generalize hy : dist (io ν m 0 fun s => g s • A.reduceFiltration q u) _ = y
    have y0 : 0 ≤ y := hy ▸ dist_nonneg
    rcases le_total x y with b | b
    · linarith [Real.sqrt_nonneg (x ^ 2 - y ^ 2)]
    · linarith [Real.le_sqrt_of_sq_le (show (x - y) ^ 2 ≤ x ^ 2 - y ^ 2 by nlinarith)]
end Gh

end JetModuleSystems.U
