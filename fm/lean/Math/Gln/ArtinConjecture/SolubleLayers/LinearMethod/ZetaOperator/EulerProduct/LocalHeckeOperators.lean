import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.TamagawaIdentity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.CosetSeries
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
noncomputable section
namespace ArtinSoluble.L.Op.ZetaEulerProduct
open Classical NumberField
variable {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {N i : ℕ} {g a b : GL (Fin N) (w.adicCompletion K)}
  {x : Matrix (Fin N) (Fin N) (w.adicCompletion K)} {ϖ : (w.adicCompletion K)ˣ}

def IsIntegralLocalMatrix₄ (x : Matrix (Fin N) (Fin N) (w.adicCompletion K)) : Prop := ∀ a b, ‖x a b‖ ≤ 1

theorem isIntegralLocalMatrix_iff_mem_range : IsIntegralLocalMatrix₄ x ↔ x ∈ (w.adicCompletionIntegers K).subtype.mapMatrix.range :=
  ⟨fun h => ⟨fun a b => ⟨_, Valued.toNormedField.norm_le_one_iff.1 (h a b)⟩, rfl⟩,
    fun ⟨z, e⟩ a b => e ▸ Valued.toNormedField.norm_le_one_iff.2 (z a b).2⟩

def dg (g : GL (Fin N) (w.adicCompletion K)) : ℤ := -(Valued.v g.val.det).log

theorem detOrder_eq_iff {n : ℤ} : dg g = n ↔ Valued.v g.val.det = WithZero.exp (-n) := by
  rw [dg, neg_eq_iff_eq_neg, ← WithZero.exp_inj, WithZero.exp_log ((map_ne_zero _).2 g.det_ne_zero)]

@[simp] theorem detOrder_mul₂ : dg (a * b) = dg a + dg b := by
  rw [detOrder_eq_iff, Units.val_mul, Matrix.det_mul, map_mul, detOrder_eq_iff.1 rfl, detOrder_eq_iff.1 rfl, neg_add, WithZero.exp_add]

@[simp] theorem detOrder_inv : dg a⁻¹ = -dg a := by rw [eq_neg_iff_add_eq_zero, ← detOrder_mul₂]; simp [dg]

theorem detOrder_diagonal (h : RamanujanSelberg.Unif w ϖ) (le : i ≤ N) : dg (RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin N) _) = i := by
  rw [detOrder_eq_iff, show (RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin N) _).val.det = ϖ.val ^ i by simp [RamanujanSelberg.blockScalarDiagonal, Finset.prod_ite, Fin.card_filter_val_lt, le],
    map_pow, h, ← WithZero.exp_nsmul]; simp

theorem norm_det : ‖g.val.det‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-dg g) := by
  rw [FinitePlace.norm_def, detOrder_eq_iff.1 rfl, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]; rfl

theorem mem_KO_iff_isIntegralLocalMatrix : g ∈ RamanujanSelberg.KO w N ↔ IsIntegralLocalMatrix₄ g.val ∧ dg g = 0 := by
  have {z : Matrix (Fin N) (Fin N) _} (e : (w.adicCompletionIntegers K).subtype.mapMatrix z = g.val) : IsUnit z ↔ dg g = 0 := by
    rw [detOrder_eq_iff, ← e, ← RingHom.map_det, Matrix.isUnit_iff_isUnit_det]
    exact (Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one
  rw [isIntegralLocalMatrix_iff_mem_range]
  exact ⟨fun ⟨z, e⟩ => ⟨⟨z.val, congrArg Units.val e⟩, (this (z := z.val) (congrArg Units.val e)).1 z.isUnit⟩,
    fun ⟨⟨z, e⟩, h⟩ => ⟨((this e).2 h).unit, Units.ext e⟩⟩

theorem integral_mul_mul_iff_of_mem_KO (ha : a ∈ RamanujanSelberg.KO w N) (hb : b ∈ RamanujanSelberg.KO w N) : IsIntegralLocalMatrix₄ (a.val * x * b.val) ↔ IsIntegralLocalMatrix₄ x := by
  have m {a} (h : a ∈ RamanujanSelberg.KO w N) := isIntegralLocalMatrix_iff_mem_range.1 (mem_KO_iff_isIntegralLocalMatrix.1 h).1
  rw [isIntegralLocalMatrix_iff_mem_range, isIntegralLocalMatrix_iff_mem_range]
  exact ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem (m (inv_mem ha)) h) (m (inv_mem hb)), fun h => mul_mem (mul_mem (m ha) h) (m hb)⟩

theorem dg_mul_mul_of_mem_KO (ha : a ∈ RamanujanSelberg.KO w N) (hb : b ∈ RamanujanSelberg.KO w N) : dg (a * g * b) = dg g := by simp [(mem_KO_iff_isIntegralLocalMatrix.1 ha).2, (mem_KO_iff_isIntegralLocalMatrix.1 hb).2]

def orb (g : GL (Fin N) (w.adicCompletion K)) : Finset (_ ⧸ RamanujanSelberg.KO w N) :=
  (finite_orbit (U := RamanujanSelberg.KO w N) (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open) (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact) g).toFinset

theorem coe_orb : MulAction.orbit (RamanujanSelberg.KO w N) (g : _ ⧸ RamanujanSelberg.KO w N) = orb g := (Set.Finite.coe_toFinset _).symm

theorem mem_orb {y} : y ∈ orb g ↔ ∃ a : RamanujanSelberg.KO w N, QuotientGroup.mk (a.1 * g) = y := Set.Finite.mem_toFinset _

theorem dg_out_eq_of_mem_orb {y} (h : y ∈ orb g) : dg y.out = dg g := by
  obtain ⟨a, rfl⟩ := mem_orb.1 h
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (a.1 * g)
  rw [e, dg_mul_mul_of_mem_KO a.2 b.2]

variable (g x) in
def cnt : ℕ := {y ∈ MulAction.orbit (RamanujanSelberg.KO w N) (g : _ ⧸ RamanujanSelberg.KO w N) | IsIntegralLocalMatrix₄ (y.out⁻¹.val * x)}.ncard

theorem cnt_eq : cnt g x = ∑ y ∈ orb g, if IsIntegralLocalMatrix₄ (y.out⁻¹.val * x) then 1 else 0 := by
  rw [cnt, coe_orb, ← Finset.card_filter, ← Set.ncard_coe_finset, Finset.coe_filter]; rfl

theorem out_smul {G : Type} [Group G] {U : Subgroup G} (a : G) (y : G ⧸ U) : ∃ u : U, (a • y).out = a * y.out * u := by
  rw [← MulAction.Quotient.mk_smul_out]; exact QuotientGroup.mk_out_eq_mul ..

theorem cnt_bi (ha : a ∈ RamanujanSelberg.KO w N) (hb : b ∈ RamanujanSelberg.KO w N) : cnt g (a.val * x * b.val) = cnt g x := by
  rw [cnt_eq, cnt_eq]
  refine .symm (Finset.sum_equiv (MulAction.toPerm a) (fun y => ?_) fun y _ => if_congr ?_ rfl rfl)
  · rw [mem_orb, mem_orb]
    exact (Equiv.mulLeft ⟨a, ha⟩).exists_congr fun k => by rw [← smul_left_cancel_iff a]; simp [mul_assoc]
  obtain ⟨u, e⟩ := out_smul a y
  rw [← integral_mul_mul_iff_of_mem_KO (inv_mem u.2) hb, MulAction.toPerm_apply, e]
  simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

theorem q_ne : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot

theorem sum_cnt (h : RamanujanSelberg.Unif w ϖ) : ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Ideal.absNorm w.asIdeal ^ i.choose 2 * cnt (RamanujanSelberg.blockScalarDiagonal i ϖ) x =
    if ∃ g ∈ RamanujanSelberg.KO w N, g.val = x then 1 else 0 := by
  have := Nat.finite_of_card_ne_zero ((AutomorphyLiftingStatement.card_res w).trans_ne q_ne)
  simp only [cnt, isIntegralLocalMatrix_iff_mem_range, ← AutomorphyLiftingStatement.card_res, RingHom.mem_range]
  refine (count (IsLocalRing.residue (w.adicCompletionIntegers K)) (ϖ := ⟨ϖ.1, Eq.trans_le h (by decide)⟩) (fun a => ?_) IsLocalRing.residue_surjective
    (w.adicCompletionIntegers K).subtype Subtype.val_injective (π := ϖ) rfl (K := RamanujanSelberg.KO w N) rfl x).trans (by congr)
  refine (IsLocalRing.residue_eq_zero_iff _).trans (((Valuation.mem_maximalIdeal_iff _ _).trans ?_).trans
    (Valuation.valuationSubring.integers _).dvd_iff_le.symm)
  show Valued.v a.1 < 1 ↔ Valued.v a.1 ≤ Valued.v ϖ.1
  rw [h, ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero]; rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin N) (w.adicCompletion K)) V} {v : V}
  (hv : ∀ a ∈ RamanujanSelberg.KO w N, ρ a v = v)
include hv

theorem sum_central (h : ∀ a, a * g = g * a) : ∑ y ∈ orb g, ρ y.out v = ρ g v := by
  obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) g
  rw [show orb g = {(g : _ ⧸ RamanujanSelberg.KO w N)} by ext; simp [mem_orb, h, eq_comm, -Subtype.exists]]; simp [e, hv]

theorem sum_inv {e : ℕ → ℂ} (h : ∀ j ≤ N, ∑ y ∈ orb (RamanujanSelberg.blockScalarDiagonal j ϖ), ρ y.out v = e j • v) (i) :
    ∑ y ∈ orb (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹, ρ y.out v = (e (N - i) / e N) • v := by
  by_cases ne : v = 0
  · simp [ne]
  have c (a : GL (Fin N) _) : a * RamanujanSelberg.blockScalarDiagonal N ϖ = RamanujanSelberg.blockScalarDiagonal N ϖ * a := by ext; simp [RamanujanSelberg.blockScalarDiagonal, mul_comm]
  have z := (sum_central hv c).symm.trans (h N le_rfl)
  have inj := (ρ.apply_bijective (RamanujanSelberg.blockScalarDiagonal N ϖ)).1
  obtain ⟨r, q⟩ : ∃ r : RamanujanSelberg.KO w N, RamanujanSelberg.blockScalarDiagonal i ϖ * (r.1 * RamanujanSelberg.blockScalarDiagonal (N - i) ϖ) = RamanujanSelberg.blockScalarDiagonal N ϖ * r.1 := by
    let r : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers K) := .of fun a b => if a = b.rev then 1 else 0
    have : r * r = 1 := Matrix.ext fun a b => by simp [r, Matrix.mul_apply, Matrix.one_apply]
    refine ⟨⟨_, ⟨r, r, this, this⟩, rfl⟩, Units.ext (Matrix.ext fun a b => ?_)⟩
    simp only [Units.val_mul, RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases e : a = b.rev
    · have := Fin.val_rev b
      split_ifs <;> first | omega | simp [r, e]
    · simp [r, e]
  apply inj
  rw [map_smul, z, smul_smul, div_mul_cancel₀ _ fun k => ne (inj (by simp [z, k])), ← h _ (N.sub_le i), map_sum]
  refine Finset.sum_equiv (MulAction.toPerm (RamanujanSelberg.blockScalarDiagonal N ϖ : GL (Fin N) _)) (fun y => ?_) fun y _ => ?_
  · rw [mem_orb, mem_orb]
    refine (Equiv.mulRight r).exists_congr fun k => ?_
    have : (Equiv.mulRight r k).1 * RamanujanSelberg.blockScalarDiagonal (N - i) ϖ = RamanujanSelberg.blockScalarDiagonal N ϖ * (k.1 * (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹) * r.1 := by
      rw [← c, mul_assoc _ (RamanujanSelberg.blockScalarDiagonal N ϖ), ← q]; simp [mul_assoc]
    rw [this, QuotientGroup.mk_mul_of_mem _ r.2]
    exact (smul_left_cancel_iff (RamanujanSelberg.blockScalarDiagonal N ϖ : GL (Fin N) _)).symm
  · obtain ⟨u, e⟩ := out_smul (RamanujanSelberg.blockScalarDiagonal N ϖ) y
    simp [e, hv]

end ArtinSoluble.L.Op.ZetaEulerProduct
