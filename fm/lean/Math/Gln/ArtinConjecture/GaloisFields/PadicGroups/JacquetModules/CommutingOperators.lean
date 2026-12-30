import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModuleHypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.LeviDoubleCosets
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.JacquetOperatorsCommute
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n i : ℕ} (σ : LocalCorrespondence.Irr x n) (χ : x.K →*₀ ℂ)

theorem conj_uni (g : Lev x n i) (u : RamanujanSelberg.Blk n i → x.K) :
    ∃ u' : RamanujanSelberg.Blk n i → x.K, g.1 * RamanujanSelberg.uni u = RamanujanSelberg.uni u' * g.1 := by
  set M : Matrix (Fin n) (Fin n) x.K := g.1.val * RamanujanSelberg.blk u * (g.1⁻¹ : GL (Fin n) x.K).val with hM
  refine ⟨fun p => M p.1.1 p.1.2, Units.ext ?_⟩
  have h1 : idem x n i * RamanujanSelberg.blk u = RamanujanSelberg.blk u := Matrix.ext fun a b => by
    rw [idem, diagonal_mul]
    by_cases ha : a.val < i <;> simp [RamanujanSelberg.blk, ha]
  have h2 : RamanujanSelberg.blk u * idem x n i = 0 := Matrix.ext fun a b => by
    rw [idem, mul_diagonal]
    by_cases hb : b.val < i <;> simp [RamanujanSelberg.blk, hb, Nat.not_le.2]
  have e1 : idem x n i * M = M := by
    simp only [hM, ← mul_assoc, lev_iff.1 g.2]
    rw [mul_assoc g.1.val, h1]
  have e2 : M * idem x n i = 0 := by
    rw [hM, mul_assoc, ← lev_iff.1 (inv_mem g.2 : g.1⁻¹ ∈ Lev x n i), ← mul_assoc, mul_assoc g.1.val, h2,
      mul_zero, zero_mul]
  have e : RamanujanSelberg.blk (fun p : RamanujanSelberg.Blk n i => M p.1.1 p.1.2) = M := Matrix.ext fun a b => by
    have a1 := congrFun (congrFun e1 a) b
    have a2 := congrFun (congrFun e2 a) b
    rw [idem, diagonal_mul] at a1
    rw [idem, mul_diagonal] at a2
    by_cases ha : a.val < i
    · by_cases hb : b.val < i
      · simp only [hb, if_true, mul_one, Matrix.zero_apply] at a2
        simp [RamanujanSelberg.blk, ha, Nat.not_le.2 hb, a2]
      · simp [RamanujanSelberg.blk, ha, Nat.le_of_not_lt hb]
    · simp only [ha, if_false, zero_mul] at a1
      simp [RamanujanSelberg.blk, ha, ← a1]
  simp only [Units.val_mul, RamanujanSelberg.uni]
  rw [e, mul_add, mul_one, add_mul, one_mul, hM, mul_assoc (g.1.val * RamanujanSelberg.blk u), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, mul_one]

theorem stable (g : Lev x n i) : JacquetKernel σ i ≤ (JacquetKernel σ i).comap (σ.π g.1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, a, rfl⟩
  obtain ⟨u', e⟩ := conj_uni g u
  refine Submodule.subset_span ⟨u', σ.π g.1 a, ?_⟩
  rw [map_sub, ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply]

def rho : Lev x n i →* Module.End ℂ (Jac σ i) where
  toFun g := (JacquetKernel σ i).mapQ (JacquetKernel σ i) (σ.π g.1) (stable σ g)
  map_one' := by refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_); simp
  map_mul' g h := by refine Submodule.linearMap_qext _ (LinearMap.ext fun a => ?_); simp

theorem rho_mk (g : Lev x n i) (a : σ.V) :
    rho σ g (Submodule.Quotient.mk a : Jac σ i) = Submodule.Quotient.mk (σ.π g.1 a) := rfl

theorem det2_mul {a b : GL (Fin n) x.K} (ha : IsLev i a) : secondBlockDet i (a * b) = secondBlockDet i a * secondBlockDet i b := by
  rw [secondBlockDet, secondBlockDet, secondBlockDet, ← det_mul]
  congr 1
  refine Matrix.ext fun p q => ?_
  simp only [submatrix_apply, Units.val_mul, mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun c : Fin n => i ≤ c.val) (by simp)
    fun c => a.val p.1 c * b.val c q.1]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_).symm
  have hp := p.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rw [ha p.1 c (by omega), zero_mul]

theorem det2_one : secondBlockDet i (1 : GL (Fin n) x.K) = 1 := by
  rw [secondBlockDet, Units.val_one, submatrix_one _ Subtype.coe_injective, det_one]

def tau : Lev x n i →* Module.End ℂ (Jac σ i) where
  toFun g := (χ (secondBlockDet i g.1))⁻¹ • rho σ g
  map_one' := by rw [Subgroup.coe_one, det2_one, map_one, inv_one, one_smul, map_one]
  map_mul' g h := by
    rw [Subgroup.coe_mul, det2_mul g.2, map_mul, mul_inv, map_mul, smul_mul_smul_comm]

theorem tau_apply (g : Lev x n i) (y : Jac σ i) : tau σ χ g y = (χ (secondBlockDet i g.1))⁻¹ • rho σ g y := rfl

theorem chi_ne (g : Lev x n i) : χ (secondBlockDet i g.1) ≠ 0 := by
  have h : secondBlockDet i g.1 * secondBlockDet i (g⁻¹ : Lev x n i).1 = 1 := by
    rw [← det2_mul g.2, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, det2_one]
  exact (map_ne_zero χ).2 (left_ne_zero_of_mul_eq_one h)

theorem fixed_of_mem_jacquetEigenspace {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) : ∀ k ∈ LeviIntegralPoints₃ x n i, tau σ χ k y = y := by
  intro k hk
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a, rfl, ha⟩ := h
    rw [tau_apply, rho_mk, ha k.1 (by rw [lo_eq]; exact ⟨hk, k.2⟩), inv_smul_smul₀ (chi_ne χ k)]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]

theorem mem_jacquetEigenspace_of_fixed {y : Jac σ i} (hy : ∀ k ∈ LeviIntegralPoints₃ x n i, tau σ χ k y = y) : y ∈ JacquetModuleEigenspace σ i χ := by
  refine Submodule.subset_span ⟨Quotient.out y, Quotient.out_eq y, fun l hl => ?_⟩
  rw [lo_eq] at hl
  have h := hy ⟨l, hl.2⟩ hl.1
  have e : (Submodule.Quotient.mk (Quotient.out y) : Jac σ i) = y := Quotient.out_eq y
  rw [← rho_mk σ ⟨l, hl.2⟩ (Quotient.out y), e]
  rw [tau_apply, inv_smul_eq_iff₀ (chi_ne χ _)] at h
  exact h

def JacquetHeckeOperator (l : Lev x n i) : Module.End ℂ (Jac σ i) := op (tau σ χ) (hfn l)

theorem jacquetHeckeOperator_mem (l : Lev x n i) {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) : JacquetHeckeOperator σ χ l y ∈ JacquetModuleEigenspace σ i χ :=
  mem_jacquetEigenspace_of_fixed σ χ fun _ hk => op_fix (hfn l) (fixed_of_mem_jacquetEigenspace σ χ hy) hk

theorem jacquetHeckeOperator_comm (l l' : Lev x n i) {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) :
    JacquetHeckeOperator σ χ l (JacquetHeckeOperator σ χ l' y) = JacquetHeckeOperator σ χ l' (JacquetHeckeOperator σ χ l y) :=
  op_comm (hfn l) (hfn l') (gelfand (hfn l) (hfn l')) (fixed_of_mem_jacquetEigenspace σ χ hy)

theorem jacquetHeckeOperator_eq_hkQ (l : Lev x n i) {y : Jac σ i} (hy : y ∈ JacquetModuleEigenspace σ i χ) : JacquetHeckeOperator σ χ l y = hkQ σ i χ l.1 y := by
  let ι : Lev x n i ⧸ LeviIntegralPoints₃ x n i → GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i := fun δ => QuotientGroup.mk δ.out.1
  have inj : Function.Injective ι := fun δ ε e => by
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' ε, QuotientGroup.eq]
    have h := QuotientGroup.eq.1 e
    rw [lo_eq] at h
    exact h.1
  have im : ι '' {δ | δ.out ∈ LeviDoubleCoset l} =
      MulAction.orbit (IntegralLeviSubgroup (x := x) (n := n) i) (l.1 : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, ⟨a, ha, b, hb, e⟩, rfl⟩
      refine ⟨⟨a.1, by rw [lo_eq]; exact ⟨ha, a.2⟩⟩, ?_⟩
      change QuotientGroup.mk (a.1 * l.1) = QuotientGroup.mk δ.out.1
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul]
      exact (QuotientGroup.mk_mul_of_mem _ (by rw [lo_eq]; exact ⟨hb, b.2⟩)).symm
    · rintro _ ⟨⟨k, hk⟩, rfl⟩
      have hk' : k ∈ RamanujanSelberg.KO x.v n ⊓ Lev x n i := lo_eq (x := x) (n := n) i ▸ hk
      let k' : Lev x n i := ⟨k, hk'.2⟩
      obtain ⟨b, hb, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := LeviIntegralPoints₃ x n i) (k' * l)
      refine ⟨((k' * l : Lev x n i) : Lev x n i ⧸ LeviIntegralPoints₃ x n i), ⟨k', hk'.1, b, hb, e⟩, ?_⟩
      change QuotientGroup.mk (((k' * l : Lev x n i) : Lev x n i ⧸ LeviIntegralPoints₃ x n i)).out.1 = QuotientGroup.mk (k * l.1)
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul]
      exact QuotientGroup.mk_mul_of_mem _ (by rw [lo_eq]; exact ⟨hb, b.2⟩)
  rw [JacquetHeckeOperator, op_apply, hkQ, hk, ← im, finsum_mem_image inj.injOn, finsum_mem_def]
  refine finsum_congr fun δ => ?_
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq]
  by_cases hd : δ.out ∈ LeviDoubleCoset l
  · rw [if_pos hd, if_pos hd, one_smul]
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) δ.out.1
    have hb' : b.1 ∈ RamanujanSelberg.KO x.v n ⊓ Lev x n i := lo_eq (x := x) (n := n) i ▸ b.2
    conv_lhs => rw [← fixed_of_mem_jacquetEigenspace σ χ hy ⟨b.1, hb'.2⟩ hb'.1, ← Module.End.mul_apply, ← map_mul, tau_apply]
    rw [hb]
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  · rw [if_neg hd, if_neg hd, zero_smul]

end ArtinGaloisProofs.JacquetOperatorsCommute

namespace ArtinGalois.ParahoricJacquetModule
open ArtinGalois.CyclicBaseChangeInputs ArtinGaloisProofs.JacquetOperatorsCommute

theorem jacComm_holds : JacComm := by
  intro x n i c σ _ _ ϖ χ _
  let T : GL (Fin n) x.K → Module.End ℂ (JacquetModuleEigenspace σ i χ) := fun l =>
    if h : IsLev i l then (JacquetHeckeOperator σ χ ⟨l, h⟩).restrict fun _ hy => jacquetHeckeOperator_mem σ χ _ hy else 0
  have lev : ∀ l : GL (Fin n) x.K, (∃ j, l = lp j ϖ ∨ l = lm i j ϖ) → IsLev i l := fun l hl => by
    obtain ⟨j, rfl | rfl⟩ := hl
    exacts [lp_lev i j ϖ, lm_lev i j ϖ]
  refine ⟨T, fun l hl y => ?_, fun l l' hl hl' => LinearMap.ext fun y => Subtype.ext ?_⟩
  · simp only [T, dif_pos (lev l hl)]
    exact jacquetHeckeOperator_eq_hkQ σ χ _ y.2
  · simp only [T, dif_pos (lev l hl), dif_pos (lev l' hl')]
    exact jacquetHeckeOperator_comm σ χ _ _ y.2

end ArtinGalois.ParahoricJacquetModule
