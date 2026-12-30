import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.TwistedAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.ParahoricCongruenceSubgroup
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymplecticTransfer
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n i c : ℕ}
local instance instNeZeroKOfNat : NeZero (1 : x.K) := ⟨one_ne_zero⟩

theorem lev_iff {g : GL (Fin n) x.K} : IsLev i g ↔ bB i g.val = 0 ∧ bC i g.val = 0 := by
  constructor
  · intro h
    exact ⟨Matrix.ext fun a b => h a.1 b.1 (iff_of_true a.2 (not_lt.2 b.2)),
      Matrix.ext fun a b => h a.1 b.1 (iff_of_false (not_lt.2 a.2) (not_not.2 b.2))⟩
  · rintro ⟨h1, h2⟩ a b h
    rcases lt_or_ge a.val i with ha | ha
    · exact congrFun (congrFun h1 ⟨a, ha⟩) ⟨b, not_lt.1 (h.1 ha)⟩
    · exact congrFun (congrFun h2 ⟨a, ha⟩) ⟨b, by_contra fun hb => not_lt.2 ha (h.2 hb)⟩
theorem det_of_lowerLeftBlock_eq_zero {M : Mx x n} (h : bC i M = 0) : M.det = (bA i M).det * (bD i M).det := by
  rw [← det_submatrix_equiv_self (eB n i) M, submatrix_eq_fromBlocks, h, det_fromBlocks_zero₂₁]
theorem uni_blocks (u : RamanujanSelberg.Blk n i → x.K) : bA i (RamanujanSelberg.uni u).val = 1 ∧
    bB i (RamanujanSelberg.uni u).val = Matrix.of (fun (a : PI n i) (b : SecondBlockIndex₂ n i) => u ⟨(a.1, b.1), a.2, b.2⟩) ∧
    bC i (RamanujanSelberg.uni u).val = 0 ∧ bD i (RamanujanSelberg.uni u).val = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Matrix.ext fun a b => ?_
  · show (1 + RamanujanSelberg.blk u) a.1 b.1 = _
    simp [RamanujanSelberg.blk, Matrix.one_apply, Subtype.ext_iff, not_le.2 b.2]
  · show (1 + RamanujanSelberg.blk u) a.1 b.1 = _
    have : a.1 ≠ b.1 := fun e => by have := a.2; have := b.2; rw [e] at *; omega
    simp [RamanujanSelberg.blk, this, a.2, b.2]
  · show (1 + RamanujanSelberg.blk u) a.1 b.1 = _
    have : a.1 ≠ b.1 := fun e => by have := a.2; have := b.2; rw [e] at *; omega
    simp [RamanujanSelberg.blk, this, not_lt.2 a.2]
  · show (1 + RamanujanSelberg.blk u) a.1 b.1 = _
    simp [RamanujanSelberg.blk, Matrix.one_apply, Subtype.ext_iff, not_lt.2 a.2]
theorem uni_of {g : GL (Fin n) x.K} (hA : bA i g.val = 1) (hC : bC i g.val = 0) (hD : bD i g.val = 1) :
    g = RamanujanSelberg.uni (i := i) fun p => g.val p.1.1 p.1.2 := by
  obtain ⟨e1, e2, e3, e4⟩ := uni_blocks (x := x) (n := n) (i := i) fun p => g.val p.1.1 p.1.2
  exact Units.ext (ext_fourBlocks (hA.trans e1.symm) (Eq.trans (Matrix.ext fun _ _ => rfl) e2.symm) (hC.trans e3.symm)
    (hD.trans e4.symm))
theorem uni_add (u w : RamanujanSelberg.Blk n i → x.K) : RamanujanSelberg.uni (u + w) = RamanujanSelberg.uni u * RamanujanSelberg.uni w := by
  obtain ⟨e1, e2, e3, e4⟩ := uni_blocks u
  obtain ⟨f1, f2, f3, f4⟩ := uni_blocks w
  obtain ⟨g1, g2, g3, g4⟩ := uni_blocks (u + w)
  obtain ⟨m1, m2, m3, m4⟩ := mul_blocks (i := i) (RamanujanSelberg.uni u).val (RamanujanSelberg.uni w).val
  refine Units.ext (ext_fourBlocks (i := i) ?_ ?_ ?_ ?_)
  · simp [m1, e1, f1, g1, f3]
  · rw [g2, Units.val_mul, m2, e1, e2, f2, f4, Matrix.one_mul, Matrix.mul_one, add_comm]
    exact Matrix.ext fun _ _ => rfl
  · simp [m3, e3, f3, g3]
  · simp [m4, e3, e4, f4, g4]
theorem uni_zero : RamanujanSelberg.uni (0 : RamanujanSelberg.Blk n i → x.K) = 1 := by
  have := uni_add (0 : RamanujanSelberg.Blk n i → x.K) 0
  rw [add_zero] at this
  exact mul_left_cancel (this.symm.trans (mul_one _).symm)
theorem uni_neg (u : RamanujanSelberg.Blk n i → x.K) : RamanujanSelberg.uni (-u) = (RamanujanSelberg.uni u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← uni_add, neg_add_cancel, uni_zero])
theorem mem_integralUnipotent_iff {g : GL (Fin n) x.K} :
    g ∈ NO (x := x) i ↔ ∃ u : RamanujanSelberg.Blk n i → x.K, (∀ p, ‖u p‖ ≤ 1) ∧ g = RamanujanSelberg.uni u := by
  refine ⟨fun hg => ?_, fun ⟨u, hu, e⟩ => Subgroup.subset_closure ⟨u, fun p => (val_one _).2 (hu p), e⟩⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg => obtain ⟨u, hu, e⟩ := hg; exact ⟨u, fun p => (val_one _).1 (hu p), e⟩
  | one => exact ⟨0, fun p => by simp, uni_zero.symm⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    exact ⟨u + w, fun p => norm_add_le_of_le_local (hu p) (hw p), (uni_add u w).symm⟩
  | inv a _ ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    exact ⟨-u, fun p => by simpa using hu p, (uni_neg u).symm⟩
theorem integralUnipotent_comm : ∀ a ∈ NO (x := x) (n := n) i, ∀ b ∈ NO (x := x) (n := n) i, a * b = b * a := by
  intro a ha b hb
  obtain ⟨u, -, rfl⟩ := mem_integralUnipotent_iff.1 ha
  obtain ⟨w, -, rfl⟩ := mem_integralUnipotent_iff.1 hb
  rw [← uni_add, ← uni_add, add_comm]
theorem mem_congruenceSet_of_integralUnipotent (c : ℕ) {g : GL (Fin n) x.K} (hg : g ∈ NO (x := x) i) : g ∈ ParahoricCongruenceSet x n i c ∧ secondBlockDet i g = 1 := by
  obtain ⟨u, hu, rfl⟩ := mem_integralUnipotent_iff.1 hg
  obtain ⟨e1, e2, e3, e4⟩ := uni_blocks u
  refine ⟨⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, fun a b => by rw [e3]; simpa using (uniformizerPowNorm_pos c).le⟩, ?_⟩
  · show ‖(1 + RamanujanSelberg.blk u) a b‖ ≤ 1
    refine norm_add_le_of_le_local (IsIntegralMatrix₃.one a b) ?_
    simp only [RamanujanSelberg.blk, Matrix.of_apply]
    split_ifs with h
    · exact hu _
    · simp
  · rw [det_of_lowerLeftBlock_eq_zero e3, e1, e4, det_one, det_one, mul_one, norm_one]
  · rw [secondBlockDet_eq_det_block, e4, det_one]
theorem uni_int {u : RamanujanSelberg.Blk n i → x.K} (h : RamanujanSelberg.uni u ∈ IntegralGLSubgroup x.v (Fin n)) (p : RamanujanSelberg.Blk n i) : ‖u p‖ ≤ 1 := by
  have := (mem_integralGLSubgroup.1 h).1 p.1.1 p.1.2
  rwa [show (RamanujanSelberg.uni u).val p.1.1 p.1.2 = u p from
    congrFun (congrFun (uni_blocks u).2.1 ⟨p.1.1, p.2.1⟩) ⟨p.1.2, p.2.2⟩] at this
theorem lev_conj {l : GL (Fin n) x.K} (hl : IsLev i l) (u : RamanujanSelberg.Blk n i → x.K) :
    ∃ w : RamanujanSelberg.Blk n i → x.K, l⁻¹ * RamanujanSelberg.uni u * l = RamanujanSelberg.uni w := by
  obtain ⟨hB, hC⟩ := lev_iff.1 hl
  have hA : IsUnit (bA i l.val).det := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 l.isUnit
    rw [det_of_lowerLeftBlock_eq_zero hC] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨i1, i2, i3, i4⟩ := mul_blocks (i := i) (l⁻¹).val l.val
  rw [l.inv_mul] at i1 i2 i3 i4
  obtain ⟨o1, o2, o3, o4⟩ := one_blocks (x := x) (n := n) (i := i)
  simp only [o1, o3, o4, hB, hC, Matrix.mul_zero, add_zero, zero_add] at i1 i3 i4
  have hC' : bC i (l⁻¹).val = 0 := by
    have := congrArg (· * (bA i l.val)⁻¹) i3
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA] using this.symm
  obtain ⟨e1, e2, e3, e4⟩ := uni_blocks u
  refine ⟨_, uni_of ?_ ?_ ?_⟩
  · simpa [Units.val_mul, -Matrix.coe_units_inv, (mul_blocks _ _).1, (mul_blocks _ _).2.1, e1, e3, hC] using i1.symm
  · simp [Units.val_mul, -Matrix.coe_units_inv, (mul_blocks _ _).2.2.1, (mul_blocks _ _).2.2.2, e1, e3, hC, hC']
  · simpa [Units.val_mul, -Matrix.coe_units_inv, (mul_blocks _ _).2.2.1, (mul_blocks _ _).2.2.2, e3, e4, hB, hC'] using i4.symm
theorem mem_map_lev {l g : GL (Fin n) x.K} (hl : IsLev i l) (hg : g ∈ NO (x := x) i)
    (h : l⁻¹ * g * l ∈ IntegralGLSubgroup x.v (Fin n)) : g ∈ (NO (x := x) i).map (MulAut.conj l).toMonoidHom := by
  obtain ⟨u, hu, rfl⟩ := mem_integralUnipotent_iff.1 hg
  obtain ⟨w, hw⟩ := lev_conj hl u
  refine Subgroup.mem_map.2 ⟨_, mem_integralUnipotent_iff.2 ⟨w, uni_int (hw ▸ h), hw⟩, ?_⟩
  simp [mul_assoc]
theorem small {l : GL (Fin n) x.K} (hl : IsLev i l) :
    ∃ M, NO (x := x) i ⊓ PrincipalCongruenceSubgroupGL x.v (Fin n) M ≤ (NO (x := x) i).map (MulAut.conj l).toMonoidHom := by
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL (v := x.v) (U := {g : GL (Fin n) x.K | l⁻¹ * g * l ∈ IntegralGLSubgroup x.v (Fin n)})
    ((integralGLSubgroup_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)).mem_nhds (by simp))
  exact ⟨M, fun g hg => mem_map_lev hl hg.1 (hM g hg.2)⟩
theorem fin_lev {l : GL (Fin n) x.K} (hl : IsLev i l) :
    Finite (NO (x := x) i ⧸ ((NO (x := x) i).map (MulAut.conj l).toMonoidHom).subgroupOf (NO i)) := by
  obtain ⟨M, hM⟩ := small hl
  exact fin_open integralGLSubgroup_compact (principalCongruenceSubgroupGL_open M) (fun g hg => (mem_congruenceSet_of_integralUnipotent 0 hg).1.1) hM

theorem lp_blocks (t : x.Kˣ) : bA i (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val = (t : x.K) • 1 ∧ bB i (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val = 0 ∧
    bC i (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val = 0 ∧ bD i (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Matrix.ext fun a b => ?_
  · simp [bA, ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, Matrix.diagonal_apply, Matrix.one_apply, Subtype.ext_iff, a.2]
  · have : a.1 ≠ b.1 := fun e => by have := a.2; have := b.2; rw [e] at *; omega
    simp [bB, ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, this]
  · have : a.1 ≠ b.1 := fun e => by have := a.2; have := b.2; rw [e] at *; omega
    simp [bC, ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, this]
  · simp [bD, ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, Matrix.diagonal_apply, Matrix.one_apply, Subtype.ext_iff, not_lt.2 a.2]
theorem lp_lev (t : x.Kˣ) : IsLev i (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t) := lev_iff.2 ⟨(lp_blocks t).2.1, (lp_blocks t).2.2.1⟩
theorem lp_mul (t s : x.Kˣ) : ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (t * s) = ArtinGalois.CyclicBaseChangeInputs.lp i t * ArtinGalois.CyclicBaseChangeInputs.lp i s := by
  obtain ⟨e1, e2, e3, e4⟩ := lp_blocks (x := x) (n := n) (i := i) t
  obtain ⟨f1, f2, f3, f4⟩ := lp_blocks (x := x) (n := n) (i := i) s
  obtain ⟨g1, g2, g3, g4⟩ := lp_blocks (x := x) (n := n) (i := i) (t * s)
  obtain ⟨m1, m2, m3, m4⟩ := mul_blocks (i := i) (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i s).val
  refine Units.ext (ext_fourBlocks (i := i) ?_ ?_ ?_ ?_)
  · simp [m1, e1, e2, f1, f3, g1, smul_smul, mul_comm]
  · simp [m2, e2, f2, g2]
  · simp [m3, e3, f3, g3]
  · simp [m4, e4, e3, f4, g4]
theorem lp_one : ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (1 : x.Kˣ) = 1 := by
  have := lp_mul (x := x) (n := n) (i := i) 1 1
  rw [one_mul] at this
  exact mul_left_cancel (this.symm.trans (mul_one _).symm)
theorem lp_inv (t : x.Kˣ) : (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t)⁻¹ = ArtinGalois.CyclicBaseChangeInputs.lp i t⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← lp_mul, mul_inv_cancel, lp_one])
theorem lp_comm {g : GL (Fin n) x.K} (hg : IsLev i g) (t : x.Kˣ) : g * ArtinGalois.CyclicBaseChangeInputs.lp i t = ArtinGalois.CyclicBaseChangeInputs.lp i t * g := by
  obtain ⟨hB, hC⟩ := lev_iff.1 hg
  obtain ⟨e1, e2, e3, e4⟩ := lp_blocks (x := x) (n := n) (i := i) t
  obtain ⟨m1, m2, m3, m4⟩ := mul_blocks (i := i) g.val (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val
  obtain ⟨k1, k2, k3, k4⟩ := mul_blocks (i := i) (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val g.val
  refine Units.ext (ext_fourBlocks (i := i) ?_ ?_ ?_ ?_)
  · simp [m1, k1, e1, e2, hB, hC]
  · simp [m2, k2, e2, e4, hB]
  · simp [m3, k3, e3, hC]
  · simp [m4, k4, e2, e4, hB, hC]
theorem conj_uni (t : x.Kˣ) (u : RamanujanSelberg.Blk n i → x.K) :
    ArtinGalois.CyclicBaseChangeInputs.lp i t * RamanujanSelberg.uni u * (ArtinGalois.CyclicBaseChangeInputs.lp i t)⁻¹ = RamanujanSelberg.uni ((t : x.K) • u) := by
  rw [mul_inv_eq_iff_eq_mul]
  obtain ⟨e1, e2, e3, e4⟩ := lp_blocks (x := x) (n := n) (i := i) t
  obtain ⟨f1, f2, f3, f4⟩ := uni_blocks u
  obtain ⟨g1, g2, g3, g4⟩ := uni_blocks ((t : x.K) • u)
  obtain ⟨m1, m2, m3, m4⟩ := mul_blocks (i := i) (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val (RamanujanSelberg.uni u).val
  obtain ⟨k1, k2, k3, k4⟩ := mul_blocks (i := i) (RamanujanSelberg.uni ((t : x.K) • u)).val (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t).val
  refine Units.ext (ext_fourBlocks (i := i) ?_ ?_ ?_ ?_)
  · simp [m1, k1, e1, e2, e3, f1, f3, g1]
  · rw [Units.val_mul, Units.val_mul, m2, k2, e1, e2, e4, f2, g1, g2, Matrix.zero_mul, add_zero, Matrix.one_mul,
      zero_add, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    exact Matrix.ext fun _ _ => rfl
  · simp [m3, k3, e3, f3, g3, g4]
  · simp [m4, k4, e3, e4, f4, g3, g4]
theorem map_lp_le {t : x.Kˣ} (ht : ‖(t : x.K)‖ ≤ 1) :
    (NO (x := x) (n := n) i).map (MulAut.conj (ArtinGalois.CyclicBaseChangeInputs.lp i t)).toMonoidHom ≤ NO i := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨u, hu, rfl⟩ := mem_integralUnipotent_iff.1 hg
  refine mem_integralUnipotent_iff.2 ⟨_, fun p => ?_, conj_uni t u⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ ht (norm_nonneg _) (hu p)
theorem decomp {ϖ : x.Kˣ} (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {g : GL (Fin n) x.K} (hg : g ∈ ParahoricCongruenceSet x n i c) :
    ∃ u l m : GL (Fin n) x.K, u ∈ NO (x := x) i ∧ (IsLev i l ∧ l ∈ ParahoricCongruenceSet x n i (c + 1)) ∧
      (m ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) c ∧ secondBlockDet i m = 1 ∧ ∀ t : x.Kˣ, ‖(t : x.K)‖ ≤ ‖(ϖ : x.K)‖ →
        (ArtinGalois.CyclicBaseChangeInputs.lp i t)⁻¹ * m * ArtinGalois.CyclicBaseChangeInputs.lp i t ∈ ParahoricCongruenceSet x n i (c + 1) ∧ secondBlockDet i ((ArtinGalois.CyclicBaseChangeInputs.lp i t)⁻¹ * m * ArtinGalois.CyclicBaseChangeInputs.lp i t) = 1) ∧
      g = u * l * m ∧ secondBlockDet i g = secondBlockDet i l := by
  obtain ⟨iA, iB, iC, iD⟩ := blk_int (i := i) (mem_integralGLSubgroup.1 hg.1).1
  obtain ⟨hI, hu⟩ := inv_int iD (diag_unit hc hg).2
  set X := bB i g.val * (bD i g.val)⁻¹ with hX
  let u : RamanujanSelberg.Blk n i → x.K := fun p => X ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩
  have hun : RamanujanSelberg.uni u ∈ NO (x := x) i := mem_integralUnipotent_iff.2 ⟨u, fun p => im_mul iB hI _ _, rfl⟩
  obtain ⟨e1, e2, e3, e4⟩ := uni_blocks (-u)
  have eX : bB i (RamanujanSelberg.uni (-u)).val = -X := e2.trans (Matrix.ext fun _ _ => rfl)
  set g1 := RamanujanSelberg.uni (-u) * g with hg1
  have h1 : g1 ∈ ParahoricCongruenceSet x n i c := congruenceSet_mul_mem (mem_congruenceSet_of_integralUnipotent c (uni_neg u ▸ inv_mem hun)).1 hg
  have b2 : bB i g1.val = 0 := by
    rw [hg1, Units.val_mul, (mul_blocks _ _).2.1, e1, eX, Matrix.one_mul, Matrix.neg_mul, hX, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, add_neg_cancel]
  have b4 : bD i g1.val = bD i g.val := by
    rw [hg1, Units.val_mul, (mul_blocks _ _).2.2.2, e3, e4, Matrix.one_mul, Matrix.zero_mul, zero_add]
  obtain ⟨jA, jB, jC, jD⟩ := blk_int (i := i) (mem_integralGLSubgroup.1 h1.1).1
  obtain ⟨m1, m2, m3, m4⟩ := blocks_matrixOfFourBlocks (x := x) (bA i g1.val) 0 0 (bD i g1.val)
  have hd : ‖(matrixOfFourBlocks (bA i g1.val) 0 0 (bD i g1.val)).det‖ = 1 := by
    rw [det_matrixOfFourBlocks_zero, norm_mul, (diag_unit hc h1).1, (diag_unit hc h1).2, one_mul]
  let l : GL (Fin n) x.K := GeneralLinearGroup.mkOfDetNeZero (matrixOfFourBlocks (bA i g1.val) 0 0 (bD i g1.val))
    (fun e => by simp [e] at hd)
  have hl : l ∈ IntegralGLSubgroup x.v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun a b => by
    show ‖matrixOfFourBlocks _ _ _ _ a b‖ ≤ 1
    simp only [matrixOfFourBlocks, Matrix.submatrix_apply]
    rcases (eB n i).symm a with a | a <;> rcases (eB n i).symm b with b | b <;>
      first | exact jA a b | exact jD a b | simp, hd⟩
  have hls : ∀ k, l ∈ ParahoricCongruenceSet x n i k := fun k => ⟨hl, fun a b => by
    rw [show bC i l.val = 0 from m3]; simpa using (uniformizerPowNorm_pos k).le⟩
  obtain ⟨n1, n2, n3, n4⟩ := blocks_matrixOfFourBlocks (x := x) 1 0 ((bD i g.val)⁻¹ * bC i g1.val) (1 : Matrix (SecondBlockIndex₂ n i) (SecondBlockIndex₂ n i) x.K)
  have em : (l⁻¹ * g1).val = matrixOfFourBlocks 1 0 ((bD i g.val)⁻¹ * bC i g1.val) 1 := by
    have : l.val * matrixOfFourBlocks 1 0 ((bD i g.val)⁻¹ * bC i g1.val) 1 = g1.val := by
      show matrixOfFourBlocks _ _ _ _ * _ = _
      refine ext_fourBlocks (i := i) ?_ ?_ ?_ ?_
      · simp [(mul_blocks _ _).1, m1, m2, n1, n3]
      · simp [(mul_blocks _ _).2.1, m1, m2, n2, n4, b2]
      · rw [(mul_blocks _ _).2.2.1, m3, m4, n1, n3, b4, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
      · simp [(mul_blocks _ _).2.2.2, m3, m4, n2, n4]
    rw [Units.val_mul]
    conv_lhs => rw [← this]
    rw [← Matrix.mul_assoc, l.inv_mul, Matrix.one_mul]
  have hC : ∀ a b, ‖((bD i g.val)⁻¹ * bC i g1.val) a b‖ ≤ ep x c := fun a b => by
    simpa using norm_mul_entry_le_nonarchimedean zero_le_one (uniformizerPowNorm_pos c).le hI h1.2 a b
  refine ⟨RamanujanSelberg.uni u, l, l⁻¹ * g1, hun, ⟨lev_iff.2 ⟨m2, m3⟩, hls _⟩, ⟨(mem_principalCongruenceSubgroupGL_pos hc).2 fun a b => ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [em, Matrix.sub_apply]
    rcases lt_or_ge a.val i with ha | ha <;> rcases lt_or_ge b.val i with hb | hb
    · rw [show matrixOfFourBlocks 1 0 _ 1 a b = _ from congrFun (congrFun n1 ⟨a, ha⟩) ⟨b, hb⟩]
      simpa [Matrix.one_apply] using (uniformizerPowNorm_pos c).le
    · rw [show matrixOfFourBlocks 1 0 _ 1 a b = _ from congrFun (congrFun n2 ⟨a, ha⟩) ⟨b, hb⟩]
      simpa [Matrix.one_apply, show a ≠ b from fun e => by subst e; omega] using (uniformizerPowNorm_pos c).le
    · rw [show matrixOfFourBlocks 1 0 _ 1 a b = _ from congrFun (congrFun n3 ⟨a, ha⟩) ⟨b, hb⟩,
        Matrix.one_apply_ne (show a ≠ b from fun e => by subst e; omega), sub_zero]
      exact hC _ _
    · rw [show matrixOfFourBlocks 1 0 _ 1 a b = _ from congrFun (congrFun n4 ⟨a, ha⟩) ⟨b, hb⟩]
      simpa [Matrix.one_apply] using (uniformizerPowNorm_pos c).le
  · rw [secondBlockDet_eq_det_block, em, n4, det_one]
  · intro t ht
    obtain ⟨p1, p2, p3, p4⟩ := lp_blocks (x := x) (n := n) (i := i) t
    obtain ⟨r1, r2, r3, r4⟩ := lp_blocks (x := x) (n := n) (i := i) t⁻¹
    rw [lp_inv]
    set k := ArtinGalois.CyclicBaseChangeInputs.lp i t⁻¹ * (l⁻¹ * g1) * ArtinGalois.CyclicBaseChangeInputs.lp i t with hk
    have q1 : bA i k.val = 1 := by
      simp [hk, em, (mul_blocks _ _).1, (mul_blocks _ _).2.1, p1, p3, r1, r2, n1, smul_smul]
    have q2 : bB i k.val = 0 := by
      simp [hk, em, (mul_blocks _ _).1, (mul_blocks _ _).2.1, p2, r2, n2]
    have q3 : bC i k.val = (t : x.K) • ((bD i g.val)⁻¹ * bC i g1.val) := by
      simp [hk, em, (mul_blocks _ _).2.2.1, (mul_blocks _ _).2.2.2, p1, p3, r3, r4, n3]
    have q4 : bD i k.val = 1 := by
      simp [hk, em, (mul_blocks _ _).2.2.1, (mul_blocks _ _).2.2.2, p2, p4, r3, r4, n4]
    have sm : ∀ a b, ‖bC i k.val a b‖ ≤ ep x (c + 1) := fun a b => by
      rw [q3, Matrix.smul_apply, smul_eq_mul, norm_mul, ep, pow_succ']
      exact mul_le_mul (ht.trans_eq (norm_pi hw)) (hC a b) (norm_nonneg _) (inv_residueCard_pos₂ _).le
    refine ⟨⟨mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩, sm⟩, by rw [secondBlockDet_eq_det_block, q4, det_one]⟩
    · rcases lt_or_ge a.val i with ha | ha <;> rcases lt_or_ge b.val i with hb | hb
      · rw [show k.val a b = _ from congrFun (congrFun q1 ⟨a, ha⟩) ⟨b, hb⟩]; exact IsIntegralMatrix₃.one _ _
      · rw [show k.val a b = _ from congrFun (congrFun q2 ⟨a, ha⟩) ⟨b, hb⟩]; simp
      · exact (sm ⟨a, ha⟩ ⟨b, hb⟩).trans (ep_level_le_one _)
      · rw [show k.val a b = _ from congrFun (congrFun q4 ⟨a, ha⟩) ⟨b, hb⟩]; exact IsIntegralMatrix₃.one _ _
    · rw [← det_submatrix_equiv_self (eB n i), submatrix_eq_fromBlocks, q2, det_fromBlocks_zero₁₂, q1, q4, det_one, det_one, mul_one, norm_one]
  · rw [mul_assoc, mul_inv_cancel_left, hg1, uni_neg, mul_inv_cancel_left]
  · rw [secondBlockDet_eq_det_block, secondBlockDet_eq_det_block, ← b4]
    exact congrArg Matrix.det m4.symm

end ArtinGaloisProofs.f41
