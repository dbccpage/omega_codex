import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1c
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_unif {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ := by
  rw [SymplecticTransfer.norm_of_val x.v h, _root_.zpow_neg_one]

theorem scalarMatrix_val_eq_smul_one (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = (z : x.K) • (1 : Matrix (Fin n) (Fin n) x.K) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [RamanujanSelberg.blockScalarDiagonal]
  · simp [RamanujanSelberg.blockScalarDiagonal, h]

theorem scalarMatrix_central₂ (z : x.Kˣ) (g : x.G n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarMatrix_val_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem scalarElement_mul (z z' : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n (z * z') : x.G n) = RamanujanSelberg.blockScalarDiagonal n z * RamanujanSelberg.blockScalarDiagonal n z' := by
  apply Units.ext
  rw [Units.val_mul, scalarMatrix_val_eq_smul_one, scalarMatrix_val_eq_smul_one, scalarMatrix_val_eq_smul_one, smul_mul_smul, one_mul, Units.val_mul]

theorem scalarElement_one : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := by
  apply Units.ext
  rw [scalarMatrix_val_eq_smul_one]; simp

theorem mem_maximalCompact_iff_integralGL {g : x.G n} : g ∈ IntegralPointsGL x n ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2.1⟩
  · rintro ⟨h1, h2⟩
    have hk : g ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h1, h2⟩
    exact ⟨⟨h1, (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk).2⟩, ⟨h2, (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (inv_mem hk)).2⟩⟩

def ZKs (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) where
  carrier := CenterMulIntegralPoints x n
  one_mem' := ⟨1, 1, mem_maximalCompact_iff_integralGL.2 (one_mem _), by rw [scalarElement_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨z, k, hk, rfl⟩ ⟨z', k', hk', rfl⟩
    refine ⟨z * z', k * k', mem_maximalCompact_iff_integralGL.2 (mul_mem (mem_maximalCompact_iff_integralGL.1 hk) (mem_maximalCompact_iff_integralGL.1 hk')), ?_⟩
    rw [scalarElement_mul, mul_assoc, ← mul_assoc k, ← scalarMatrix_central₂ z' k]
    group
  inv_mem' := by
    rintro _ ⟨z, k, hk, rfl⟩
    refine ⟨z⁻¹, k⁻¹, mem_maximalCompact_iff_integralGL.2 (inv_mem (mem_maximalCompact_iff_integralGL.1 hk)), ?_⟩
    have hd : (RamanujanSelberg.blockScalarDiagonal n z⁻¹ : x.G n) = (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← scalarElement_mul, inv_mul_cancel, scalarElement_one]
    rw [hd, _root_.mul_inv_rev, ← hd]; exact (scalarMatrix_central₂ _ _).symm

theorem mem_centreCompactSubgroup_iff_mem {g : x.G n} : g ∈ ZKs x n ↔ g ∈ CenterMulIntegralPoints x n := Iff.rfl

theorem integralGL_le_ZKs : SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) ≤ ZKs x n := fun k hk =>
  ⟨1, k, mem_maximalCompact_iff_integralGL.2 hk, by rw [scalarElement_one, one_mul]⟩

theorem mem_principalCongruenceSubgroup_of_inKm₃ {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 0 < m) {X : IntegralLocalMatrix x n} {g : x.G n}
    (h : InCongruenceSubgroup₂ ϖ m X g) : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm]
  intro i j
  have hg : g.val - 1 = ((ϖ : x.K) ^ m) • X.map (fun y => (y : x.K)) := by
    rw [h]; abel
  rw [hg]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, norm_pow, norm_unif hϖ]
  have hX : ‖((X i j : x.v.adicCompletionIntegers x.F) : x.K)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 (X i j).2
  calc _ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ m * 1 := mul_le_mul_of_nonneg_left hX (pow_pos (SymplecticTransfer.inv_residueCard_pos₂ x.v) m).le
    _ = _ := mul_one _

theorem unif_nonunit {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (hi : (ϖ : x.K) ∈ x.v.adicCompletionIntegers x.F) :
    IsLocalRing.residue (x.v.adicCompletionIntegers x.F) ⟨ϖ, hi⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ‖((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F).val‖ ≤ 1 :=
    (SymplecticTransfer.mem_int_iff _).1 (u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ).val.2
  have h2 : (ϖ : x.K) * ((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F).val = 1 := by
    have := congrArg Subtype.val (u.mul_inv)
    rw [hu] at this
    exact this
  have h3 := congrArg norm h2
  rw [norm_mul, norm_one, norm_unif hϖ] at h3
  have := SymplecticTransfer.inv_residueCard_lt_one₂ x.v
  have h0 := SymplecticTransfer.inv_residueCard_pos₂ x.v
  nlinarith [norm_nonneg (((u⁻¹ : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F).val)]

theorem exists_inKm_residue_eq_zero_of_mem_congruence {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 1 ≤ e) {g : x.G n}
    (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) e) :
    ∃ X : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ (e - 1) X g ∧ X.map (IsLocalRing.residue _) = 0 := by
  have hq := SymplecticTransfer.inv_residueCard_pos₂ x.v
  have hn : ‖(ϖ : x.K)‖ ≤ 1 := by rw [norm_unif hϖ]; exact (SymplecticTransfer.inv_residueCard_lt_one₂ x.v).le
  have hi : (ϖ : x.K) ∈ x.v.adicCompletionIntegers x.F := (SymplecticTransfer.mem_int_iff _).2 hn
  have hY : ∀ i j, ((ϖ : x.K) ^ e)⁻¹ * (g.val - 1) i j ∈ x.v.adicCompletionIntegers x.F := fun i j => by
    rw [SymplecticTransfer.mem_int_iff, norm_mul, norm_inv, norm_pow, norm_unif hϖ]
    have := hg.1 i j
    rw [inv_pow, inv_inv]
    calc SymplecticTransfer.qv x.v ^ e * ‖(g.val - 1) i j‖ ≤ SymplecticTransfer.qv x.v ^ e * (SymplecticTransfer.qv x.v)⁻¹ ^ e :=
          mul_le_mul_of_nonneg_left this (pow_pos (SymplecticTransfer.residueCard_pos₃ x.v) e).le
      _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_pos (SymplecticTransfer.residueCard_pos₃ x.v) e).ne']
  let X : IntegralLocalMatrix x n := Matrix.of fun i j => (⟨ϖ, hi⟩ : x.v.adicCompletionIntegers x.F) * ⟨_, hY i j⟩
  refine ⟨X, ?_, ?_⟩
  · show g.val = _
    ext i j
    have key : ((X i j : x.v.adicCompletionIntegers x.F) : x.K) = (ϖ : x.K) * (((ϖ : x.K) ^ e)⁻¹ * (g.val - 1) i j) := rfl
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, key, smul_eq_mul]
    have hϖ0 : (ϖ : x.K) ≠ 0 := ϖ.ne_zero
    have : (ϖ : x.K) ^ (e - 1) * ((ϖ : x.K) * (((ϖ : x.K) ^ e)⁻¹ * (g.val - 1) i j)) = (g.val - 1) i j := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel he, mul_inv_cancel₀ (pow_ne_zero _ hϖ0), one_mul]
    rw [this, Matrix.sub_apply]; abel
  · ext i j
    simp only [X, Matrix.map_apply, Matrix.of_apply, map_mul, unif_nonunit hϖ hi, zero_mul, Matrix.zero_apply]

end ArtinGaloisProofs.a5_e1c
