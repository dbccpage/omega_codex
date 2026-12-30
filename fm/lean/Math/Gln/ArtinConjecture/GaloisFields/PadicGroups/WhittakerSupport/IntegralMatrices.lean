import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MackeyDiagonal
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev OO (x : LocalCorrespondence.LF) := x.v.adicCompletionIntegers x.F
abbrev IntegralLinearSubgroup (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) := SymplecticTransfer.IntegralGLSubgroup x.v (Fin n)
def ι (x : LocalCorrespondence.LF) : OO x →+* x.K := (OO x).subtype

theorem ι_apply (y : OO x) : ι x y = (y : x.K) := rfl

theorem norm_O (y : OO x) : ‖(y : x.K)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 y.2

theorem mem_maximalCompact_iff_mem_integralLinearSubgroup (g : x.G n) : g ∈ IntegralPointsGL x n ↔ g ∈ IntegralLinearSubgroup x n := by
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2.1⟩
  · rintro ⟨h1, h2⟩
    have hk : g ∈ IntegralLinearSubgroup x n := SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h1, h2⟩
    exact ⟨⟨h1, SymplecticTransfer.norm_det_integralGLSubgroup hk⟩, ⟨h2, SymplecticTransfer.norm_det_integralGLSubgroup (inv_mem hk)⟩⟩

theorem scalarMatrix_val_eq_scalar (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = Matrix.scalar (Fin n) (z : x.K) := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply]

theorem scalarMatrix_commute (z : x.Kˣ) (g : x.G n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  ext1
  simp only [Units.val_mul, scalarMatrix_val_eq_scalar]
  exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _)

theorem scalarMatrix_mul₂ (z z' : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n (z * z') : x.G n) = RamanujanSelberg.blockScalarDiagonal n z * RamanujanSelberg.blockScalarDiagonal n z' := by
  ext1
  simp only [Units.val_mul, scalarMatrix_val_eq_scalar, Units.val_mul, map_mul]

theorem scalarMatrix_one : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := by
  ext1
  simp [scalarMatrix_val_eq_scalar]

theorem scalarMatrix_inv (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n)⁻¹ = RamanujanSelberg.blockScalarDiagonal n z⁻¹ := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← scalarMatrix_mul₂, inv_mul_cancel, scalarMatrix_one]

def ZKs (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) where
  carrier := CenterMulIntegralPoints x n
  mul_mem' := by
    rintro _ _ ⟨z, k, hk, rfl⟩ ⟨z', k', hk', rfl⟩
    refine ⟨z * z', k * k', (mem_maximalCompact_iff_mem_integralLinearSubgroup _).2 (mul_mem ((mem_maximalCompact_iff_mem_integralLinearSubgroup _).1 hk) ((mem_maximalCompact_iff_mem_integralLinearSubgroup _).1 hk')), ?_⟩
    rw [scalarMatrix_mul₂, mul_assoc, ← mul_assoc k, ← scalarMatrix_commute, mul_assoc, mul_assoc]
  one_mem' := ⟨1, 1, (mem_maximalCompact_iff_mem_integralLinearSubgroup _).2 (one_mem _), by rw [scalarMatrix_one, one_mul]⟩
  inv_mem' := by
    rintro _ ⟨z, k, hk, rfl⟩
    refine ⟨z⁻¹, k⁻¹, (mem_maximalCompact_iff_mem_integralLinearSubgroup _).2 (inv_mem ((mem_maximalCompact_iff_mem_integralLinearSubgroup _).1 hk)), ?_⟩
    rw [_root_.mul_inv_rev, scalarMatrix_inv, scalarMatrix_commute]

theorem mem_centreCompactSubgroup {g : x.G n} : g ∈ ZKs x n ↔ g ∈ CenterMulIntegralPoints x n := Iff.rfl

theorem mem_centreCompact_of_mem_integralLinearSubgroup {g : x.G n} (h : g ∈ IntegralLinearSubgroup x n) : g ∈ CenterMulIntegralPoints x n :=
  ⟨1, g, (mem_maximalCompact_iff_mem_integralLinearSubgroup _).2 h, by rw [scalarMatrix_one, one_mul]⟩

theorem mem_integralGL_of_isUnit_det (M : IntegralLocalMatrix x n) (hM : IsUnit M.det) (g : x.G n) (hg : g.val = (ι x).mapMatrix M) :
    g ∈ IntegralLinearSubgroup x n := by
  have hI : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have e1 : g.val * (ι x).mapMatrix M⁻¹ = 1 := by rw [hg, ← map_mul, hI, map_one]
  have h2 : (g⁻¹).val = (ι x).mapMatrix M⁻¹ := by
    calc (g⁻¹).val = (g⁻¹).val * (g.val * (ι x).mapMatrix M⁻¹) := by rw [e1, mul_one]
      _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [hg]; exact norm_O (M i j)
  · rw [h2]; exact norm_O ((M⁻¹) i j)

theorem norm_unif' {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ)⁻¹ := by
  have := SymplecticTransfer.norm_of_val (v := x.v) hϖ
  rw [this, _root_.zpow_neg_one]; rfl

theorem one_lt_q : (1 : ℝ) < x.q := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem q_pos : (0 : ℝ) < x.q := lt_trans one_pos one_lt_q

theorem norm_unif_lt {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ < 1 := by
  rw [norm_unif' hϖ]; exact inv_lt_one_of_one_lt₀ one_lt_q

def ϖO {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : OO x := ⟨ϖ, (SymplecticTransfer.mem_int_iff _).2 (norm_unif_lt hϖ).le⟩

theorem residue_ϖO {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) : IsLocalRing.residue (OO x) (ϖO hϖ) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : ((u * u⁻¹ : (OO x)ˣ) : OO x) = 1 := by simp
  have h2 := congrArg (fun y : OO x => ‖(y : x.K)‖) h1
  simp only [Units.val_mul, hu] at h2
  have h3 : ‖((ϖO hϖ : OO x) : x.K)‖ * ‖(((u⁻¹ : (OO x)ˣ) : OO x) : x.K)‖ = 1 := by
    rw [← norm_mul]; simpa using h2
  have h4 := norm_O (((u⁻¹ : (OO x)ˣ) : OO x))
  have h5 : ‖((ϖO hϖ : OO x) : x.K)‖ < 1 := norm_unif_lt hϖ
  nlinarith [norm_nonneg ((ϖO hϖ : OO x) : x.K), norm_nonneg ((((u⁻¹ : (OO x)ˣ) : OO x) : x.K))]

theorem mem_KG_of_inKm {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) {X : IntegralLocalMatrix x n} {g : x.G n}
    (h : InCongruenceSubgroup₂ ϖ m X g) : g ∈ IntegralLinearSubgroup x n := by
  let M : IntegralLocalMatrix x n := 1 + (ϖO hϖ) ^ m • X
  have hg : g.val = (ι x).mapMatrix M := by
    rw [h]; ext i j
    simp [M, RingHom.mapMatrix_apply, ι_apply, Matrix.one_apply, ϖO]
    split_ifs <;> simp
  have hdet : IsUnit M.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    have : (IsLocalRing.residue (OO x)).mapMatrix M = 1 := by
      simp only [M, map_add, map_one, RingHom.mapMatrix_apply]
      ext i j
      simp [residue_ϖO hϖ, zero_pow (by omega : m ≠ 0)]
    rw [this, det_one]; exact one_ne_zero
  exact mem_integralGL_of_isUnit_det M hdet g hg

theorem mem_integralLinearSubgroup_of_unitriangular (g : x.G n) (h1 : g.val.BlockTriangular id) (h2 : ∀ i, g.val i i = 1)
    (h3 : ∀ i j, ‖g.val i j‖ ≤ 1) : g ∈ IntegralLinearSubgroup x n := by
  let M : IntegralLocalMatrix x n := Matrix.of fun i j => ⟨g.val i j, (SymplecticTransfer.mem_int_iff _).2 (h3 i j)⟩
  have hg : g.val = (ι x).mapMatrix M := by ext i j; rfl
  have hb : M.BlockTriangular id := fun i j hij => by
    apply Subtype.ext; exact h1 hij
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hb]
    exact Finset.prod_eq_one fun i _ => Subtype.ext (h2 i)
  exact mem_integralGL_of_isUnit_det M (by rw [hdet]; exact isUnit_one) g hg

end ArtinGaloisProofs.TorusConjugationUnipotent
