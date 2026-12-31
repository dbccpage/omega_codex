import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev O (x : LocalCorrespondence.LF) := x.v.adicCompletionIntegers x.F
abbrev ιO (x : LocalCorrespondence.LF) : O x →+* x.K := (x.v.adicCompletionIntegers x.F).subtype

theorem unif_v {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) := h

theorem exp_lt : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

theorem unif_lt {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v (ϖ : x.K) < 1 := by
  rw [unif_v h]; exact exp_lt

theorem unif_mem {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : (ϖ : x.K) ∈ O x := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact le_of_lt (unif_lt h)

def pO {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : O x := ⟨ϖ, unif_mem h⟩

theorem coe_pO_eq_uniformizer {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : ιO x (pO h) = ϖ := rfl

theorem pO_mem_maximalIdeal {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : pO h ∈ IsLocalRing.maximalIdeal (O x) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : Valued.v (((u : O x) : x.K) * (((u⁻¹ : (O x)ˣ) : O x) : x.K)) = 1 := by
    have e : ((u : O x) : x.K) * (((u⁻¹ : (O x)ˣ) : O x) : x.K) = 1 := by
      have := congrArg (fun y : O x => (y : x.K)) u.mul_inv
      exact_mod_cast this
    rw [e, map_one]
  rw [hu, map_mul] at h1
  have h2 : Valued.v ((((u⁻¹ : (O x)ˣ) : O x)) : x.K) ≤ 1 := ((u⁻¹ : (O x)ˣ) : O x).2
  have h3 : Valued.v ((pO h : O x) : x.K) * Valued.v ((((u⁻¹ : (O x)ˣ) : O x)) : x.K) ≤
      Valued.v ((pO h : O x) : x.K) := mul_le_of_le_one_right' h2
  rw [h1] at h3
  exact absurd (unif_lt h) (not_lt.2 h3)

theorem residue_uniformizer_eq_zero {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : IsLocalRing.residue (O x) (pO h) = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).2 (pO_mem_maximalIdeal h)

theorem map_one_add {m : ℕ} (p : O x) (X : IntegralLocalMatrix x n) :
    (1 + p ^ m • X).map (ιO x) = 1 + ((ιO x p) ^ m) • X.map (ιO x) := by
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp

theorem levelCongruence_iff_val_eq_map {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} {X : IntegralLocalMatrix x n} {g : x.G n} :
    InCongruenceSubgroup₂ ϖ m X g ↔ g.val = (1 + (pO h) ^ m • X).map (ιO x) := by
  rw [map_one_add]; rfl

theorem matrix_eq_of_inKm_of_inKm {ϖ : x.Kˣ} {m : ℕ} {X Y : IntegralLocalMatrix x n} {g : x.G n}
    (hX : InCongruenceSubgroup₂ ϖ m X g) (hY : InCongruenceSubgroup₂ ϖ m Y g) : X = Y := by
  unfold InCongruenceSubgroup₂ at hX hY
  rw [hX] at hY
  have h2 := add_left_cancel hY
  have hne : ((ϖ : x.K) ^ m) ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  refine Matrix.ext fun i j => Subtype.ext ?_
  have := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hne this


theorem unit_v (a : (O x)ˣ) : Valued.v ((a : O x) : x.K) = 1 := by
  have e : ((a : O x) : x.K) * (((a⁻¹ : (O x)ˣ) : O x) : x.K) = 1 := by
    have := congrArg (fun y : O x => (y : x.K)) a.mul_inv
    exact_mod_cast this
  have h1 : Valued.v ((a : O x) : x.K) * Valued.v (((a⁻¹ : (O x)ˣ) : O x) : x.K) = 1 := by
    rw [← map_mul, e, map_one]
  have h2 : Valued.v ((((a⁻¹ : (O x)ˣ) : O x)) : x.K) ≤ 1 := ((a⁻¹ : (O x)ˣ) : O x).2
  refine le_antisymm (a : O x).2 ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ Valued.v ((a : O x) : x.K) := mul_le_of_le_one_right' h2

theorem norm_le_one_O (a : O x) : ‖(a : x.K)‖ ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff.2 a.2

theorem norm_unit (a : (O x)ˣ) : ‖((a : O x) : x.K)‖ = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.2 (le_of_eq (unit_v a)))
    (Valued.toNormedField.one_le_norm_iff.2 (ge_of_eq (unit_v a)))

theorem map_val (u : GL (Fin n) (O x)) : (GeneralLinearGroup.map (ιO x) u).val = u.val.map (ιO x) := rfl

theorem intU_map (u : GL (Fin n) (O x)) : IsIntegralUnitDet (GeneralLinearGroup.map (ιO x) u).val := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [map_val]; exact norm_le_one_O _
  · rw [map_val]
    have hu : IsUnit u.val.det := (Matrix.isUnit_iff_isUnit_det _).1 u.isUnit
    have : (u.val.map (ιO x)).det = ιO x u.val.det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact norm_unit hu.unit

theorem mem_maximalCompact_iff_mem_integralGL {g : x.G n} : g ∈ IntegralPointsGL x n ↔ g ∈ RamanujanSelberg.KO x.v n := by
  constructor
  · rintro ⟨h1, h2⟩
    have hA : ∀ i j, g.val i j ∈ O x := fun i j => Valued.toNormedField.norm_le_one_iff.1 (h1.1 i j)
    have hB : ∀ i j, (g⁻¹).val i j ∈ O x := fun i j => Valued.toNormedField.norm_le_one_iff.1 (h2.1 i j)
    let A : Matrix (Fin n) (Fin n) (O x) := fun i j => ⟨g.val i j, hA i j⟩
    let B : Matrix (Fin n) (Fin n) (O x) := fun i j => ⟨(g⁻¹).val i j, hB i j⟩
    have eA : A.map (ιO x) = g.val := rfl
    have eB : B.map (ιO x) = (g⁻¹).val := rfl
    have inj : Function.Injective (fun M : Matrix (Fin n) (Fin n) (O x) => M.map (ιO x)) := by
      intro M N h
      exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
    have hAB : A * B = 1 := inj (by
      show (A * B).map (ιO x) = (1 : Matrix (Fin n) (Fin n) (O x)).map (ιO x)
      rw [Matrix.map_mul, eA, eB, Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.mul_inv)
    have hBA : B * A = 1 := inj (by
      show (B * A).map (ιO x) = (1 : Matrix (Fin n) (Fin n) (O x)).map (ιO x)
      rw [Matrix.map_mul, eA, eB, Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.inv_mul)
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext eA⟩
  · rintro ⟨u, rfl⟩
    refine ⟨intU_map u, ?_⟩
    rw [← map_inv]
    exact intU_map u⁻¹

theorem exists_integral_unit_of_levelCongruence {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) {X : IntegralLocalMatrix x n} {g : x.G n}
    (hg : InCongruenceSubgroup₂ ϖ m X g) : ∃ u : GL (Fin n) (O x), GeneralLinearGroup.map (ιO x) u = g ∧
      u.val = 1 + (pO h) ^ m • X := by
  rw [levelCongruence_iff_val_eq_map h] at hg
  set M : Matrix (Fin n) (Fin n) (O x) := 1 + (pO h) ^ m • X
  have hres : (IsLocalRing.residue (O x)).mapMatrix M = 1 := by
    ext i j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, map_pow, residue_uniformizer_eq_zero h, zero_pow (by omega : m ≠ 0), zero_mul, add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have hdet : IsLocalRing.residue (O x) M.det ≠ 0 := by
    rw [RingHom.map_det, hres, Matrix.det_one]; exact one_ne_zero
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hdet)
  exact ⟨hu.unit, Units.ext (by rw [map_val]; exact hg.symm), rfl⟩

theorem mem_integral_KO_of_inKm {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) {X : IntegralLocalMatrix x n} {g : x.G n}
    (hg : InCongruenceSubgroup₂ ϖ m X g) : g ∈ RamanujanSelberg.KO x.v n := by
  obtain ⟨u, hu, -⟩ := exists_integral_unit_of_levelCongruence h hm hg
  exact ⟨u, hu⟩

theorem scalarMatrix_val_eq_smul (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = (z : x.K) • (1 : Matrix (Fin n) (Fin n) x.K) := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.one_apply]

theorem scalarMatrix_mul_eq_mul (z : x.Kˣ) (g : x.G n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem scalarMatrix_map_mul (z w : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n (z * w) : x.G n) = RamanujanSelberg.blockScalarDiagonal n z * RamanujanSelberg.blockScalarDiagonal n w := by
  apply Units.ext
  rw [Units.val_mul, scalarMatrix_val_eq_smul, scalarMatrix_val_eq_smul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Units.val_mul]

theorem scalarMatrix_map_one : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := by
  apply Units.ext; rw [scalarMatrix_val_eq_smul]; simp

def ZKs (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) where
  carrier := CenterMulIntegralPoints x n
  one_mem' := ⟨1, 1, mem_maximalCompact_iff_mem_integralGL.2 (one_mem _), by rw [scalarMatrix_map_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨z, k, hk, rfl⟩ ⟨w, l, hl, rfl⟩
    refine ⟨z * w, k * l, mem_maximalCompact_iff_mem_integralGL.2 (mul_mem (mem_maximalCompact_iff_mem_integralGL.1 hk) (mem_maximalCompact_iff_mem_integralGL.1 hl)), ?_⟩
    rw [scalarMatrix_map_mul, mul_assoc, ← mul_assoc k, ← scalarMatrix_mul_eq_mul w k]; group
  inv_mem' := by
    rintro _ ⟨z, k, hk, rfl⟩
    refine ⟨z⁻¹, k⁻¹, mem_maximalCompact_iff_mem_integralGL.2 (inv_mem (mem_maximalCompact_iff_mem_integralGL.1 hk)), ?_⟩
    have : (RamanujanSelberg.blockScalarDiagonal n z⁻¹ : x.G n) = (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← scalarMatrix_map_mul, inv_mul_cancel, scalarMatrix_map_one]
    rw [this, _root_.mul_inv_rev, ← this]
    exact (scalarMatrix_mul_eq_mul _ _).symm

theorem mem_centreCompactSubgroup_iff {g : x.G n} : g ∈ ZKs x n ↔ g ∈ CenterMulIntegralPoints x n := Iff.rfl

theorem mem_centreCompact_of_mem_integralGL {g : x.G n} (hg : g ∈ RamanujanSelberg.KO x.v n) : g ∈ CenterMulIntegralPoints x n := ⟨1, g, mem_maximalCompact_iff_mem_integralGL.2 hg, by rw [scalarMatrix_map_one, one_mul]⟩

theorem mem_ZK_of_inKm {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {m : ℕ} (hm : 1 ≤ m) {X : IntegralLocalMatrix x n} {g : x.G n}
    (hg : InCongruenceSubgroup₂ ϖ m X g) : g ∈ CenterMulIntegralPoints x n := mem_centreCompact_of_mem_integralGL (mem_integral_KO_of_inKm h hm hg)

end ArtinGaloisProofs.a5_e1b
