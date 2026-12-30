import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.WhittakerPairing
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.IsotypicProjector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_O_of_norm {a : x.K} (ha : ‖a‖ ≤ 1) : a ∈ O x := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact Valued.toNormedField.norm_le_one_iff.1 ha

def toInt (X : Matrix (Fin n) (Fin n) x.K) (h : ∀ i j, ‖X i j‖ ≤ 1) : IntegralLocalMatrix x n :=
  Matrix.of fun i j => ⟨X i j, mem_O_of_norm (h i j)⟩

theorem toInt_map (X : Matrix (Fin n) (Fin n) x.K) (h : ∀ i j, ‖X i j‖ ≤ 1) :
    (toInt X h).map (ιO x) = X := rfl

theorem mem_maximalCompact_of_integral_of_det_eq_one {g : x.G n} (h : ∀ i j, ‖g.val i j‖ ≤ 1) (hd : g.val.det = 1) : g ∈ RamanujanSelberg.KO x.v n := by
  have hdet : (toInt g.val h).det = 1 := by
    apply Subtype.ext
    show ιO x (toInt g.val h).det = ιO x 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, toInt_map, hd, map_one]
  have hu : IsUnit (toInt g.val h) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact isUnit_one)
  exact ⟨hu.unit, Units.ext (by rw [map_val]; exact toInt_map g.val h)⟩

theorem norm_le_of_mem_maximalCompact₂ {g : x.G n} (h : g ∈ RamanujanSelberg.KO x.v n) : ∀ i j, ‖g.val i j‖ ≤ 1 :=
  (mem_maximalCompact_iff_mem_integralGL.2 h).1.1

theorem mem_KO_of_mem_ZK_of_det_eq_one (hn : 1 ≤ n) {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (hd : g.val.det = 1) : g ∈ RamanujanSelberg.KO x.v n := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  have hv : (RamanujanSelberg.blockScalarDiagonal n z * k : x.G n).val = (z : x.K) • k.val := by
    rw [Units.val_mul, scalarMatrix_val_eq_smul, Matrix.smul_mul, Matrix.one_mul]
  refine mem_maximalCompact_of_integral_of_det_eq_one (fun i j => ?_) hd
  rw [hv, Matrix.det_smul, Fintype.card_fin] at hd
  have h1 : ‖(z : x.K)‖ ^ n = 1 := by
    have h2 : ‖(z : x.K) ^ n * k.val.det‖ = 1 := by rw [hd, norm_one]
    rwa [norm_mul, norm_pow, hk.1.2, mul_one] at h2
  have hz : ‖(z : x.K)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  rw [hv, Matrix.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
  exact hk.1.1 i j

theorem levelSubgroup_conj {ϖ : x.Kˣ} {m : ℕ} {X : IntegralLocalMatrix x n} {k g : x.G n} (hk : InCongruenceSubgroup₂ ϖ m X k)
    (hg : g ∈ CenterMulIntegralPoints x n) : ∃ Y : IntegralLocalMatrix x n, InCongruenceSubgroup₂ ϖ m Y (g⁻¹ * k * g) := by
  obtain ⟨z, c, hc, rfl⟩ := hg
  obtain ⟨u, rfl⟩ := mem_maximalCompact_iff_mem_integralGL.1 hc
  refine ⟨(u⁻¹).val * X * u.val, ?_⟩
  have e : (RamanujanSelberg.blockScalarDiagonal n z * GeneralLinearGroup.map (ιO x) u)⁻¹ * k * (RamanujanSelberg.blockScalarDiagonal n z * GeneralLinearGroup.map (ιO x) u)
      = GeneralLinearGroup.map (ιO x) u⁻¹ * k * GeneralLinearGroup.map (ιO x) u := by
    rw [map_inv, _root_.mul_inv_rev]
    have hz : (RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * k * RamanujanSelberg.blockScalarDiagonal n z = k := by rw [mul_assoc, ← scalarMatrix_mul_eq_mul z k]; group
    calc _ = (GeneralLinearGroup.map (ιO x) u)⁻¹ * ((RamanujanSelberg.blockScalarDiagonal n z)⁻¹ * k * RamanujanSelberg.blockScalarDiagonal n z) * GeneralLinearGroup.map (ιO x) u := by
          group
      _ = _ := by rw [hz]
  show InCongruenceSubgroup₂ ϖ m _ (_ * k * _)
  unfold InCongruenceSubgroup₂ at hk ⊢
  erw [e]
  rw [Units.val_mul, Units.val_mul, map_val, map_val, hk]
  show _ = 1 + ((ϖ : x.K) ^ m) • ((u⁻¹).val * X * u.val).map (ιO x)
  have h1 : (u⁻¹).val.map (ιO x) * u.val.map (ιO x) = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul]; simp
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul,
    Matrix.smul_mul]
  rfl

theorem rho_deep (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} (hL : L.Has e ϖ ψ₀ β)
    {X : IntegralLocalMatrix x n} {k : x.G n} (hk : InCongruenceSubgroup₂ ϖ e X k) (b : L.V) : L.ρ k b = b := by
  obtain ⟨a, ha, hθ⟩ := hL
  let S : Submodule ℂ L.V :=
    { carrier := {b | ∀ (X : IntegralLocalMatrix x n) (k : x.G n), InCongruenceSubgroup₂ ϖ e X k → L.ρ k b = b}
      zero_mem' := fun X k _ => map_zero _
      add_mem' := fun {p q} hp hq X k hX => by rw [map_add, hp X k hX, hq X k hX]
      smul_mem' := fun r p hp X k hX => by rw [map_smul, hp X k hX] }
  have haS : a ∈ S := by
    intro X k hX
    have hX' : InCongruenceSubgroup₂ ϖ (e - 1) ((pO h) ^ 1 • X) k := by
      have e2 : e = (e - 1) + 1 := by omega
      rw [levelCongruence_iff_val_eq_map h] at hX ⊢
      rw [smul_smul, ← pow_add, ← e2]
      exact hX
    rw [hθ _ k hX', thetaV_deep h ψ₀ β le_rfl, one_smul]
  have hS : ∀ g ∈ CenterMulIntegralPoints x n, ∀ p ∈ S, L.ρ g p ∈ S := by
    intro g hg p hp X k hX
    obtain ⟨Y, hY⟩ := levelSubgroup_conj hX hg
    have hkz : k ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hX
    have hyz : g⁻¹ * k * g ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm h (by omega) hY
    rw [← rho_mul L hkz hg, show k * g = g * (g⁻¹ * k * g) by group, rho_mul L hg hyz, hp Y _ hY]
  rcases L.irr S hS with h0 | h1
  · exact absurd ((Submodule.mem_bot ℂ).1 (h0 ▸ haS)) ha
  · exact (h1 ▸ Submodule.mem_top : b ∈ S) X k hk

theorem uni_det {u : x.G n} (hu : IsUpperUnitriangularLocal u) : u.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hu.1]
  exact Finset.prod_eq_one fun i _ => hu.2 i

theorem uni_diag {A B : Matrix (Fin n) (Fin n) x.K} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hA hj, zero_mul]
    · rw [hB hj, mul_zero]
  · simp

def superdiagSum₂ (M : Matrix (Fin n) (Fin n) x.K) : x.K :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then M i j else 0

theorem superdiagSum_mul {A B : x.G n} (hA : IsUpperUnitriangularLocal A) (hB : IsUpperUnitriangularLocal B) : superdiagSum₂ (A * B).val = superdiagSum₂ A.val + superdiagSum₂ B.val := by
  unfold superdiagSum₂
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · have hne : i ≠ j := fun h => by subst h; omega
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i j hne]
    · rw [hA.2, hB.2, one_mul, mul_one, add_comm]
    · intro c _ hc
      rcases lt_or_ge c.val i.val with hci | hci
      · rw [hA.1 (show id c < id i from Fin.lt_def.2 hci), zero_mul]
      · have : j.val < c.val := by
          have h1 := Fin.val_ne_of_ne hc.1
          have h2 := Fin.val_ne_of_ne hc.2
          omega
        rw [hB.1 (show id j < id c from Fin.lt_def.2 this), mul_zero]
    · simp
    · simp
  · simp

def UnitriangularSubgroup₄ (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (x.G n) where
  carrier := {u | IsUpperUnitriangularLocal u}
  one_mem' := ⟨by simpa using Matrix.blockTriangular_one (b := id), fun i => by simp⟩
  mul_mem' {A B} hA hB := ⟨by rw [Units.val_mul]; exact hA.1.mul hB.1, fun i => by
    rw [Units.val_mul, uni_diag hA.1 hB.1, hA.2, hB.2, one_mul]⟩
  inv_mem' {A} hA := by
    haveI : Invertible A.val := A.invertible
    have hi : (A⁻¹).val.BlockTriangular id := by
      rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hA.1
    refine ⟨hi, fun i => ?_⟩
    have h := uni_diag hi hA.1 i
    rw [Units.inv_mul, hA.2, mul_one, Matrix.one_apply_eq] at h
    exact h.symm

def cj (t : x.G n) : UnitriangularSubgroup₄ x n →* x.G n where
  toFun u := t⁻¹ * u * t
  map_one' := by simp
  map_mul' u w := by simp [mul_assoc]

theorem unipotentConj_apply (t : x.G n) (u : UnitriangularSubgroup₄ x n) : cj t u = t⁻¹ * u * t := rfl

theorem det_unipotentConj (t : x.G n) (u : UnitriangularSubgroup₄ x n) : (cj t u).val.det = 1 := by
  rw [unipotentConj_apply, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, uni_det u.2, mul_one, ← Matrix.det_mul,
    Units.inv_mul, Matrix.det_one]

def U0 (t : x.G n) : Subgroup (UnitriangularSubgroup₄ x n) := (RamanujanSelberg.KO x.v n).comap (cj t)

theorem unipotentChar_eq_apply_superdiagSum (ψ : AddChar x.K Circle) (u : x.G n) : superdiagonalCharacter ψ u = (ψ (superdiagSum₂ u.val) : ℂ) := by
  unfold superdiagonalCharacter superdiagSum₂
  rfl

theorem superdiagSum_one : superdiagSum₂ (1 : x.G n).val = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · exact Matrix.one_apply_ne (fun h => by subst h; omega)
  · rfl

theorem unipotentChar_one (ψ : AddChar x.K Circle) : superdiagonalCharacter ψ (1 : x.G n) = 1 := by
  rw [unipotentChar_eq_apply_superdiagSum, superdiagSum_one, AddChar.map_zero_eq_one, Circle.coe_one]

theorem unipotentChar_mul (ψ : AddChar x.K Circle) {u w : x.G n} (hu : IsUpperUnitriangularLocal u) (hw : IsUpperUnitriangularLocal w) :
    superdiagonalCharacter ψ (u * w) = superdiagonalCharacter ψ u * superdiagonalCharacter ψ w := by
  rw [unipotentChar_eq_apply_superdiagSum, unipotentChar_eq_apply_superdiagSum, unipotentChar_eq_apply_superdiagSum, superdiagSum_mul hu hw, AddChar.map_add_eq_mul, Circle.coe_mul]

def psH (ψ : AddChar x.K Circle) : UnitriangularSubgroup₄ x n →* ℂ where
  toFun u := superdiagonalCharacter ψ u.1
  map_one' := unipotentChar_one ψ
  map_mul' u w := unipotentChar_mul ψ u.2 w.2

theorem unipotentCharHom_ne_zero (ψ : AddChar x.K Circle) (u : UnitriangularSubgroup₄ x n) : psH ψ u ≠ 0 := Circle.coe_ne_zero _

end ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup
