import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OrdinaryPart.DoubleCosetFiniteness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev ee (a : ℤ) : WithZero (Multiplicative ℤ) := WithZero.exp (-a)

theorem valuationPower_zero : ee 0 = 1 := by simp [ee]
theorem valuationPower_mul (a b : ℤ) : ee a * ee b = ee (a + b) := by rw [← WithZero.exp_add]; congr 1; ring
theorem valuationPower_le_iff {a b : ℤ} : ee a ≤ ee b ↔ b ≤ a := by rw [WithZero.exp_le_exp]; omega
theorem ee_lt_one_of_pos {a : ℤ} (h : 0 < a) : ee a < 1 := by
  rw [← valuationPower_zero, WithZero.exp_lt_exp]; omega
theorem ee_le_one_of_nonneg {a : ℤ} (h : 0 ≤ a) : ee a ≤ 1 := by rw [← valuationPower_zero, valuationPower_le_iff]; exact h

theorem valuation_uniformizer_zpow₃ {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (a : ℤ) : Valued.v ((ϖ ^ a : x.Kˣ) : x.K) = ee a := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu,
    ← WithZero.exp_zsmul]
  simp [ee]

def EntriesValuationLe₄ (a : ℤ) (X : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ i j, Valued.v (X i j) ≤ ee a

theorem EntriesValuationLe₄.mono {a b : ℤ} {X : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ a X) (hab : b ≤ a) : EntriesValuationLe₄ b X :=
  fun i j => (h i j).trans (valuationPower_le_iff.2 hab)
theorem EntriesValuationLe₄.zero (a : ℤ) : EntriesValuationLe₄ (x := x) (n := n) a 0 := fun i j => by simp
theorem EntriesValuationLe₄.one : EntriesValuationLe₄ (x := x) (n := n) 0 1 := fun i j => by
  rw [Matrix.one_apply, valuationPower_zero]; split_ifs <;> simp
theorem EntriesValuationLe₄.add {a : ℤ} {X Y : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ a X) (h' : EntriesValuationLe₄ a Y) : EntriesValuationLe₄ a (X + Y) :=
  fun i j => Valuation.map_add_le _ (h i j) (h' i j)
theorem EntriesValuationLe₄.neg {a : ℤ} {X : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ a X) : EntriesValuationLe₄ a (-X) := fun i j => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact h i j
theorem EntriesValuationLe₄.sub {a : ℤ} {X Y : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ a X) (h' : EntriesValuationLe₄ a Y) : EntriesValuationLe₄ a (X - Y) :=
  fun i j => Valuation.map_sub_le _ (h i j) (h' i j)
theorem EntriesValuationLe₄.mul {a b : ℤ} {X Y : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ a X) (h' : EntriesValuationLe₄ b Y) : EntriesValuationLe₄ (a + b) (X * Y) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun c _ => ?_
    rw [map_mul, ← valuationPower_mul]
    exact mul_le_mul' (h i c) (h' c j)
theorem EntriesValuationLe₄.mul_int {a : ℤ} {X Y : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ a X) (h' : EntriesValuationLe₄ 0 Y) : EntriesValuationLe₄ a (X * Y) := by
  simpa using h.mul h'
theorem EntriesValuationLe₄.int_mul {a : ℤ} {X Y : Matrix (Fin n) (Fin n) x.K} (h : EntriesValuationLe₄ 0 X) (h' : EntriesValuationLe₄ a Y) : EntriesValuationLe₄ a (X * Y) := by
  simpa using h.mul h'

def PrincipalCongruenceSubgroup₈ (M : ℕ) : Subgroup (GL (Fin n) x.K) where
  carrier := {g | EntriesValuationLe₄ 0 g.val ∧ EntriesValuationLe₄ 0 (g⁻¹).val ∧ EntriesValuationLe₄ M (g.val - 1)}
  one_mem' := ⟨EntriesValuationLe₄.one, by simpa using EntriesValuationLe₄.one, by simpa using EntriesValuationLe₄.zero _⟩
  mul_mem' := by
    rintro g h ⟨g1, g2, g3⟩ ⟨h1, h2, h3⟩
    refine ⟨g1.mul_int h1, ?_, ?_⟩
    · rw [_root_.mul_inv_rev]; exact h2.mul_int g2
    · have e : (g * h).val - 1 = (g.val - 1) * h.val + (h.val - 1) := by rw [Units.val_mul]; noncomm_ring
      rw [e]; exact (g3.mul_int h1).add h3
  inv_mem' := by
    rintro g ⟨g1, g2, g3⟩
    refine ⟨g2, by rwa [inv_inv], ?_⟩
    have e : (g⁻¹).val - 1 = -((g⁻¹).val * (g.val - 1)) := by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [e]; exact (g2.int_mul g3).neg

theorem mem_principalCongruenceSubgroup_iff₂ {M : ℕ} {g : GL (Fin n) x.K} :
    g ∈ PrincipalCongruenceSubgroup₈ M ↔ EntriesValuationLe₄ 0 g.val ∧ EntriesValuationLe₄ 0 (g⁻¹).val ∧ EntriesValuationLe₄ (M : ℤ) (g.val - 1) := Iff.rfl

theorem Kc_antitone₂ {M M' : ℕ} (h : M ≤ M') : (PrincipalCongruenceSubgroup₈ M' : Subgroup (GL (Fin n) x.K)) ≤ PrincipalCongruenceSubgroup₈ M :=
  fun _ hg => ⟨hg.1, hg.2.1, hg.2.2.mono (by omega)⟩

theorem mem_K0 {g : GL (Fin n) x.K} : g ∈ PrincipalCongruenceSubgroup₈ 0 ↔ EntriesValuationLe₄ 0 g.val ∧ EntriesValuationLe₄ 0 (g⁻¹).val :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by simpa using h.1.sub EntriesValuationLe₄.one⟩⟩

theorem principalCongruenceSubgroup_le_zero (M : ℕ) : (PrincipalCongruenceSubgroup₈ M : Subgroup (GL (Fin n) x.K)) ≤ PrincipalCongruenceSubgroup₈ 0 := Kc_antitone₂ (Nat.zero_le _)

theorem conj_mem_Kc {M : ℕ} {k g : GL (Fin n) x.K} (hk : k ∈ PrincipalCongruenceSubgroup₈ 0) (hg : g ∈ PrincipalCongruenceSubgroup₈ M) : k * g * k⁻¹ ∈ PrincipalCongruenceSubgroup₈ M := by
  refine ⟨?_, ?_, ?_⟩
  · exact (mem_K0.1 (mul_mem (mul_mem hk (principalCongruenceSubgroup_le_zero M hg)) (inv_mem hk))).1
  · exact (mem_K0.1 (mul_mem (mul_mem hk (principalCongruenceSubgroup_le_zero M hg)) (inv_mem hk))).2
  · have e : (k * g * k⁻¹).val - 1 = k.val * (g.val - 1) * (k⁻¹).val := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]; exact ((mem_K0.1 hk).1.int_mul hg.2.2).mul_int (mem_K0.1 hk).2

theorem mem_integralGL_iff_mem_principalCongruenceSubgroup {g : GL (Fin n) x.K} : g ∈ RamanujanSelberg.KO x.v n ↔ g ∈ PrincipalCongruenceSubgroup₈ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine mem_K0.2 ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [valuationPower_zero]; exact (u.val a b).2
    · rw [valuationPower_zero, ← map_inv]; exact ((u⁻¹).val a b).2
  · rw [mem_K0]
    rintro ⟨h1, h2⟩
    let O := x.v.adicCompletionIntegers x.F
    let A : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨g.val a b, (h1 a b).trans valuationPower_zero.le⟩
    let C : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨(g⁻¹).val a b, (h2 a b).trans valuationPower_zero.le⟩
    have hinj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* _) := fun P Q h => by
      exact Matrix.ext fun a b => Subtype.ext (congrFun (congrFun h a) b)
    have hA : O.subtype.mapMatrix A = g.val := rfl
    have hC : O.subtype.mapMatrix C = (g⁻¹).val := rfl
    have e1 : A * C = 1 := hinj (by rw [map_mul, map_one, hA, hC, Units.mul_inv])
    have e2 : C * A = 1 := hinj (by rw [map_mul, map_one, hA, hC, Units.inv_mul])
    exact ⟨⟨A, C, e1, e2⟩, Units.ext rfl⟩

theorem K0_open : IsOpen ((PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) := by
  have h : ((PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) = (RamanujanSelberg.KO x.v n : Set _) :=
    Set.ext fun g => mem_integralGL_iff_mem_principalCongruenceSubgroup.symm
  rw [h, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open

theorem K0_compact : IsCompact ((PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) := by
  have h : ((PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) = (RamanujanSelberg.KO x.v n : Set _) :=
    Set.ext fun g => mem_integralGL_iff_mem_principalCongruenceSubgroup.symm
  rw [h, RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact

def dg (d : Fin n → x.Kˣ) : GL (Fin n) x.K where
  val := Matrix.diagonal fun i => (d i : x.K)
  inv := Matrix.diagonal fun i => ((d i)⁻¹ : x.Kˣ)
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp

theorem diagonalGL_val₆ (d : Fin n → x.Kˣ) : (dg d).val = Matrix.diagonal fun i => (d i : x.K) := rfl
theorem diagonalGL_mul₃ (d e : Fin n → x.Kˣ) : dg d * dg e = dg (d * e) := by
  apply Units.ext; rw [Units.val_mul, diagonalGL_val₆, diagonalGL_val₆, Matrix.diagonal_mul_diagonal]; simp [diagonalGL_val₆]
theorem diagonalUnit_inv₆ (d : Fin n → x.Kˣ) : (dg d)⁻¹ = dg d⁻¹ := Units.ext rfl
theorem diagonalGL_comm₅ (d e : Fin n → x.Kˣ) : dg d * dg e = dg e * dg d := by rw [diagonalGL_mul₃, diagonalGL_mul₃, mul_comm]
theorem conj_diagonalGL_apply (d : Fin n → x.Kˣ) (g : GL (Fin n) x.K) (a b : Fin n) :
    ((dg d)⁻¹ * g * dg d).val a b = ((d a : x.K))⁻¹ * g.val a b * d b := by
  rw [Units.val_mul, Units.val_mul, diagonalUnit_inv₆, diagonalGL_val₆, diagonalGL_val₆, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp

theorem isOpen_principalCongruenceSubgroup₅ (M : ℕ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) :
    IsOpen ((PrincipalCongruenceSubgroup₈ M : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) := by
  have hS : IsOpen {g : GL (Fin n) x.K | ∀ i j, Valued.v ((g.val - 1) i j * ((ϖ ^ (-(M : ℤ)) : x.Kˣ) : x.K)) ≤ 1} := by
    simp only [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    refine IsOpen.preimage
      (f := fun g : GL (Fin n) x.K => (g.val - 1) i j * ((ϖ ^ (-(M : ℤ)) : x.Kˣ) : x.K)) ?_
      (show IsOpen {a : x.K | Valued.v a ≤ 1} from Valued.isOpen_valuationSubring x.K)
    exact (((Units.continuous_val (M := Matrix (Fin n) (Fin n) x.K)).sub continuous_const).matrix_elem i j).mul
      continuous_const
  have e : ((PrincipalCongruenceSubgroup₈ M : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) =
      ((PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) : Set (GL (Fin n) x.K)) ∩
        {g : GL (Fin n) x.K | ∀ i j, Valued.v ((g.val - 1) i j * ((ϖ ^ (-(M : ℤ)) : x.Kˣ) : x.K)) ≤ 1} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_setOf_eq, mem_principalCongruenceSubgroup_iff₂, map_mul, valuation_uniformizer_zpow₃ hu]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2, (h1.sub EntriesValuationLe₄.one).mono (by simp)⟩, fun i j => (mul_le_mul' (h3 i j) le_rfl).trans ?_⟩
      rw [valuationPower_mul, add_neg_cancel, valuationPower_zero]
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      refine ⟨h1, h2, fun i j => ?_⟩
      have := mul_le_mul' (h3 i j) (le_refl (ee (M : ℤ)))
      rwa [mul_assoc, valuationPower_mul, neg_add_cancel, valuationPower_zero, mul_one, one_mul] at this
  rw [e]; exact K0_open.inter hS

theorem finite_quotient_principalCongruenceSubgroup (M : ℕ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) :
    Finite ((PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) ⧸ (PrincipalCongruenceSubgroup₈ M).subgroupOf (PrincipalCongruenceSubgroup₈ 0)) := by
  haveI : CompactSpace (PrincipalCongruenceSubgroup₈ 0 : Subgroup (GL (Fin n) x.K)) := isCompact_iff_compactSpace.1 K0_compact
  exact Subgroup.quotient_finite_of_isOpen _ ((isOpen_principalCongruenceSubgroup₅ M hu).preimage continuous_subtype_val)

end ArtinGaloisProofs.loctrin
