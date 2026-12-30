import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Intertwining
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LinearAlgebra.Endomorphisms.ResidueRangeIndexDeterminant
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem v_le (a : O x) : Valued.v (a : x.K) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 a.2

theorem disc_lt (z : WithZero (Multiplicative ℤ)) (k : ℤ) (h : z < WithZero.exp k) : z ≤ WithZero.exp (k - 1) := by
  by_cases hz : z = 0
  · rw [hz]; exact zero_le
  · rw [← WithZero.exp_log hz] at h ⊢
    rw [WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)

theorem dvd_of_v {a b : O x} (hb : b ≠ 0) (h : Valued.v (a : x.K) ≤ Valued.v (b : x.K)) : b ∣ a := by
  have hb' : (b : x.K) ≠ 0 := fun e => hb (Subtype.ext e)
  have hv : Valued.v ((a : x.K) / b) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ h zero_le
  refine ⟨⟨(a : x.K) / b, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hv⟩, Subtype.ext ?_⟩
  change (a : x.K) = b * ((a : x.K) / b)
  field_simp

theorem isUnit_iff_v {a : O x} : IsUnit a ↔ Valued.v (a : x.K) = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one

section pw
variable {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1))
include hp

theorem p_ne : p ≠ 0 := by
  rintro rfl
  rw [ZeroMemClass.coe_zero, map_zero] at hp
  exact WithZero.exp_ne_zero hp.symm

theorem p_dvd_of_lt {y : O x} (h : Valued.v (y : x.K) < 1) : p ∣ y := by
  refine dvd_of_v (p_ne hp) ?_
  rw [hp]
  have := disc_lt _ 0 (by simpa using h)
  simpa using this

theorem p_nonunit : ¬ IsUnit p := by
  rw [isUnit_iff_v, hp]
  intro h
  have := congrArg WithZero.log h
  simp at this

theorem res_eq_zero_iff {y : O x} : IsLocalRing.residue (O x) y = 0 ↔ p ∣ y := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    refine p_dvd_of_lt hp (lt_of_le_of_ne (v_le y) ?_)
    exact fun e => h (isUnit_iff_v.2 e)
  · rintro ⟨z, rfl⟩ hu
    exact p_nonunit hp (isUnit_of_mul_isUnit_left hu)

theorem res_p : IsLocalRing.residue (O x) p = 0 := (res_eq_zero_iff hp).2 dvd_rfl

theorem isUnit_one_add (Y : Matrix (Fin n) (Fin n) (O x)) : IsUnit (1 + p • Y) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h : IsLocalRing.residue (O x) (1 + p • Y).det = 1 := by
    rw [RingHom.map_det]
    have e : (IsLocalRing.residue (O x)).mapMatrix (1 + p • Y) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [res_p hp]
      · simp [Matrix.one_apply, hij, res_p hp]
    rw [e, Matrix.det_one]
  by_contra hc
  have : IsLocalRing.residue (O x) (1 + p • Y).det = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hc)
  rw [h] at this
  exact one_ne_zero this

def u1 (Y : Matrix (Fin n) (Fin n) (O x)) : GL (Fin n) (O x) := (isUnit_one_add hp Y).unit

theorem u1_val (Y : Matrix (Fin n) (Fin n) (O x)) : (u1 hp Y).val = 1 + p • Y := rfl

end pw


section red
variable (p : O x)
abbrev UniformiserPowerIdeal (j : ℕ) : Ideal (O x) := Ideal.span {p ^ j}
def red (j : ℕ) : GL (Fin n) (O x) →* GL (Fin n) (O x ⧸ UniformiserPowerIdeal p j) := GeneralLinearGroup.map (Ideal.Quotient.mk _)

theorem red_apply (j : ℕ) (g : GL (Fin n) (O x)) (a b : Fin n) :
    (red p j g).val a b = Ideal.Quotient.mk (UniformiserPowerIdeal p j) (g.val a b) := rfl

theorem red_eq_iff {j : ℕ} {g h : GL (Fin n) (O x)} :
    red p j g = red p j h ↔ ∀ a b, p ^ j ∣ g.val a b - h.val a b := by
  rw [Units.ext_iff, Matrix.ext_iff.symm]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [red_apply, red_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem mem_ker_iff {j : ℕ} {g : GL (Fin n) (O x)} :
    g ∈ (red p j).ker ↔ ∃ X : Matrix (Fin n) (Fin n) (O x), g.val = 1 + p ^ j • X := by
  rw [MonoidHom.mem_ker, ← map_one (red p j), red_eq_iff]
  constructor
  · intro h
    choose X hX using h
    refine ⟨Matrix.of X, Matrix.ext fun a b => ?_⟩
    have := hX a b
    simp only [Units.val_one, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
    rw [← this]; ring
  · rintro ⟨X, hX⟩ a b
    rw [hX]
    exact ⟨X a b, by simp⟩

end red

theorem q_ne : x.q ≠ 0 := fun h0 => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)

theorem card_res : Nat.card (IsLocalRing.ResidueField (O x)) = x.q := AutomorphyLiftingStatement.card_res x.v

instance : Finite (IsLocalRing.ResidueField (O x)) := Nat.finite_of_card_ne_zero (by rw [card_res]; exact q_ne)

theorem irr_p {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1)) : Irreducible p := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  ext y
  rw [Ideal.mem_span_singleton, ← res_eq_zero_iff hp, IsLocalRing.residue_eq_zero_iff]

theorem card_quot {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1)) (j : ℕ) :
    Nat.card (O x ⧸ UniformiserPowerIdeal p j) = x.q ^ j := by
  let f : O x →ₗ[O x] O x := (p ^ j) • LinearMap.id
  have hf : Function.Injective f := fun a b e => by
    have : p ^ j * a = p ^ j * b := e
    exact mul_left_cancel₀ (pow_ne_zero _ (p_ne hp)) this
  have hdet : Associated (LinearMap.det f) (p ^ j) := by
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  have key := LinearMap.index_range_eq_card_residueField_pow_of_associated_det_pow (O x) (O x) f hf p (irr_p hp) j hdet
  have hr : LinearMap.range f = UniformiserPowerIdeal p j := by
    ext y
    rw [LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z, mul_comm _ _⟩
    · rintro ⟨z, rfl⟩; exact ⟨z, mul_comm _ _⟩
  rw [hr, card_res] at key
  rw [← key]
  rfl

section emb
abbrev ι (x : LocalCorrespondence.LF) (n : ℕ) : GL (Fin n) (O x) →* x.G n := GeneralLinearGroup.map (inc x)

theorem scalarMatrix_val_smul_one (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n).val = (z : x.K) • 1 := by
  refine Matrix.ext fun a b => ?_
  by_cases hab : a = b
  · subst hab; simp [RamanujanSelberg.blockScalarDiagonal]
  · simp [RamanujanSelberg.blockScalarDiagonal, hab]

theorem scalarMatrix_mul_comm_local (z : x.Kˣ) (g : x.G n) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, scalarMatrix_val_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])

theorem scalarMatrix_one_eq_one : (RamanujanSelberg.blockScalarDiagonal n (1 : x.Kˣ) : x.G n) = 1 := Units.ext (by rw [scalarMatrix_val_smul_one]; simp)

theorem inclusion_mem_centreCompact (k : GL (Fin n) (O x)) : ι x n k ∈ CenterMulIntegralPoints x n := ⟨1, ι x n k, map_mem_maximalCompact₂ k, by rw [scalarMatrix_one_eq_one, one_mul]⟩

theorem exists_integral_lift_of_mem_KO {g : x.G n} (hg : g ∈ IntegralPointsGL x n) : ∃ k : GL (Fin n) (O x), ι x n k = g := by
  obtain ⟨⟨a, -⟩, ⟨b, -⟩⟩ := hg
  let M : Matrix (Fin n) (Fin n) (O x) := fun i j => ⟨g.val i j, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (a i j)⟩
  let M' : Matrix (Fin n) (Fin n) (O x) := fun i j => ⟨(g⁻¹).val i j, (RamanujanSelberg.HeckeCosetSatake.nle _).1 (b i j)⟩
  have e : M.map (inc x) = g.val := rfl
  have e' : M'.map (inc x) = (g⁻¹).val := rfl
  have inj : Function.Injective fun N : Matrix (Fin n) (Fin n) (O x) => N.map (inc x) :=
    Matrix.map_injective Subtype.val_injective
  have m1 : M * M' = 1 := inj (by
    simp only [Matrix.map_mul, e, e']
    rw [Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul]; simp)
  have m2 : M' * M = 1 := inj (by
    simp only [Matrix.map_mul, e, e']
    rw [Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul]; simp)
  exact ⟨⟨M, M', m1, m2⟩, Units.ext e⟩

theorem exists_eq_dia_mul_of_mem_ZK {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) : ∃ (z : x.Kˣ) (k : GL (Fin n) (O x)), g = RamanujanSelberg.blockScalarDiagonal n z * ι x n k := by
  obtain ⟨z, k, hk, rfl⟩ := hg
  obtain ⟨k', rfl⟩ := exists_integral_lift_of_mem_KO hk
  exact ⟨z, k', rfl⟩

def pO (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : O x :=
  ⟨ϖ, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by
    rw [show Valued.v ϖ.val = _ from h]; exact WithZero.exp_le_exp.2 (by norm_num))⟩

theorem valuation_pO_eq_exp_neg_one (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : Valued.v ((pO ϖ h : O x) : x.K) = WithZero.exp (-1) := h

theorem levelCongruence_inclusion_iff (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) (j : ℕ) (X : IntegralLocalMatrix x n) (g : GL (Fin n) (O x)) :
    InCongruenceSubgroup₂ ϖ j X (ι x n g) ↔ g.val = 1 + (pO ϖ h) ^ j • X := by
  have inj : Function.Injective fun N : Matrix (Fin n) (Fin n) (O x) => N.map (inc x) :=
    Matrix.map_injective Subtype.val_injective
  have e : (1 + (pO ϖ h) ^ j • X).map (inc x) = 1 + ((ϖ : x.K) ^ j) • X.map (fun y => (y : x.K)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [pO]
    · simp [pO, hab]
  unfold InCongruenceSubgroup₂
  rw [← e]
  exact ⟨fun h' => inj h', fun h' => congrArg (fun N => N.map (inc x)) h'⟩

end emb

end ArtinGaloisProofs.InducingDimensionUpperBound
