import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.ColumnClearing
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.PositiveDiagonal
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

def pos (D : Datum B) (w : RamanujanSelberg.Pl D.K) (i j : Fin D.N) : Prop :=
  if Str D w then D.N - 1 ≤ i.val ∧ j.val < D.N - 1 else i.val < D.N - 1 ∧ D.N - 1 ≤ j.val

def pp (D : Datum B) (w : RamanujanSelberg.Pl D.K) (j : Fin D.N) : Prop :=
  if Str D w then j.val < D.N - 1 else D.N - 1 ≤ j.val

lemma pos_iff (i j : Fin D.N) : pos D w i j ↔ ¬ pp D w i ∧ pp D w j := by
  unfold pos pp
  split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

lemma lastIndex_val : (lastIndex₂ D).val = D.N - 1 := rfl

lemma zd_pos (π : w.adicCompletion D.K) {i j : Fin D.N} (h : pos D w i j) :
    (ArtinGaloisProofs.UOperatorCommutation.zd w π i)⁻¹ * ArtinGaloisProofs.UOperatorCommutation.zd w π j = π := by
  have hi := i.isLt
  have hj := j.isLt
  unfold pos at h
  unfold ArtinGaloisProofs.UOperatorCommutation.zd
  by_cases hs : Str D w
  · rw [if_pos hs] at h
    have e1 : i = lastIndex₂ D := Fin.ext (by rw [lastIndex_val]; omega)
    have e2 : j ≠ lastIndex₂ D := fun e => by rw [e, lastIndex_val] at h; omega
    rw [if_pos e1, if_neg e2, if_pos hs, inv_one, one_mul]
  · rw [if_neg hs] at h
    have e1 : i ≠ lastIndex₂ D := fun e => by rw [e, lastIndex_val] at h; omega
    have e2 : j = lastIndex₂ D := Fin.ext (by rw [lastIndex_val]; omega)
    rw [if_neg e1, if_pos e2, if_neg hs, inv_inv, mul_one]

lemma conj_entry (T a : LocalGeneralLinear D w) (d : Fin D.N → w.adicCompletion D.K) (hT : T.val = Matrix.diagonal d)
    (hd : ∀ i, d i ≠ 0) (i j : Fin D.N) :
    (T⁻¹ * a * T).val i j = (d i)⁻¹ * a.val i j * d j := by
  rw [Units.val_mul, Units.val_mul, linv hT hd, hT]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma localLevel_anti {k c c' : ℕ} (h : c ≤ c') {g : LocalGeneralLinear D w} (hg : g ∈ BlockCongruenceSubgroup D w k c') : g ∈ BlockCongruenceSubgroup D w k c :=
  ⟨hg.1, fun i j hij => le_trans (hg.2 i j hij) (WithZero.exp_le_exp.2 (by omega))⟩

lemma unif_le {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) : Valued.v π ≤ 1 := by
  unfold IsUnif at hπ; rw [hπ]; exact le_of_lt exp_lt_one

lemma exp_succ (c : ℕ) : WithZero.exp (-1 : ℤ) * WithZero.exp (-(c : ℤ)) = WithZero.exp (-((c + 1 : ℕ) : ℤ)) := by
  rw [← WithZero.exp_add]; congr 1; push_cast; ring

end ArtinGaloisProofs.LevelInclusion

namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry
variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

lemma zd_ne' {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) (j : Fin D.N) : ArtinGaloisProofs.UOperatorCommutation.zd w π j ≠ 0 :=
  ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ) j

lemma proj_mul_parabolic_mul_proj_eq_zero (p : Fin D.N → Prop) {n m : LocalGeneralLinear D w} (hn : n ∈ NKs p) (hm : m ∈ LKs p) :
    ComplementProjectionMatrix D w p * (n * m).val * CoordinateProjection D w p = 0 := by
  have h1 : ComplementProjectionMatrix D w p * n.val = ComplementProjectionMatrix D w p := hn.1
  have h2 : m.val * CoordinateProjection D w p = CoordinateProjection D w p * m.val := hm
  rw [Units.val_mul, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc, (isComplementaryIdempotents_coordinateProjection (D := D) (w := w) p).hPE, zero_mul]

lemma proj_mul_parabolic_inv_mul_proj_eq_zero (p : Fin D.N → Prop) {n m : LocalGeneralLinear D w} (hn : n ∈ NKs p) (hm : m ∈ LKs p) :
    ComplementProjectionMatrix D w p * ((n * m)⁻¹).val * CoordinateProjection D w p = 0 := by
  have hn' : n⁻¹ ∈ NKs p := (NKs p).inv_mem hn
  have hm' : m⁻¹ ∈ LKs p := (LKs p).inv_mem hm
  have h1 : n⁻¹.val * CoordinateProjection D w p = CoordinateProjection D w p := hn'.2
  have h2 : (m⁻¹).val * CoordinateProjection D w p = CoordinateProjection D w p * (m⁻¹).val := hm'
  rw [mul_inv_rev, Units.val_mul, mul_assoc, mul_assoc, h1, h2, ← mul_assoc, (isComplementaryIdempotents_coordinateProjection (D := D) (w := w) p).hPE, zero_mul]

lemma entry_eq_zero_of_proj_mul_proj (p : Fin D.N → Prop) (X : Mw D w) (h : ComplementProjectionMatrix D w p * X * CoordinateProjection D w p = 0) {i j : Fin D.N}
    (hi : ¬ p i) (hj : p j) : X i j = 0 := by
  have e := congrFun (congrFun h i) j
  rw [mul_coordinateProjection_apply, Pmul_apply, if_neg hi, if_pos hj, one_mul, mul_one] at e
  exact e

lemma lowerUnipotent_diag_eq_one (p : Fin D.N → Prop) {u : LocalGeneralLinear D w} (hu : u ∈ NKm p) (i : Fin D.N) : u.val i i = 1 := by
  by_cases hi : p i
  · have e := congrFun (congrFun hu.1 i) i
    rw [coordinateProjection_mul_apply, if_pos hi, one_mul] at e
    rw [e]; unfold CoordinateProjection; rw [Matrix.diagonal_apply_eq, if_pos hi]
  · have e := congrFun (congrFun hu.2 i) i
    rw [mul_complementProjectionMatrix_apply, if_neg hi, mul_one] at e
    rw [e]; unfold ComplementProjectionMatrix; rw [Matrix.diagonal_apply_eq, if_neg hi]

lemma conj_lowerUnipotent_integral {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) (T : LocalGeneralLinear D w)
    (hT : T.val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) {u : LocalGeneralLinear D w} (hu : u ∈ NKm (pp D w))
    (hui : ∀ i j, Valued.v (u.val i j) ≤ 1) (i j : Fin D.N) : Valued.v ((T⁻¹ * u * T).val i j) ≤ 1 := by
  rw [conj_entry T u _ hT (zd_ne' hπ)]
  by_cases hij : i = j
  · subst hij
    rw [lowerUnipotent_diag_eq_one _ hu, mul_one, inv_mul_cancel₀ (zd_ne' hπ i)]; simp
  · by_cases h0 : u.val i j = 0
    · rw [h0]; simp
    · have hpq := offDiagonal_position_of_mem_oppositeUnipotent (pp D w) hu hij h0
      have hps : pos D w i j := (pos_iff i j).2 hpq
      have e : (ArtinGaloisProofs.UOperatorCommutation.zd w π i)⁻¹ * u.val i j * ArtinGaloisProofs.UOperatorCommutation.zd w π j =
          ((ArtinGaloisProofs.UOperatorCommutation.zd w π i)⁻¹ * ArtinGaloisProofs.UOperatorCommutation.zd w π j) * u.val i j := by ring
      rw [e, zd_pos π hps, map_mul]
      exact mul_le_one' (unif_le hπ) (hui i j)

lemma conj_pos {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) (T : LocalGeneralLinear D w)
    (hT : T.val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) (u : LocalGeneralLinear D w) {i j : Fin D.N} (h : pos D w i j) :
    (T⁻¹ * u * T).val i j = π * u.val i j := by
  rw [conj_entry T u _ hT (zd_ne' hπ)]
  have e : (ArtinGaloisProofs.UOperatorCommutation.zd w π i)⁻¹ * u.val i j * ArtinGaloisProofs.UOperatorCommutation.zd w π j =
      ((ArtinGaloisProofs.UOperatorCommutation.zd w π i)⁻¹ * ArtinGaloisProofs.UOperatorCommutation.zd w π j) * u.val i j := by ring
  rw [e, zd_pos π h]

lemma mem_localLevel_one_iff (g : LocalGeneralLinear D w) : g ∈ BlockCongruenceSubgroup D w (D.N - 1) 1 ↔ g ∈ ParahoricSideSet (pp D w) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hi hj => ?_⟩
    have := h2 i j ((pos_iff i j).2 ⟨hi, hj⟩)
    simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hij => ?_⟩
    have hh := (pos_iff (w := w) i j).1 hij
    simpa using h2 i j hh.1 hh.2

theorem F_loc (J : Subgroup (LocalGeneralLinear D w)) (hJ : ∀ g, g ∈ J ↔ g ∈ BlockCongruenceSubgroup D w (D.N - 1) 1) {c : ℕ} (hc : 1 ≤ c)
    {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) (T : LocalGeneralLinear D w)
    (hT : T.val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) (g : LocalGeneralLinear D w) (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) c) :
    ∃ b b' : LocalGeneralLinear D w, b ∈ BlockCongruenceSubgroup D w (D.N - 1) (c + 1) ∧ b' ∈ BlockCongruenceSubgroup D w (D.N - 1) (c + 1) ∧ g = b * (T * b' * T⁻¹) := by
  have hJ' : ∀ g, g ∈ J ↔ g ∈ ParahoricSideSet (pp D w) := fun g => (hJ g).trans (mem_localLevel_one_iff g)
  have hgJ : g ∈ J := (hJ g).2 (localLevel_anti hc hg)
  obtain ⟨n, hn, m, hm, hu⟩ := exists_iwahori_factorization₃ (pp D w) J hJ' g hgJ
  rw [Subgroup.mem_inf] at hn hm
  have hbO : n * m ∈ GOs D w := (GOs D w).mul_mem hn.2 hm.2
  have hgO : g ∈ GOs D w := hg.1
  set u := (n * m)⁻¹ * g with hudef
  have huO : u ∈ GOs D w := (GOs D w).mul_mem ((GOs D w).inv_mem hbO) hgO
  have huO' : u⁻¹ ∈ GOs D w := (GOs D w).inv_mem huO
  have hu' : u⁻¹ ∈ NKm (pp D w) := (NKm (pp D w)).inv_mem hu
  refine ⟨n * m, T⁻¹ * u * T, ⟨hbO, fun i j hij => ?_⟩, ⟨⟨?_, ?_⟩, fun i j hij => ?_⟩, ?_⟩
  · have hh := (pos_iff (w := w) i j).1 hij
    rw [entry_eq_zero_of_proj_mul_proj (pp D w) _ (proj_mul_parabolic_mul_proj_eq_zero (pp D w) hn.1 hm.1) hh.1 hh.2]; simp
  · exact conj_lowerUnipotent_integral hπ T hT hu huO.1
  · have e : (T⁻¹ * u * T)⁻¹ = T⁻¹ * u⁻¹ * T := by group
    rw [e]; exact conj_lowerUnipotent_integral hπ T hT hu' huO'.1
  · rw [conj_pos hπ T hT u hij, map_mul]
    have hπv : Valued.v π = WithZero.exp (-1 : ℤ) := hπ
    rw [hπv, ← exp_succ]
    refine mul_le_mul' le_rfl ?_
    have hh := (pos_iff (w := w) i j).1 hij
    rw [hudef, Units.val_mul, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun k _ => ?_
    by_cases hk : pp D w k
    · rw [entry_eq_zero_of_proj_mul_proj (pp D w) _ (proj_mul_parabolic_inv_mul_proj_eq_zero (pp D w) hn.1 hm.1) hh.1 hk]; simp
    · rw [map_mul]
      have h1 : Valued.v (((n * m)⁻¹).val i k) ≤ 1 := ((GOs D w).inv_mem hbO).1 i k
      have h2 : Valued.v (g.val k j) ≤ WithZero.exp (-(c : ℤ)) := hg.2 k j ((pos_iff k j).2 ⟨hk, hh.2⟩)
      calc Valued.v (((n * m)⁻¹).val i k) * Valued.v (g.val k j) ≤ 1 * WithZero.exp (-(c : ℤ)) :=
            mul_le_mul' h1 h2
        _ = _ := one_mul _
  · rw [hudef]; group

theorem G_loc {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) (T : LocalGeneralLinear D w)
    (hT : T.val = Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) {c : ℕ} {a : LocalGeneralLinear D w} (ha : a ∈ BlockCongruenceSubgroup D w (D.N - 1) c)
    (hO : T⁻¹ * a * T ∈ IntegralGeneralLinear₃ D w) : T⁻¹ * a * T ∈ BlockCongruenceSubgroup D w (D.N - 1) c := by
  refine ⟨hO, fun i j hij => ?_⟩
  rw [conj_pos hπ T hT a hij, map_mul]
  exact le_trans (mul_le_of_le_one_left' (unif_le hπ)) (ha.2 i j hij)

end ArtinGaloisProofs.LevelInclusion
