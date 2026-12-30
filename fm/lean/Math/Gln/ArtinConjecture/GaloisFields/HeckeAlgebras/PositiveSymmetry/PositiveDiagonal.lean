import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.IwahoriFactorization
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K} (p : Fin D.N → Prop)

lemma valued_diagonal_mul_mul_diagonal_le (d e : Fin D.N → w.adicCompletion D.K) (hde : ∀ i, d i * e i = 1) (q : Fin D.N → Fin D.N → Prop)
    (hq : ∀ i j, q i j → Valued.v (d i) ≤ Valued.v (d j)) (A : Mw D w) (hA : ∀ i j, i ≠ j → A i j ≠ 0 → q i j)
    (i j : Fin D.N) : Valued.v ((Matrix.diagonal d * A * Matrix.diagonal e) i j) ≤ Valued.v (A i j) := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij; rw [mul_comm (d i) (A i i), mul_assoc, hde i, mul_one]
  by_cases h0 : A i j = 0
  · rw [h0, mul_zero, zero_mul]
  have hq' := hq i j (hA i j hij h0)
  rw [map_mul, map_mul]
  calc Valued.v (d i) * Valued.v (A i j) * Valued.v (e j) ≤ Valued.v (d j) * Valued.v (A i j) * Valued.v (e j) := by
        gcongr
    _ = Valued.v (A i j) * (Valued.v (d j) * Valued.v (e j)) := by ac_rfl
    _ = Valued.v (A i j) := by rw [← map_mul, hde j, map_one, mul_one]

lemma linv {l : LocalGeneralLinear D w} {d : Fin D.N → w.adicCompletion D.K} (hl : l.val = Matrix.diagonal d) (hd : ∀ i, d i ≠ 0) :
    (l⁻¹).val = Matrix.diagonal fun i => (d i)⁻¹ := by
  have h1 : l.val * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [hl, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i)
  calc (l⁻¹).val = (l⁻¹).val * (l.val * Matrix.diagonal (fun i => (d i)⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

lemma valued_inv_le_valued_inv {a b : w.adicCompletion D.K} (ha : a ≠ 0) (hb : b ≠ 0) (h : Valued.v b ≤ Valued.v a) :
    Valued.v a⁻¹ ≤ Valued.v b⁻¹ := by
  have ha' : Valued.v a ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have hb' : Valued.v b ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  rw [map_inv₀, map_inv₀]
  calc (Valued.v a)⁻¹ = (Valued.v a)⁻¹ * Valued.v b * (Valued.v b)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb', mul_one]
    _ ≤ (Valued.v a)⁻¹ * Valued.v a * (Valued.v b)⁻¹ := by gcongr
    _ = (Valued.v b)⁻¹ := by rw [inv_mul_cancel₀ ha', one_mul]

theorem positive_of_diagonal_valuation_le (J : Subgroup (LocalGeneralLinear D w)) (hJ : ∀ g, g ∈ J ↔ g ∈ ParahoricSideSet p) {l : LocalGeneralLinear D w} {d : Fin D.N → w.adicCompletion D.K}
    (hl : l.val = Matrix.diagonal d) (hd : ∀ i, d i ≠ 0)
    (hpos : ∀ i j, p i → ¬ p j → Valued.v (d i) ≤ Valued.v (d j)) : Pos (mkS p J hJ) l := by
  have hli := linv hl hd
  have hlL : l ∈ LKs p := by
    show l.val * CoordinateProjection D w p = CoordinateProjection D w p * l.val
    rw [hl]; unfold CoordinateProjection; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hde : ∀ i, d i * (d i)⁻¹ = 1 := fun i => mul_inv_cancel₀ (hd i)
  have hed : ∀ i, (d i)⁻¹ * d i = 1 := fun i => inv_mul_cancel₀ (hd i)
  have hpos' : ∀ i j, (¬ p i ∧ p j) → Valued.v ((d i)⁻¹) ≤ Valued.v ((d j)⁻¹) := fun i j h =>
    valued_inv_le_valued_inv (hd i) (hd j) (hpos j i h.2 h.1)
  refine ⟨hlL, fun n hn => ⟨levi_conj_mem_unipotent p hlL hn.1, ?_, ?_⟩, fun g hg => ?_⟩
  · intro i j
    rw [Units.val_mul, Units.val_mul, hl, hli]
    exact (valued_diagonal_mul_mul_diagonal_le d _ hde _ (fun i j h => hpos i j h.1 h.2) _ (fun i j hij h0 => and_not_of_entry_ne_zero_of_mem_NKs p hn.1 hij h0) i j).trans
      (hn.2.1 i j)
  · intro i j
    rw [show (l * n * l⁻¹)⁻¹ = l * n⁻¹ * l⁻¹ by group, Units.val_mul, Units.val_mul, hl, hli]
    exact (valued_diagonal_mul_mul_diagonal_le d _ hde _ (fun i j h => hpos i j h.1 h.2) _
      (fun i j hij h0 => and_not_of_entry_ne_zero_of_mem_NKs p ((NKs p).inv_mem hn.1) hij h0) i j).trans (hn.2.2 i j)
  · obtain ⟨n, hn, m, hm, hu⟩ := exists_iwahori_factorization₃ p J hJ g hg
    have huJ : (n * m)⁻¹ * g ∈ J :=
      J.mul_mem (J.inv_mem (J.mul_mem ((mkS p J hJ).hN0 hn) ((mkS p J hJ).hL0 hm))) hg
    have huJ' := (hJ _).1 huJ
    have hui := (hJ _).1 (J.inv_mem huJ)
    have e : (n * m * l)⁻¹ * (g * l) = l⁻¹ * ((n * m)⁻¹ * g) * l := by group
    refine ⟨n, hn, m, hm, ?_⟩
    show (n * m * l)⁻¹ * (g * l) ∈ J
    rw [e, hJ]
    have hv : (l⁻¹ * ((n * m)⁻¹ * g) * l).val =
        Matrix.diagonal (fun i => (d i)⁻¹) * ((n * m)⁻¹ * g).val * Matrix.diagonal d := by
      rw [Units.val_mul, Units.val_mul, hl, hli]
    have key := valued_diagonal_mul_mul_diagonal_le (fun i => (d i)⁻¹) d hed (fun i j => ¬ p i ∧ p j) hpos' ((n * m)⁻¹ * g).val
      (fun i j hij h0 => offDiagonal_position_of_mem_oppositeUnipotent p hu hij h0)
    refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hi hj => ?_⟩
    · rw [hv]; exact (key i j).trans (huJ'.1.1 i j)
    · rw [show (l⁻¹ * ((n * m)⁻¹ * g) * l)⁻¹ = l⁻¹ * ((n * m)⁻¹ * g)⁻¹ * l by group,
        Units.val_mul, Units.val_mul, hl, hli]
      exact (valued_diagonal_mul_mul_diagonal_le (fun i => (d i)⁻¹) d hed (fun i j => ¬ p i ∧ p j) hpos' _
        (fun i j hij h0 => offDiagonal_position_of_mem_oppositeUnipotent p ((NKm p).inv_mem hu) hij h0) i j).trans (hui.1.1 i j)
    · rw [hv]; exact (key i j).trans (huJ'.2 i j hi hj)

end ArtinGaloisProofs.PositiveMonoidSymmetry
