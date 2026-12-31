import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ResidueLift
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb Zb AbsGaloisRat)
noncomputable section
namespace ArtinGaloisProofs.NebentypusDeterminant
open ArtinGalois.Fam

variable {B : Base} {D : Datum B}

def IsResidueClassOf (w : RamanujanSelberg.Pl D.K) (v : RamanujanSelberg.Pl D.F) (x : w.adicCompletion D.K) (r : (𝓞 D.F ⧸ v.asIdeal)ˣ) : Prop :=
  ∃ y : 𝓞 D.F, Ideal.Quotient.mk _ y = (r : 𝓞 D.F ⧸ v.asIdeal) ∧ Valued.v (x - baseToCompletion (D := D) w (y : D.F)) < 1

theorem toCompletion_integer_eq (w : RamanujanSelberg.Pl D.K) (z : 𝓞 D.F) :
    baseToCompletion (D := D) w (z : D.F) = algebraMap D.K (w.adicCompletion D.K) ((algebraMap (𝓞 D.F) (𝓞 D.K) z : 𝓞 D.K) : D.K) := rfl

theorem algebraMap_algebraic_integers_tower (z : 𝓞 D.F) : algebraMap (𝓞 D.K) Zb (algebraMap (𝓞 D.F) (𝓞 D.K) z) = algebraMap (𝓞 D.F) Zb z :=
  RingOfIntegers.ext rfl

theorem v_lt_iff (w : RamanujanSelberg.Pl D.K) (a : 𝓞 D.K) :
    Valued.v (algebraMap D.K (w.adicCompletion D.K) (a : D.K)) < 1 ↔ a ∈ w.asIdeal := by
  rw [show Valued.v (algebraMap D.K (w.adicCompletion D.K) (a : D.K)) = w.valuation D.K (a : D.K) from
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (a : D.K)]
  exact HeightOneSpectrum.valuation_lt_one_iff_mem w a

theorem v_le_one (w : RamanujanSelberg.Pl D.K) (a : 𝓞 D.K) :
    Valued.v (algebraMap D.K (w.adicCompletion D.K) (a : D.K)) ≤ 1 := by
  rw [show Valued.v (algebraMap D.K (w.adicCompletion D.K) (a : D.K)) = w.valuation D.K (a : D.K) from
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) (a : D.K)]
  exact HeightOneSpectrum.valuation_le_one w a

theorem mem_w_iff {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) (z : 𝓞 D.F) :
    algebraMap (𝓞 D.F) (𝓞 D.K) z ∈ w.asIdeal ↔ z ∈ v.asIdeal := by
  obtain ⟨P, -, hPK, hPF⟩ := h
  rw [← hPK, ← hPF, Ideal.mem_comap, Ideal.mem_comap, algebraMap_algebraic_integers_tower]

theorem sub_coe (w : RamanujanSelberg.Pl D.K) (y y' : 𝓞 D.F) :
    algebraMap D.K (w.adicCompletion D.K) ((algebraMap (𝓞 D.F) (𝓞 D.K) (y - y') : 𝓞 D.K) : D.K) =
      baseToCompletion (D := D) w (y : D.F) - baseToCompletion (D := D) w (y' : D.F) := by
  rw [toCompletion_integer_eq, toCompletion_integer_eq, ← map_sub, map_sub (algebraMap (𝓞 D.F) (𝓞 D.K))]
  rfl

theorem isResidueClassOf_unique {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (hv : PlaceLiesAbove w v) {x : w.adicCompletion D.K}
    {r r' : (𝓞 D.F ⧸ v.asIdeal)ˣ} (h : IsResidueClassOf w v x r) (h' : IsResidueClassOf w v x r') : r = r' := by
  obtain ⟨y, hy, hx⟩ := h
  obtain ⟨y', hy', hx'⟩ := h'
  apply Units.ext
  rw [← hy, ← hy', Ideal.Quotient.eq, ← mem_w_iff hv, ← v_lt_iff, sub_coe]
  have e : baseToCompletion (D := D) w (y : D.F) - baseToCompletion (D := D) w (y' : D.F) =
      (x - baseToCompletion (D := D) w (y' : D.F)) - (x - baseToCompletion (D := D) w (y : D.F)) := by ring
  rw [e]
  exact Valuation.map_sub_lt _ hx' hx

theorem approx (i : Fin D.r) (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hv : PlaceLiesAbove w (D.q i n)) {x : w.adicCompletion D.K}
    (hx : Valued.v x ≤ 1) : ∃ y : 𝓞 D.F, Valued.v (x - baseToCompletion (D := D) w (y : D.F)) < 1 := by
  obtain ⟨k, hk⟩ : ∃ k : D.K, Valued.v (x - algebraMap D.K (w.adicCompletion D.K) k) < 1 := by
    have hd := HeightOneSpectrum.denseRange_algebraMap D.K w
    have hU : {z : w.adicCompletion D.K | Valued.v (z - x) < 1} ∈ nhds x := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun y hy => ?_⟩
      have hy' : Valued.v.restrict (y - x) < 1 := by simpa using hy
      exact (Valuation.restrict_lt_one_iff _).mp hy'
    obtain ⟨_, hz, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.mp (hd x) _ hU
    refine ⟨k, ?_⟩
    rw [Valuation.map_sub_swap]
    exact hz
  have hk1 : w.valuation D.K k ≤ 1 := by
    rw [← show Valued.v (algebraMap D.K (w.adicCompletion D.K) k) = w.valuation D.K k from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) k]
    have e : algebraMap D.K (w.adicCompletion D.K) k = x - (x - algebraMap D.K (w.adicCompletion D.K) k) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hx hk.le)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer (v := w) (K := D.K) hk1 1
  obtain ⟨P, hPm, hPK, hPF⟩ := hv
  have hne : P.under (𝓞 D.F) ≠ ⊥ := by
    rw [hPF]
    exact (D.q i n).ne_bot
  obtain ⟨y, hy⟩ := res_exists D.F D.K P hne (D.q_splitsCompletely i n P hPm hPF) a
  have hmem : a - algebraMap (𝓞 D.F) (𝓞 D.K) y ∈ w.asIdeal := by
    rw [← hPK, Ideal.mem_comap, map_sub, algebraMap_algebraic_integers_tower]
    exact hy
  refine ⟨y, ?_⟩
  have h3 := (v_lt_iff w _).mpr hmem
  have ha' : Valued.v (algebraMap D.K (w.adicCompletion D.K) ((a : 𝓞 D.K) : D.K) -
      algebraMap D.K (w.adicCompletion D.K) k) < 1 := by
    rw [← map_sub, show Valued.v (algebraMap D.K (w.adicCompletion D.K) ((a : D.K) - k)) = w.valuation D.K ((a : D.K) - k) from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) _]
    exact ha
  have e : x - baseToCompletion (D := D) w (y : D.F) = (x - algebraMap D.K (w.adicCompletion D.K) k) +
      (algebraMap D.K (w.adicCompletion D.K) k - algebraMap D.K (w.adicCompletion D.K) ((a : 𝓞 D.K) : D.K)) +
      algebraMap D.K (w.adicCompletion D.K) ((a - algebraMap (𝓞 D.F) (𝓞 D.K) y : 𝓞 D.K) : D.K) := by
    rw [toCompletion_integer_eq]
    push_cast
    ring
  rw [e]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ hk ?_) h3
  rw [Valuation.map_sub_swap]
  exact ha'

theorem exists_isResidueClassOf (i : Fin D.r) (n : ℕ) {w : RamanujanSelberg.Pl D.K} (hv : PlaceLiesAbove w (D.q i n)) {x : w.adicCompletion D.K}
    (hx : Valued.v x = 1) : ∃ r, IsResidueClassOf w (D.q i n) x r := by
  obtain ⟨y, hy⟩ := approx i n hv hx.le
  have hy1 : Valued.v (baseToCompletion (D := D) w (y : D.F)) = 1 := by
    rw [← hx]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hx]
    exact hy
  have hyq : y ∉ (D.q i n).asIdeal := by
    intro hq
    rw [← mem_w_iff hv, ← v_lt_iff, ← toCompletion_integer_eq, hy1] at hq
    exact lt_irrefl _ hq
  have : (D.q i n).asIdeal.IsMaximal := (D.q i n).isMaximal
  letI : Field (𝓞 D.F ⧸ (D.q i n).asIdeal) := Ideal.Quotient.field _
  have hne : Ideal.Quotient.mk (D.q i n).asIdeal y ≠ 0 := by
    rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨Units.mk0 _ hne, y, rfl, hy⟩

theorem toCompletion_integer_mul (w : RamanujanSelberg.Pl D.K) (y y' : 𝓞 D.F) :
    baseToCompletion (D := D) w ((y * y' : 𝓞 D.F) : D.F) = baseToCompletion (D := D) w (y : D.F) * baseToCompletion (D := D) w (y' : D.F) := by
  rw [toCompletion_integer_eq, toCompletion_integer_eq, toCompletion_integer_eq, ← map_mul, map_mul (algebraMap (𝓞 D.F) (𝓞 D.K))]
  rfl

theorem isResidueClassOf_mul {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} {x x' : w.adicCompletion D.K} {r r' : (𝓞 D.F ⧸ v.asIdeal)ˣ}
    (h : IsResidueClassOf w v x r) (h' : IsResidueClassOf w v x' r') (hx' : Valued.v x' ≤ 1) : IsResidueClassOf w v (x * x') (r * r') := by
  obtain ⟨y, hy, hx⟩ := h
  obtain ⟨y', hy', hxx⟩ := h'
  refine ⟨y * y', by rw [map_mul, hy, hy', Units.val_mul], ?_⟩
  have ht : Valued.v (baseToCompletion (D := D) w (y : D.F)) ≤ 1 := by
    rw [toCompletion_integer_eq]
    exact v_le_one w _
  have e : x * x' - baseToCompletion (D := D) w ((y * y' : 𝓞 D.F) : D.F) =
      (x - baseToCompletion (D := D) w (y : D.F)) * x' + baseToCompletion (D := D) w (y : D.F) * (x' - baseToCompletion (D := D) w (y' : D.F)) := by
    rw [toCompletion_integer_mul]
    ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact lt_of_le_of_lt (le_trans (mul_le_mul' le_rfl hx') (mul_one _).le) hx
  · rw [map_mul]
    exact lt_of_le_of_lt (le_trans (mul_le_mul' ht le_rfl) (one_mul _).le) hxx

theorem isResidueClassOf_congr {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} {x x'' : w.adicCompletion D.K} {r : (𝓞 D.F ⧸ v.asIdeal)ˣ}
    (h : IsResidueClassOf w v x r) (hxx : Valued.v (x'' - x) < 1) : IsResidueClassOf w v x'' r := by
  obtain ⟨y, hy, hx⟩ := h
  refine ⟨y, hy, ?_⟩
  have e : x'' - baseToCompletion (D := D) w (y : D.F) = (x'' - x) + (x - baseToCompletion (D := D) w (y : D.F)) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hxx hx

end ArtinGaloisProofs.NebentypusDeterminant
