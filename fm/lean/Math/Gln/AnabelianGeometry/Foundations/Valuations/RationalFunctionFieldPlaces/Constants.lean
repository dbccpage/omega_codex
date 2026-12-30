import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepStatement
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield

noncomputable section

namespace PadicSections
namespace G
namespace ConstantResidueUnique

open Polynomial HE LineArithmeticStep

variable (p : ℕ) [Fact p.Prime]

instance : CharP (RatFuncZModClosure p) p := inferInstance

def kF : Subfield (RatFuncZModClosure p) := FrobeniusPeriodicSubfield.sub (F := RatFuncZModClosure p) p

theorem mem_kF_iff_mem_kA {x : RatFuncZModClosure p} : x ∈ kF p ↔ x ∈ kA p := Iff.rfl

instance : IsAlgClosed (kF p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (kF p).subtype) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible ‹_›).ne')
  have hP0 : P.map (kF p).subtype ≠ 0 := Polynomial.map_ne_zero hm.ne_zero
  have hmem := FrobeniusPeriodicSubfield.mem_of_root (F := RatFuncZModClosure p) p hP0 (fun n => by
    rw [Polynomial.coeff_map]; exact (P.coeff n).2) hy
  refine ⟨⟨y, hmem⟩, ?_⟩
  apply (kF p).subtype_injective
  rw [map_zero, ← hy, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := P) (kF p).subtype ⟨y, hmem⟩).symm

theorem mem_valuationSubring_of_mem_kF (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kF p) : c ∈ W := by
  obtain ⟨n, hn, h⟩ := hc
  by_contra hW
  have h1 : 1 < W.valuation c := by
    rw [← not_le, W.valuation_le_one_iff]; exact hW
  have h2 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have h3 := pow_lt_pow_right₀ h1 h2
  rw [pow_one, ← map_pow, h] at h3
  exact lt_irrefl _ h3

theorem cX_ne_of_mem_kF {c : RatFuncZModClosure p} (hc : c ∈ kF p) : cX p ≠ c := by
  obtain ⟨n, hn, h⟩ := hc
  intro he
  rw [← he] at h
  apply RatFunc.transcendental_X (K := ZMod p)
  refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (by omega)
    (Fact.out : p.Prime).one_lt, ?_⟩
  apply (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective
  rw [map_zero]
  simp only [map_sub, map_pow, Polynomial.aeval_X]
  exact sub_eq_zero.mpr h

def ιp : ZMod p →+* kF p :=
  (algebraMap (ZMod p) (RatFuncZModClosure p)).codRestrict (kF p) (fun a => ⟨1, le_rfl, by
    rw [pow_one, ← map_pow, ZMod.pow_card]⟩)

theorem exists_rel (z : RatFuncZModClosure p) : ∃ P : Polynomial (Polynomial (kF p)), P ≠ 0 ∧
    P.eval₂ (eval₂RingHom (kF p).subtype (cX p)) z = 0 := by
  have halg : IsAlgebraic (RatFunc (ZMod p)) z := Algebra.IsAlgebraic.isAlgebraic z
  obtain ⟨q, hq, hqz⟩ :=
    (IsFractionRing.isAlgebraic_iff (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p)).mpr halg
  refine ⟨q.map (mapRingHom (ιp p)), ?_, ?_⟩
  · intro h0
    apply hq
    apply Polynomial.map_injective (mapRingHom (ιp p))
      (Polynomial.map_injective (ιp p) (ιp p).injective)
    rw [h0, Polynomial.map_zero]
  · rw [Polynomial.eval₂_map]
    have hcomp : (eval₂RingHom (kF p).subtype (cX p)).comp (mapRingHom (ιp p)) =
        algebraMap (Polynomial (ZMod p)) (RatFuncZModClosure p) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_C, coe_eval₂RingHom,
          Polynomial.eval₂_C]
        rw [← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (ZMod p) (Polynomial (ZMod p)) (RatFuncZModClosure p)]
        rfl
      · simp only [RingHom.comp_apply, coe_mapRingHom, Polynomial.map_X, coe_eval₂RingHom,
          Polynomial.eval₂_X]
        rw [IsScalarTower.algebraMap_apply (Polynomial (ZMod p)) (RatFunc (ZMod p)) (RatFuncZModClosure p),
          RatFunc.algebraMap_X]
        rfl
    rw [hcomp]
    exact hqz

theorem residue (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
    (hα : W.valuation (cX p - α) < 1) {z : RatFuncZModClosure p} (hz : z ∈ W) :
    ∃ c ∈ kF p, W.valuation (z - c) < 1 := by
  have hxW : cX p ∈ W := by
    have h1 := ResidueCloseConstant.mem_of_lt W hα
    have h2 := mem_valuationSubring_of_mem_kF p W hαk
    simpa using W.add_mem _ _ h1 h2
  obtain ⟨P, hP, hPz⟩ := exists_rel p z
  exact ResidueCloseConstant.exists_close (kF p) W (fun c hc => mem_valuationSubring_of_mem_kF p W hc) (cX p) z hxW ⟨α, hαk⟩ hα
    (cX_ne_of_mem_kF p hαk) hz P hP hPz

theorem valuation_eq_one_of_mem_kF (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kF p) (h0 : c ≠ 0) :
    W.valuation c = 1 := by
  have h1 := (W.valuation_le_one_iff c).mpr (mem_valuationSubring_of_mem_kF p W hc)
  have h2 := (W.valuation_le_one_iff c⁻¹).mpr (mem_valuationSubring_of_mem_kF p W ((kF p).inv_mem hc))
  rw [map_inv₀] at h2
  have h3 : W.valuation c ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  exact le_antisymm h1 (by
    by_contra h
    push Not at h
    have := one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h3, h⟩
    exact absurd h2 (not_le.mpr this))

theorem residue_unique (W : ValuationSubring (RatFuncZModClosure p)) {z c c' : RatFuncZModClosure p} (hc : c ∈ kF p)
    (hc' : c' ∈ kF p) (h : W.valuation (z - c) < 1) (h' : W.valuation (z - c') < 1) : c = c' := by
  by_contra hne
  have hd : c' - c ∈ kF p := (kF p).sub_mem hc' hc
  have h1 := valuation_eq_one_of_mem_kF p W hd (sub_ne_zero.mpr (Ne.symm hne))
  have h2 : W.valuation (c' - c) < 1 := by
    have : c' - c = (z - c) - (z - c') := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [h1] at h2
  exact lt_irrefl _ h2

end ConstantResidueUnique
end G
end PadicSections
