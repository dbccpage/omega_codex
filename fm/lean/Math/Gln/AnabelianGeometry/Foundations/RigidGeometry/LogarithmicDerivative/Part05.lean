import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.ChordIdentity
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
variable (S') in
def DiscPowerSeries₂ (x : S.K) (j : Fin (r + 1)) : PowerSeries S'.K := PowerSeries.mk fun n => S'.C.c (S.C.co x j n)
def ChordPowerSeries (T : Tm E S S') (j : Fin (r + 1)) : PowerSeries S'.K :=
  1 - (DiscPowerSeries₂ S' (T.p 1).1 j - PowerSeries.C (S'.C.c (S.C.ev (T.p 1).1 j 0))) *
    Ring.inverse (DiscPowerSeries₂ S' (T.p 1).2 j + PowerSeries.C (S'.C.c (S.C.ev (T.p 1).2 j 0))) *
    (PowerSeries.C T.y + PowerSeries.C (S'.C.c (S.C.ev (T.p 1).2 j 0))) *
    Ring.inverse (PowerSeries.C T.x - PowerSeries.C (S'.C.c (S.C.ev (T.p 1).1 j 0)))
def DifferentialChordSeries (T : Tm E S S') (j : Fin (r + 1)) : PowerSeries S'.K :=
  Ring.inverse (2 * DiscPowerSeries₂ S' (T.p 1).2 j) * PowerSeries.derivative (R := _) (DiscPowerSeries₂ S' (T.p 1).1 j) *
    ((PowerSeries.C T.y + DiscPowerSeries₂ S' (T.p 1).2 j) * Ring.inverse (PowerSeries.C T.x - DiscPowerSeries₂ S' (T.p 1).1 j))
def ChordFormalLogarithmCoeff (T : Tm E S S') (j : Fin (r + 1)) (n : ℕ) : S'.K := match n with
  | 0 => 0
  | n + 1 => S'.C.c ((n + 1 : ℕ) : ℂ_[l])⁻¹ *
      PowerSeries.coeff n (PowerSeries.derivative (R := _) (ChordPowerSeries T j) * Ring.inverse (ChordPowerSeries T j))
end
def ChordLogDerivativeCoeffs : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (j : Fin (r + 1)) (n : ℕ),
  S'.C.h (PowerSeries.coeff n (PowerSeries.derivative (R := _) (ChordPowerSeries T j) * Ring.inverse (ChordPowerSeries T j))) =
    -S'.C.h (PowerSeries.coeff n (DifferentialChordSeries T j))
def DiscRestrictionCommutes : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (W : DoubleSeries S S') (γ : PolarIndex r')
    (j : Fin (r + 1)) (n : ℕ),
  S.C.co (-po (W.C.co (W.C.h (T.g W 1))) γ * S.C.de (T.p 1).1 * Ring.inverse (2 * (T.p 1).2)) j n =
    -po (S'.C.co (S'.C.h (PowerSeries.coeff n (DifferentialChordSeries T j)))) γ
def FormalLogarithmConverges : Prop := L1 → L3 → N3 → R1 → ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (T : Tm E S S') (j : Fin (r + 1)) (z : ℂ_[l]),
  ‖z‖ < 1 → HasSum (fun n => S'.C.c (z ^ n) * S'.C.h (ChordFormalLogarithmCoeff T j n)) (S'.V.L (T.ep j z))

theorem logDerivativeFourthClause_of_steps (hC : ChordLogDerivativeCoeffs) (hR : DiscRestrictionCommutes) (hL : FormalLogarithmConverges) : LogDerivativeFourthClause := by
  intro h1 h3 n3 r1 l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w η hA hη γ j z hz
  have hL3' := h3 r' (IntegerSubring₃ k) ℂ_[l] S'.K S'.D S'.C
  have hs := hL h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T j z hz
  have hpo := hs.map (AddMonoidHom.mk' (fun u : S'.K => S'.C.co u γ.1 (-((γ.2 : ℤ) + 1))) fun u v => by
    simp [map_add]) (continuous_seriesCoeff S'.C γ.1 _)
  simp only [AddMonoidHom.mk'_apply, Function.comp_def, coeff_const_mul_logDeriv] at hpo
  have hsh := (hasSum_nat_add_iff' 1).mpr hpo
  simp only [Finset.range_one, Finset.sum_singleton, ChordFormalLogarithmCoeff, map_zero, Pi.zero_apply, mul_zero, sub_zero] at hsh
  have c1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  show S'.C.co (S'.V.L (T.ep j z)) γ.1 (-((γ.2 : ℤ) + 1)) = _
  rw [← hsh.tsum_eq, hη 1 γ, c1]
  unfold Lr.pi
  refine tsum_congr fun n => ?_
  rw [hR h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T W γ j n, (hL3'.2.1 _ _).2.2, coeff_const_mul_logDeriv,
    hC h1 h3 n3 r1 l f r r' k ρ R Ω κ P b a ε E S S' T j n, map_neg]
  simp only [po, Pi.neg_apply]
  rw [Ring.inverse_eq_inv']
  ring
end PadicSections.G.LocalCurveModels
