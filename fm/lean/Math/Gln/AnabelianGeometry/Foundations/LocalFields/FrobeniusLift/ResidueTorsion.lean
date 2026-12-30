import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.UnitBall
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.ResidueTorsion
open Polynomial PadicSections.G.ArtinSchreierPicard.FrobeniusLiftStatement PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃

variable {l : ℕ} [Fact l.Prime]

theorem norm_int (z : ℤ_[l]) : ‖(algebraMap ℚ_[l] ℂ_[l]) (z : ℚ_[l])‖ ≤ 1 := by
  have : ‖((z : ℚ_[l]) : ℂ_[l])‖ = ‖(z : ℚ_[l])‖ := PadicComplex.norm_extends' l _
  rw [show (algebraMap ℚ_[l] ℂ_[l]) (z : ℚ_[l]) = ((z : ℚ_[l]) : ℂ_[l]) from rfl, this]
  exact z.2

def ι : ℤ_[l] →+* ClosedUnitBallSubring₁₄ l :=
  ((algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom).codRestrict (ClosedUnitBallSubring₁₄ l) norm_int

theorem coe_ι (z : ℤ_[l]) : ((ι z : ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] (z : ℚ_[l]) := rfl

theorem hcomp (z : ℤ_[l]) :
    ZMod.castHom (dvd_refl l) (PadicComplexUnitBall₃.UnitBallResidueField l) (PadicInt.toZMod z) = Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) (ι z) := by
  have hs := PadicInt.toZMod_spec z
  set a := PadicInt.toZMod z
  have h1 : Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) (ι (z - (ZMod.cast a : ℤ_[l]))) = 0 := by
    rw [res_eq_zero, coe_ι]
    have hm : ‖z - (ZMod.cast a : ℤ_[l])‖ < 1 := by
      rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal]; exact hs
    have : ‖((((z - (ZMod.cast a : ℤ_[l]) : ℤ_[l]) : ℚ_[l])) : ℂ_[l])‖ = ‖((z - (ZMod.cast a : ℤ_[l]) : ℤ_[l]) : ℚ_[l])‖ :=
      PadicComplex.norm_extends' l _
    rw [show algebraMap ℚ_[l] ℂ_[l] (((z - (ZMod.cast a : ℤ_[l]) : ℤ_[l]) : ℚ_[l])) = (((z - (ZMod.cast a : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) : ℂ_[l]) from rfl, this]
    exact hm
  rw [map_sub, map_sub, sub_eq_zero] at h1
  rw [h1, ZMod.cast_eq_val, map_natCast, map_natCast]
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [map_natCast]

theorem rs : UnitHasCoprimePowerCongruentOne := by
  intro l _ c hc
  obtain ⟨α, hα⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl l)).exists_dist_lt c one_pos
  rw [dist_eq_norm] at hα
  set α' : ℂ_[l] := (α : ℂ_[l]) with hα'
  have hα1 : ‖α'‖ ≤ 1 := by
    have e : α' = c - (c - α') := by ring
    rw [e, sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc.le (by rw [norm_neg]; exact hα.le))
  have hαn : ‖α‖ ≤ 1 := by rwa [hα', PadicComplex.norm_extends] at hα1
  have hint : IsIntegral ℚ_[l] α := Algebra.IsIntegral.isIntegral α
  have hmon := minpoly.monic hint
  have hco : ∀ n, ‖(minpoly ℚ_[l] α).coeff n‖ ≤ 1 :=
    (spectralValue_le_one_iff hmon).mp (by rw [← PadicAlgCl.spectralNorm_eq] at hαn; exact hαn)
  have hlift : minpoly ℚ_[l] α ∈ lifts (PadicInt.Coe.ringHom (p := l)) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hco n⟩, rfl⟩
  obtain ⟨P, hPm, -, hPmon⟩ := lifts_and_degree_eq_and_monic hlift hmon
  set a : ClosedUnitBallSubring₁₄ l := ⟨α', hα1⟩
  set x : ClosedUnitBallSubring₁₄ l := ⟨c, hc.le⟩
  have hxa : Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) x = Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) a := by
    rw [← sub_eq_zero, ← map_sub, res_eq_zero]; exact hα
  have hev : eval₂ ι a P = 0 := by
    apply Subtype.ext
    rw [show ((eval₂ ι a P : ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = (ClosedUnitBallSubring₁₄ l).subtype (eval₂ ι a P) from rfl, hom_eval₂]
    rw [show (ClosedUnitBallSubring₁₄ l).subtype.comp ι = (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom from rfl]
    rw [← eval₂_map, hPm, show (ClosedUnitBallSubring₁₄ l).subtype a = (α : ℂ_[l]) from rfl, PadicComplex.coe_eq, ← aeval_def,
      aeval_algebraMap_apply, minpoly.aeval, map_zero]
    rfl
  letI : Algebra (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l) := (ZMod.castHom (dvd_refl l) (PadicComplexUnitBall₃.UnitBallResidueField l)).toAlgebra
  have hI : IsIntegral (ZMod l) (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) x) := by
    refine ⟨P.map PadicInt.toZMod, hPmon.map _, ?_⟩
    rw [eval₂_map, hxa]
    have : (algebraMap (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l)).comp PadicInt.toZMod = (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l)).comp ι :=
      RingHom.ext hcomp
    rw [this, ← hom_eval₂, hev, map_zero]
  have hx0 : Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) x ≠ 0 := by
    rw [Ne, res_eq_zero]; exact not_lt.mpr (by rw [show ((x : ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = c from rfl, hc])
  set E := IntermediateField.adjoin (ZMod l) {Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) x}
  haveI : FiniteDimensional (ZMod l) E := IntermediateField.adjoin.finiteDimensional hI
  haveI : Finite E := Module.finite_of_finite (ZMod l)
  letI : Fintype E := Fintype.ofFinite E
  set y : E := ⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hy0 : y ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hy := FiniteField.pow_card_sub_one_eq_one y hy0
  have hq1 : 1 < Fintype.card E := Fintype.one_lt_card
  refine ⟨Fintype.card E - 1, by omega, ?_, ?_⟩
  · intro hd
    have hq : ((Fintype.card E : ℕ) : PadicComplexUnitBall₃.UnitBallResidueField l) = 0 := by
      have := congrArg Subtype.val (FiniteField.cast_card_eq_zero E)
      exact this
    have hd2 : l ∣ Fintype.card E := (CharP.cast_eq_zero_iff (PadicComplexUnitBall₃.UnitBallResidueField l) l _).mp hq
    have : l ∣ Fintype.card E - (Fintype.card E - 1) := Nat.dvd_sub hd2 hd
    rw [show Fintype.card E - (Fintype.card E - 1) = 1 by omega] at this
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.dvd_one.mp this)
  · have h3 : Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) (x ^ (Fintype.card E - 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one, sub_eq_zero]
      have := congrArg Subtype.val hy
      simpa using this
    rw [res_eq_zero] at h3
    simpa [x] using h3

end PadicSections.G.ArtinSchreierPicard.ResidueTorsion
