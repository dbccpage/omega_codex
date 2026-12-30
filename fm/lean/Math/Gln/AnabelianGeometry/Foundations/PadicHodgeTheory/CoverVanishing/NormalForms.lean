import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.InertiaInvariants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.ContractingMap
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.Basic
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ApproximateHomomorphism
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.UnitCriterion
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O : Type} [NormedCommRing O] {D : PolarGapData r O} {K R K' : Type}
  [NormedCommRing K] [NormedCommRing R] [NormedCommRing K']

theorem eq_zero_of_mem_level_zero (C : Ce K) (g : C.Q) (hg : g ∈ C.G 0) : g = 0 := by
  obtain ⟨z, -, -, hz, rfl⟩ := (mem_filtration_iff_normalForm C 0 le_rfl g).1 hg
  rw [norm_le_zero_iff.mp hz, add_zero, unitClass_one₂]

def UnitBallRestriction (T : Subring R) (s : ℂ_[l] → R) (hs : ∀ z, ‖z‖ ≤ 1 → s z ∈ T) (z : ℂ_[l]) : T :=
  if h : ‖z‖ ≤ 1 then ⟨s z, hs z h⟩ else 0

theorem coe_unitBallRestriction (T : Subring R) (s : ℂ_[l] → R) (hs : ∀ z, ‖z‖ ≤ 1 → s z ∈ T) {z : ℂ_[l]} (hz : ‖z‖ ≤ 1) :
    (UnitBallRestriction T s hs z : R) = s z := by
  simp [UnitBallRestriction, hz]

theorem isApproximateHom_unitBallRestriction (T : Subring R) (s : ℂ_[l] → R) (hs : ∀ z, ‖z‖ ≤ 1 → s z ∈ T) {ρ : ℝ} (hN : IsApproximateHom s ρ) :
    IsApproximateHom (UnitBallRestriction T s hs) ρ := by
  have : IsUltrametricDist ℂ_[l] := inferInstance
  have h1 : ‖(1 : ℂ_[l])‖ ≤ 1 := by simp
  refine ⟨?_, fun x y hx hy => ?_⟩
  · show ‖((UnitBallRestriction T s hs 1 - 1 : T) : R)‖ ≤ ρ
    push_cast
    rw [coe_unitBallRestriction T s hs h1]
    exact hN.1
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  have hxy' : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  obtain ⟨a, b, c⟩ := hN.2 x y hx hy
  refine ⟨?_, ?_, ?_⟩
  · show ‖(UnitBallRestriction T s hs x : R)‖ ≤ _
    rw [coe_unitBallRestriction T s hs hx]; exact a
  · show ‖((UnitBallRestriction T s hs (x + y) - UnitBallRestriction T s hs x - UnitBallRestriction T s hs y : T) : R)‖ ≤ ρ
    push_cast
    rw [coe_unitBallRestriction T s hs hx, coe_unitBallRestriction T s hs hy, coe_unitBallRestriction T s hs hxy]; exact b
  · show ‖((UnitBallRestriction T s hs (x * y) - UnitBallRestriction T s hs x * UnitBallRestriction T s hs y : T) : R)‖ ≤ ρ
    push_cast
    rw [coe_unitBallRestriction T s hs hx, coe_unitBallRestriction T s hs hy, coe_unitBallRestriction T s hs hxy']; exact c

theorem exists_normal_form_coeff_mem_subring (hN1 : N1) (hL2 : L2) (hW2 : W2) (C : PolarGapLaurentChart D ℂ_[l] K) (C' : PolarGapLaurentChart D R K') (T : Subring R)
    (hT : IsClosed (T : Set R)) (s : ℂ_[l] → R) (hs : ∀ z, ‖z‖ ≤ 1 → s z ∈ T) (hι : ∀ c, C'.ι c ∈ T) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) (hlC : ‖(l : ℂ_[l])‖ < 1) (hlR : ‖(l : R)‖ < 1) (hN : IsApproximateHom s ρ)
    (hsι : ∀ c, ‖c‖ ≤ 1 → ‖s (C.ι c) - C'.ι c‖ ≤ ρ) (ψ : C.toCe.Z l →+ C'.toCe.Z l) (hψ : C.LiftsCoefficientMap C' s ρ ψ)
    (x : C.toCe.Z l) (n : ℕ) :
    ∃ w, C'.h w = w ∧ ‖w‖ < 1 ∧ (∀ j i, C'.co w j i ∈ T) ∧ C'.toCe.at (ψ x) n = C'.toCe.cl (1 + w) := by
  have : IsUltrametricDist ℂ_[l] := C.ul.1
  have : IsUltrametricDist R := C'.ul.1
  let ιT : O →+* T := C'.ι.codRestrict T hι
  obtain ⟨CT, -, hCTι⟩ := hL2 r O T (CoeffSubringSeries C' T hT) D (CoeffSubringLaurentRing C' T hT) ιT fun c => C'.io c
  have : IsUltrametricDist T := CT.ul.1
  have hlT : ‖(l : T)‖ < 1 := by
    have e : ((l : T) : R) = l := map_natCast T.subtype l
    show ‖((l : T) : R)‖ < 1
    rw [e]; exact hlR
  have hNT := isApproximateHom_unitBallRestriction T s hs hN
  have hsιT : ∀ c, ‖c‖ ≤ 1 → ‖UnitBallRestriction T s hs (C.ι c) - CT.ι c‖ ≤ ρ := by
    intro c hc
    have h1 : ‖C.ι c‖ ≤ 1 := (C.io c).trans hc
    rw [hCTι]
    show ‖((UnitBallRestriction T s hs (C.ι c) : R) - (ιT c : R))‖ ≤ ρ
    rw [coe_unitBallRestriction T s hs h1]
    exact hsι c hc
  obtain ⟨ψT, hψT, -⟩ := hW2 l r O ℂ_[l] K T (CoeffSubringSeries C' T hT) D C CT (UnitBallRestriction T s hs) ρ Fact.out hlC hlT
    hρ0 hρ hNT hsιT
  have hlKT : ‖(l : CoeffSubringSeries C' T hT)‖ < 1 := norm_natCast_lt_one_of_Lr CT.toLr hlT
  have hlK' : ‖(l : K')‖ < 1 := norm_natCast_lt_one_of_Lr C'.toLr hlR
  obtain ⟨Ψ, τ, hup, hΨn, hLfτ, -⟩ := contracting_ringHom_acts_on_cover CT C' T.subtype (fun x => le_rfl) (fun c => by rw [hCTι]; rfl) hlKT hlK'
  have hup' : ∀ x j i, C'.co (Ψ x) j i = (CT.co x j i : R) := hup
  have hcomp := lifts_comp₂ hN1 C CT C' (UnitBallRestriction T s hs) T.subtype hρ0 hρ hNT
    (nearHom_of_ringHom T.subtype (fun x => le_rfl) hρ0.le) ψT τ hψT (hLfτ ρ hρ0.le hρ)
  have hcomp' := lifts_congr_of_close C C' (T.subtype ∘ UnitBallRestriction T s hs) s (fun c hc => by
    show ‖(UnitBallRestriction T s hs c : R) - s c‖ ≤ ρ
    rw [coe_unitBallRestriction T s hs hc, sub_self, norm_zero]; exact hρ0.le) _ hcomp
  obtain ⟨ψ0, -, hu⟩ := hW2 l r O ℂ_[l] K R K' D C C' s ρ Fact.out hlC hlR hρ0 hρ hN hsι
  have heq : τ.comp ψT = ψ := (hu _ hcomp').trans (hu _ hψ).symm
  obtain ⟨zT, hzh, hz1, -, hzx⟩ := (mem_filtration_iff_normalForm CT.toCe 1 zero_le_one _).1 ((ψT x).1 n).2
  refine ⟨Ψ zT, ?_, lt_of_le_of_lt (hΨn zT) hz1, fun j i => by rw [hup']; exact (CT.co zT j i).2, ?_⟩
  · rw [(CT.ft zT).2.2.2] at hzh
    rw [(C'.ft (Ψ zT)).2.2.2]
    obtain ⟨h1, h2⟩ := hzh
    refine ⟨fun j i hi => by rw [hup', h1 j i hi]; rfl, fun p hp => ?_⟩
    have h3 := h2 p hp
    simp only [po] at h3 ⊢
    rw [hup', h3]
    rfl
  · have hU1 : U1 (1 + zT) := by simpa [U1] using hz1
    have h4 := hLfτ 0 le_rfl zero_lt_one (ψT x) n (1 + zT) (Ψ (1 + zT)) hU1 hzx
      (fun j i => by rw [hup']; simp)
    rw [← heq]
    show C'.toCe.at (τ (ψT x)) n = _
    rw [sub_eq_zero.mp (eq_zero_of_mem_level_zero _ _ h4), map_add, map_one]

end PadicSections.G.LocalCurveModels
