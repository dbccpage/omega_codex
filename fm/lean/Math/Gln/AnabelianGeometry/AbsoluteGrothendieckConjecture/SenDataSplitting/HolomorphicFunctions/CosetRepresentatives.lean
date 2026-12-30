import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.FiniteNet

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

def fn_T (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (r : ℝ) (hr : 0 ≤ r) :
    AddSubgroup (Fin h → ℤ_[p]) where
  carrier := {a | r * ‖β a‖ < expConvergenceRadius p}
  zero_mem' := by
    show r * ‖β 0‖ < expConvergenceRadius p
    rw [(AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβ).1, norm_zero, mul_zero]; exact padicExpRadius_pos
  add_mem' := by
    intro a b ha hb
    show r * ‖β (a + b)‖ < expConvergenceRadius p
    rw [(AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβ).2.1]
    calc r * ‖β a + β b‖ ≤ r * max ‖β a‖ ‖β b‖ :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hr
      _ = max (r * ‖β a‖) (r * ‖β b‖) := mul_max_of_nonneg _ _ hr
      _ < expConvergenceRadius p := max_lt ha hb
  neg_mem' := by
    intro a ha
    show r * ‖β (-a)‖ < expConvergenceRadius p
    rw [(AbsoluteGrothendieck.W71.Ch.pointMap_padicInt_linear hβ).2.2.1, norm_neg]; exact ha

theorem fn_mem_T (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {r : ℝ} (hr : 0 ≤ r)
    (a : Fin h → ℤ_[p]) : a ∈ fn_T hβ r hr ↔ r * ‖β a‖ < expConvergenceRadius p := Iff.rfl

theorem fn_Xi (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) : ∃ Ξ : Finset (Fin h → ℤ_[p]), 0 ∈ Ξ ∧
      ∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p := by
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  obtain ⟨N, hN⟩ := fn_near hio hβ (show 0 < expConvergenceRadius p / r by positivity)
  set T := fn_T hβ r hr.le
  let rep : (Fin h → ℤ_[p]) ⧸ T → (Fin h → ℤ_[p]) := fun c => if c = 0 then 0 else Quotient.out c
  have hrep : ∀ c, (QuotientAddGroup.mk (rep c) : (Fin h → ℤ_[p]) ⧸ T) = c := by
    intro c
    by_cases hc : c = 0
    · simp [rep, hc]
    · simp only [rep, if_neg hc]; exact QuotientAddGroup.out_eq' c
  set Ξ := ((padicResidueNet (p := p) h N).image (fun a => (QuotientAddGroup.mk a : (Fin h → ℤ_[p]) ⧸ T))).image rep
  have hfix : ∀ ξ ∈ Ξ, rep (QuotientAddGroup.mk ξ) = ξ := by
    intro ξ hξ
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hξ
    rw [hrep]
  have hiff : ∀ a b : Fin h → ℤ_[p], r * ‖β (a - b)‖ < expConvergenceRadius p ↔
      (QuotientAddGroup.mk a : (Fin h → ℤ_[p]) ⧸ T) = QuotientAddGroup.mk b := by
    intro a b
    rw [QuotientAddGroup.eq_iff_sub_mem]; rfl
  refine ⟨Ξ, ?_, fun a => ?_⟩
  · refine Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, zero_mem_padicResidueNet h N, rfl⟩, ?_⟩
    simp [rep]
  · obtain ⟨a', ha', hlt⟩ := hN a
    have hmk : (QuotientAddGroup.mk a : (Fin h → ℤ_[p]) ⧸ T) = QuotientAddGroup.mk a' :=
      (hiff a a').mp (by rw [lt_div_iff₀ hr] at hlt; linarith)
    refine ⟨rep (QuotientAddGroup.mk a'), ⟨Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨a', ha', rfl⟩, rfl⟩,
      (hiff _ _).mpr (by rw [hrep, hmk])⟩, ?_⟩
    rintro ξ ⟨hξ, hlt'⟩
    rw [← hfix ξ hξ, ← (hiff _ _).mp hlt', hmk]
end
end AbsoluteGrothendieck.W71.Fn
