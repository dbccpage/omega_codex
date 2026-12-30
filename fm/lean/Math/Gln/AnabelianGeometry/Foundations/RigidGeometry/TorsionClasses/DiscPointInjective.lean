import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.MovingStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.GoodChart
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem value_eq_value_at_place {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) {f : L} {c c' : k}
    (h : Val V f c) (h' : Val V f c') : c = c' := by
  by_contra hne
  have hx0 : algebraMap k L (c' - c) ≠ 0 := (_root_.map_ne_zero _).2 (sub_ne_zero.2 (Ne.symm hne))
  have hd : V.1.valuation (algebraMap k L (c' - c)) < 1 := by
    have e : algebraMap k L (c' - c) = (f - algebraMap k L c) - (f - algebraMap k L c') := by rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have h2 := V.2.1 (c' - c)⁻¹
  rw [map_inv₀] at h2
  rw [valuation_eq_one_of_mem_of_inv_mem₁₆ _ _ (V.2.1 (c' - c)) h2 hx0] at hd
  exact lt_irrefl _ hd

section Disc
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem exists_discPoint_of_lies_over (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (P : HPlace Ω F) (hP : M.PlaceReducesTo₂ P (X.w j)) :
    ∃ x, ‖b.j x‖ < 1 ∧ P = X.Q j x := by
  have hinf : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  have hch : M.ch (X.w j) = M.t⁻¹ := by unfold GaussModel.ch; rw [if_neg hinf]
  obtain ⟨-, hta, hunif, -⟩ := X.pl.2.2.2.2 j
  obtain ⟨c, hcP, hcw⟩ := hP (X.ta j) (hch ▸ hta)
  have hw0 : Val (X.w j).2 (M.red (X.w j).1 (X.ta j)) 0 := by
    show (X.w j).2.1.valuation (M.red (X.w j).1 (X.ta j) - algebraMap κ _ 0) < 1
    rw [map_zero, sub_zero]; exact hunif.1
  have hrc : b.r c = 0 := value_eq_value_at_place (X.w j).2 hcw hw0
  have hc1 : ‖b.j c.1‖ ≤ 1 := (b.ok.2.2.1 c.1).1 c.2
  have hc : ‖b.j c.1‖ < 1 := by
    refine lt_of_le_of_ne hc1 fun h1 => ?_
    have hc0 : c.1 ≠ 0 := by intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hi : c.1⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    have hm : b.r c * b.r ⟨c.1⁻¹, hi⟩ = 1 := by
      rw [← map_mul, ← map_one b.r]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hc0)
    rw [hrc, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨c.1, hc, ((X.pt j c.1 hc).1 P).2 ⟨hP, hcP⟩⟩

theorem discPoint_lies_over_and_value (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {x : Ω} (hx : ‖b.j x‖ < 1) :
    M.PlaceReducesTo₂ (X.Q j x) (X.w j) ∧ Val (X.Q j x) (X.ta j) x := ((X.pt j x hx).1 _).1 rfl

theorem eq_of_discPoint_lies_over (hM2 : M2) (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {x : Ω} (hx : ‖b.j x‖ < 1) (w : M.SpecialFibrePlace)
    (hw : M.PlaceReducesTo₂ (X.Q j x) w) : w = X.w j := by
  have hO := (discPoint_lies_over_and_value X j hx).1
  have hsm : M.SameChartValues (X.w j) w := (((hM2 l Ω κ F b M).2.2 (X.w j)).2.1 (X.Q j x) w hO).1 hw
  exact (X.pl.2.2.2.2 j).1.1 w hsm

theorem discPoint_injective (hM2 : M2) (X : ModelInDiscsAtInfinity M τ C) {j j' : Fin (r + 1)} {x x' : Ω} (hx : ‖b.j x‖ < 1)
    (hx' : ‖b.j x'‖ < 1) (h : X.Q j x = X.Q j' x') : j = j' ∧ x = x' := by
  have hO' := (discPoint_lies_over_and_value X j' hx').1
  rw [← h] at hO'
  have hjj : j' = j := X.pl.2.2.1 (eq_of_discPoint_lies_over hM2 X j hx _ hO')
  subst hjj
  refine ⟨rfl, ?_⟩
  have hV := (discPoint_lies_over_and_value X j' hx).2
  have hV' := (discPoint_lies_over_and_value X j' hx').2
  rw [← h] at hV'
  exact value_eq_value_at_place _ hV hV'

end Disc
end PadicSections.G.LocalCurveModels
