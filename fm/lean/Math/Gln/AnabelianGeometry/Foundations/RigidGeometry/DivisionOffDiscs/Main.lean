import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.PoleOrderBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory

theorem exactDivisionOffDiscs_holds (hPA : ModelPatchingStatement) : ExactDivisionOffDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X c hc hcA k'' x hx hco
  obtain ⟨kc, hkc⟩ := (X.xp.2.2 c).2.1
  obtain ⟨ki, hki⟩ := (X.xp.2.2 c⁻¹).2.1
  set N := (D.Γ.sup fun p => p.2) + 1 with hN
  set g : F := ∏ j', X.ta j' ^ N with hg
  obtain ⟨kg, hkg⟩ := (X.xp.2.2 g).2.1
  have := k.2; have := k''.2; have := kc.2; have := ki.2; have := kg.2
  set L := k.1 ⊔ k''.1 ⊔ kc.1 ⊔ ki.1 ⊔ kg.1 with hL
  have hLf : FiniteDimensional ℚ_[l] L := inferInstance
  have hT : IsClosed ((L.toSubalgebra.toSubring : Subring ℂ_[l]) : Set ℂ_[l]) := by
    have : FiniteDimensional ℚ_[l] L.toSubalgebra.toSubmodule := hLf
    exact Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule
  have hkL : k.1 ≤ L := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hk''L : k''.1 ≤ L := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hkcL : kc.1 ≤ L := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hkiL : ki.1 ≤ L := le_sup_right.trans le_sup_left
  have hkgL : kg.1 ≤ L := le_sup_right
  have hι : ∀ o, C.ι o ∈ L.toSubalgebra.toSubring := by
    intro o
    rw [X.pl.2.1]
    have hO : (IntegerSubring₃ k : Subring ℂ_[l]) ≤ k.1.toSubalgebra.toSubring := Subring.closure_le.2 fun z hz => hz.1
    exact hkL (hO o.2)
  have hxT : x ∈ CoeffSubringSeries C _ hT := fun j n => hk''L (hco j n)
  have hcT : X.ex c ∈ CoeffSubringSeries C _ hT := fun j n => hkcL (hkc j n)
  have hiT : X.ex c⁻¹ ∈ CoeffSubringSeries C _ hT := fun j n => hkiL (hki j n)
  have hgT : X.ex g ∈ CoeffSubringSeries C _ hT := fun j n => hkgL (hkg j n)
  set w := x * X.ex c⁻¹ with hw
  have hwT : w ∈ CoeffSubringSeries C _ hT := (CoeffSubringSeries C _ hT).mul_mem hxT hiT
  have haT := a_mem_coeffSubringSeries C _ hT hι hwT
  have hbT := b_mem_coeffSubringSeries C _ hT hι hwT
  have hhT := h_mem_coeffSubringSeries C _ hT hι hwT
  have hyA : C.a w ∈ C.A := ((C.sp (C.a w)).2.2.2.1).2 (C.sp w).2.2.2.2.2.1
  have hx2 : X.ex g = ∏ j', X.ex (X.ta j') ^ N := by rw [hg, map_prod]; simp [map_pow]
  have hta : ∀ j', X.ta j' ≠ 0 := by
    intro j' h
    have h1 := (X.pl.2.2.2.2 j').2.2.2
    rw [h, map_zero, map_zero] at h1
    have h2 := congrFun h1 1
    simp at h2
  have hgne : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun j' _ => pow_ne_zero _ (hta j')
  have hx2u : IsUnit (X.ex g) := (isUnit_iff_ne_zero.2 hgne).map X.ex
  have hu0 : X.ex c ≠ 0 := by
    intro h
    have h1 : (1 : K) = 0 := by rw [← map_one X.ex, ← mul_inv_cancel₀ hc, map_mul, h, zero_mul]
    have h2 := (X.pl.2.2.2.2 0).2.2.2
    rw [← mul_one (X.ex (X.ta 0)), h1, mul_zero, map_zero] at h2
    have h3 := congrFun h2 1
    simp at h3
  have hx2B : X.ex g ∈ C.B := by
    rw [hx2]; exact C.B.prod_mem fun j' _ => C.B.pow_mem (expansion_parameter_mem X j') N
  have hx3B : (C.b w + C.h w) * X.ex g ∈ C.B := by
    rw [add_mul]
    refine C.B.add_mem (C.B.mul_mem (splitting_b_mem_B_and_co_zero C w).1 hx2B) ?_
    rw [hx2]; exact gapPart_mul_prod_parameter_pow_mem X w
  have hx1A : x - X.ex c * C.a w ∈ C.A := C.A.sub_mem hx (C.A.mul_mem hcA hyA)
  have hcw : X.ex c * w = x := by
    rw [hw, mul_comm x, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hsum := (C.sp w).1
  have heq : (x - X.ex c * C.a w) * X.ex g = X.ex c * ((C.b w + C.h w) * X.ex g) := by
    linear_combination (-(X.ex g)) * hcw - (X.ex c * X.ex g) * hsum
  have hcoef : ∀ s j n, C.co ((![X.ex c, x - X.ex c * C.a w, X.ex g, (C.b w + C.h w) * X.ex g] : Fin 4 → K) s) j n ∈
      (⟨L, hLf⟩ : FinitePadicSubfield l).1 := by
    intro s
    fin_cases s
    · exact hcT
    · exact (CoeffSubringSeries C _ hT).sub_mem hxT ((CoeffSubringSeries C _ hT).mul_mem hcT haT)
    · exact hgT
    · exact (CoeffSubringSeries C _ hT).mul_mem ((CoeffSubringSeries C _ hT).add_mem hbT hhT) hgT
  obtain ⟨-, -, h3⟩ := hPA l Ω κ F b M k r D K τ C X ⟨L, hLf⟩ _ hcoef hcA hu0
  obtain ⟨a, ha⟩ := h3 hx1A hx2B hx3B hx2u heq
  have ha' : x - X.ex c * C.a w = X.ex a * X.ex c := ha
  refine ⟨a * c, C.a w, hyA, ?_⟩
  rw [map_mul]; linear_combination ha'

theorem divisionOffDiscs_holds (hPA : ModelPatchingStatement) : DivisionOffDiscs := divisionOffDiscs_of_exact (exactDivisionOffDiscs_holds hPA)

end PadicSections.G.LocalCurveModels.Q
