import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RiemannRochSections
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem memPlaceIdealPow_sub_of_mul {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {π a y : F} (hπ : IsUnif V π) {e N : ℤ}
    (ha : V.1.valuation a = V.1.valuation π ^ e) (h : MemPlaceIdealPow V π N (a * y)) : MemPlaceIdealPow V π (N - e) y := by
  unfold MemPlaceIdealPow at *
  have hne : V.1.valuation π ≠ 0 := ne_of_gt (isUnif_valuation_pos V hπ)
  rw [map_mul, ha] at h
  have := mul_le_mul' (le_refl (V.1.valuation π ^ (-e))) h
  rwa [← mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, one_mul, ← zpow_add₀ hne, neg_add_eq_sub] at this

theorem memPlaceIdealPow_sum {k F : Type} [Field k] [Field F] [Algebra k F] {V : HPlace k F} {π : F} {N : ℤ} {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, MemPlaceIdealPow V π N (f i)) : MemPlaceIdealPow V π N (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => unfold MemPlaceIdealPow; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memPlaceIdealPow_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem expansion_algebraMap_mem_A (X : ModelInDiscsAtInfinity M τ C) (c : Ω) : X.ex (algebraMap Ω F c) ∈ C.A :=
  (expansion_mem_A_iff_regular_off_discs X _).2 fun Q _ => Q.2.1 c

theorem exists_uniformizer_regular_off_discs (X : ModelInDiscsAtInfinity M τ C) (P : HPlace Ω F) (hP : ¬ IsPlaceInDisc X P) :
    ∃ f, X.ex f ∈ C.A ∧ ∀ π, IsUnif P π → P.1.valuation f = P.1.valuation π := by
  obtain ⟨f, E, hfE, hfA, hEP, -⟩ := exists_regular_off_discs_with_orders X ∅ (by simp) (fun _ => 0) P hP 1 (Or.inr rfl) (by simp)
  refine ⟨f, hfA, fun π hπ => ?_⟩
  rw [hfE.2 P π hπ, hEP, zpow_one]

theorem exists_taylor_approx_regular_off_discs (X : ModelInDiscsAtInfinity M τ C) (P : HPlace Ω F) (hP : ¬ IsPlaceInDisc X P) {π : F} (hπ : IsUnif P π) (N : ℕ) :
    ∀ h ∈ P.1, ∃ h', X.ex h' ∈ C.A ∧ MemPlaceIdealPow P π N (h - h') := by
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨-, -, -, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  obtain ⟨f, hfA, hfv⟩ := exists_uniformizer_regular_off_discs X P hP
  have hf0 : f ≠ 0 := by
    intro h0; have := hfv π hπ; rw [h0, map_zero] at this; exact ne_of_gt (isUnif_valuation_pos P hπ) this.symm
  induction N with
  | zero => intro h hh; exact ⟨0, by rw [map_zero]; exact C.A.zero_mem, by rw [sub_zero]; exact (memPlaceIdealPow_zero_iff P π h).2 hh⟩
  | succ N ih =>
    intro h hh
    obtain ⟨c, hc⟩ := exists_value_of_deg_one P (hdeg1 P) hh
    set h₁ := (h - algebraMap Ω F c) / f
    have e1 : f * h₁ = h - algebraMap Ω F c := mul_div_cancel₀ _ hf0
    have hh₁ : h₁ ∈ P.1 := by
      rw [← memPlaceIdealPow_zero_iff P π]
      refine memPlaceIdealPow_of_uniformizer_mul hπ (hfv π hπ) ?_
      rw [e1, zero_add]; exact memPlaceIdealPow_one_sub_value hπ hc
    obtain ⟨h₁', hA', hD'⟩ := ih h₁ hh₁
    refine ⟨algebraMap Ω F c + f * h₁', ?_, ?_⟩
    · rw [map_add, map_mul]; exact C.A.add_mem (expansion_algebraMap_mem_A X c) (C.A.mul_mem hfA hA')
    · have e2 : h - (algebraMap Ω F c + f * h₁') = f * (h₁ - h₁') := by rw [mul_sub, e1]; ring
      rw [e2]
      have hf1 : MemPlaceIdealPow P π 1 f := by unfold MemPlaceIdealPow; rw [hfv π hπ, zpow_one]
      have := memPlaceIdealPow_mul hπ hf1 hD'
      push_cast; rwa [add_comm]

end PadicSections.G.LocalCurveModels.Q.DeL
