import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.OrderOfInverseParameter
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.PolynomialNormalization
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem discOrdersSumDegree_isAwayFromConstantTerms (hND : NoDefect₂) (hM1 : M1) : DiscOrdersSumDegree := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X
  have : IsAlgClosed κ := b.ok.1.2.1
  have hdv : ∀ i : Fin M.n, ∃ D : HDiv κ (M.Fb i), IsDivOf κ (M.Fb i) (M.red i M.t) D ∧
      (∀ V : HPlace κ (M.Fb i), ∃ π, IsUnif V π) := fun i => by
    obtain ⟨-, hu, hdiv, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
    have htr := transcendental_reduction_coordinate₂ M i
    have hs0 : M.red i M.t ≠ 0 := by intro h; apply htr; rw [h]; exact isAlgebraic_zero
    obtain ⟨D, hD⟩ := hdiv _ hs0
    exact ⟨D, hD, hu⟩
  choose Dv hDv hU using hdv
  obtain ⟨-, hinj, polarization_condition, hj⟩ := X.pl
  have hloc : ∀ j, (DiscOrderInverseParameter X j : ℤ) = -(Dv (X.w j).1 (X.w j).2) ∧ 1 ≤ DiscOrderInverseParameter X j ∧
      (∀ n : ℕ, n < DiscOrderInverseParameter X j → ‖X.e M.t⁻¹ j n‖ < 1) ∧ ‖X.e M.t⁻¹ j (DiscOrderInverseParameter X j)‖ = 1 := fun j => by
    obtain ⟨-, -, hUj, -⟩ := hj j
    have hv := hDv (X.w j).1 (X.w j).2 _ hUj
    refine ReductionExpansionOrder.ord_eq hM1 X j _ ?_
    rw [ModelPlaceValues.red_inv_t, map_inv₀, hv, ← zpow_neg]
  refine ⟨fun j => (hloc j).2, ?_⟩
  set f : M.SpecialFibrePlace → ℤ := fun p => max (-(Dv p.1 p.2)) 0 with hf
  have hfj : ∀ j, f (X.w j) = DiscOrderInverseParameter X j := fun j => by
    rw [hf]; dsimp only; rw [← (hloc j).1]; have := (hloc j).2.1; omega
  have hnn : ∀ p : M.SpecialFibrePlace, (∀ j, X.w j ≠ p) → f p = 0 := fun p hp => by
    have hreg : M.red p.1 M.t ∈ p.2.1 := by
      by_contra h
      obtain ⟨j, hj'⟩ := (polarization_condition p).1 h
      exact hp j hj'
    obtain ⟨π, hπ⟩ := hU p.1 p.2
    have hv := hDv p.1 p.2 π hπ
    have hle : p.2.1.valuation (M.red p.1 M.t) ≤ 1 := (p.2.1.valuation_le_one_iff _).2 hreg
    rw [hv] at hle
    have h0 := ((LtL_D1_PtA.zpow_le_one_lt_one_eq_self_iff (Voc_unif_ne_zero _ hπ) hπ.1 (Dv p.1 p.2)).1).1 hle
    rw [hf]; dsimp only; omega
  have hS : Finset.univ.image X.w ⊆ Finset.univ.sigma (fun i => (Dv i).support) := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 ?_⟩
    have h1 := (hloc j).1
    have h2 := (hloc j).2.1
    omega
  have hsum : (∑ j, (DiscOrderInverseParameter X j : ℤ)) = ∑ i, (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) : ℤ) := by
    calc (∑ j, (DiscOrderInverseParameter X j : ℤ)) = ∑ j, f (X.w j) := Finset.sum_congr rfl (fun j _ => (hfj j).symm)
      _ = ∑ p ∈ Finset.univ.image X.w, f p := (Finset.sum_image (fun x _ y _ h => hinj h)).symm
      _ = ∑ p ∈ Finset.univ.sigma (fun i => (Dv i).support), f p := Finset.sum_subset hS (fun p _ hp =>
            hnn p (fun j hj' => hp (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj'⟩)))
      _ = ∑ i, ∑ V ∈ (Dv i).support, max (-(Dv i V)) 0 := Finset.sum_sigma _ _ _
      _ = ∑ i, (Module.finrank κ⟮M.red i M.t⟯ (M.Fb i) : ℤ) := Finset.sum_congr rfl (fun i _ =>
            (PadicSections.G.degreeEqPoleDivisorDegree_holds κ (M.Fb i) (M.rd i).1 _ (Dv i) (transcendental_reduction_coordinate₂ M i) (hDv i)).symm)
  have hN := hND l Ω κ F b M
  have : ((∑ j, DiscOrderInverseParameter X j : ℕ) : ℤ) = ((Module.finrank Ω⟮M.t⟯ F : ℕ) : ℤ) := by
    push_cast; rw [hsum, ← hN]; push_cast; rfl
  exact_mod_cast this
end PadicSections.G.LocalCurveModels
