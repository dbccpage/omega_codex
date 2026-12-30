import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SeparatingFunction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SimplePoleReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace ReductionSubtraction
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
theorem degree_on_residueDisc_eq_order_reduction (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (g : F) (E : HDiv Ω F) (hgE : IsPrincipalDivisorOf g E) (i0 : Fin M.n)
    (W : HPlace κ (M.Fb i0)) (hW : M.Gd ⟨i0, W⟩) (E0 : HDiv κ (M.Fb i0)) (hE0 : IsPrincipalDivisorOf (M.red i0 g) E0) :
    (E.sum fun Q n => if M.PlaceReducesTo₂ Q ⟨i0, W⟩ then n else 0) = E0 W := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have hc1 : ∀ i', ∃ c : Ω, (M.V i').valuation (algebraMap Ω F c * g) = 1 := fun i' =>
    (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i' g hgE.1
  choose c1 hc1 using hc1
  let cc : Fin M.n → Ω := fun i' => if i' = i0 then 1 else c1 i'
  have hne : ∀ i', M.red i' (algebraMap Ω F (cc i') * g) ≠ 0 := by
    intro i'
    by_cases h : i' = i0
    · subst h; simpa [cc] using hE0.1
    · simp only [cc, if_neg h]
      exact ConstantReductionOnComponent.reduction_ne_zero_of_valuation_eq_one i' _ (((M.V i').valuation_le_one_iff _).1 (hc1 i').le) (hc1 i')
  have hE : ∀ i', ∃ E' : HDiv κ (M.Fb i'), (i' = i0 → HEq E' E0) ∧ IsDivOf κ (M.Fb i') (M.red i' (algebraMap Ω F (cc i') * g)) E' := by
    intro i'
    by_cases h : i' = i0
    · subst h
      refine ⟨E0, fun _ => HEq.rfl, ?_⟩
      simpa [cc] using hE0.2
    · obtain ⟨E', hE'⟩ := (PadicSections.V.CBaseT_base κ (M.Fb i') (M.rd i').1).2.2.1 _ (hne i')
      exact ⟨E', fun h' => absurd h' h, hE'⟩
  choose E' hE'0 hE' using hE
  have hcn := hCn l Ω κ F b M g E cc E' ⟨i0, W⟩ hgE fun i' => ⟨hne i', hE' i'⟩
  rw [hcn]
  have hsm : ∀ w' : M.SpecialFibrePlace, M.SameChartValues ⟨i0, W⟩ w' ↔ w' = ⟨i0, W⟩ := fun w' =>
    ⟨hW.1 w', fun h => h ▸ ((hM2 l Ω κ F b M).1.refl _)⟩
  rw [Fintype.sum_eq_single i0]
  · simp only [hsm]
    have hiff : ∀ W' : HPlace κ (M.Fb i0), ((⟨i0, W'⟩ : M.SpecialFibrePlace) = ⟨i0, W⟩) ↔ W' = W := fun W' =>
      ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩
    simp only [hiff]
    have h0 : E' i0 = E0 := eq_of_heq (hE'0 i0 rfl)
    rw [h0, Finsupp.sum_ite_eq']
    split_ifs with hW'
    · rfl
    · exact (Finsupp.notMem_support_iff.1 hW').symm
  · intro i' hi'
    apply Finset.sum_eq_zero
    intro W' _
    dsimp only
    rw [if_neg]
    intro h
    exact hi' (congrArg Sigma.fst ((hsm _).1 h))
theorem reduction_sub (i : Fin M.n) (x y : F) (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x - y) = M.red i x - M.red i y := by
  have hs : x - y ∈ M.V i := (M.V i).sub_mem hx hy
  unfold GaussModel.red
  rw [dif_pos hs, dif_pos hx, dif_pos hy, ← map_sub]
  rfl
end ReductionSubtraction
end PadicSections.G.LocalCurveModels
