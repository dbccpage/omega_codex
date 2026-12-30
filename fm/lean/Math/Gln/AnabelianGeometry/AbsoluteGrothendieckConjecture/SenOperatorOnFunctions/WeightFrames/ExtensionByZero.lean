import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.Basis
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

open Classical in
theorem extendByZero_one_apply {V : Subgroup F} (m : V → ℂ_[p]) (y : F) :
    xt p V 1 m y = if h : y ∈ V then m ⟨y, h⟩ else 0 := by
  simp only [xt, inv_one, mul_one]

theorem extendByZero_hom_mem_Pol_two {V : Subgroup F} (hV : IsOpen (V : Set F)) (ψ : V → ℂ_[p]) (hψ : isContinuousHomToCp p V ψ) :
    xt p V 1 ψ ∈ Pol p V 2 := by
  have hx := extendByZero_one_apply p ψ
  refine ⟨?_, ?_⟩
  · rw [continuous_iff_continuousAt]; intro y
    by_cases hy : y ∈ V
    · refine ContinuousOn.continuousAt ?_ (hV.mem_nhds hy)
      rw [continuousOn_iff_continuous_restrict]
      refine Continuous.congr (f := fun v : (V : Set F) => ψ ⟨v.1, v.2⟩) hψ.1 ?_
      intro v; simp only [Set.restrict_apply, hx]; rw [dif_pos (show (v : F) ∈ V from v.2)]
    · refine ContinuousOn.continuousAt (f := xt p V 1 ψ) (s := (V : Set F)ᶜ) ?_
        ((V.isClosed_of_isOpen hV).isOpen_compl.mem_nhds hy)
      exact (continuousOn_const (c := (0 : ℂ_[p]))).congr fun z hz => by
        rw [hx, dif_neg (show z ∉ V from hz)]
  · intro l hl hlen y
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    have ha : a ∈ V := hl a (by simp)
    have hb : b ∈ V := hl b (by simp)
    simp only [dif, hx, mul_one, one_mul]
    by_cases hy : y ∈ V
    · have h1 : a * b * y ∈ V := V.mul_mem (V.mul_mem ha hb) hy
      have h2 : b * y ∈ V := V.mul_mem hb hy
      have h3 : a * y ∈ V := V.mul_mem ha hy
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos hy]
      have e1 : ψ ⟨a * b * y, h1⟩ = ψ ⟨a, ha⟩ + ψ ⟨b, hb⟩ + ψ ⟨y, hy⟩ := by rw [← hψ.2, ← hψ.2]; rfl
      have e2 : ψ ⟨b * y, h2⟩ = ψ ⟨b, hb⟩ + ψ ⟨y, hy⟩ := by rw [← hψ.2]; rfl
      have e3 : ψ ⟨a * y, h3⟩ = ψ ⟨a, ha⟩ + ψ ⟨y, hy⟩ := by rw [← hψ.2]; rfl
      rw [e1, e2, e3]; ring
    · have h1 : a * b * y ∉ V := fun h => hy ((V.mul_mem_cancel_left (V.mul_mem ha hb)).mp h)
      have h2 : b * y ∉ V := fun h => hy ((V.mul_mem_cancel_left hb).mp h)
      have h3 : a * y ∉ V := fun h => hy ((V.mul_mem_cancel_left ha).mp h)
      simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg hy, sub_zero]

theorem extendByZero_weight {V : Subgroup F} {H H' : Subgroup (padicInertiaSubgroup p)} (hH0 : H ≤ H0)
    (hK : actionPreservesSubgroup p ρ H V) (k : ℤ) (ψ : V → ℂ_[p]) (hψ : isCyclotomicEigenHom p ρ V H' k ψ) :
    WtA p (ac p ρ) (H ⊓ H') k (xt p V 1 ψ) := by
  intro σ hσ y
  have hσ0 : σ ∈ H0 := hH0 hσ.1
  have hac : ac p ρ σ y = ρ ⟨σ, hσ0⟩ y := by simp [ac, hσ0]
  rw [hac, extendByZero_one_apply, extendByZero_one_apply]
  by_cases hy : y ∈ V
  · have hy' : ρ ⟨σ, hσ0⟩ y ∈ V := (hK ⟨σ, hσ0⟩ hσ.1 y).mpr hy
    rw [dif_pos hy', dif_pos hy]
    exact hψ.2 ⟨σ, hσ0⟩ hσ.2 ⟨y, hy⟩ hy'
  · have hy' : ρ ⟨σ, hσ0⟩ y ∉ V := fun h => hy ((hK ⟨σ, hσ0⟩ hσ.1 y).mp h)
    rw [dif_neg hy', dif_neg hy, show σ • (0 : ℂ_[p]) = 0 from smul_zero σ, mul_zero]
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.WeightFrameBasis
