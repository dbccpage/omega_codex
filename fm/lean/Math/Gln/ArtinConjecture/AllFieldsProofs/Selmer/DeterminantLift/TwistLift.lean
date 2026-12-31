import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.SolutionMaps
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantTwist.Teichmuller
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantTwist.UniversalDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantTwist.FreeComplementLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantLift.ProductContinuity
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantLift.ConstantSeriesContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantCharacterLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem twist_lift {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    (χ₀ : D.K.G → L) (h₀mul : ∀ g h, χ₀ (g * h) = χ₀ g * χ₀ h) (h₀cont : IsCont L χ₀)
    (h₀unr : ∀ g ∈ inertiaOff D.K.G S.set, χ₀ g = 1) (h₀wild : ∀ (v : WildPrime D.K) (g : Dec v.1), χ₀ ↑g = (c v g).det) :
    ∃ θ : D.K.G → MvPowerSeries (Fin m) L, (∀ g h, θ (g * h) = θ g * θ h) ∧ IsCont (MvPowerSeries (Fin m) L) θ ∧
      (∀ g, π (θ g) * algebraMap L (U c S) (χ₀ g) = ((uSol c S).x g).det) ∧ (∀ g ∈ inertiaOff D.K.G S.set, θ g = 1) ∧
      ∀ (v : WildPrime D.K) (g : Dec v.1), θ ↑g = 1 := by
  classical
  have : IsLocalHom (algebraMap L (U c S)) := isLocalHom_algebraMap L c S
  obtain ⟨dmul, dres, dcont, dunr, dwild⟩ := ArtinAllFieldsProofs.UniversalSolutionDeterminant.det_x L c hc S
  have h₀one : χ₀ 1 = 1 := ArtinAllFieldsProofs.UniversalSolutionDeterminant.chi_one L S χ₀ h₀mul h₀unr
  have h₀inv : ∀ g, χ₀ g * χ₀ g⁻¹ = 1 := fun g => by rw [← h₀mul, mul_inv_cancel, h₀one]
  obtain ⟨ω, ωmul, ωone, ωcont, ωres, ωtriv⟩ := ArtinAllFieldsProofs.UniversalSolutionDeterminant.teich_split L χ₀ h₀mul h₀one h₀cont
  have ωinv : ∀ g, ω g * ω g⁻¹ = 1 := fun g => by rw [← ωmul, mul_inv_cancel, ωone]
  have ωinv1 : ∀ g, ω g = 1 → ω g⁻¹ = 1 := fun g h => by simpa [h] using ωinv g
  have mapm : ∀ a : L, a - 1 ∈ maximalIdeal L → algebraMap L (U c S) a - 1 ∈ maximalIdeal (U c S) := fun a h => by
    have := map_nonunit (algebraMap L (U c S)) _ h
    simpa using this
  have mulm : ∀ a b : U c S, a - 1 ∈ maximalIdeal (U c S) → b - 1 ∈ maximalIdeal (U c S) → a * b - 1 ∈ maximalIdeal (U c S) :=
    fun a b ha hb => by
      have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
      rw [this]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) hb
  have wild1 : ∀ (v : WildPrime D.K) (g : Dec v.1), ω ↑g = 1 := fun v g =>
    ωtriv _ (by rw [h₀wild v g]; exact ArtinAllFieldsProofs.UniversalSolutionDeterminant.det_res1 ((hc v).res g))
  have unr1 : ∀ g ∈ inertiaOff D.K.G S.set, ω g = 1 := fun g hg => ωtriv _ (by rw [h₀unr g hg, sub_self]; exact Ideal.zero_mem _)
  let ψ : D.K.G → U c S := fun g => ((uSol c S).x g).det * algebraMap L (U c S) (χ₀ g⁻¹ * ω g)
  have hψmul : ∀ g h, ψ (g * h) = ψ g * ψ h := fun g h => by
    simp only [ψ, mul_inv_rev, h₀mul, ωmul, dmul, map_mul]; ring
  have hψres : ∀ g, ψ g - 1 ∈ maximalIdeal (U c S) := fun g =>
    mulm _ _ (dres g) (mapm _ (by simpa using ωres g⁻¹))
  have hψcont : IsCont (U c S) ψ :=
    dcont.mul ((((h₀cont.comp continuous_inv).mul ωcont)).localHom (algebraMap L (U c S)))
  have hψunr : ∀ g ∈ inertiaOff D.K.G S.set, ψ g = 1 := fun g hg => by
    have h1 : χ₀ g⁻¹ = 1 := by simpa [h₀unr g hg] using h₀inv g
    simp only [ψ, dunr g hg, h1, unr1 g hg, mul_one, map_one]
  have hψwild : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ ↑g = 1 := fun v g => by
    simp only [ψ, dwild v g, wild1 v g, mul_one, ← h₀wild v g, ← map_mul, h₀inv, map_one]
  obtain ⟨Λ, Λmul, Λcont, Λπ, Λunr, Λwild⟩ :=
    ArtinAllFieldsProofs.UniversalSolutionDeterminant.free_lift S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC ψ hψmul hψres hψcont hψunr hψwild
  refine ⟨fun g => Λ g * MvPowerSeries.C (ω g⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    simp only [Λmul, mul_inv_rev, ωmul, map_mul]; ring
  · exact Λcont.mul (ArtinAllFieldsProofs.DeterminantCharacterLift.cont_C _ (ωcont.comp continuous_inv))
  · intro g
    rw [map_mul, hπC, Λπ]
    simp only [ψ, mul_assoc, ← map_mul]
    have : χ₀ g⁻¹ * (ω g * (ω g⁻¹ * χ₀ g)) = 1 := by
      calc χ₀ g⁻¹ * (ω g * (ω g⁻¹ * χ₀ g)) = (χ₀ g * χ₀ g⁻¹) * (ω g * ω g⁻¹) := by ring
        _ = 1 := by rw [h₀inv, ωinv, mul_one]
    rw [this, map_one, mul_one]
  · intro g hg
    simp [Λunr g hg, ωinv1 g (unr1 g hg)]
  · intro v g
    simp [Λwild v g, ωinv1 _ (wild1 v g)]

end ArtinAllFieldsProofs.DeterminantCharacterLift
