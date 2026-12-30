import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.SolutionMaps
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Pushout
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.DefectOfLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.ScalarDefect
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.TraceZeroPart
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.AnnihilationLinearity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.JacobianObstructionVanishing
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem obstruction {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f}
    (ht : Smo.Fn ((Ideal.Quotient.mk (RingHom.ker f)).comp π) (RingHom.ker π) t) :
    ∃ u ≠ 0, ∃ d : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f,
      Smo.Der ((Ideal.Quotient.mk (RingHom.ker f)).comp π) d ∧ (∀ a, d (MvPowerSeries.C a) = 0) ∧
      ∀ x, π x = 0 → d x = u * t x := by
  classical
  have hPr : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : IsDomain (U c S ⧸ RingHom.ker f) := Ideal.Quotient.isDomain _
  have : IsLocalHom (algebraMap L (U c S)) := isLocalHom_algebraMap L c S
  obtain ⟨cD, hP, hN'⟩ := ArtinAllFieldsProofs.SquareZeroLiftDefects.base_facts S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm
  have : IsLocalRing (U c S ⧸ RingHom.ker f) := cD.isLocalRing
  obtain ⟨f₂, w, e, ho, hft, hwt, hlift⟩ := ArtinAllFieldsProofs.SquareZeroLiftDefects.exists_obstruction_trace_zero S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC ht
  obtain ⟨u₁, hu₁, f', w', e', ho', hs', hf0, hw0, hk₁⟩ :=
    ArtinAllFieldsProofs.SquareZeroLiftDefects.trace_killed S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm f₂ w e ho
  have hk₂ := ArtinAllFieldsProofs.SquareZeroLiftDefects.scalar_killed S _ hP hN' f' w' e' hs'
    (fun g h => by
      have h1 := hft g h; have h2 := hf0 g h
      rw [Pi.sub_apply, Pi.sub_apply, sub_mul, Matrix.trace_sub, h1, zero_sub, neg_eq_zero] at h2
      exact h2)
    (fun v g => by
      have h1 := hwt v g; have h2 := hw0 v g
      rw [Pi.sub_apply, Pi.sub_apply, sub_mul, Matrix.trace_sub, h1, zero_sub, neg_eq_zero] at h2
      exact h2)
  have h₂ := hk₂.smul u₁
  rw [mul_one] at h₂
  have hk := hk₁.add h₂
  simp only [sub_add_cancel] at hk
  set u₂ : U c S ⧸ RingHom.ker f := 1 with hu₂d
  have hu₂ : u₂ ≠ 0 := one_ne_zero
  rw [show u₁ = u₂ * u₁ by rw [hu₂d, one_mul]] at hk
  obtain ⟨B, _, _, _, _, q, ψ, ι, hB⟩ := ArtinAllFieldsProofs.SquareZeroLiftDefects.exists_ext (𝔓 := RingHom.ker f) L π hπ hπC ht (u₂ * u₁)
  obtain ⟨P, hP, hPc, hPq⟩ := hlift (u₂ * u₁) B q ψ ι hB hk
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := ArtinAllFieldsProofs.SquareZeroLiftDefects.der_of_lift L c hc S (RingHom.ker f) π hπC ht (u₂ * u₁) hB P hP hPc hPq
  exact ⟨u₂ * u₁, mul_ne_zero hu₂ hu₁, d, hd₁, hd₂, hd₃⟩

end ArtinAllFieldsProofs.JacobianObstructionVanishing
