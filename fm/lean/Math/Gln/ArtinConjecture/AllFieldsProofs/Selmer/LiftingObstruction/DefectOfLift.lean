import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Pushout
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.DeterminantLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.DefectObstruction
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.CorrectedLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.ScalarParts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem exists_obstruction_trace_zero {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f}
    (ht : Smo.Fn ((Ideal.Quotient.mk (RingHom.ker f)).comp π) (RingHom.ker π) t) :
    ∃ (f₂ : D.K.G → D.K.G → Mat n (U c S ⧸ RingHom.ker f)) (w : WildPrime D.K → D.K.G → Mat n (U c S ⧸ RingHom.ker f))
      (e : TamePrime D.K → Mat n (U c S ⧸ RingHom.ker f)), IsLiftObstruction S (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) f₂ w e ∧
      (∀ g h, (f₂ g h * ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).x (g * h)⁻¹).trace = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), (w v ↑g * (((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).x ↑g *
        ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f))).j v)⁻¹).trace = 0) ∧
      ∀ (u : U c S ⧸ RingHom.ker f) (B : Type) [CommRing B] [Algebra L B] [ArtinSoluble.CA.IsCNL B] [IsLocalHom (algebraMap L B)]
        (q : B →ₐ[L] U c S) (ψ : MvPowerSeries (Fin m) L →ₐ[L] B) (ι : (U c S ⧸ RingHom.ker f) →+ B),
        IsExt π (Ideal.Quotient.mk (RingHom.ker f)) t u q ψ ι → Killed S (Base.of ((uSol c S).map (Ideal.Quotient.mk (RingHom.ker f)))) u f₂ w e →
        ∃ P : Sol D.K n B, IsSol S P ∧ P.c = cmpMap (algebraMap L B) c ∧ P.map q = uSol c S := by
  classical
  obtain ⟨χ, hχm, hχc, hχπ, hχu, hχw⟩ := det_lift S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC
  obtain ⟨x, jj, η, hx, hdet, hxc, hcont, hcontW, hψ⟩ :=
    ArtinAllFieldsProofs.CorrectedLiftSolution.exists_lift L c hc S (RingHom.ker f) π hπ hπC ht hN χ hχm hχc hχπ hχu
  obtain ⟨htr₁, htr₂⟩ := ArtinAllFieldsProofs.CorrectedLiftSolution.traces L c hc S (RingHom.ker f) π hπ hπC ht hx χ hχm hχw hdet
  refine ⟨fun g h => (ArtinAllFieldsProofs.CorrectedLiftSolution.liftProductDefect x g h).map t,
    fun v g => (ArtinAllFieldsProofs.CorrectedLiftSolution.wildFrameDefect x jj (cmpMap (MvPowerSeries.C (σ := Fin m) (R := L)) c) v g).map t,
    fun v => (ArtinAllFieldsProofs.CorrectedLiftSolution.tameChartDefect x η v).map t,
    ArtinAllFieldsProofs.CorrectedLiftSolution.isObs S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC ht hx hxc hcont hcontW, htr₁, htr₂, ?_⟩
  intro u B _ _ _ _ q ψ ι hB hK
  exact ArtinAllFieldsProofs.CorrectedLiftSolution.exists_sol L c hc S (RingHom.ker f) π hπ hπC ht hx hψ u B q ψ ι hB hK

end ArtinAllFieldsProofs.SquareZeroLiftDefects
