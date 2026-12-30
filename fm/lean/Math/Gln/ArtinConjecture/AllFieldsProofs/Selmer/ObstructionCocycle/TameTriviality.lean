import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ObstructionCocycle.SetTheoreticLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.TameLift.Main
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.TameLift.DeepPrimeLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CorrectedLiftSolution
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem tame {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    {t : MvPowerSeries (Fin m) L → U c S ⧸ RingHom.ker f}
    (ht : Smo.Fn ((Ideal.Quotient.mk (RingHom.ker f)).comp π) (RingHom.ker π) t)
    {x : D.K.G → Mat n (MvPowerSeries (Fin m) L)} {jj : WildPrime D.K → Mat n (MvPowerSeries (Fin m) L)}
    {η : TamePrime D.K → Fin (n + 1) → MvPowerSeries (Fin m) L} (hx : LiftData L c S π x jj η) (hxc : IsCont (MvPowerSeries (Fin m) L) x) (v : TamePrime D.K) (hv : v.1 ∈ S.primes) :
    ∃ (k : D.K.G → Mat n (U c S ⧸ RingHom.ker f)) (δη : Fin (n + 1) → U c S ⧸ RingHom.ker f),
      IsCont (U c S ⧸ RingHom.ker f) (fun g : Dec v.1 => k ↑g) ∧
      (∀ g h : Dec v.1, (liftProductDefect x ↑g ↑h).map t = k (↑g * ↑h) -
        ((uSol c S).x ↑g).map (Ideal.Quotient.mk (RingHom.ker f)) * k ↑h -
        k ↑g * ((uSol c S).x ↑h).map (Ideal.Quotient.mk (RingHom.ker f))) ∧
      (tameChartDefect x η v).map t + k (tau v.1) - chartLin (((uSol c S).x (frob v.1)).map (Ideal.Quotient.mk (RingHom.ker f)))
        (fun i => Ideal.Quotient.mk (RingHom.ker f) ((uSol c S).η v i)) δη (k (frob v.1)) = 0 :=
  ArtinAllFieldsProofs.TameLiftDecompositionGroup.tame_of_hasLocalLift L c hc f π hπ ht hx hxc v
    (ArtinAllFieldsProofs.TameLiftDecompositionGroup.exists_localLift hSA L c hc π hπ hx hxc v hv)

end ArtinAllFieldsProofs.CorrectedLiftSolution
