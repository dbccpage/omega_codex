import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
def LastFibreCuspsPermuted : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (r : ℕ) (Y : HyperbolicMarkedExtension p g (n + r)) (t : MovingCuspTower X r Y) (σ : Equiv.Perm (Fin r)) (Θ : Y.E ≃ₜ* Y.E), X.HasInfiniteOrderExponent → Nonempty (Up Y) →
  (∀ i, X.ConjugateByFibre (t.pj (σ i).castSucc ∘ Θ) (t.pj i.castSucc)) → X.ConjugateByFibre (t.pj (Fin.last r) ∘ Θ) (t.pj (Fin.last r)) → (∃ b, IsMarkedExtensionIso₂ Y Y b Θ) ∧
    (∀ k, Y.ConjugateByFibre (fun s => Θ (Y.M.j (Y.M.S.c (Fin.castAdd r k) s))) fun s => Y.M.j (Y.M.S.c (Fin.castAdd r k) s)) ∧
    ∀ i, Y.ConjugateByFibre (fun s => Θ (Y.M.j (Y.M.S.c (Fin.natAdd n i) s))) fun s => Y.M.j (Y.M.S.c (Fin.natAdd n (σ i)) s)
def FlipPreservesDiagonalCuspGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (U : Up X) (s : U.E ≃ₜ* U.E), X.HasInfiniteOrderExponent → X.ConjugateByFibre (U.A.N.π ∘ s) U.A.f → X.ConjugateByFibre (U.A.f ∘ s) U.A.N.π →
  ∃ u : ℤˣ, U.fo.ConjugateByFibre (fun a => s (U.A.N.j (U.A.N.S.c (Fin.last n) a))) fun a => U.A.N.j (U.A.N.S.c (Fin.last n) (a ^ (u : ℤ)))
def CuspsDeterminedByPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (r : ℕ) (Y : HyperbolicMarkedExtension p g (n + r)) (t : MovingCuspTower X r Y),
  (∀ k, X.ConjugateByFibre (fun s => t.pj (Fin.last r) (Y.M.j (Y.M.S.c (Fin.castAdd r k) s))) fun s => X.M.j (X.M.S.c k s)) ∧
  (∀ i, (∀ s, t.pj (Fin.last r) (Y.M.j (Y.M.S.c (Fin.natAdd n i) s)) = 1) ∧ ∀ H : Subgroup Y.E,
    H = Subgroup.normalizer (Set.range fun s => Y.M.j (Y.M.S.c (Fin.natAdd n i) s)) → (∀ x, ∃ e ∈ H, Y.M.π e = x) ∧ X.ConjugateByFibre (fun e : H => t.pj (Fin.last r) e) fun e => t.pj i.castSucc e) ∧
  ∀ x : Fin (r + 1) → X.F, ∃ e, ∀ i, t.pj i e = X.M.j (x i)
def L3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (X' : HyperbolicMarkedExtension p g n) b e, IsMarkedExtensionIso₂ X X' b e → Nonempty (Up X) → Nonempty (Up X')
def NumberFieldTowersExtend : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (ρ : X.B →* Ω ≃ₐ[K] Ω),
  Continuous ρ → Function.Surjective ρ → X.χ = (cy p K Ω).comp ρ → CuspidalExtension.Lc X.M ρ → X.HasInfiniteOrderExponent ∧ X.EveryTowerExtends
def OfS : Prop := (SurfaceGroupCuspidalElements → MovingCuspBasicProperties → CuspsDeterminedByPoints) ∧ (SurfaceGroupCuspidalElements → CuspsDeterminedByPoints → SwapAdjacentPoints → MovingCuspTowerStatement → LastFibreCuspsPermuted) ∧ (SurfaceGroupCuspidalElements → MovingCuspBasicProperties → N2 → N3 → MapsOverIdentityAreInner → FlipPreservesDiagonalCuspGroup) ∧ (L2 → L3 → NumberFieldTowersExtend)
end ProPGrothendieck.MarkedExtensions₂
