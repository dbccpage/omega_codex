import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.BaseChangeStatement

namespace AbsoluteGrothendieck.CurveSpreadingOut
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def MattuckTheoremPadic : Prop := ∀ (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [Algebra ℚ_[q] K] [IsAlgClosure ℚ_[q] K] (l : ℕ),
    l.Prime → l ≠ q → ∀ (Γ : Subgroup (K ≃ₐ[ℚ_[q]] K)) (X : Cv K) (ρ : Γ →* RingAut X.F), Model ℚ_[q] Γ X ρ →
  ∃ U : AddSubgroup (J X), (∀ x ∈ U, ∀ γ : Γ, aJ (ρ γ) x = x) ∧ (∀ x ∈ U, ∃ y ∈ U, l • y = x) ∧
    ∃ S : Finset (J X), ∀ x : J X, (∀ γ : Γ, aJ (ρ γ) x = x) → ∃ s ∈ S, x - s ∈ U
def DeuringCasselsSpreadingOutSteinitz : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K], Cardinal.mk K = Cardinal.continuum →
  ∀ (n : ℕ) (X : Fin n → Cv K), ∃ S : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
    ∃ j : K →+* Qb p, Function.Bijective j ∧ ∀ i : Fin n, GoodAt j (X i)

class IsAlgClosedCharZero (k : Type) [Field k] : Prop extends IsAlgClosed k, CharZero k

def CountableModelCurveTheorem : Prop := ∀ (k : Type) [Field k] [IsAlgClosedCharZero k] (l q p : ℕ) [Fact l.Prime] [Fact q.Prime]
    [Fact p.Prime] [Algebra k ℂ_[q]] (j : k →+* Qb q) (jp : k →+* Qb p) (G : Type) [Group G] [Fintype G]
    (S S' : CurveWithActionReduction k q G) (g N : ℕ) (u : G → ℤ)
    (θ : AddCommGroup.torsion (J S.X) ≃+ AddCommGroup.torsion (J S'.X)),
  Function.Bijective j → Function.Bijective jp →
  (∀ c : k, algebraMap k ℂ_[q] c = algebraMap (Qb q) ℂ_[q] (j c)) →
  5 < q → q % 4 = 3 → q ≠ l → p ≠ q → p ≠ l → 0 < N → ¬ q ∣ N → orderOf (p : ZMod (q ^ 2)) = q * (q - 1) → 2 ≤ g →
  Idem u N → S.Ok j g u N → S'.Ok j g u N → GoodAt jp S.X → IsIsogenyMatchingTorsionIso l S.a S'.a θ →
  ∃ A : S.XC.F →ₗ[ℂ_[q]] S'.XC.F, Scn (NewRegularForms S.aC u N) (NewRegularForms S'.aC u N) A ∧
    ∀ (s : G), ∀ f ∈ NewRegularForms S.aC u N, A (formPullbackCoefficient (S.aC s) f) = formPullbackCoefficient (S'.aC s) (A f)

end
end AbsoluteGrothendieck.CurveSpreadingOut
