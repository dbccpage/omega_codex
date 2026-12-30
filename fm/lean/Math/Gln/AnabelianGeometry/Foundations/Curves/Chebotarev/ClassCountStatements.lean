import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Norm

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

def PowerClassCountsInvariantDegree (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → 1 ≤ h r ∧ ∀ n : ℕ, 2 * g ≤ n + 1 →
    (∃ D : X →₀ ℤ, AbsoluteGrothendieck.ClassGroupPTorsion.Inv (τ ^ r) D ∧ AbsoluteGrothendieck.ClassGroupPTorsion.dg D = n) →
    ((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard : ℤ) * ((Q : ℤ) ^ r - 1) = (h r : ℤ) * (((Q : ℤ) ^ r) ^ (n + 1 - g) - 1)

def TwistClassCountsInvariantDegree : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    ∀ T : ConstantExtensionTwist ka E E₁ σ, ∃ (g : ℕ) (h : ℕ → ℕ), PowerClassCountsInvariantDegree (B.HPlace T.k T.L) (K.PlacePermOfAut T.ps) (Nat.card ka ^ T.a) g h

def PeriodicPlaceExists : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    ∀ T : ConstantExtensionTwist ka E E₁ σ, ∃ x : B.HPlace T.k T.L, ∃ m : ℕ, 1 ≤ m ∧ (K.PlacePermOfAut T.ps ^ m) x = x

def DegreeOneDivisorOfCounts : Prop :=
  ∀ (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ), 2 ≤ Q → FinFix X τ →
    (∃ x : X, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) x = x) → PowerClassCountsInvariantDegree X τ Q g h →
    ∃ D : X →₀ ℤ, AbsoluteGrothendieck.ClassGroupPTorsion.Inv τ D ∧ AbsoluteGrothendieck.ClassGroupPTorsion.dg D = 1

def InvariantDegreeOneDivisor : Prop :=
  ∀ (ka E E₁ : Type) [Field ka] [Finite ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁],
    B.IsFunField ka E → FiniteDimensional E E₁ → IsGalois E E₁ → ∀ σ : E₁ ≃ₐ[E] E₁,
    ∀ T : ConstantExtensionTwist ka E E₁ σ, ∃ D : B.HPlace T.k T.L →₀ ℤ, AbsoluteGrothendieck.ClassGroupPTorsion.Inv (K.PlacePermOfAut T.ps) D ∧ AbsoluteGrothendieck.ClassGroupPTorsion.dg D = 1

theorem hCls_of_invariant_degree_one_divisor {X : Type} {τ : Equiv.Perm X} {Q g : ℕ} {h : ℕ → ℕ} (hw : PowerClassCountsInvariantDegree X τ Q g h)
    {D : X →₀ ℤ} (hD : AbsoluteGrothendieck.ClassGroupPTorsion.Inv τ D) (hd : AbsoluteGrothendieck.ClassGroupPTorsion.dg D = 1) : PowerClassCounts X τ Q g h := by
  intro r hr
  refine ⟨(hw r hr).1, fun n hn => (hw r hr).2 n hn ⟨n • D, ?_, ?_⟩⟩
  · exact AbsoluteGrothendieck.ClassGroupPTorsion.invariant_perm_pow (fun x => by simp [hD x]) r
  · rw [AbsoluteGrothendieck.ClassGroupPTorsion.zetaNorm_degree_nsmul, hd, mul_one]

theorem constantTwistClassCounts_of_periodicPlace (hw : TwistClassCountsInvariantDegree) (hs : DegreeOneDivisorOfCounts) (hp : PeriodicPlaceExists) (h4 : ConstantTwistFixedPlaces) : ConstantTwistClassCounts := by
  intro ka E E₁ _ _ _ _ _ _ hF hfd hG σ T
  obtain ⟨g, h, hc⟩ := hw ka E E₁ hF hfd hG σ T
  have hQ : 2 ≤ Nat.card ka ^ T.a :=
    le_trans (Finite.one_lt_card (α := ka)) (Nat.le_self_pow (by have := T.a_pos; omega) _)
  obtain ⟨D, hD, hd⟩ := hs _ _ _ g h hQ (h4 ka E E₁ hF hfd hG σ T).1 (hp ka E E₁ hF hfd hG σ T) hc
  exact ⟨g, h, hCls_of_invariant_degree_one_divisor hc hD hd⟩

theorem constantTwistClassCounts_of_degreeOne (hw : TwistClassCountsInvariantDegree) (hd1 : InvariantDegreeOneDivisor) : ConstantTwistClassCounts := by
  intro ka E E₁ _ _ _ _ _ _ hF hfd hG σ T
  obtain ⟨g, h, hc⟩ := hw ka E E₁ hF hfd hG σ T
  obtain ⟨D, hD, hd⟩ := hd1 ka E E₁ hF hfd hG σ T
  exact ⟨g, h, hCls_of_invariant_degree_one_divisor hc hD hd⟩

end FunctionFieldChebotarev
end G
end PadicSections
