import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.ResidueField
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteQuotients
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.SelfDualLattices
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.NormValuation
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}
def smL (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Submodule (oF F) (QuadraticBaseChange₂ a b A) :=
  L.map (LinearMap.mulLeft (oF F) (t : QuadraticBaseChange₂ a b A))
def SelfDualStableLattices (lam : A →ₗ[F] F) (X h : A) : Set (Submodule (oF F) (QuadraticBaseChange₂ a b A)) :=
  {L | Lat (F := F) L ∧ (∀ y ∈ L, (⟨X, 0⟩ : QuadraticBaseChange₂ a b A) * y ∈ L ∧ (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ L) ∧ perp (bU lam h) L = L}
def torusOrbitSetoid (a b : F) (A : Type) [CommRing A] [Algebra F A] : Setoid (Submodule (oF F) (QuadraticBaseChange₂ a b A)) where
  r L L' := ∃ t ∈ TT a b A, L' = smL t L
  iseqv := by
    refine ⟨fun L => ⟨1, Subgroup.one_mem _, ?_⟩, ?_, ?_⟩
    · ext y; simp [smL]
    · rintro L L' ⟨t, ht, rfl⟩
      refine ⟨t⁻¹, Subgroup.inv_mem _ ht, ?_⟩
      ext y; simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
      constructor
      · intro hy; exact ⟨(t : QuadraticBaseChange₂ a b A) * y, ⟨y, hy, rfl⟩, by simp [← mul_assoc]⟩
      · rintro ⟨z, ⟨y', hy', rfl⟩, rfl⟩; simpa [← mul_assoc] using hy'
    · rintro L L' L'' ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩
      refine ⟨s * t, Subgroup.mul_mem _ hs ht, ?_⟩
      ext y; simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
      constructor
      · rintro ⟨z, ⟨y', hy', rfl⟩, rfl⟩; exact ⟨y', hy', by simp [mul_assoc]⟩
      · rintro ⟨y', hy', rfl⟩; exact ⟨(t : QuadraticBaseChange₂ a b A) * y', ⟨y', hy', rfl⟩, by simp [mul_assoc]⟩
def latticeStabiliser₂ (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Subgroup (QuadraticBaseChange₂ a b A)ˣ := Subgroup.closure {t | smL t L = L}
def SelfDualOrbitCount (lam : A →ₗ[F] F) (X h : A) : ℕ :=
  ∑ᶠ o : Quotient (torusOrbitSetoid a b A), if (Quotient.out o) ∈ SelfDualStableLattices (a := a) (b := b) lam X h then
    (latticeStabiliser₂ (Quotient.out o)).relIndex (T0 a b A) else 0
def QuadraticNormSubgroup (a b : F) (A : Type) [CommRing A] [Algebra F A] : Subgroup Aˣ := (Units.map (QuadraticAlgebra.norm (R := A) (a := algebraMap F A a) (b := algebraMap F A b))).range
def StableLatticeCount (lam : A →ₗ[F] F) (X : A) : ℕ :=
  ∑ᶠ h : Aˣ ⧸ QuadraticNormSubgroup a b A, SelfDualOrbitCount (a := a) (b := b) lam X ((Quotient.out (s := QuotientGroup.leftRel _) h : Aˣ) : A)
def KappaLatticeIdentity₂ : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ((∑ᶠ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂),
      (eps (a := a) (b := b) q l₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂).1 : ℤ) *
      (SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) : ℤ) : ℤ) : ℚ) =
    (-(q : ℚ)) ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))) *
      StableLatticeCount (a := a) (b := b) l₁ X₁ * StableLatticeCount (a := a) (b := b) l₂ X₂
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
def unitNormParitySign {F : Type} [NormedField F] (ϖ : F) {A : Type} [CommRing A] [Algebra F A] (t : Aˣ) : ℤ := (-1) ^ (algebraNormValuation ϖ t).natAbs
def EpsilonEqOne : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ h : A₁ˣ, SelfDualOrbitCount (a := a) (b := b) l₁ X₁ (h : A₁) ≠ 0 → eps (a := a) (b := b) q l₁ (h : A₁) = 1
def EpsilonTwist : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ h : A₁ˣ, eps (a := a) (b := b) q l₁ (h : A₁) = eps (a := a) (b := b) q l₁ 1 * unitNormParitySign ϖ h
def KappaFundamentalLemma : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ((∑ᶠ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂),
      unitNormParitySign ϖ (Units.map (RingHom.fst A₁ A₂).toMonoidHom (Quotient.out (s := QuotientGroup.leftRel _) h)) *
      (SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) : ℤ) : ℤ) : ℚ) =
    (-(q : ℚ)) ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))) *
      ((∑ᶠ h : A₁ˣ ⧸ QuadraticNormSubgroup a b A₁, unitNormParitySign ϖ (Quotient.out (s := QuotientGroup.leftRel _) h) *
        (SelfDualOrbitCount (a := a) (b := b) l₁ X₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₁ˣ) : A₁) : ℤ) : ℤ) : ℚ) *
      StableLatticeCount (a := a) (b := b) l₂ X₂

section dec
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]
structure Dec (a b : F) {k : ℕ} (e π : Fin k → A) (s : Finset (Fin k)) : Prop where
  idem : ∀ i, e i * e i = e i
  orth : ∀ i j, i ≠ j → e i * e j = 0
  one : ∑ i, e i = 1
  ne : ∀ i, e i ≠ 0
  field : ∀ i x, x * e i ≠ 0 → ∃ y, x * y = e i
  spl : ∀ i, i ∈ s ↔ ∃ z : A, z * e i = z ∧ z * z - algebraMap F A b * z - algebraMap F A a * e i = 0
  pe : ∀ i ∈ s, π i * e i = π i
  isIntegralOfMem : ∀ i ∈ s, IsIntegral (oF F) (π i)
  pinv : ∀ i ∈ s, ∃ y, π i * y = e i
  unif : ∀ i ∈ s, ∀ x : A, x * e i = x → x ≠ 0 → ∃ n : ℕ, ∃ u v : A, IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧
    u * v = e i ∧ (x = π i ^ n * u ∨ x * π i ^ n = u)
def sh {k : ℕ} (e π : Fin k → A) (S : Finset (Fin k)) (c : A) : A := c * ∏ i ∈ S, (π i + (1 - e i))
def dif {k : ℕ} (f : A → ℤ) (e π : Fin k → A) (s : Finset (Fin k)) (c : A) : ℤ :=
  ∑ S ∈ s.powerset, (-1) ^ (s.card - S.card) * f (sh e π S c)
end dec
def ReducedAlgebraDecomposition : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A],
  LF F q ϖ → IsUnramifiedQuadratic F a b → FiniteDimensional F A → IsReduced A →
  ∃ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s
def SelfDualNormalisation : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  (∃ u : A₁ˣ, Dat F q ϖ a b A₁ X₁ (l₁ ∘ₗ LinearMap.mulLeft F (u : A₁))) ∧
  ∃ u : A₂ˣ, Dat F q ϖ a b A₂ X₂ (l₂ ∘ₗ LinearMap.mulLeft F (u : A₂))
def UnitaryGermIdentity : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (X : A)
  (lam : A →ₗ[F] F), Dat F q ϖ a b A X lam → IsReduced A →
  ∀ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s → ∀ h : Aˣ, ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    dif (fun c => (UnitaryLatticeCount (a := a) (b := b) lam X c : ℤ)) e π s ((h : A) * algebraMap F A (ϖ ^ (2 * M))) =
      SelfDualOrbitCount (a := a) (b := b) lam X (h : A)
def decP {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] {k₁ k₂ : ℕ} (e₁ : Fin k₁ → A₁) (e₂ : Fin k₂ → A₂) :
    Fin (k₁ + k₂) → A₁ × A₂ := Fin.append (fun i => (e₁ i, 0)) (fun j => (0, e₂ j))
def finsetAppend {k₁ k₂ : ℕ} (s₁ : Finset (Fin k₁)) (s₂ : Finset (Fin k₂)) : Finset (Fin (k₁ + k₂)) :=
  s₁.map (Fin.castAddEmb k₂) ∪ s₂.map (Fin.natAddEmb k₁)
def GG : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ (k₁ : ℕ) (e₁ π₁ : Fin k₁ → A₁) (s₁ : Finset (Fin k₁)) (k₂ : ℕ) (e₂ π₂ : Fin k₂ → A₂) (s₂ : Finset (Fin k₂)),
  Dec (F := F) a b e₁ π₁ s₁ → Dec (F := F) a b e₂ π₂ s₂ → ∃ N : ℕ,
  ∀ (w : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂) → ℕ) (w₁ : A₁ˣ ⧸ QuadraticNormSubgroup a b A₁ → ℕ) (w₂ : A₂ˣ ⧸ QuadraticNormSubgroup a b A₂ → ℕ),
    (∀ h, N ≤ w h) → (∀ h, N ≤ w₁ h) → (∀ h, N ≤ w₂ h) →
  ((∑ᶠ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂),
      unitNormParitySign ϖ (Units.map (RingHom.fst A₁ A₂).toMonoidHom (Quotient.out (s := QuotientGroup.leftRel _) h)) *
      dif (LinearLatticeCount q (l₁.coprod l₂) (X₁, X₂)) (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂)
        (((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) * algebraMap F (A₁ × A₂) (ϖ ^ (2 * w h))) : ℤ) : ℚ) =
    (-(q : ℚ)) ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))) *
      ((∑ᶠ h : A₁ˣ ⧸ QuadraticNormSubgroup a b A₁, unitNormParitySign ϖ (Quotient.out (s := QuotientGroup.leftRel _) h) *
        dif (LinearLatticeCount q l₁ X₁) e₁ π₁ s₁ (((Quotient.out (s := QuotientGroup.leftRel _) h : A₁ˣ) : A₁) * algebraMap F A₁ (ϖ ^ (2 * w₁ h))) : ℤ) : ℚ) *
      ((∑ᶠ h : A₂ˣ ⧸ QuadraticNormSubgroup a b A₂,
        dif (LinearLatticeCount q l₂ X₂) e₂ π₂ s₂ (((Quotient.out (s := QuotientGroup.leftRel _) h : A₂ˣ) : A₂) * algebraMap F A₂ (ϖ ^ (2 * w₂ h))) : ℤ) : ℚ)
def ProductDecomposition : Prop := ∀ (F : Type) [NormedField F] (a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (k₁ : ℕ) (e₁ π₁ : Fin k₁ → A₁) (s₁ : Finset (Fin k₁)) (k₂ : ℕ) (e₂ π₂ : Fin k₂ → A₂) (s₂ : Finset (Fin k₂)),
  Dec (F := F) a b e₁ π₁ s₁ → Dec (F := F) a b e₂ π₂ s₂ → Dec (F := F) a b (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂)
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
theorem cast_fs {ι : Type} (f : ι → ℕ) : ((∑ᶠ x, f x : ℕ) : ℤ) = ∑ᶠ x, (f x : ℤ) := by
  by_cases hf : f.HasFiniteSupport
  · exact (Nat.castAddMonoidHom ℤ).map_finsum hf
  · have H : ¬ (fun i => (f i : ℤ)).HasFiniteSupport := fun h => hf (h.of_comp Nat.cast_zero Nat.cast_injective)
    rw [finsum_of_not_hasFiniteSupport hf, finsum_of_not_hasFiniteSupport H, Nat.cast_zero]
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
namespace UnitaryTraceFormula.Fl
open KappaLatticeIdentity in
theorem kappaLatticeIdentity_of_epsilon (k : KappaFundamentalLemma) (e1 : EpsilonEqOne) (e2 : EpsilonTwist) : KappaLatticeIdentity₂ := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD hr1 hr2
  have k' := k F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  have E1 := e1 F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  have E2 := e2 F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  set κ := eps (a := a) (b := b) q l₁ 1 with hκ
  have hL : (∑ᶠ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂),
      (eps (a := a) (b := b) q l₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂).1 : ℤ) *
      (SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) : ℤ)) =
      κ * ∑ᶠ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂),
      unitNormParitySign ϖ (Units.map (RingHom.fst A₁ A₂).toMonoidHom (Quotient.out (s := QuotientGroup.leftRel _) h)) *
      (SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) : ℤ) := by
    rw [mul_finsum]; refine finsum_congr fun h => ?_
    have := E2 (Units.map (RingHom.fst A₁ A₂).toMonoidHom (Quotient.out (s := QuotientGroup.leftRel _) h))
    have hc : ((Units.map (RingHom.fst A₁ A₂).toMonoidHom (Quotient.out (s := QuotientGroup.leftRel _) h) : A₁ˣ) : A₁) =
      ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂).1 := rfl
    rw [hc] at this; rw [this]; ring
  have hS : ((StableLatticeCount (a := a) (b := b) l₁ X₁ : ℕ) : ℤ) = κ * ∑ᶠ h : A₁ˣ ⧸ QuadraticNormSubgroup a b A₁, unitNormParitySign ϖ (Quotient.out (s := QuotientGroup.leftRel _) h) *
        (SelfDualOrbitCount (a := a) (b := b) l₁ X₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₁ˣ) : A₁) : ℤ) := by
    unfold StableLatticeCount; rw [cast_fs, mul_finsum]; refine finsum_congr fun h => ?_
    by_cases h0 : SelfDualOrbitCount (a := a) (b := b) l₁ X₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₁ˣ) : A₁) = 0
    · rw [h0]; simp
    · have h1 := E1 _ h0
      have h2 := E2 (Quotient.out (s := QuotientGroup.leftRel _) h)
      rw [h1] at h2; rw [← mul_assoc, ← h2, one_mul]
  have hq : ((StableLatticeCount (a := a) (b := b) l₁ X₁ : ℕ) : ℚ) = (((StableLatticeCount (a := a) (b := b) l₁ X₁ : ℕ) : ℤ) : ℚ) := by norm_cast
  rw [hL, hq, hS]; push_cast; rw [k']; ring
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}
theorem quadraticTrace_base_mul (c : A) (z : QuadraticBaseChange₂ a b A) : trB ((⟨c, 0⟩ : QuadraticBaseChange₂ a b A) * z) = c * trB z := by
  simp only [trB, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
theorem bU_unit_shift (l : A →ₗ[F] F) (u : Aˣ) (h : A) :
    bU (a := a) (b := b) (l ∘ₗ LinearMap.mulLeft F (u : A)) ((u⁻¹ : Aˣ) * h) = bU (a := a) (b := b) l h := by
  funext x y
  have e : (⟨((u⁻¹ : Aˣ) : A) * h, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y = ⟨((u⁻¹ : Aˣ) : A), 0⟩ * ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * star x * y) := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
  simp only [bU, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [e, quadraticTrace_base_mul, ← mul_assoc, Units.mul_inv, one_mul]
theorem selfDualOrbitCount_congr (l l' : A →ₗ[F] F) (X h h' : A) (hb : bU (a := a) (b := b) l h = bU (a := a) (b := b) l' h') :
    SelfDualOrbitCount (a := a) (b := b) l X h = SelfDualOrbitCount (a := a) (b := b) l' X h' := by
  unfold SelfDualOrbitCount SelfDualStableLattices; rw [hb]
theorem linearLatticeCount_comp_mulLeft (q : ℕ) (l : A →ₗ[F] F) (u : Aˣ) (X c : A) :
    LinearLatticeCount q (l ∘ₗ LinearMap.mulLeft F (u : A)) X ((u⁻¹ : Aˣ) * c) = LinearLatticeCount q l X c := by
  unfold LinearLatticeCount; congr 1; ext Λ
  simp only [Set.mem_ofPred_eq, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, Units.mul_inv, one_mul]
theorem sh_mul {k : ℕ} (e π : Fin k → A) (S : Finset (Fin k)) (u c : A) : sh e π S (u * c) = u * sh e π S c := by
  simp only [sh, mul_assoc]
theorem dif_mul {k : ℕ} (f : A → ℤ) (e π : Fin k → A) (s : Finset (Fin k)) (u c : A) :
    dif f e π s (u * c) = dif (fun x => f (u * x)) e π s c := by
  simp only [dif, sh_mul]
theorem unit_sh {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)} (hd : Dec (F := F) a b e π s) (S : Finset (Fin k)) (hS : S ⊆ s)
    (c : A) (hc : IsUnit c) : IsUnit (sh e π S c) := by
  unfold sh
  refine hc.mul ?_
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
  intro i hi
  obtain ⟨y, hy⟩ := hd.pinv i (hS hi)
  refine IsUnit.of_mul_eq_one (y * e i + (1 - e i)) ?_
  have h1 := hd.pe i (hS hi); have h2 := hd.idem i
  linear_combination e i * hy - h1 + (2 - y) * h2

theorem linearLatticeCount_eq_CU_of_jacquetRallis (jr : JacquetRallisIdentity) {q : ℕ} {ϖ : F} {X : A} {lam : A →ₗ[F] F} (hD : Dat F q ϖ a b A X lam) (c : A) (hc : IsUnit c) :
    LinearLatticeCount q lam X c = (UnitaryLatticeCount (a := a) (b := b) lam X c : ℤ) := by
  have := jr (Module.finrank F A) F q ϖ a b A X lam hD rfl hc.unit (Set.mem_univ _)
  rwa [hc.unit_spec] at this
theorem difference_of_jacquetRallisIdentity (jr : JacquetRallisIdentity) {q : ℕ} {ϖ : F} {X : A} {lam : A →ₗ[F] F} (hD : Dat F q ϖ a b A X lam) {k : ℕ} {e π : Fin k → A}
    {s : Finset (Fin k)} (hd : Dec (F := F) a b e π s) (c : A) (hc : IsUnit c) :
    dif (LinearLatticeCount q lam X) e π s c = dif (fun x => (UnitaryLatticeCount (a := a) (b := b) lam X x : ℤ)) e π s c := by
  unfold dif; refine Finset.sum_congr rfl fun S hS => ?_
  rw [linearLatticeCount_eq_CU_of_jacquetRallis jr hD _ (unit_sh hd S (Finset.mem_powerset.1 hS) c hc)]
theorem unit_c (ϖ : F) (hϖ : ϖ ≠ 0) (h : Aˣ) (M : ℕ) : IsUnit ((h : A) * algebraMap F A (ϖ ^ M)) :=
  h.isUnit.mul ((isUnit_iff_ne_zero.2 (pow_ne_zero _ hϖ)).map (algebraMap F A))
theorem part (jr : JacquetRallisIdentity) {q : ℕ} {ϖ : F} {X : A} (l : A →ₗ[F] F) (u : Aˣ)
    (hD : Dat F q ϖ a b A X (l ∘ₗ LinearMap.mulLeft F (u : A))) {k : ℕ} {e π : Fin k → A}
    {s : Finset (Fin k)} (hd : Dec (F := F) a b e π s) (h : Aˣ) (M : ℕ)
    (hM : dif (fun c => (UnitaryLatticeCount (a := a) (b := b) (l ∘ₗ LinearMap.mulLeft F (u : A)) X c : ℤ)) e π s
      (((u⁻¹ * h : Aˣ) : A) * algebraMap F A (ϖ ^ (2 * M))) =
      SelfDualOrbitCount (a := a) (b := b) (l ∘ₗ LinearMap.mulLeft F (u : A)) X ((u⁻¹ * h : Aˣ) : A)) :
    dif (LinearLatticeCount q l X) e π s ((h : A) * algebraMap F A (ϖ ^ (2 * M))) = SelfDualOrbitCount (a := a) (b := b) l X h := by
  have e1 : dif (LinearLatticeCount q l X) e π s ((h : A) * algebraMap F A (ϖ ^ (2 * M))) =
      dif (LinearLatticeCount q (l ∘ₗ LinearMap.mulLeft F (u : A)) X) e π s (((u⁻¹ : Aˣ) : A) * ((h : A) * algebraMap F A (ϖ ^ (2 * M)))) := by
    rw [dif_mul _ _ _ _ ((u⁻¹ : Aˣ) : A)]; simp only [linearLatticeCount_comp_mulLeft]
  have hu : ((u⁻¹ : Aˣ) : A) * ((h : A) * algebraMap F A (ϖ ^ (2 * M))) = ((u⁻¹ * h : Aˣ) : A) * algebraMap F A (ϖ ^ (2 * M)) := by
    rw [Units.val_mul, mul_assoc]
  rw [e1, hu, difference_of_jacquetRallisIdentity jr hD hd _ (unit_c ϖ hD.1.ne _ _), hM, Units.val_mul]
  exact congrArg _ (selfDualOrbitCount_congr _ _ _ _ _ (bU_unit_shift l u h))
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
namespace UnitaryTraceFormula.Fl
open KappaLatticeIdentity in
theorem kappaFundamentalLemma_of_jacquetRallis (jr : JacquetRallisIdentity) (nrm : SelfDualNormalisation) (dec : ReducedAlgebraDecomposition) (productDecomposition_holds : ProductDecomposition) (ug : UnitaryGermIdentity) (gg : GG) : KappaFundamentalLemma := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD hr1 hr2
  obtain ⟨⟨u₁, hD₁⟩, ⟨u₂, hD₂⟩⟩ := nrm F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  have hϖ : ϖ ≠ 0 := hD.1.ne
  obtain ⟨k₁, e₁, π₁, s₁, hd₁⟩ := dec F q ϖ a b A₁ hD.1 hD.2.1 hD₁.2.2.1 hr1
  obtain ⟨k₂, e₂, π₂, s₂, hd₂⟩ := dec F q ϖ a b A₂ hD.1 hD.2.1 hD₂.2.2.1 hr2
  have hdP := productDecomposition_holds F a b A₁ A₂ k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hd₂
  obtain ⟨N, hN⟩ := gg F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2 k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hd₂
  choose NP hNP using ug F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) hD inferInstance _ _ _ _ hdP
  choose N1 hN1 using ug F q ϖ a b A₁ X₁ _ hD₁ hr1 _ _ _ _ hd₁
  choose N2 hN2 using ug F q ϖ a b A₂ X₂ _ hD₂ hr2 _ _ _ _ hd₂
  have H := hN (fun h => N + NP (Quotient.out (s := QuotientGroup.leftRel _) h))
    (fun h => N + N1 (u₁⁻¹ * Quotient.out (s := QuotientGroup.leftRel _) h))
    (fun h => N + N2 (u₂⁻¹ * Quotient.out (s := QuotientGroup.leftRel _) h))
    (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_right _ _) (fun _ => Nat.le_add_right _ _)
  have eP : ∀ h : (A₁ × A₂)ˣ ⧸ QuadraticNormSubgroup a b (A₁ × A₂), dif (LinearLatticeCount q (l₁.coprod l₂) (X₁, X₂)) (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂)
      (((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) *
        algebraMap F (A₁ × A₂) (ϖ ^ (2 * (N + NP (Quotient.out (s := QuotientGroup.leftRel _) h))))) =
      SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) ((Quotient.out (s := QuotientGroup.leftRel _) h : (A₁ × A₂)ˣ) : A₁ × A₂) :=
    fun h => by rw [difference_of_jacquetRallisIdentity jr hD hdP _ (unit_c ϖ hϖ _ _)]; exact hNP _ _ (Nat.le_add_left _ _)
  have e1 : ∀ h : A₁ˣ ⧸ QuadraticNormSubgroup a b A₁, dif (LinearLatticeCount q l₁ X₁) e₁ π₁ s₁ (((Quotient.out (s := QuotientGroup.leftRel _) h : A₁ˣ) : A₁) *
        algebraMap F A₁ (ϖ ^ (2 * (N + N1 (u₁⁻¹ * Quotient.out (s := QuotientGroup.leftRel _) h))))) =
      SelfDualOrbitCount (a := a) (b := b) l₁ X₁ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₁ˣ) : A₁) :=
    fun h => part jr l₁ u₁ hD₁ hd₁ _ _ (hN1 _ _ (Nat.le_add_left _ _))
  have e2 : ∀ h : A₂ˣ ⧸ QuadraticNormSubgroup a b A₂, dif (LinearLatticeCount q l₂ X₂) e₂ π₂ s₂ (((Quotient.out (s := QuotientGroup.leftRel _) h : A₂ˣ) : A₂) *
        algebraMap F A₂ (ϖ ^ (2 * (N + N2 (u₂⁻¹ * Quotient.out (s := QuotientGroup.leftRel _) h))))) =
      SelfDualOrbitCount (a := a) (b := b) l₂ X₂ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₂ˣ) : A₂) :=
    fun h => part jr l₂ u₂ hD₂ hd₂ _ _ (hN2 _ _ (Nat.le_add_left _ _))
  simp only [eP, e1, e2] at H
  have hS : ((StableLatticeCount (a := a) (b := b) l₂ X₂ : ℕ) : ℚ) = (((∑ᶠ h : A₂ˣ ⧸ QuadraticNormSubgroup a b A₂,
      (SelfDualOrbitCount (a := a) (b := b) l₂ X₂ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₂ˣ) : A₂) : ℤ)) : ℤ) : ℚ) := by
    unfold StableLatticeCount; rw [← cast_fs]; norm_cast
  rw [hS]; exact H
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
variable {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] {k₁ k₂ : ℕ}
@[simp] theorem decP_l (e₁ : Fin k₁ → A₁) (e₂ : Fin k₂ → A₂) (i : Fin k₁) : decP e₁ e₂ (Fin.castAdd k₂ i) = (e₁ i, 0) := by
  simp [decP]
@[simp] theorem decP_r (e₁ : Fin k₁ → A₁) (e₂ : Fin k₂ → A₂) (j : Fin k₂) : decP e₁ e₂ (Fin.natAdd k₁ j) = (0, e₂ j) := by
  simp [decP]
@[simp] theorem castAdd_mem_finsetAppend (s₁ : Finset (Fin k₁)) (s₂ : Finset (Fin k₂)) (i : Fin k₁) : Fin.castAdd k₂ i ∈ finsetAppend s₁ s₂ ↔ i ∈ s₁ := by
  simp only [finsetAppend, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
    · have : x = i := Fin.ext (by simpa using congrArg Fin.val he)
      exact this ▸ hx
    · have := congrArg Fin.val he; simp at this; omega
  · intro h; exact Or.inl ⟨i, h, rfl⟩
@[simp] theorem natAdd_mem_finsetAppend (s₁ : Finset (Fin k₁)) (s₂ : Finset (Fin k₂)) (j : Fin k₂) : Fin.natAdd k₁ j ∈ finsetAppend s₁ s₂ ↔ j ∈ s₂ := by
  simp only [finsetAppend, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩)
    · have := congrArg Fin.val he; simp at this; omega
    · have : x = j := Fin.ext (by simpa using congrArg Fin.val he)
      exact this ▸ hx
  · intro h; exact Or.inr ⟨j, h, rfl⟩
end UnitaryTraceFormula.Fl.KappaLatticeIdentity

namespace UnitaryTraceFormula.Fl
open KappaLatticeIdentity in
theorem productDecomposition_holds : ProductDecomposition := by
  intro F _ a b A₁ A₂ _ _ _ _ k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; induction i using Fin.addCases with
    | left i => simp [h1.idem i]
    | right j => simp [h2.idem j]
  · intro i j hij
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simp [h1.orth i j (fun h => hij (h ▸ rfl))]
      | right j => simp
    | right i => induction j using Fin.addCases with
      | left j => simp
      | right j => simp [h2.orth i j (fun h => hij (h ▸ rfl))]
  · rw [Fin.sum_univ_add]; simp only [decP_l, decP_r]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, h1.one, h2.one]
  · intro i; induction i using Fin.addCases with
    | left i => simp [h1.ne i]
    | right j => simp [h2.ne j]
  · intro i x hx; induction i using Fin.addCases with
    | left i =>
      simp only [decP_l] at hx ⊢
      have : x.1 * e₁ i ≠ 0 := fun h => hx (Prod.ext (by simpa using h) (by simp))
      obtain ⟨y, hy⟩ := h1.field i _ this
      exact ⟨(y, 0), Prod.ext (by simpa using hy) (by simp)⟩
    | right j =>
      simp only [decP_r] at hx ⊢
      have : x.2 * e₂ j ≠ 0 := fun h => hx (Prod.ext (by simp) (by simpa using h))
      obtain ⟨y, hy⟩ := h2.field j _ this
      exact ⟨(0, y), Prod.ext (by simp) (by simpa using hy)⟩
  · intro i; induction i using Fin.addCases with
    | left i =>
      rw [castAdd_mem_finsetAppend, h1.spl i]; simp only [decP_l]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        exact ⟨(z, 0), Prod.ext (by simpa using hz1) (by simp),
          Prod.ext (by simpa [Prod.algebraMap_apply] using hz2) (by simp)⟩
      · rintro ⟨z, hz1, hz2⟩
        exact ⟨z.1, by simpa using congrArg Prod.fst hz1, by simpa [Prod.algebraMap_apply] using congrArg Prod.fst hz2⟩
    | right j =>
      rw [natAdd_mem_finsetAppend, h2.spl j]; simp only [decP_r]
      constructor
      · rintro ⟨z, hz1, hz2⟩
        exact ⟨(0, z), Prod.ext (by simp) (by simpa using hz1),
          Prod.ext (by simp) (by simpa [Prod.algebraMap_apply] using hz2)⟩
      · rintro ⟨z, hz1, hz2⟩
        exact ⟨z.2, by simpa using congrArg Prod.snd hz1, by simpa [Prod.algebraMap_apply] using congrArg Prod.snd hz2⟩
  · intro i hi; induction i using Fin.addCases with
    | left i => simp only [castAdd_mem_finsetAppend] at hi; simp [h1.pe i hi]
    | right j => simp only [natAdd_mem_finsetAppend] at hi; simp [h2.pe j hi]
  · intro i hi; induction i using Fin.addCases with
    | left i => simp only [castAdd_mem_finsetAppend] at hi; simp only [decP_l]; exact IsIntegral.pair (h1.isIntegralOfMem i hi) isIntegral_zero
    | right j => simp only [natAdd_mem_finsetAppend] at hi; simp only [decP_r]; exact IsIntegral.pair isIntegral_zero (h2.isIntegralOfMem j hi)
  · intro i hi; induction i using Fin.addCases with
    | left i =>
      simp only [castAdd_mem_finsetAppend] at hi; obtain ⟨y, hy⟩ := h1.pinv i hi
      exact ⟨(y, 0), by simp [hy]⟩
    | right j =>
      simp only [natAdd_mem_finsetAppend] at hi; obtain ⟨y, hy⟩ := h2.pinv j hi
      exact ⟨(0, y), by simp [hy]⟩
  · intro i hi x hx hx0; induction i using Fin.addCases with
    | left i =>
      simp only [castAdd_mem_finsetAppend] at hi; simp only [decP_l] at hx ⊢
      have h2x : x.2 = 0 := by simpa using (congrArg Prod.snd hx).symm
      have h1x : x.1 * e₁ i = x.1 := by simpa using congrArg Prod.fst hx
      have h0 : x.1 ≠ 0 := fun h => hx0 (Prod.ext h h2x)
      obtain ⟨n, u, v, hu, hv, huv, hx'⟩ := h1.unif i hi x.1 h1x h0
      refine ⟨n, (u, 0), (v, 0), IsIntegral.pair hu isIntegral_zero, IsIntegral.pair hv isIntegral_zero,
        by simp [huv], ?_⟩
      rcases hx' with h | h
      · left; exact Prod.ext (by simpa using h) (by simp [h2x])
      · right; exact Prod.ext (by simpa using h) (by simp [h2x])
    | right j =>
      simp only [natAdd_mem_finsetAppend] at hi; simp only [decP_r] at hx ⊢
      have h1x : x.1 = 0 := by simpa using (congrArg Prod.fst hx).symm
      have h2x : x.2 * e₂ j = x.2 := by simpa using congrArg Prod.snd hx
      have h0 : x.2 ≠ 0 := fun h => hx0 (Prod.ext h1x h)
      obtain ⟨n, u, v, hu, hv, huv, hx'⟩ := h2.unif j hi x.2 h2x h0
      refine ⟨n, (0, u), (0, v), IsIntegral.pair isIntegral_zero hu, IsIntegral.pair isIntegral_zero hv,
        by simp [huv], ?_⟩
      rcases hx' with h | h
      · left; exact Prod.ext (by simp [h1x]) (by simpa using h)
      · right; exact Prod.ext (by simp [h1x]) (by simpa using h)
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
section uniformiserDecomposition_holds
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]
structure IsFactorUniformiserFamily {k : ℕ} (e π : Fin k → A) : Prop where
  pe : ∀ i, π i * e i = π i
  isIntegralUniformiser : ∀ i, IsIntegral (oF F) (π i)
  pinv : ∀ i, ∃ y, π i * y = e i
  unif : ∀ i, ∀ x : A, x * e i = x → x ≠ 0 → ∃ n : ℕ, ∃ u v : A, IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧
    u * v = e i ∧ (x = π i ^ n * u ∨ x * π i ^ n = u)
def elementNormParitySign (ϖ : F) (x : A) : ℤ := (-1) ^ (Classical.epsilon fun m : ℤ => ‖Algebra.norm F x‖ = ‖ϖ‖ ^ m).natAbs
end uniformiserDecomposition_holds
def UniformiserDecomposition : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A],
  LF F q ϖ → IsUnramifiedQuadratic F a b → FiniteDimensional F A → IsReduced A →
  ∃ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s ∧ IsFactorUniformiserFamily (F := F) e π
def NormClassRepresentatives : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A],
  LF F q ϖ → IsUnramifiedQuadratic F a b → FiniteDimensional F A → IsReduced A →
  ∀ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s → IsFactorUniformiserFamily (F := F) e π →
  ∀ h : Aˣ, ∃! p : Finset (Fin k), p ⊆ Finset.univ \ s ∧
    ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (h : A) = sh e π p 1 * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)
def EtaClassFunction : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A],
  LF F q ϖ → IsUnramifiedQuadratic F a b → FiniteDimensional F A → ∀ (x : A), IsUnit x → ∀ w : (QuadraticBaseChange₂ a b A)ˣ,
    elementNormParitySign ϖ (x * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = elementNormParitySign ϖ x
def EtaFstClassFunction : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂], LF F q ϖ → IsUnramifiedQuadratic F a b → FiniteDimensional F A₁ → FiniteDimensional F A₂ → ∀ (x : A₁ × A₂), IsUnit x →
  ∀ w : (QuadraticBaseChange₂ a b (A₁ × A₂))ˣ, elementNormParitySign ϖ (x * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b (A₁ × A₂))).1 = elementNormParitySign ϖ x.1
def OrbitalIsClassFunction : Prop := ∀ (F : Type) [NormedField F] (a b : F) (A : Type) [CommRing A] [Algebra F A] (lam : A →ₗ[F] F) (X : A)
  (h : A) (w : (QuadraticBaseChange₂ a b A)ˣ), SelfDualOrbitCount (a := a) (b := b) lam X (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = SelfDualOrbitCount (a := a) (b := b) lam X h
def GeneralLinearIdentityDeepPoints : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ (k₁ : ℕ) (e₁ π₁ : Fin k₁ → A₁) (s₁ : Finset (Fin k₁)) (k₂ : ℕ) (e₂ π₂ : Fin k₂ → A₂) (s₂ : Finset (Fin k₂)),
  Dec (F := F) a b e₁ π₁ s₁ → IsFactorUniformiserFamily (F := F) e₁ π₁ → Dec (F := F) a b e₂ π₂ s₂ → IsFactorUniformiserFamily (F := F) e₂ π₂ → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
  ((∑ p ∈ (Finset.univ \ finsetAppend s₁ s₂).powerset, elementNormParitySign ϖ (sh (decP e₁ e₂) (decP π₁ π₂) p 1).1 *
      dif (LinearLatticeCount q (l₁.coprod l₂) (X₁, X₂)) (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂)
        (sh (decP e₁ e₂) (decP π₁ π₂) p 1 * algebraMap F (A₁ × A₂) (ϖ ^ (2 * M))) : ℤ) : ℚ) =
    (-(q : ℚ)) ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))) *
      ((∑ p ∈ (Finset.univ \ s₁).powerset, elementNormParitySign ϖ (sh e₁ π₁ p 1) *
        dif (LinearLatticeCount q l₁ X₁) e₁ π₁ s₁ (sh e₁ π₁ p 1 * algebraMap F A₁ (ϖ ^ (2 * M))) : ℤ) : ℚ) *
      ((∑ p ∈ (Finset.univ \ s₂).powerset,
        dif (LinearLatticeCount q l₂ X₂) e₂ π₂ s₂ (sh e₂ π₂ p 1 * algebraMap F A₂ (ϖ ^ (2 * M))) : ℤ) : ℚ)
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}
theorem fs_reindex {Q ι : Type} (P : Finset ι) (φ : Q → ι) (hφ : ∀ q, φ q ∈ P) (hinj : Function.Injective φ)
    (hsurj : ∀ p ∈ P, ∃ q, φ q = p) (G : ι → ℤ) : ∑ᶠ q, G (φ q) = ∑ p ∈ P, G p := by
  let e : Q ≃ {p // p ∈ P} := Equiv.ofBijective (fun q => ⟨φ q, hφ q⟩)
    ⟨fun x y h => hinj (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
      obtain ⟨q, hq⟩ := hsurj p hp; exact ⟨q, Subtype.ext hq⟩⟩
  have : ∑ᶠ q, G (φ q) = ∑ᶠ q, (fun x : {p // p ∈ P} => G x.1) (e q) := rfl
  rw [this]; refine (finsum_comp_equiv e (f := fun x : {p // p ∈ P} => G x.1)).trans ?_
  rw [finsum_eq_sum_of_fintype, Finset.sum_coe_sort P (fun p => G p)]
theorem sum_classes {k : ℕ} (e π : Fin k → A) (s : Finset (Fin k))
    (hcls : ∀ h : Aˣ, ∃! p : Finset (Fin k), p ⊆ Finset.univ \ s ∧
      ∃ w : (QuadraticBaseChange₂ a b A)ˣ, (h : A) = sh e π p 1 * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A))
    (hunit : ∀ p ⊆ Finset.univ \ s, IsUnit (sh e π p 1)) (G : A → ℤ)
    (hG : ∀ x : A, IsUnit x → ∀ w : (QuadraticBaseChange₂ a b A)ˣ, G (x * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = G x) :
    ∑ᶠ h : Aˣ ⧸ QuadraticNormSubgroup a b A, G ((Quotient.out (s := QuotientGroup.leftRel _) h : Aˣ) : A) =
      ∑ p ∈ (Finset.univ \ s).powerset, G (sh e π p 1) := by
  let φ : Aˣ ⧸ QuadraticNormSubgroup a b A → Finset (Fin k) := fun h => Classical.choose (hcls (Quotient.out (s := QuotientGroup.leftRel _) h)).exists
  have hφ : ∀ h, φ h ⊆ Finset.univ \ s ∧ ∃ w : (QuadraticBaseChange₂ a b A)ˣ,
      ((Quotient.out (s := QuotientGroup.leftRel _) h : Aˣ) : A) = sh e π (φ h) 1 * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) :=
    fun h => Classical.choose_spec (hcls (Quotient.out (s := QuotientGroup.leftRel _) h)).exists
  have key : ∀ h, G ((Quotient.out (s := QuotientGroup.leftRel _) h : Aˣ) : A) = G (sh e π (φ h) 1) := fun h => by
    obtain ⟨w, hw⟩ := (hφ h).2; rw [hw, hG _ (hunit _ (hφ h).1) w]
  refine (finsum_congr key).trans ?_
  refine fs_reindex (Q := Aˣ ⧸ QuadraticNormSubgroup a b A) _ φ (fun h => Finset.mem_powerset.2 (hφ h).1) ?_ ?_ (fun p => G (sh e π p 1))
  · intro h h' hh
    obtain ⟨w, hw⟩ := (hφ h).2; obtain ⟨w', hw'⟩ := (hφ h').2
    rw [← hh] at hw'
    rw [← QuotientGroup.out_eq' h, ← QuotientGroup.out_eq' h']
    refine QuotientGroup.eq.2 ⟨w⁻¹ * w', ?_⟩
    rw [eq_inv_mul_iff_mul_eq]
    refine Units.ext ?_
    have hn : QuadraticAlgebra.norm ((w : QuadraticBaseChange₂ a b A)) * QuadraticAlgebra.norm (((w⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [Units.val_mul, Units.coe_map, map_mul]
    change ((Quotient.out (s := QuotientGroup.leftRel _) h : Aˣ) : A) * _ = ((Quotient.out (s := QuotientGroup.leftRel _) h' : Aˣ) : A)
    rw [hw, hw']; linear_combination (sh e π (φ h) 1 * QuadraticAlgebra.norm (w' : QuadraticBaseChange₂ a b A)) * hn
  · intro p hp
    have hp' := Finset.mem_powerset.1 hp
    refine ⟨QuotientGroup.mk (hunit p hp').unit, ?_⟩
    obtain ⟨n, hn⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := QuadraticNormSubgroup a b A) (hunit p hp').unit))
    refine ((hcls _).unique (hφ _) ⟨hp', n⁻¹, ?_⟩)
    have := congrArg Units.val hn
    simp only [Units.coe_map, Units.val_mul] at this
    set o := Quotient.out (s := QuotientGroup.leftRel _) (QuotientGroup.mk (s := QuadraticNormSubgroup a b A) (hunit p hp').unit)
    have h1 : (o : A) * QuadraticAlgebra.norm (n : QuadraticBaseChange₂ a b A) = sh e π p 1 := by
      rw [← (hunit p hp').unit_spec]; change (o : A) * QuadraticAlgebra.norm (n : QuadraticBaseChange₂ a b A) = _
      rw [show QuadraticAlgebra.norm (n : QuadraticBaseChange₂ a b A) = ((o⁻¹ : Aˣ) : A) * (hunit p hp').unit from this, Units.mul_inv_cancel_left]
    have hN : QuadraticAlgebra.norm (n : QuadraticBaseChange₂ a b A) * QuadraticAlgebra.norm (((n⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [← h1]; linear_combination (-(o : A)) * hN
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl.KappaLatticeIdentity
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}
theorem unit_shU {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)} (hd : Dec (F := F) a b e π s) (hu : IsFactorUniformiserFamily (F := F) e π)
    (p : Finset (Fin k)) : IsUnit (sh e π p 1) := by
  unfold sh
  refine isUnit_one.mul ?_
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
  intro i hi
  obtain ⟨y, hy⟩ := hu.pinv i
  refine IsUnit.of_mul_eq_one (y * e i + (1 - e i)) ?_
  have h1 := hu.pe i; have h2 := hd.idem i
  linear_combination e i * hy - h1 + (2 - y) * h2
theorem uniformiserDecomposition_prod {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] {k₁ k₂ : ℕ} {e₁ π₁ : Fin k₁ → A₁}
    {e₂ π₂ : Fin k₂ → A₂} (h1 : IsFactorUniformiserFamily (F := F) e₁ π₁) (h2 : IsFactorUniformiserFamily (F := F) e₂ π₂) :
    IsFactorUniformiserFamily (F := F) (decP e₁ e₂) (decP π₁ π₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; induction i using Fin.addCases with
    | left i => simp [h1.pe i]
    | right j => simp [h2.pe j]
  · intro i; induction i using Fin.addCases with
    | left i => simp only [decP_l]; exact IsIntegral.pair (h1.isIntegralUniformiser i) isIntegral_zero
    | right j => simp only [decP_r]; exact IsIntegral.pair isIntegral_zero (h2.isIntegralUniformiser j)
  · intro i; induction i using Fin.addCases with
    | left i => obtain ⟨y, hy⟩ := h1.pinv i; exact ⟨(y, 0), by simp [hy]⟩
    | right j => obtain ⟨y, hy⟩ := h2.pinv j; exact ⟨(0, y), by simp [hy]⟩
  · intro i x hx hx0; induction i using Fin.addCases with
    | left i =>
      simp only [decP_l] at hx ⊢
      have h2x : x.2 = 0 := by simpa using (congrArg Prod.snd hx).symm
      have h1x : x.1 * e₁ i = x.1 := by simpa using congrArg Prod.fst hx
      have h0 : x.1 ≠ 0 := fun h => hx0 (Prod.ext h h2x)
      obtain ⟨n, u, v, hu, hv, huv, hx'⟩ := h1.unif i x.1 h1x h0
      refine ⟨n, (u, 0), (v, 0), IsIntegral.pair hu isIntegral_zero, IsIntegral.pair hv isIntegral_zero, by simp [huv], ?_⟩
      rcases hx' with h | h
      · left; exact Prod.ext (by simpa using h) (by simp [h2x])
      · right; exact Prod.ext (by simpa using h) (by simp [h2x])
    | right j =>
      simp only [decP_r] at hx ⊢
      have h1x : x.1 = 0 := by simpa using (congrArg Prod.fst hx).symm
      have h2x : x.2 * e₂ j = x.2 := by simpa using congrArg Prod.snd hx
      have h0 : x.2 ≠ 0 := fun h => hx0 (Prod.ext h1x h)
      obtain ⟨n, u, v, hu, hv, huv, hx'⟩ := h2.unif j x.2 h2x h0
      refine ⟨n, (0, u), (0, v), IsIntegral.pair isIntegral_zero hu, IsIntegral.pair isIntegral_zero hv, by simp [huv], ?_⟩
      rcases hx' with h | h
      · left; exact Prod.ext (by simp [h1x]) (by simpa using h)
      · right; exact Prod.ext (by simp [h1x]) (by simpa using h)
end UnitaryTraceFormula.Fl.KappaLatticeIdentity
namespace UnitaryTraceFormula.Fl
open KappaLatticeIdentity in
theorem kappaFundamentalLemma_of_jacquetRallis_classFunctions (jr : JacquetRallisIdentity) (nrm : SelfDualNormalisation) (uniformiserDecomposition_holds : UniformiserDecomposition) (ug : UnitaryGermIdentity) (cls : NormClassRepresentatives) (etaClassFunction_holds : EtaClassFunction) (etaFstClassFunction_holds : EtaFstClassFunction) (orbitalIsClassFunction_holds : OrbitalIsClassFunction)
    (gg3 : GeneralLinearIdentityDeepPoints) : KappaFundamentalLemma := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD hr1 hr2
  obtain ⟨⟨u₁, hD₁⟩, ⟨u₂, hD₂⟩⟩ := nrm F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2
  have hϖ : ϖ ≠ 0 := hD.1.ne
  have f1 := hD₁.2.2.1
  have f2 := hD₂.2.2.1
  obtain ⟨k₁, e₁, π₁, s₁, hd₁, hu₁⟩ := uniformiserDecomposition_holds F q ϖ a b A₁ hD.1 hD.2.1 f1 hr1
  obtain ⟨k₂, e₂, π₂, s₂, hd₂, hu₂⟩ := uniformiserDecomposition_holds F q ϖ a b A₂ hD.1 hD.2.1 f2 hr2
  have hdP := productDecomposition_holds F a b A₁ A₂ k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hd₂
  have huP := uniformiserDecomposition_prod hu₁ hu₂
  obtain ⟨N, hN⟩ := gg3 F q ϖ a b A₁ A₂ X₁ X₂ l₁ l₂ hD hr1 hr2 k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ hd₁ hu₁ hd₂ hu₂
  choose NP hNP using ug F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) hD inferInstance _ _ _ _ hdP
  choose N1 hN1 using ug F q ϖ a b A₁ X₁ _ hD₁ hr1 _ _ _ _ hd₁
  choose N2 hN2 using ug F q ϖ a b A₂ X₂ _ hD₂ hr2 _ _ _ _ hd₂
  have uP : ∀ p, IsUnit (sh (decP e₁ e₂) (decP π₁ π₂) p 1) := unit_shU hdP huP
  have v1 : ∀ p, IsUnit (sh e₁ π₁ p 1) := unit_shU hd₁ hu₁
  have v2 : ∀ p, IsUnit (sh e₂ π₂ p 1) := unit_shU hd₂ hu₂
  let BP : ℕ := Finset.univ.sup fun p => NP (uP p).unit
  let B1 : ℕ := Finset.univ.sup fun p => N1 (u₁⁻¹ * (v1 p).unit)
  let B2 : ℕ := Finset.univ.sup fun p => N2 (u₂⁻¹ * (v2 p).unit)
  have lP : ∀ p, NP (uP p).unit ≤ N + BP + B1 + B2 := fun p => by
    have : NP (uP p).unit ≤ BP := Finset.le_sup (f := fun p => NP (uP p).unit) (Finset.mem_univ p)
    omega
  have l1 : ∀ p, N1 (u₁⁻¹ * (v1 p).unit) ≤ N + BP + B1 + B2 := fun p => by
    have : N1 (u₁⁻¹ * (v1 p).unit) ≤ B1 := Finset.le_sup (f := fun p => N1 (u₁⁻¹ * (v1 p).unit)) (Finset.mem_univ p)
    omega
  have l2 : ∀ p, N2 (u₂⁻¹ * (v2 p).unit) ≤ N + BP + B1 + B2 := fun p => by
    have : N2 (u₂⁻¹ * (v2 p).unit) ≤ B2 := Finset.le_sup (f := fun p => N2 (u₂⁻¹ * (v2 p).unit)) (Finset.mem_univ p)
    omega
  have H := hN (N + BP + B1 + B2) (by omega)
  generalize N + BP + B1 + B2 = M at H lP l1 l2
  have eP : ∀ p, dif (LinearLatticeCount q (l₁.coprod l₂) (X₁, X₂)) (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂)
      (sh (decP e₁ e₂) (decP π₁ π₂) p 1 * algebraMap F (A₁ × A₂) (ϖ ^ (2 * M))) =
      SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) (sh (decP e₁ e₂) (decP π₁ π₂) p 1) := fun p => by
    have := hNP (uP p).unit M (lP p)
    rw [(uP p).unit_spec] at this
    rw [difference_of_jacquetRallisIdentity jr hD hdP _ ((uP p).mul ((isUnit_iff_ne_zero.2 (pow_ne_zero _ hϖ)).map (algebraMap F (A₁ × A₂))))]
    exact this
  have e1 : ∀ p, dif (LinearLatticeCount q l₁ X₁) e₁ π₁ s₁ (sh e₁ π₁ p 1 * algebraMap F A₁ (ϖ ^ (2 * M))) =
      SelfDualOrbitCount (a := a) (b := b) l₁ X₁ (sh e₁ π₁ p 1) := fun p => by
    have := part jr l₁ u₁ hD₁ hd₁ (v1 p).unit M (hN1 _ _ (l1 p))
    rwa [(v1 p).unit_spec] at this
  have e2 : ∀ p, dif (LinearLatticeCount q l₂ X₂) e₂ π₂ s₂ (sh e₂ π₂ p 1 * algebraMap F A₂ (ϖ ^ (2 * M))) =
      SelfDualOrbitCount (a := a) (b := b) l₂ X₂ (sh e₂ π₂ p 1) := fun p => by
    have := part jr l₂ u₂ hD₂ hd₂ (v2 p).unit M (hN2 _ _ (l2 p))
    rwa [(v2 p).unit_spec] at this
  simp only [eP, e1, e2] at H
  have c0 := sum_classes (a := a) (b := b) (decP e₁ e₂) (decP π₁ π₂) (finsetAppend s₁ s₂)
    (cls F q ϖ a b (A₁ × A₂) hD.1 hD.2.1 hD.2.2.1 inferInstance _ _ _ _ hdP huP) (fun p _ => uP p)
    (fun x => elementNormParitySign ϖ x.1 * (SelfDualOrbitCount (a := a) (b := b) (l₁.coprod l₂) (X₁, X₂) x : ℤ))
    (fun x hx w => by
      rw [etaFstClassFunction_holds F q ϖ a b A₁ A₂ hD.1 hD.2.1 f1 f2 x hx w, orbitalIsClassFunction_holds F a b (A₁ × A₂) _ _ x w])
  have c1 := sum_classes (a := a) (b := b) e₁ π₁ s₁
    (cls F q ϖ a b A₁ hD.1 hD.2.1 f1 hr1 _ _ _ _ hd₁ hu₁) (fun p _ => v1 p)
    (fun x => elementNormParitySign ϖ x * (SelfDualOrbitCount (a := a) (b := b) l₁ X₁ x : ℤ))
    (fun x hx w => by
      rw [etaClassFunction_holds F q ϖ a b A₁ hD.1 hD.2.1 f1 x hx w, orbitalIsClassFunction_holds F a b A₁ _ _ x w])
  have c2 := sum_classes (a := a) (b := b) e₂ π₂ s₂
    (cls F q ϖ a b A₂ hD.1 hD.2.1 f2 hr2 _ _ _ _ hd₂ hu₂) (fun p _ => v2 p)
    (fun x => (SelfDualOrbitCount (a := a) (b := b) l₂ X₂ x : ℤ))
    (fun x hx w => by rw [orbitalIsClassFunction_holds F a b A₂ _ _ x w])
  have hS : ((StableLatticeCount (a := a) (b := b) l₂ X₂ : ℕ) : ℚ) = (((∑ᶠ h : A₂ˣ ⧸ QuadraticNormSubgroup a b A₂,
      (SelfDualOrbitCount (a := a) (b := b) l₂ X₂ ((Quotient.out (s := QuotientGroup.leftRel _) h : A₂ˣ) : A₂) : ℤ)) : ℤ) : ℚ) := by
    unfold StableLatticeCount; rw [← cast_fs]; norm_cast
  rw [hS]
  refine Eq.trans (congrArg (Int.cast (R := ℚ)) c0) (Eq.trans H ?_)
  rw [← c1, ← c2]
  rfl
end UnitaryTraceFormula.Fl
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.Fl
section defs
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A]
def NondegenerateFunctionalData (F : Type) [NormedField F] (q : ℕ) (ϖ : F) {A : Type} [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F) : Prop :=
  LF F q ϖ ∧ FiniteDimensional F A ∧ Algebra.adjoin F {X} = ⊤ ∧ IsIntegral (oF F) X ∧ ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0
def StableLatticesUnder (F : Type) [NormedField F] {A : Type} [CommRing A] [Algebra F A] (X : A) : Set (Submodule (oF F) A) :=
  {L | Lat (F := F) L ∧ ∀ y ∈ L, X * y ∈ L}
def dl (lam : A →ₗ[F] F) (L : Submodule (oF F) A) : Submodule (oF F) A := perp (fun x y => lam (x * y)) L
def sg (q : ℕ) (X : A) (L : Submodule (oF F) A) : ℤ := (-1) ^ (chi q L (MonogenicOrder (F := F) X)).natAbs
def SignedLatticeCount (q : ℕ) (lam : A →ₗ[F] F) (X x y : A) : ℤ :=
  ∑ᶠ L : StableLatticesUnder F X, sg q X L.1 * if x ∈ L.1 ∧ y ∈ dl lam L.1 then 1 else 0
def AlternatingMembershipSum {k : ℕ} (e π : Fin k → A) (Q : Submodule (oF F) A) : ℤ :=
  ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (-1) ^ U.card * if sh e π U 1 ∈ Q then 1 else 0
def AlternatingDualMembershipSum {k : ℕ} (lam : A →ₗ[F] F) (e π : Fin k → A) (c : A) (P : Submodule (oF F) A) : ℤ :=
  ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (-1) ^ U.card * if sh e π U c ∈ dl lam P then 1 else 0
end defs
def prL {F : Type} [NormedField F] {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]
    (L : Submodule (oF F) (A₁ × A₂)) : Submodule (oF F) A₁ := L.map (LinearMap.fst (oF F) A₁ A₂)
def scL {F : Type} [NormedField F] {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]
    (L : Submodule (oF F) (A₁ × A₂)) : Submodule (oF F) A₂ := L.comap (LinearMap.inr (oF F) A₁ A₂)
def GeneralLinearCountEqSigned : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F),
  NondegenerateFunctionalData F q ϖ X lam → ∀ c : Aˣ, LinearLatticeCount q lam X c = SignedLatticeCount q lam X 1 c
def SignedCountScaling : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F),
  NondegenerateFunctionalData F q ϖ X lam → ∀ (t : Aˣ) (x y : A), SignedLatticeCount q lam X x ((t : A) * y) = elementNormParitySign ϖ (t : A) * SignedLatticeCount q lam X ((t : A) * x) y
def EtaUniformiserProduct : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A],
  LF F q ϖ → IsUnramifiedQuadratic F a b → FiniteDimensional F A → IsReduced A →
  ∀ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s → IsFactorUniformiserFamily (F := F) e π →
  ∀ U : Finset (Fin k), elementNormParitySign ϖ (sh e π U 1) = (-1) ^ (U \ s).card
def StableLatticeFiniteness : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F),
  NondegenerateFunctionalData F q ϖ X lam → ∀ x y : Aˣ, {L : Submodule (oF F) A | L ∈ StableLatticesUnder F X ∧ (x : A) ∈ L ∧ (y : A) ∈ dl lam L}.Finite
def ProjectionStableLattices : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂), prL L ∈ StableLatticesUnder F X₁ ∧ scL L ∈ StableLatticesUnder F X₂
def GraphLatticeFibreCount : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ P ∈ StableLatticesUnder F X₁, ∀ Q ∈ StableLatticesUnder F X₂, Nat.card {L : Submodule (oF F) (A₁ × A₂) // L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂) ∧ prL L = P ∧ scL L = Q} =
    q ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))).toNat
def LatticeSignProduct : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  0 ≤ chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂)) ∧
  ∀ L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂), sg q ((X₁, X₂) : A₁ × A₂) L =
    (-1) ^ (chi q ((MonogenicOrder (F := F) X₁).prod (MonogenicOrder (F := F) X₂)) (MonogenicOrder (F := F) ((X₁, X₂) : A₁ × A₂))).natAbs * sg q X₁ (prL L) * sg q X₂ (scL L)
def AlternatingSumProductIdentity : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A₁ A₂ : Type) [CommRing A₁] [Algebra F A₁] [CommRing A₂]
  [Algebra F A₂] (X₁ : A₁) (X₂ : A₂) (l₁ : A₁ →ₗ[F] F) (l₂ : A₂ →ₗ[F] F),
  Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂) → IsReduced A₁ → IsReduced A₂ →
  ∀ (k₁ : ℕ) (e₁ π₁ : Fin k₁ → A₁) (s₁ : Finset (Fin k₁)) (k₂ : ℕ) (e₂ π₂ : Fin k₂ → A₂) (s₂ : Finset (Fin k₂)),
  Dec (F := F) a b e₁ π₁ s₁ → IsFactorUniformiserFamily (F := F) e₁ π₁ → Dec (F := F) a b e₂ π₂ s₂ → IsFactorUniformiserFamily (F := F) e₂ π₂ → ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
  ∀ L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂),
    (∑ U ∈ (Finset.univ : Finset (Fin k₂)).powerset, (-1 : ℤ) ^ U.card * if ((1 : A₁), sh e₂ π₂ U 1) ∈ L then 1 else 0) *
    (∑ U ∈ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ U.card *
      if (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M))) ∈ dl (l₁.coprod l₂) L then 1 else 0) =
    AlternatingMembershipSum e₂ π₂ (scL L) * AlternatingDualMembershipSum l₁ e₁ π₁ (algebraMap F A₁ (ϖ ^ (2 * M))) (prL L)
def AlternatingDualSumSupport : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F),
  NondegenerateFunctionalData F q ϖ X lam → IsReduced A → ∀ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s → IsFactorUniformiserFamily (F := F) e π →
  ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ P ∈ StableLatticesUnder F X, AlternatingDualMembershipSum lam e π (algebraMap F A (ϖ ^ (2 * M))) P ≠ 0 → (1 : A) ∈ P
def AlternatingSumSupport : Prop := ∀ (F : Type) [NormedField F] (q : ℕ) (ϖ a b : F) (A : Type) [CommRing A] [Algebra F A] (X : A) (lam : A →ₗ[F] F),
  NondegenerateFunctionalData F q ϖ X lam → IsReduced A → ∀ (k : ℕ) (e π : Fin k → A) (s : Finset (Fin k)), Dec (F := F) a b e π s → IsFactorUniformiserFamily (F := F) e π →
  ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ Q ∈ StableLatticesUnder F X, AlternatingMembershipSum e π Q ≠ 0 → algebraMap F A (ϖ ^ (2 * M)) ∈ dl lam Q
end UnitaryTraceFormula.Fl
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.OrbitalClassFunction
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {a b : F} {A : Type} [CommRing A] [Algebra F A]

theorem mem_smulLattice_iff {t : (QuadraticBaseChange₂ a b A)ˣ} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} {y : QuadraticBaseChange₂ a b A} :
    y ∈ smL t L ↔ ((t⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y ∈ L := by
  simp only [smL, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨_, h, by simp⟩

theorem mul_mem_smulLattice {t : (QuadraticBaseChange₂ a b A)ˣ} {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} {x : QuadraticBaseChange₂ a b A} (hx : x ∈ L) :
    (t : QuadraticBaseChange₂ a b A) * x ∈ smL t L := by
  rw [mem_smulLattice_iff]; simpa using hx

theorem smulLattice_one (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL 1 L = L := by
  ext y; simp [mem_smulLattice_iff]

theorem smulLattice_mul (s t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL (s * t) L = smL s (smL t L) := by
  ext y; simp only [mem_smulLattice_iff, mul_inv_rev, Units.val_mul, mul_assoc]

theorem smulLattice_comm (s t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL s (smL t L) = smL t (smL s L) := by
  rw [← smulLattice_mul, ← smulLattice_mul, mul_comm]

theorem smL_inv_smL (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL t⁻¹ (smL t L) = L := by
  rw [← smulLattice_mul, inv_mul_cancel, smulLattice_one]

theorem smL_smL_inv (t : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : smL t (smL t⁻¹ L) = L := by
  rw [← smulLattice_mul, mul_inv_cancel, smulLattice_one]

theorem smulLattice_injective (t : (QuadraticBaseChange₂ a b A)ˣ) {L L' : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (h : smL t L = smL t L') : L = L' := by
  rw [← smL_inv_smL t L, h, smL_inv_smL]

theorem latticeStabiliser_smulLattice (w : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : latticeStabiliser₂ (smL w L) = latticeStabiliser₂ L := by
  unfold latticeStabiliser₂
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  rw [smulLattice_comm]
  exact ⟨fun h => smulLattice_injective w h, fun h => by rw [h]⟩

theorem isLattice_smulLattice (w : (QuadraticBaseChange₂ a b A)ˣ) {L : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (h : Lat (F := F) L) : Lat (F := F) (smL w L) := by
  refine ⟨h.1.map _, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hy : ((w⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y ∈ Submodule.span F (L : Set (QuadraticBaseChange₂ a b A)) := by
    rw [h.2]; trivial
  have key : ∀ z ∈ Submodule.span F (L : Set (QuadraticBaseChange₂ a b A)), (w : QuadraticBaseChange₂ a b A) * z ∈ Submodule.span F ((smL w L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : Set (QuadraticBaseChange₂ a b A)) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (mul_mem_smulLattice hx)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  simpa using key _ hy

theorem bU_norm_eq (lam : A →ₗ[F] F) (h : A) (w : QuadraticBaseChange₂ a b A) (x y : QuadraticBaseChange₂ a b A) :
    bU (a := a) (b := b) lam (h * QuadraticAlgebra.norm w) x y = bU (a := a) (b := b) lam h (w * x) (w * y) := by
  unfold bU
  congr 2
  have e : (⟨h * QuadraticAlgebra.norm w, 0⟩ : QuadraticBaseChange₂ a b A) = ⟨h, 0⟩ * (w * star w) := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  rw [e, star_mul']
  ring

theorem perp_smulLattice (lam : A →ₗ[F] F) (h : A) (w : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    perp (bU (a := a) (b := b) lam h) (smL w L) =
      smL w (perp (bU (a := a) (b := b) lam (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A))) L) := by
  unfold perp
  conv_rhs => rw [smL, Submodule.map_span]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, LinearMap.mulLeft_apply, bU_norm_eq]
  constructor
  · intro hy
    refine ⟨((w⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y, fun x hx => ?_, by simp⟩
    simpa using hy _ (mul_mem_smulLattice hx)
  · rintro ⟨z, hz, rfl⟩ x hx
    have := hz _ (mem_smulLattice_iff.1 hx)
    simpa using this

theorem smulLattice_mem_selfDualStableLattices (lam : A →ₗ[F] F) (X h : A) (w : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A))
    (hL : L ∈ SelfDualStableLattices (a := a) (b := b) lam X (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A))) :
    smL w L ∈ SelfDualStableLattices (a := a) (b := b) lam X h := by
  obtain ⟨h1, h2, h3⟩ := hL
  refine ⟨isLattice_smulLattice w h1, fun y hy => ?_, ?_⟩
  · have := h2 _ (mem_smulLattice_iff.1 hy)
    constructor
    · rw [mem_smulLattice_iff, mul_left_comm]; exact this.1
    · rw [mem_smulLattice_iff, mul_left_comm]; exact this.2
  · rw [perp_smulLattice, h3]

theorem norm_inv_mul (h : A) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) * QuadraticAlgebra.norm ((w⁻¹ : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) = h := by
  rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

theorem smulLattice_mem_selfDualStableLattices_iff (lam : A →ₗ[F] F) (X h : A) (w : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    smL w L ∈ SelfDualStableLattices (a := a) (b := b) lam X h ↔ L ∈ SelfDualStableLattices (a := a) (b := b) lam X (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) := by
  refine ⟨fun H => ?_, smulLattice_mem_selfDualStableLattices lam X h w L⟩
  have := smulLattice_mem_selfDualStableLattices lam X (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) w⁻¹ (smL w L) (by rwa [norm_inv_mul])
  rwa [smL_inv_smL] at this

theorem norm_TT {t : (QuadraticBaseChange₂ a b A)ˣ} (ht : t ∈ TT a b A) : QuadraticAlgebra.norm (t : QuadraticBaseChange₂ a b A) = 1 := by
  have : TT a b A ≤ (Units.map (QuadraticAlgebra.norm (R := A) (a := algebraMap F A a) (b := algebraMap F A b))).ker := by
    refine (Subgroup.closure_le _).2 fun u hu => ?_
    have hu' : star (u : QuadraticBaseChange₂ a b A) * u = 1 := hu
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext
    show QuadraticAlgebra.norm (u : QuadraticBaseChange₂ a b A) = 1
    have e := QuadraticAlgebra.algebraMap_norm_eq_mul_star (u : QuadraticBaseChange₂ a b A)
    rw [mul_comm, hu'] at e
    have := congrArg QuadraticAlgebra.re e
    have r1 : (1 : QuadraticBaseChange₂ a b A).re = 1 := rfl
    simpa [r1] using this
  have h2 := this ht
  rw [MonoidHom.mem_ker] at h2
  simpa using congrArg Units.val h2

def gS (lam : A →ₗ[F] F) (X h : A) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) : ℕ :=
  if L ∈ SelfDualStableLattices (a := a) (b := b) lam X h then (latticeStabiliser₂ L).relIndex (T0 a b A) else 0

theorem gS_smL (lam : A →ₗ[F] F) (X h : A) (w : (QuadraticBaseChange₂ a b A)ˣ) (L : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    gS (a := a) (b := b) lam X h (smL w L) = gS (a := a) (b := b) lam X (h * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) L := by
  unfold gS
  simp only [smulLattice_mem_selfDualStableLattices_iff, latticeStabiliser_smulLattice]

theorem gS_of_orbS (lam : A →ₗ[F] F) (X h : A) {L L' : Submodule (oF F) (QuadraticBaseChange₂ a b A)} (hr : (torusOrbitSetoid a b A) L L') :
    gS (a := a) (b := b) lam X h L' = gS (a := a) (b := b) lam X h L := by
  obtain ⟨t, ht, rfl⟩ := hr
  rw [gS_smL, norm_TT ht, mul_one]

def torusOrbitSmulEquiv (w : (QuadraticBaseChange₂ a b A)ˣ) : Quotient (torusOrbitSetoid a b A) ≃ Quotient (torusOrbitSetoid a b A) where
  toFun := Quotient.map (smL w) (by
    rintro L L' ⟨t, ht, rfl⟩
    exact ⟨t, ht, smulLattice_comm _ _ _⟩)
  invFun := Quotient.map (smL w⁻¹) (by
    rintro L L' ⟨t, ht, rfl⟩
    exact ⟨t, ht, smulLattice_comm _ _ _⟩)
  left_inv := by
    intro o
    induction o using Quotient.inductionOn with
    | h L => simp [Quotient.map_mk, smL_inv_smL]
  right_inv := by
    intro o
    induction o using Quotient.inductionOn with
    | h L => simp [Quotient.map_mk, smL_smL_inv]

theorem selfDualOrbitCount_eq (lam : A →ₗ[F] F) (X h : A) :
    SelfDualOrbitCount (a := a) (b := b) lam X h = ∑ᶠ o : Quotient (torusOrbitSetoid a b A), gS (a := a) (b := b) lam X h (Quotient.out o) := rfl

end UnitaryTraceFormula.Fl.OrbitalClassFunction
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.ProductLatticeIndex
open UnitaryTraceFormula.SchwartzProductAlgebras UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [Gd F] {q : ℕ} {ϖ : F}

theorem card_of_surj {O G S : Type} [Ring O] [AddCommGroup G] [Module O G] (N : Submodule O G) (g : G → S)
    (hs : Function.Surjective g) (he : ∀ x y, g x = g y ↔ x - y ∈ N) : Nat.card (G ⧸ N) = Nat.card S := by
  have hm : ∀ t : G ⧸ N, Submodule.Quotient.mk (Quotient.out t) = t := fun t => Quotient.out_eq t
  refine Nat.card_congr (Equiv.ofBijective (fun t => g (Quotient.out t)) ⟨?_, ?_⟩)
  · intro s t hst
    have h2 := (Submodule.Quotient.eq N).2 ((he _ _).1 hst)
    rwa [hm, hm] at h2
  · intro s
    obtain ⟨x, rfl⟩ := hs s
    exact ⟨Submodule.Quotient.mk x, (he _ _).2 ((Submodule.Quotient.eq N).1 (hm _))⟩

section gen
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

theorem isLattice_prod₂ (h : LF F q ϖ) {P : Submodule (oF F) V} {Q : Submodule (oF F) W} (hP : Lat (F := F) P)
    (hQ : Lat (F := F) Q) : Lat (F := F) (P.prod Q) := by
  refine lat_of_pow h (hP.1.prod hQ.1) fun v => ?_
  obtain ⟨n, hn⟩ := pow_mem h hP v.1
  obtain ⟨m, hm⟩ := pow_mem h hQ v.2
  exact ⟨max n m, pow_mem_mono h (le_max_left _ _) hn, pow_mem_mono h (le_max_right _ _) hm⟩

theorem chi_const (h : LF F q ϖ) (g : V ≃ₗ[F] V) {T U : Submodule (oF F) V} (hT : Lat (F := F) T) (hU : Lat (F := F) U) :
    chi q (mp g.toLinearMap T) T = chi q (mp g.toLinearMap U) U := by
  have e : chi q (mp g.toLinearMap T) (mp g.toLinearMap U) = chi q T U := by
    unfold chi; rw [ix_mp_linearEquiv, ix_mp_linearEquiv]
  have e2 : chi q U T = - chi q T U := by unfold chi; ring
  have a1 := UnitaryTraceFormula.IntegralClosureIndex.chi_add h (lat_map g hT) (lat_map g hU) hU
  have a2 := UnitaryTraceFormula.IntegralClosureIndex.chi_add h (lat_map g hT) hU hT
  have a3 := UnitaryTraceFormula.IntegralClosureIndex.chi_add h (lat_map g hT) (lat_map g hU) hT
  have a4 := UnitaryTraceFormula.IntegralClosureIndex.chi_add h (lat_map g hU) hU hT
  linarith

theorem ix_const_of_lattice (h : LF F q ϖ) (g : V ≃ₗ[F] V) {T U : Submodule (oF F) V} (hT : Lat (F := F) T) (hU : Lat (F := F) U)
    (hTg : T ≤ mp g.toLinearMap T) (hUg : U ≤ mp g.toLinearMap U) :
    ix (mp g.toLinearMap T) T = ix (mp g.toLinearMap U) U := by
  have e := chi_const (q := q) h g hT hU
  rw [UnitaryTraceFormula.IntegralClosureIndex.chi_le h (lat_map g hT) hT hTg, UnitaryTraceFormula.IntegralClosureIndex.chi_le h (lat_map g hU) hU hUg] at e
  rw [UnitaryTraceFormula.IntegralClosureIndex.latticeIndex_pow h (lat_map g hT) hT, UnitaryTraceFormula.IntegralClosureIndex.latticeIndex_pow h (lat_map g hU) hU]
  exact congrArg (q ^ ·) (by exact_mod_cast e)
end gen

section alg
variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]

def LatticeHom₂ (P : Submodule (oF F) A₁) (Q : Submodule (oF F) A₂) : Submodule (oF F) (A₁ →ₗ[F] A₂) where
  carrier := {f | ∀ p ∈ P, f p ∈ Q}
  add_mem' := fun ha hb p hp => Q.add_mem (ha p hp) (hb p hp)
  zero_mem' := fun p hp => Q.zero_mem
  smul_mem' := fun c f hf p hp => Q.smul_mem c (hf p hp)

theorem mem_TH {P : Submodule (oF F) A₁} {Q : Submodule (oF F) A₂} {f : A₁ →ₗ[F] A₂} : f ∈ LatticeHom₂ P Q ↔ ∀ p ∈ P, f p ∈ Q := Iff.rfl

def DD (X₁ : A₁) (X₂ : A₂) : (A₁ →ₗ[F] A₂) →ₗ[F] (A₁ →ₗ[F] A₂) where
  toFun f := LinearMap.mulLeft F X₂ ∘ₗ f - f ∘ₗ LinearMap.mulLeft F X₁
  map_add' f g := by ext x; simp; ring
  map_smul' c f := by ext x; simp [smul_sub]

theorem commutatorMap_apply₂ (X₁ : A₁) (X₂ : A₂) (f : A₁ →ₗ[F] A₂) (x : A₁) : DD X₁ X₂ f x = X₂ * f x - f (X₁ * x) := rfl

theorem commutatorMap_injective₂ {X₁ : A₁} {X₂ : A₂} (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1) :
    Function.Injective (DD (F := F) X₁ X₂) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : ∀ x, f (X₁ * x) = X₂ * f x := fun x => by
    have := commutatorMap_apply₂ X₁ X₂ f x
    rw [hf, LinearMap.zero_apply] at this
    exact (sub_eq_zero.1 this.symm).symm
  have h2 : ∀ (n : ℕ) x, f (X₁ ^ n * x) = X₂ ^ n * f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ, pow_succ, mul_assoc, mul_assoc, ih, h1]
  have h3 : ∀ (p : F[X]) x, f (aeval X₁ p * x) = aeval X₂ p * f x := fun p x => by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [map_add, add_mul, hp, hr]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, mul_assoc, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, h2]
  obtain ⟨p, hp0, hp1⟩ := hp
  ext x
  have := h3 p x
  rw [hp0, hp1] at this
  simpa using this.symm

variable [FiniteDimensional F A₁] [FiniteDimensional F A₂]

def CommutatorAutomorphism {X₁ : A₁} {X₂ : A₂} (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1) : (A₁ →ₗ[F] A₂) ≃ₗ[F] (A₁ →ₗ[F] A₂) :=
  LinearEquiv.ofInjectiveEndo (DD X₁ X₂) (commutatorMap_injective₂ hp)

def CommutatorPreimageHom {X₁ : A₁} {X₂ : A₂} (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1) (P : Submodule (oF F) A₁) (Q : Submodule (oF F) A₂) :
    Submodule (oF F) (A₁ →ₗ[F] A₂) := mp (CommutatorAutomorphism hp).symm.toLinearMap (LatticeHom₂ P Q)

theorem mem_commutatorPreimageHom {X₁ : A₁} {X₂ : A₂} (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1) {P : Submodule (oF F) A₁}
    {Q : Submodule (oF F) A₂} {f : A₁ →ₗ[F] A₂} : f ∈ CommutatorPreimageHom hp P Q ↔ DD X₁ X₂ f ∈ LatticeHom₂ P Q := by
  have e : ∀ g, CommutatorAutomorphism hp g = DD X₁ X₂ g := fun g => rfl
  constructor
  · rintro ⟨g, hg, rfl⟩
    have : DD X₁ X₂ ((CommutatorAutomorphism hp).symm g) = g := by rw [← e]; exact (CommutatorAutomorphism hp).apply_symm_apply g
    show DD X₁ X₂ ((CommutatorAutomorphism hp).symm g) ∈ LatticeHom₂ P Q
    rwa [this]
  · intro hf
    exact ⟨DD X₁ X₂ f, hf, by rw [← e]; exact (CommutatorAutomorphism hp).symm_apply_apply f⟩

theorem lat_TH (h : LF F q ϖ) {P : Submodule (oF F) A₁} {Q : Submodule (oF F) A₂} (hP : Lat (F := F) P) (hQ : Lat (F := F) Q) :
    Lat (F := F) (LatticeHom₂ P Q) := by
  obtain ⟨ι, _, E, rfl⟩ := lat_basis h hP
  have hmem : ∀ g : A₁ →ₗ[F] A₂, (∀ i, g (E i) ∈ Q) → g ∈ LatticeHom₂ (Submodule.span (oF F) (Set.range E)) Q := fun g hg => by
    have : Submodule.span (oF F) (Set.range E) ≤ Q.comap (g.restrictScalars (oF F)) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hg i)
    exact fun p hp => this hp
  have : Module.Finite (oF F) Q := Module.Finite.iff_fg.2 hQ.1
  have : IsNoetherian (oF F) (ι → Q) := isNoetherian_of_isNoetherianRing_of_finite _ _
  let φ : LatticeHom₂ (Submodule.span (oF F) (Set.range E)) Q →ₗ[oF F] (ι → Q) :=
    { toFun := fun f i => ⟨f.1 (E i), f.2 _ (Submodule.subset_span ⟨i, rfl⟩)⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hφ : Function.Injective φ := fun f g hfg => Subtype.ext (E.ext fun i => congrArg Subtype.val (congrFun hfg i))
  have : Module.Finite (oF F) (LatticeHom₂ (Submodule.span (oF F) (Set.range E)) Q) := Module.Finite.of_injective φ hφ
  refine lat_of_pow h (Module.Finite.iff_fg.1 inferInstance) fun f => ?_
  have : ∀ i, ∃ N : ℕ, ϖ ^ N • f (E i) ∈ Q := fun i => pow_mem h hQ _
  choose N hN using this
  refine ⟨Finset.univ.sup N, hmem _ fun i => ?_⟩
  exact pow_mem_mono h (Finset.le_sup (Finset.mem_univ i)) (hN i)
end alg
end UnitaryTraceFormula.Fl.ProductLatticeIndex
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.Fl.ProductLatticeIndex
open UnitaryTraceFormula.SchwartzProductAlgebras UnitaryTraceFormula.Fl.LatticeVolumeRatio
variable {F : Type} [NormedField F] [Gd F] {q : ℕ} {ϖ : F}
variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]

theorem mem_latticeFstProjection {L : Submodule (oF F) (A₁ × A₂)} {x : A₁} : x ∈ prL L ↔ ∃ y, (x, y) ∈ L := by
  constructor
  · rintro ⟨⟨u, v⟩, hv, rfl⟩
    exact ⟨v, hv⟩
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), hy, rfl⟩

theorem mem_latticeSndSection {L : Submodule (oF F) (A₁ × A₂)} {y : A₂} : y ∈ scL L ↔ ((0 : A₁), y) ∈ L := Iff.rfl

def shearEquiv₂ (f : A₁ →ₗ[F] A₂) : (A₁ × A₂) ≃ₗ[F] (A₁ × A₂) where
  toFun v := (v.1, v.2 + f v.1)
  invFun v := (v.1, v.2 - f v.1)
  map_add' u v := by ext <;> simp; ring
  map_smul' c v := by ext <;> simp [smul_add]
  left_inv v := by simp
  right_inv v := by simp

def GraphLattice (f : A₁ →ₗ[F] A₂) (P : Submodule (oF F) A₁) (Q : Submodule (oF F) A₂) : Submodule (oF F) (A₁ × A₂) :=
  mp (shearEquiv₂ f).toLinearMap (P.prod Q)

theorem mem_graphLattice {f : A₁ →ₗ[F] A₂} {P : Submodule (oF F) A₁} {Q : Submodule (oF F) A₂} {v : A₁ × A₂} :
    v ∈ GraphLattice f P Q ↔ v.1 ∈ P ∧ v.2 - f v.1 ∈ Q := by
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, by simpa [shearEquiv₂] using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(shearEquiv₂ f).symm v, ⟨h1, h2⟩, (shearEquiv₂ f).apply_symm_apply v⟩

variable [FiniteDimensional F A₁] [FiniteDimensional F A₂]

theorem graphLattice_stable_and_projection_eq (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} {P : Submodule (oF F) A₁} {Q : Submodule (oF F) A₂} (hP : P ∈ StableLatticesUnder F X₁)
    (hQ : Q ∈ StableLatticesUnder F X₂) {f : A₁ →ₗ[F] A₂} (hf : DD X₁ X₂ f ∈ LatticeHom₂ P Q) :
    GraphLattice f P Q ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂) ∧ prL (GraphLattice f P Q) = P ∧ scL (GraphLattice f P Q) = Q := by
  refine ⟨⟨lat_map (shearEquiv₂ f) (isLattice_prod₂ h hP.1 hQ.1), fun v hv => ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mem_graphLattice.1 hv
    refine mem_graphLattice.2 ⟨hP.2 _ h1, ?_⟩
    have e : ((X₁, X₂) * v).2 - f ((X₁, X₂) * v).1 = X₂ * (v.2 - f v.1) + DD X₁ X₂ f v.1 := by
      rw [commutatorMap_apply₂]; simp only [Prod.snd_mul, Prod.fst_mul]; ring
    rw [e]
    exact Q.add_mem (hQ.2 _ h2) (hf _ h1)
  · ext x
    rw [mem_latticeFstProjection]
    constructor
    · rintro ⟨y, hy⟩
      exact (mem_graphLattice.1 hy).1
    · intro hx
      exact ⟨f x, mem_graphLattice.2 ⟨hx, by simpa using Q.zero_mem⟩⟩
  · ext y
    rw [mem_latticeSndSection]
    constructor
    · intro hy
      simpa using (mem_graphLattice.1 hy).2
    · intro hy
      exact mem_graphLattice.2 ⟨P.zero_mem, by simpa using hy⟩

theorem exists_graphLattice_eq (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} {P : Submodule (oF F) A₁} {Q : Submodule (oF F) A₂} (hP : P ∈ StableLatticesUnder F X₁)
    {L : Submodule (oF F) (A₁ × A₂)} (hL : L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂)) (hpr : prL L = P) (hsc : scL L = Q) :
    ∃ f : A₁ →ₗ[F] A₂, DD X₁ X₂ f ∈ LatticeHom₂ P Q ∧ GraphLattice f P Q = L := by
  obtain ⟨ι, _, E, hE⟩ := lat_basis h hP.1
  have hex : ∀ i, ∃ z, (E i, z) ∈ L := fun i => mem_latticeFstProjection.1 (by
    rw [hpr, hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose z hz using hex
  let f : A₁ →ₗ[F] A₂ := E.constr F z
  have hfE : ∀ i, f (E i) = z i := fun i => E.constr_basis F z i
  have key : ∀ p ∈ P, (p, f p) ∈ L := by
    have : P ≤ L.comap (((LinearMap.id : A₁ →ₗ[F] A₁).prod f).restrictScalars (oF F)) := by
      rw [hE]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      show (E i, f (E i)) ∈ L
      rw [hfE]; exact hz i
    exact fun p hp => this hp
  have hsub : ∀ {x x' : A₁} {y y' : A₂}, (x, y) ∈ L → (x, y') ∈ L → y - y' ∈ Q := fun {x x' y y'} h1 h2 => by
    rw [← hsc, mem_latticeSndSection]
    simpa using L.sub_mem h1 h2
  refine ⟨f, fun p hp => ?_, ?_⟩
  · rw [commutatorMap_apply₂]
    have h1 : (X₁ * p, X₂ * f p) ∈ L := by simpa using hL.2 _ (key p hp)
    exact hsub (x' := 0) h1 (key _ (hP.2 p hp))
  · ext ⟨x, y⟩
    rw [mem_graphLattice]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← hsc, mem_latticeSndSection] at h2
      simpa using L.add_mem (key x h1) h2
    · intro hv
      have h1 : x ∈ P := by rw [← hpr]; exact mem_latticeFstProjection.2 ⟨y, hv⟩
      exact ⟨h1, hsub (x' := 0) hv (key x h1)⟩

abbrev Fib (X₁ : A₁) (X₂ : A₂) (P : Submodule (oF F) A₁) (Q : Submodule (oF F) A₂) : Type :=
  {L : Submodule (oF F) (A₁ × A₂) // L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂) ∧ prL L = P ∧ scL L = Q}

theorem card_fib (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1) {P : Submodule (oF F) A₁}
    {Q : Submodule (oF F) A₂} (hP : P ∈ StableLatticesUnder F X₁) (hQ : Q ∈ StableLatticesUnder F X₂) :
    Nat.card (Fib X₁ X₂ P Q) = ix (CommutatorPreimageHom hp P Q) (LatticeHom₂ P Q) := by
  symm
  refine card_of_surj _ (fun f : CommutatorPreimageHom hp P Q => (⟨GraphLattice f.1 P Q, graphLattice_stable_and_projection_eq h hP hQ ((mem_commutatorPreimageHom hp).1 f.2)⟩ : Fib X₁ X₂ P Q)) ?_ ?_
  · rintro ⟨L, hL, hpr, hsc⟩
    obtain ⟨f, hf, rfl⟩ := exists_graphLattice_eq h hP hL hpr hsc
    exact ⟨⟨f, (mem_commutatorPreimageHom hp).2 hf⟩, rfl⟩
  · rintro ⟨f, hf⟩ ⟨g, hg⟩
    rw [Subtype.mk.injEq]
    constructor
    · intro e p hp'
      have h1 : (p, f p) ∈ GraphLattice f P Q := mem_graphLattice.2 ⟨hp', by simpa using Q.zero_mem⟩
      rw [e] at h1
      exact (mem_graphLattice.1 h1).2
    · intro e
      have e' : ∀ p ∈ P, f p - g p ∈ Q := e
      ext v
      rw [mem_graphLattice, mem_graphLattice]
      refine and_congr_right fun h1 => ?_
      have h2 := e' _ h1
      constructor
      · intro h3
        have := Q.add_mem h3 h2
        simpa using this
      · intro h3
        have := Q.sub_mem h3 h2
        simpa using this

theorem TH_le (hp : ∃ p : F[X], aeval (X₁ : A₁) p = 0 ∧ aeval (X₂ : A₂) p = 1) {P : Submodule (oF F) A₁} {Q : Submodule (oF F) A₂}
    (hP : P ∈ StableLatticesUnder F X₁) (hQ : Q ∈ StableLatticesUnder F X₂) : LatticeHom₂ P Q ≤ CommutatorPreimageHom hp P Q := fun f hf =>
  (mem_commutatorPreimageHom hp).2 fun p hp' => by
    rw [commutatorMap_apply₂]
    exact Q.sub_mem (hQ.2 _ (hf p hp')) (hf _ (hP.2 p hp'))

theorem card_indep (h : LF F q ϖ) {X₁ : A₁} {X₂ : A₂} (hp : ∃ p : F[X], aeval X₁ p = 0 ∧ aeval X₂ p = 1)
    {P P' : Submodule (oF F) A₁} {Q Q' : Submodule (oF F) A₂} (hP : P ∈ StableLatticesUnder F X₁) (hQ : Q ∈ StableLatticesUnder F X₂) (hP' : P' ∈ StableLatticesUnder F X₁)
    (hQ' : Q' ∈ StableLatticesUnder F X₂) : Nat.card (Fib X₁ X₂ P Q) = Nat.card (Fib X₁ X₂ P' Q') := by
  rw [card_fib h hp hP hQ, card_fib h hp hP' hQ']
  exact ix_const_of_lattice h (CommutatorAutomorphism hp).symm (lat_TH h hP.1 hQ.1) (lat_TH h hP'.1 hQ'.1) (TH_le hp hP hQ) (TH_le hp hP' hQ')
end UnitaryTraceFormula.Fl.ProductLatticeIndex
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.LatticeSignEpsilon
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F}

theorem fst_data {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂] {X₁ : A₁} {X₂ : A₂}
    {l₁ : A₁ →ₗ[F] F} {l₂ : A₂ →ₗ[F] F} (hd : Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂)) :
    FiniteDimensional F A₁ ∧ ∀ y : A₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0 := by
  obtain ⟨hF, hq, hfd, hadj, hint, hs⟩ := hd
  refine ⟨Module.Finite.of_surjective (LinearMap.fst F A₁ A₂) LinearMap.fst_surjective, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := nondegenerate_of_isSelfDualOrder₂ hF hs (isLattice_monogenicOrder hF hadj hint) (y, 0) (by simpa [Prod.ext_iff] using hy)
  refine ⟨x.1, ?_⟩
  simpa using hx

def uB (h : Aˣ) : (QuadraticBaseChange₂ a b A)ˣ where
  val := ⟨h, 0⟩
  inv := ⟨((h⁻¹ : Aˣ) : A), 0⟩
  val_inv := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  inv_val := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem norm_B [FiniteDimensional F A] (h : A) : Algebra.norm F (⟨h, 0⟩ : QuadraticBaseChange₂ a b A) = Algebra.norm F h ^ 2 := by
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  let g : QuadraticBaseChange₂ a b A ≃ₗ[F] A × A :=
    { toFun := fun z => (z.re, z.im)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun z => rfl
      right_inv := fun p => rfl }
  rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_conj _ g, sq, ← LinearMap.det_prodMap]
  congr 1
  refine LinearMap.ext fun p => ?_
  refine Prod.ext ?_ ?_
  · show ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * (⟨p.1, p.2⟩ : QuadraticBaseChange₂ a b A)).re = h * p.1
    simp
  · show ((⟨h, 0⟩ : QuadraticBaseChange₂ a b A) * (⟨p.1, p.2⟩ : QuadraticBaseChange₂ a b A)).im = h * p.2
    simp

theorem perp_h (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) (h : Aˣ)
    (M : Submodule (oF F) (QuadraticBaseChange₂ a b A)) :
    perp (bU lam (h : A)) M = sc (uB h)⁻¹ (perp (bU lam 1) M) := by
  haveI := hF.ultra
  have g := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd h
  have g1 := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd 1
  rw [Units.val_one] at g1
  have key : ∀ x y, bU (a := a) (b := b) lam (h : A) x y = bU lam 1 x (((uB h : (QuadraticBaseChange₂ a b A)ˣ) : QuadraticBaseChange₂ a b A) * y) := by
    intro x y
    unfold bU
    congr 2
    have e1 : (⟨1, 0⟩ : QuadraticBaseChange₂ a b A) = 1 := rfl
    show (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * star x * y = (⟨1, 0⟩ : QuadraticBaseChange₂ a b A) * star x * ((⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A) * y)
    rw [e1]; ring
  ext y
  rw [LatticeVolumeRatio.mem_perp g, mem_sc, inv_inv, LatticeVolumeRatio.mem_perp g1]
  simp only [key]

theorem sign_add (m v : ℤ) : (-1 : ℤ) ^ (m + v).natAbs = (-1) ^ m.natAbs * (-1) ^ v.natAbs := by
  rw [← pow_add]
  apply neg_one_pow_congr
  rw [Int.natAbs_even, Nat.even_add, Int.natAbs_even, Int.natAbs_even, Int.even_add]

theorem eps_h (hF : LF F q ϖ) (hq : IsUnramifiedQuadratic F a b) (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) [FiniteDimensional F A]
    [IsReduced A] (h : Aˣ) :
    eps (a := a) (b := b) q lam (h : A) = eps (a := a) (b := b) q lam 1 * unitNormParitySign ϖ h := by
  haveI := hF.ultra
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  haveI := isReduced_quadraticAlgebra (A := A) (a := a) (b := b) hF hq
  have g0 := LatticeVolumeRatio.good_unitaryPairing (a := a) (b := b) hF hq hnd 1
  rw [Units.val_one] at g0
  have g1 := isNondegenerateSymmetricForm_of_good g0
  have hO := isLattice_integralClosureLattice (E := QuadraticBaseChange₂ a b A) hF
  have hOω : ∀ y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A), (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ IntegralClosureLattice F (QuadraticBaseChange₂ a b A) := fun y hy =>
    (integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem (isIntegral_omega₂ hF hq) hy
  have hP := lat_perp hF g1 hO
  have hPω : ∀ y ∈ perp (bU (a := a) (b := b) lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)),
      (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * y ∈ perp (bU (a := a) (b := b) lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    intro y hy
    rw [LatticeVolumeRatio.mem_perp g0] at hy ⊢
    intro x hx
    have := hy (star (⟨0, 1⟩ : QuadraticBaseChange₂ a b A) * x)
      ((integralClosure (oF F) (QuadraticBaseChange₂ a b A)).mul_mem (star_int (isIntegral_omega₂ hF hq)) hx)
    rwa [bilinForm_mul_left_eq_star_mul_right, star_star] at this
  have hS := lat_sc hF (uB (a := a) (b := b) h)⁻¹ hP
  have c1 := chi_sc (q := q) hF (uB (a := a) (b := b) h) hS
  have e : sc (uB (a := a) (b := b) h) (sc (uB h)⁻¹ (perp (bU (a := a) (b := b) lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)))) =
      perp (bU (a := a) (b := b) lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) := by
    ext y; simp [mem_sc]
  rw [e] at c1
  have n1 : ‖Algebra.norm F (((uB (a := a) (b := b) h : (QuadraticBaseChange₂ a b A)ˣ)) : QuadraticBaseChange₂ a b A)‖ = ‖ϖ‖ ^ (2 * algebraNormValuation ϖ h) := by
    show ‖Algebra.norm F (⟨(h : A), 0⟩ : QuadraticBaseChange₂ a b A)‖ = _
    rw [norm_B, norm_pow, LatticeQuotientRepresentatives.normValuation_spec hF h, ← zpow_natCast, ← zpow_mul, mul_comm]
    rfl
  have c2 := norm_uniformizer_zpow_injective hF (c1.symm.trans n1)
  have e1 := chi_add hF hS hP hO
  obtain ⟨m, hm⟩ := chi_even hF hq hP hO hPω hOω
  unfold eps unitNormParitySign QuadraticIntegralClosure
  show (-1 : ℤ) ^ (chi q (perp (bU lam (h : A)) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) / 2).natAbs =
    (-1) ^ (chi q (perp (bU lam 1) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A))) (IntegralClosureLattice F (QuadraticBaseChange₂ a b A)) / 2).natAbs * (-1) ^ (algebraNormValuation ϖ h).natAbs
  rw [perp_h hF hq hnd h, ← e1, c2, hm,
    show (2 * algebraNormValuation ϖ h + (m + m)) / 2 = m + algebraNormValuation ϖ h by omega, show (m + m) / 2 = m by omega, sign_add]

end UnitaryTraceFormula.LatticeSignEpsilon
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.OrbitalClassFunction
open UnitaryTraceFormula.Fl UnitaryTraceFormula.OrbitalIntegralFormula

section core
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F] {q : ℕ} {ϖ a b : F}
  {A : Type} [CommRing A] [Algebra F A] [FiniteDimensional F A]

theorem norm_even (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    ∃ m : ℤ, ‖Algebra.norm F (QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A))‖ = ‖ϖ‖ ^ (2 * m) := by
  haveI : Fact (∀ r : F, r ^ 2 ≠ a + b * r) := ⟨QuadraticNormArithmetic.sq_ne_of_isUnramifiedQuadratic h⟩
  haveI : FiniteDimensional F (QuadraticBaseChange₂ a b A) := Module.Finite.trans A _
  let K := QuadraticAlgebra F a b
  let f : K →ₐ[F] QuadraticBaseChange₂ a b A := QuadraticAlgebra.lift ⟨(⟨0, 1⟩ : QuadraticBaseChange₂ a b A), by
    have r1 : (1 : QuadraticBaseChange₂ a b A).re = 1 := rfl
    have i1 : (1 : QuadraticBaseChange₂ a b A).im = 0 := rfl
    ext <;> simp [Algebra.algebraMap_eq_smul_one, r1, i1]⟩
  letI : Algebra K (QuadraticBaseChange₂ a b A) := f.toRingHom.toAlgebra
  haveI : IsScalarTower F K (QuadraticBaseChange₂ a b A) := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : FiniteDimensional K (QuadraticBaseChange₂ a b A) := Module.Finite.of_restrictScalars_finite F K _
  have e1 : Algebra.norm F (QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = Algebra.norm F (w : QuadraticBaseChange₂ a b A) := by
    have e : Algebra.norm A (w : QuadraticBaseChange₂ a b A) = QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) := by
      rw [Algebra.norm_apply]
      exact QuadraticAlgebra.det_toLinearMap_eq_norm _
    rw [← e]
    exact Algebra.norm_norm (R := F) (S := A) (A := QuadraticBaseChange₂ a b A) (a := (w : QuadraticBaseChange₂ a b A))
  have hs : Algebra.norm K (w : QuadraticBaseChange₂ a b A) ≠ 0 := (w.isUnit.map (Algebra.norm K)).ne_zero
  have e2 : Algebra.norm F (w : QuadraticBaseChange₂ a b A) = QuadraticAlgebra.norm (Algebra.norm K (w : QuadraticBaseChange₂ a b A)) := by
    refine (Algebra.norm_norm (R := F) (S := K) (A := QuadraticBaseChange₂ a b A) (a := (w : QuadraticBaseChange₂ a b A))).symm.trans ?_
    rw [Algebra.norm_apply]
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  have hne : (Algebra.norm K (w : QuadraticBaseChange₂ a b A)).re ≠ 0 ∨ (Algebra.norm K (w : QuadraticBaseChange₂ a b A)).im ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hs (QuadraticAlgebra.ext hc.1 hc.2)
  obtain ⟨m, hm⟩ := QuadraticNormArithmetic.k_norm hl h hne
  exact ⟨m, by rw [e1, e2, QuadraticAlgebra.norm_def]; exact hm⟩

theorem eps_spec (hl : LF F q ϖ) {y : A} (hy : IsUnit y) :
    ‖Algebra.norm F y‖ = ‖ϖ‖ ^ (Classical.epsilon fun m : ℤ => ‖Algebra.norm F y‖ = ‖ϖ‖ ^ m) :=
  Classical.epsilon_spec (F_disc hl.ne hl.lt hl.disc (hy.map (Algebra.norm F)).ne_zero)

theorem neg_pow_par {m n k : ℤ} (h : n = m + 2 * k) : (-1 : ℤ) ^ n.natAbs = (-1) ^ m.natAbs := by
  rcases Int.even_or_odd m with hm | hm
  · have h2 : Even n := by rw [h]; exact hm.add (even_two_mul k)
    rw [(Int.natAbs_even.2 hm).neg_one_pow, (Int.natAbs_even.2 h2).neg_one_pow]
  · have h2 : Odd n := by rw [h]; exact hm.add_even (even_two_mul k)
    rw [(Int.natAbs_odd.2 hm).neg_one_pow, (Int.natAbs_odd.2 h2).neg_one_pow]

theorem eta_mul_norm (hl : LF F q ϖ) (h : IsUnramifiedQuadratic F a b) (x : A) (hx : IsUnit x) (w : (QuadraticBaseChange₂ a b A)ˣ) :
    elementNormParitySign ϖ (x * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) = elementNormParitySign ϖ x := by
  have hN : IsUnit (QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) := w.isUnit.map QuadraticAlgebra.norm
  obtain ⟨k, hk⟩ := norm_even hl h w
  have h1 := eps_spec hl hx
  have h2 := eps_spec hl (hx.mul hN)
  unfold elementNormParitySign
  refine neg_pow_par (k := k) ?_
  refine zpow_right_injective₀ (norm_pos_iff.2 hl.ne) hl.lt.ne ?_
  show ‖ϖ‖ ^ _ = ‖ϖ‖ ^ _
  rw [← h2, zpow_add₀ (norm_pos_iff.2 hl.ne).ne', ← h1, ← hk, map_mul, norm_mul]

end core

section prod
variable {F : Type} [NormedField F] {a b : F} {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]

def prB : QuadraticBaseChange₂ a b (A₁ × A₂) →+* QuadraticBaseChange₂ a b A₁ where
  toFun z := ⟨z.re.1, z.im.1⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem norm_quadraticFst (z : QuadraticBaseChange₂ a b (A₁ × A₂)) :
    QuadraticAlgebra.norm (prB z : QuadraticBaseChange₂ a b A₁) = (QuadraticAlgebra.norm z).1 := by
  rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def]
  show z.re.1 * z.re.1 + algebraMap F A₁ b * z.re.1 * z.im.1 - algebraMap F A₁ a * z.im.1 * z.im.1 = _
  simp

end prod
end UnitaryTraceFormula.Fl.OrbitalClassFunction
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl
open OrbitalClassFunction

theorem etaClassFunction_holds : EtaClassFunction := by
  intro F _ q ϖ a b A _ _ hF hq hfd x hx w
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  exact eta_mul_norm hF hq x hx w

theorem etaFstClassFunction_holds : EtaFstClassFunction := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ hF hq h1 h2 x hx w
  have hx1 : IsUnit x.1 := hx.map (RingHom.fst A₁ A₂)
  have := etaClassFunction_holds F q ϖ a b A₁ hF hq h1 x.1 hx1 (Units.map (prB (a := a) (b := b) (A₁ := A₁) (A₂ := A₂)).toMonoidHom w)
  rw [← this, Prod.fst_mul]
  congr 2

theorem orbitalIsClassFunction_holds : OrbitalIsClassFunction := by
  intro F _ a b A _ _ lam X h w
  have e1 : (∑ᶠ o : Quotient (torusOrbitSetoid a b A), gS (a := a) (b := b) lam X h (Quotient.out o)) =
      ∑ᶠ o : Quotient (torusOrbitSetoid a b A), gS (a := a) (b := b) lam X h (Quotient.out (torusOrbitSmulEquiv (a := a) (b := b) w o)) :=
    (finsum_comp_equiv (torusOrbitSmulEquiv (a := a) (b := b) w) (f := fun o => gS (a := a) (b := b) lam X h (Quotient.out o))).symm
  rw [selfDualOrbitCount_eq, selfDualOrbitCount_eq, e1]
  refine finsum_congr fun o => ?_
  rw [← gS_smL]
  have e2 : (⟦smL w (Quotient.out o)⟧ : Quotient (torusOrbitSetoid a b A)) = torusOrbitSmulEquiv w o := by
    conv_rhs => rw [← Quotient.out_eq o]
    rfl
  have e3 := Quotient.mk_out (s := torusOrbitSetoid a b A) (smL w (Quotient.out o))
  rw [e2] at e3
  exact gS_of_orbS lam X h e3 |>.symm ▸ rfl

end UnitaryTraceFormula.Fl
end
end
