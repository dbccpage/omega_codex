import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
def IsProPGroup₃ (p : ℕ) (P : Type) [Group P] [TopologicalSpace P] : Prop := ∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e
def SurfaceGeneratorsDense₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F),
  Dense (Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)) : Set F)
def SurfaceUniversalProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (D : Type) [Group D] [TopologicalSpace D] [Pf D], IsProPGroup₃ p D →
  ∀ (u v : Fin g → D) (w : Fin n → D), rel u v w = 1 → ∃! t : F →ₜ* D, (∀ i, t (S.a i) = u i) ∧ (∀ i, t (S.b i) = v i) ∧ ∀ i, t (S.c i (ofAdd 1)) = w i
def PadicPowersInProPGroups : Prop := ∀ (p : ℕ) [Fact p.Prime], Pf (Multiplicative ℤ_[p]) ∧ IsProPGroup₃ p (Multiplicative ℤ_[p]) ∧
  ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P], IsProPGroup₃ p P → ∀ x : P, ∃! c : Multiplicative ℤ_[p] →ₜ* P, c (ofAdd 1) = x
def FT : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P], IsProPGroup₃ p P → ∀ H : Subgroup P,
  ((∀ l : P →* Multiplicative (ZMod p), IsLocallyConstant l → (∀ x ∈ H, l x = 1) → l = 1) → Dense (H : Set P)) ∧
  (IsClosed (H : Set P) → Pf H ∧ IsProPGroup₃ p H)
def SurfaceGroupHopfian : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : ProPSurfaceGroup p g n F) (σ : F →ₜ* F), Function.Surjective σ → ∃ τ : F ≃ₜ* F, ∀ x, τ x = σ x
def ChangeOfSurfaceGenerators : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : ProPSurfaceGroup p g n F) (a b : Fin g → F) (c : Fin n → Multiplicative ℤ_[p] →ₜ* F),
  rel a b (fun i => c i (ofAdd 1)) = 1 → Dense (Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range fun i => c i (ofAdd 1)) : Set F) →
  ∃ T : ProPSurfaceGroup p g n F, T.a = a ∧ T.b = b ∧ T.c = c
def AutomorphismsPeriodicAtEachLevel : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (_ : ProPSurfaceGroup p g n F) (σ : F ≃ₜ* F) (R : Type) (φ : F → R), IsLocallyConstant φ →
  ∃ r, 0 < r ∧ ∀ t, φ (σ^[r] t) = φ t
def SurfaceGroupBasicProperties : Prop := SurfaceGeneratorsDense₂ ∧ SurfaceUniversalProperty ∧ PadicPowersInProPGroups ∧ FT ∧ SurfaceGroupHopfian ∧ ChangeOfSurfaceGenerators ∧ AutomorphismsPeriodicAtEachLevel
def EveryTypeOccurs : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ), ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P), Nonempty (ProPSurfaceGroup p g n P)
def OneMeasureBoundsAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (X I : Type) [TopologicalSpace X] [CompactSpace X] [Fintype I] (R : X → X → Prop) (x : I → X → X) (o : I → TestFunctionFunctional p X),
  (∀ i, Continuous (x i)) → (∀ i, IsPadicMeasure₂ (o i)) →
  (∀ k (ψ : I → LocallyConstant X (ZMod (p ^ k))), (∀ i s t, R s t → ψ i s = ψ i t) → (∀ t, ∑ i, (ψ i (x i t) - ψ i t) = 0) → ∑ i, o i k (ψ i) = 0) →
  ∃ m, IsPadicMeasure₂ m ∧ ∀ i k (φ ψ : LocallyConstant X (ZMod (p ^ k))), (∀ s t, R s t → φ s = φ t) → (∀ t, ψ t = φ (x i t)) → o i k φ = m k ψ - m k φ
def OpenSubgroupCupFormIndex : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (U : OpenSubgroup Q),
  ∃ (h : ℕ) (T : ProPSurfaceGroup p (h + 2) 0 U), ∀ l m : Q →ₜ* Multiplicative ℤ_[p], T.om (fun x => l x) (fun x => m x) = (U.toSubgroup.index : ℤ_[p]) * S.om l m
def CentralExtensionSplitsIndexP : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (_ : ProPSurfaceGroup p g 0 Q) (e : Q →* Multiplicative (ZMod p)) (D D' : Type) [Group D] [Finite D] [Group D'] (π : D →* D') (z : D) (t : Q →* D'),
  IsLocallyConstant e → e ≠ 1 → IsPGroup p D → Function.Surjective π → z ∈ Subgroup.center D → z ^ p = 1 → π.ker = Subgroup.zpowers z → IsLocallyConstant t →
  ∃ s : e.ker →* D, IsLocallyConstant s ∧ ∀ x, π (s x) = t x
def F2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (_ : ProPSurfaceGroup p (g + 2) 0 Q) (y z : Q),
  (∃ (w : Multiplicative ℤ_[p] →ₜ* Q) (s t : Multiplicative ℤ_[p]), (w (ofAdd 1) = y ∨ w (ofAdd 1) = z) ∧ y = w s ∧ z = w t) ∨
  ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ u v : D, ∃ (O : OpenSubgroup Q) (hy : y ∈ O) (hz : z ∈ O) (t : O →* D),
    IsLocallyConstant t ∧ t ⟨y, hy⟩ = u ∧ t ⟨z, hz⟩ = v
def ClosedSurfaceGroupTorsionFree : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (_ : ProPSurfaceGroup p (g + 2) 0 Q) (w : Multiplicative ℤ_[p] →ₜ* Q), w (ofAdd 1) ≠ 1 → Function.Injective w
end ProPGrothendieck.CuspidalExtension
