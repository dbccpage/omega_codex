import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.EmbeddingDefs
import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.CayleyRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators

def AtR {k : Type} [Field k] [NumberField k] (σ : k →+* ℂ) (Q : ∀ (𝕜 : Type) [RCLike 𝕜], Prop) : Prop := ((InfinitePlace.mk σ).IsReal → Q ℝ) ∧ (¬ (InfinitePlace.mk σ).IsReal → Q ℂ)

def St_cos : Prop := ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] (μ : Measure G) (ν : Measure H) (j : H →* G) (π : G → H) (F : G → ℂ),
  μ.IsHaarMeasure → μ.IsMulRightInvariant → ν.IsHaarMeasure → ν.IsInvInvariant → Continuous j → Continuous π → (∀ y x, π (y * j x) = π y * x) → Continuous F → HasCompactSupport F →
  (∀ y, ∫ x, F (y * j x) ∂ν = 0) → ∫ y, F y ∂μ = 0
def CompletionRealOrComplex : Prop := ∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ), (Nonempty ((InfinitePlace.mk σ).Completion ≃+* ℝ) → (InfinitePlace.mk σ).IsReal) ∧ (Nonempty ((InfinitePlace.mk σ).Completion ≃+* ℂ) → ¬ (InfinitePlace.mk σ).IsReal) ∧
  (Nonempty ((InfinitePlace.mk σ).Completion ≃+* ℝ) ∨ ∃ e : (InfinitePlace.mk σ).Completion ≃+* ℂ, Continuous e ∧ ∀ x : k, e (algebraMap k _ x) = σ x)
def St_prj : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ), AtS σ fun 𝕜 _ _ _ e => ∃ π : G k n → GL (Fin n) 𝕜, Continuous π ∧ ∀ y x, π (y * infinitePlaceEmbedding _ e x) = π y * x
def TranslatedPointCoordinates : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ), AtS σ fun 𝕜 _ _ _ e => ∀ (y : G k n) (h : GL (Fin n) 𝕜),
  MatrixZetaIntegrals.vec (glInfiniteComponent (y * infinitePlaceEmbedding _ e h)).val = aS σ (glInfiniteComponent y).val h.val ∧ ∀ u, gv u (y * infinitePlaceEmbedding _ e h) = gv u y
def St_ch1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) (b : (Fin (n * n) → EE k) → ℂ), ContDiff ℝ (⊤ : ℕ∞) b → AtR σ fun 𝕜 _ => ∀ a c : Fin n,
  pM a c (fun x : Mx n 𝕜 => b (aS σ Y x)) = fun x => ∑ r, sS σ (Y r a) * dS σ (finProdFinEquiv (r, c)) b (aS σ Y x)
def DetCommutingOperatorsMul : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (n : ℕ) (d : Fin n → Fin n → Module.End ℂ V) (y : Matrix (Fin n) (Fin n) ℂ), (∀ a c a' c', Commute (d a c) (d a' c')) →
  ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) • ((List.finRange n).map fun c => ∑ r, y r (τ c) • d r c).prod = y.det • ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) • ((List.finRange n).map fun c => d (τ c) c).prod
def CayleyOperatorChainRule : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ) (Y : Matrix (Fin n) (Fin n) (EE k)) (b : (Fin (n * n) → EE k) → ℂ), ContDiff ℝ (⊤ : ℕ∞) b → AtR σ fun 𝕜 _ => ∀ x : Mx n 𝕜,
  ∑ τ : Equiv.Perm (Fin n), (τ.sign : ℤ) * (List.finRange n).foldr (fun c h => pM (τ c) c h) (fun x : Mx n 𝕜 => b (aS σ Y x)) x = sS σ Y.det * Dsg σ b (aS σ Y x)
def St_loc : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ) (Y : GL (Fin n) (EE k)) (b : (Fin (n * n) → EE k) → ℂ), IsArchimedeanTestFunction₂ b → AtR σ fun 𝕜 _ =>
  TFl (fun x : Mx n 𝕜 => b (aS σ Y.val x)) ∧ ∀ h : GL (Fin n) 𝕜, MatrixDetOperator (fun x : Mx n 𝕜 => b (aS σ Y.val x)) h.val = sS σ Y.val.det * Dsg σ b (aS σ Y.val h.val)
def St_chr : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (σ : k →+* ℂ), AtS σ fun 𝕜 _ _ _ e => ∀ (w : ℂ) (t : (k →+* ℂ) → ℕ), ∃ x₀ : CharacterEntry, rA 𝕜 x₀ = w - t σ - ((n : ℂ) + 1) / 2 ∧ ∀ (y : G k n) (h : GL (Fin n) 𝕜),
  sS σ (glInfiniteComponent (y * infinitePlaceEmbedding _ e h)).val.det = sS σ (glInfiniteComponent y).val.det * cc (dt h).val ∧ ch (x₀ + e1 𝕜) (dt h) = ch x₀ (dt h) * cc (dt h).val ∧
  exp (w * lnd (y * infinitePlaceEmbedding _ e h)) / sP t (glInfiniteComponent (y * infinitePlaceEmbedding _ e h)).val.det = exp (w * lnd y) / sP t (glInfiniteComponent y).val.det * (ch (x₀ + e1 𝕜) (dt h) * (md (dt h).val ^ (((n : ℝ) - 1) / 2) : ℝ))
def FinitePartSetClopenCompact : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (M : (Ad k)ˣ) (C : Set (Fin (n * n) → EE k)), IsClopen (LocalZetaFunction.AdelicPrincipalCongruenceSet n M) ∧ (IsCompact C → C ⊆ {x | IsUnit (coordinateDet x)} → IsCompact {y : G k n | y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M ∧ MatrixZetaIntegrals.vec (glInfiniteComponent y).val ∈ C})
def CayleyOperatorOneStep : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (σ : k →+* ℂ), AtS σ fun 𝕜 _ _ _ e => ∀ (M : (Ad k)ˣ) (Φ : G k n → ℂ) (l : Multiset ℂ) (t : (k →+* ℂ) → ℕ) (b : (Fin (n * n) → EE k) → ℂ) (w : ℂ),
  Continuous Φ → WAt (infinitePlaceEmbedding _ e) Φ l → IsArchimedeanTestFunction₂ b → A1 M (Dsg σ b) Φ w t = (-1) ^ n * (l.map fun z => z + w - t σ - ((n : ℂ) + 1) / 2).prod * A1 M b Φ w (t + Pi.single σ 1)
def St_step : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (σ : k →+* ℂ) (M : (Ad k)ˣ) (Φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ) (t : (k →+* ℂ) → ℕ) (b : (Fin (n * n) → EE k) → ℂ) (w : ℂ),
  Continuous Φ → HasWeakInfinitesimalCharacter Φ l → IsArchimedeanTestFunction₂ b → A1 M (Dsg σ b) Φ w t = (-1) ^ n * ((l σ).map fun z => z + w - t σ - ((n : ℂ) + 1) / 2).prod * A1 M b Φ w (t + Pi.single σ 1)
def St_Wpi : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) T M (a : Sys k) (φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ), 0 < n → MatrixZetaIntegrals.Vec T M a φ → HasWeakInfinitesimalCharacter φ l → HasWeakInfinitesimalCharacter (SpinorDefinitions.TranslatedInnerProduct φ φ) l
def St_nrm : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (M : (Ad k)ˣ) (y : G k n), y ∈ LocalZetaFunction.AdelicPrincipalCongruenceSet n M → sP (fun _ => 2) (glInfiniteComponent y).val.det = exp (2 * lnd y)
def St_rec : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) T M (a : Sys k) (φ : G k n → ℂ) (l : (k →+* ℂ) → Multiset ℂ) (b : (Fin (n * n) → EE k) → ℂ) (s : ℂ), 0 < n → MatrixZetaIntegrals.Vec T M a φ → HasWeakInfinitesimalCharacter φ l → IsArchimedeanTestFunction₂ b →
  LocalZetaFunction.A0 M (ProductSquaredCayleyOperator b) φ (s + ((n : ℂ) - 1) / 2) = ((∑ σ, l σ).map fun z => (s - 1 + z) * (s - 2 + z)).prod * LocalZetaFunction.A0 M b φ (s - 2 + ((n : ℂ) - 1) / 2)

end GeneralLinearForms.CayleyRelation
