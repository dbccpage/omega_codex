import Gln.Functoriality.TensorProducts.Statements.IntermediateStatements
import Gln.Functoriality.TensorProducts.SphericalComponent.CompactAverage
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Places
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer (rt)
open SymplecticTransfer.LB (fx)
open LocalHarmonicAnalysis.Jac (Inv)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule AtI Fin' Pre)
open AutomorphicRepComparison.ScalarSubquotient (Stab IsIrreducibleSubquotient Line)
open InducedModule (AdelicLeviFunction AdelicLevi slc finiteVectorTensor globalInducedModule finitePlaceProjection GenBy IsFinitelyGeneratedGK)
open InducedModule.IsotypicModuleQuotient (SmV localRightTranslationRep)
open RamanujanSelberg (GK Pl cj capelli)
open CompactSubgroupAverage (av)
def IdempotentOperatorsFiniteSpan : Prop := ∀ (G X Y : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G X) (ρ : Representation ℂ G Y) (C L : Subgroup G)
  (hC : IsCompact (C : Set G)) (hL : IsCompact (L : Set G)) (I : Submodule ℂ X), SymplecticTransfer.Smooth ρ → FiniteDimensional ℂ (fx ρ C) →
  FiniteDimensional ℂ (fx ρ L) → I ≤ Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X, (∀ g y, j (ρ g y) = τ g (j y)) ∧ ∃ y, x = j y} →
  ∃ s : Finset G, ∀ g, ∃ c : G → ℂ, ∀ φ ∈ I, (∀ l ∈ L, τ l φ = φ) → av τ hC (τ g φ) = ∑ x ∈ s, c x • av τ hC (τ x φ)
def ProductAveraging : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] (X : Type) [AddCommGroup X] [Module ℂ X] (τ : Representation ℂ (∀ i, G i) X) (T : Submodule ℂ X)
  (C : ∀ i, Subgroup (G i)) (hC : ∀ i, IsCompact (C i : Set (G i))) (hP : IsCompact (Subgroup.pi Set.univ C : Set (∀ i, G i))),
  T ≤ SmV τ → Inv τ T →
  (∀ (L : ∀ i, Subgroup (G i)) (s : ∀ i, Set (G i)), (∀ i, ∀ Φ ∈ T, (∀ l ∈ L i, τ (Pi.mulSingle i l) Φ = Φ) →
      (∀ x ∈ s i, av (τ.comp (MonoidHom.mulSingle G i)) (hC i) (τ (Pi.mulSingle i x) Φ) = 0) → Φ = 0) →
    ∀ Φ ∈ T, (∀ i, ∀ l ∈ L i, τ (Pi.mulSingle i l) Φ = Φ) → (∀ y, (∀ i, y i ∈ s i) → av τ hP (τ y Φ) = 0) → Φ = 0) ∧
  ((∀ i x, ∃ c : ℂ, ∀ Φ ∈ T, (∀ k ∈ C i, τ (Pi.mulSingle i k) Φ = Φ) →
      av (τ.comp (MonoidHom.mulSingle G i)) (hC i) (τ (Pi.mulSingle i x) Φ) = c • Φ) →
    ∀ y, ∃ c : ℂ, ∀ Φ ∈ T, (∀ k ∈ Subgroup.pi Set.univ C, τ k Φ = Φ) → av τ hP (τ y Φ) = c • Φ)
def AbstractComponentReplacement : Prop := ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  (τ : Representation ℂ G X) (O : Set (X → X)) (I V₀ V₁ : Submodule ℂ X) (C L : Subgroup G) (hC : IsCompact (C : Set G))
  (hL : IsCompact (L : Set G)) (ι : Type) [Finite ι] (β : ι → X →ₗ[ℂ] X), I ≤ SmV τ → Inv τ I → Stab O I → Line O I →
  (∀ A ∈ O, ∀ g, ∀ φ ∈ I, A (τ g φ) = τ g (A φ)) → V₁ ≤ I → IsIrreducibleSubquotient (O ∪ Set.range fun g x => τ g x) V₀ V₁ →
  (∃ f ∈ V₁, f ∉ V₀ ∧ ∀ l ∈ L, τ l f = f) →
  (∃ s : Finset G, ∀ g, ∃ c : G → ℂ, ∀ φ ∈ I, (∀ l ∈ L, τ l φ = φ) → av τ hL (τ g φ) = ∑ x ∈ s, c x • av τ hL (τ x φ)) →
  (∀ s, ∀ φ ∈ I, β s φ ∈ I ∧ (∀ k ∈ C, τ k (β s φ) = β s φ) ∧ ∀ A ∈ O, β s (A φ) = A (β s φ)) →
  (∀ φ ∈ I, (∀ l ∈ L, τ l φ = φ) → (∀ s, β s φ = 0) → φ = 0) →
  (∀ g, ∀ φ ∈ I, (∀ k ∈ C, τ k φ = φ) → ∃ c : ℂ, av τ hC (τ g φ) = c • φ) →
  ∃ V₀' V₁', V₁' ≤ I ∧ IsIrreducibleSubquotient (O ∪ Set.range fun g x => τ g x) V₀' V₁' ∧ (∃ y ∈ V₁', y ∉ V₀' ∧ ∀ k ∈ C, τ k y = y) ∧
    ∀ φ ∈ V₁, φ ∉ V₀ → ∃ D : X →ₗ[ℂ] X, D φ ∉ V₀' ∧
      ∀ f ∈ V₁, D f ∈ V₁' ∧ (f ∈ V₀ → D f ∈ V₀') ∧ ∀ A ∈ O, D (A f) - A (D f) ∈ V₀'
section defs
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ}
def OperatorsAwayFrom (n : ℕ) (u : Pl K) : Set (Fa K n → Fa K n) :=
  {A | (∃ w X, A = lieDerivativeAlong (jR w) X) ∨ (∃ w X, A = lieDerivativeAlong (jC w) X) ∨ (∃ w X, A = lieDerivativeAlong ((jC w).comp (cj n)) X) ∨
    (∃ k ∈ ArchimedeanMaximalCompactGL K n, A = rt ((k, 1) : GK K n)) ∨ ∃ x : GK K n, x.1 = 1 ∧ finitePlaceProjection u x = 1 ∧ A = rt x}
theorem operatorsAwayFrom_subset (u : Pl K) : OperatorsAwayFrom n u ⊆ AutomorphicRepComparison.ScalarSubquotient.Ops K n := by
  rintro _ (h | h | h | h | ⟨x, a, -, rfl⟩)
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))),
    .inr (.inr (.inr (.inr ⟨x.2, by rw [show x = (1, x.2) from Prod.ext a rfl]⟩)))]
theorem operatorsAwayFrom_comm {u : Pl K} {A} (h : A ∈ OperatorsAwayFrom n u) (g) (φ : Fa K n) : A (rt (finitePlaceEmbeddingGL u g) φ) = rt (finitePlaceEmbeddingGL u g) (A φ) := by
  have c : ∀ x : GK K n, x.2 = 1 → x * finitePlaceEmbeddingGL u g = finitePlaceEmbeddingGL u g * x := fun x h => AutomorphicRepComparison.LocalComponent.comm_12 h (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst u g)
  rcases h with ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨w, X, rfl⟩ | ⟨k, -, rfl⟩ | ⟨x, -, b, rfl⟩
  · exact InducedModule.TypeSpaceFiniteDim.lieDeriv_translate_of_commute _ X (fun a => c _ rfl) φ
  · exact InducedModule.TypeSpaceFiniteDim.lieDeriv_translate_of_commute _ X (fun a => c _ rfl) φ
  · exact InducedModule.TypeSpaceFiniteDim.lieDeriv_translate_of_commute _ X (fun a => c _ rfl) φ
  · rw [InducedModule.SphericalLine₃.rt_rt_eq_rt_mul, InducedModule.SphericalLine₃.rt_rt_eq_rt_mul, c _ rfl]
  · rw [InducedModule.SphericalLine₃.rt_rt_eq_rt_mul, InducedModule.SphericalLine₃.rt_rt_eq_rt_mul, InducedModule.SphericalLine₃.finite_place_commute_of_proj_eq_one u g b]
theorem stable_iff_operatorsAwayFrom (u : Pl K) {V : Submodule ℂ (Fa K n)} : IsAdelicLieCompactSubmodule V ↔ Stab (OperatorsAwayFrom n u ∪ Set.range fun g x => localRightTranslationRep u g x) V := by
  refine ⟨fun h φ p A a => ?_, fun h => AutomorphicRepComparison.ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.2 fun φ p A a => ?_⟩
  · rcases a with a | ⟨g, rfl⟩
    exacts [AutomorphicRepComparison.ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.1 h φ p A (operatorsAwayFrom_subset u a), InducedModule.SphericalLine₃.rt_mem_of_stb_of_fst_eq_one h (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst u g) p]
  · rcases a with a | a | a | a | ⟨x, rfl⟩
    · exact h φ p _ (.inl (.inl a))
    · exact h φ p _ (.inl (.inr (.inl a)))
    · exact h φ p _ (.inl (.inr (.inr (.inl a))))
    · exact h φ p _ (.inl (.inr (.inr (.inr (.inl a)))))
    · obtain ⟨x', e, a, b, -⟩ := InducedModule.SphericalLine₃.dec u ((1, x) : GK K n) rfl
      rw [e, ← InducedModule.SphericalLine₃.rt_rt_eq_rt_mul]
      exact h _ (h φ p _ (.inl (.inr (.inr (.inr (.inr ⟨x', a, b, rfl⟩)))))) _ (.inr ⟨_, rfl⟩)
theorem irreducible_iff_operatorsAwayFrom (u : Pl K) {W V : Submodule ℂ (Fa K n)} : IsIrreducibleAdelicSubquotient W V ↔ IsIrreducibleSubquotient (OperatorsAwayFrom n u ∪ Set.range fun g x => localRightTranslationRep u g x) W V := by
  simp only [IsIrreducibleAdelicSubquotient, IsIrreducibleSubquotient, stable_iff_operatorsAwayFrom u]
theorem line_operatorsAwayFrom (u : Pl K) {V : Submodule ℂ (Fa K n)} (h : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) : Line (OperatorsAwayFrom n u) V :=
  fun A a => AutomorphicRepComparison.ScalarSubquotient.line_ops h A (operatorsAwayFrom_subset u a)
def jM (m : Fin r → ℕ) (u : Pl K) : (∀ i, GLv (Fin (m i)) u) →* AdelicLevi K m := MonoidHom.piMap fun _ => finitePlaceEmbeddingGL u
def leviRightTranslation (m : Fin r → ℕ) (u : Pl K) : Representation ℂ (∀ i, GLv (Fin (m i)) u) (AdelicLeviFunction K m) :=
  (InducedModule.IsotypicModuleQuotient.rightRegularFunctionRep₂ (AdelicLevi K m) ℂ).comp (jM m u)
theorem leviRightTranslation_apply (u : Pl K) (y) (Φ : AdelicLeviFunction K m) : leviRightTranslation m u y Φ = rt (jM m u y) Φ := rfl
def IntegralLeviSubgroup₂ (m : Fin r → ℕ) (u : Pl K) : Subgroup (∀ i, GLv (Fin (m i)) u) := Subgroup.pi Set.univ fun i => SymplecticTransfer.IntegralGLSubgroup u (Fin (m i))
theorem isCompact_KM₂ (m : Fin r → ℕ) (u : Pl K) : IsCompact (IntegralLeviSubgroup₂ m u : Set (∀ i, GLv (Fin (m i)) u)) :=
  isCompact_univ_pi fun _ => SymplecticTransfer.integralGLSubgroup_compact
structure Slots (S : Finset (Pl K)) (M : Submodule ℂ (ArchimedeanGL₃ K n → ℂ)) (Pf : LocalFunctionSpaces S n)
    (B : (ArchimedeanGL₃ K n → ℂ) →ₗ[ℂ] (GLFiniteAdeles K n → ℂ) →ₗ[ℂ] Fa K n) : Prop where
  pre : ∀ F ∈ M, ∀ ξ ∈ Pif Pf, Pre (B F ξ)
  kk : ∀ F ∈ M, ∀ ξ ∈ Pif Pf, ∀ κ ∈ ArchimedeanMaximalCompactGL K n, B (rt κ F) ξ = rt ((κ, 1) : GK K n) (B F ξ)
  lie : AtI (K := K) (n := n) fun _ _ j => ∀ X, ∀ F ∈ M, ∀ ξ ∈ Pif Pf,
    B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ = lieDerivativeAlong j X (B F ξ)
  fin : ∀ F ∈ M, ∀ ξ ∈ Pif Pf, ∀ h ∈ FiniteAdelicGLAwayFrom S n, B F (rt h ξ) = rt ((1, h) : GK K n) (B F ξ)
  ne : ∃ F ∈ M, ∃ ξ ∈ Pif Pf, B F ξ ≠ 0
def Rcf (W V : Submodule ℂ (Fa K n)) (v : Pl K) {Y : Type} [AddCommGroup Y] [Module ℂ Y] (P : Submodule ℂ (GLv (Fin n) v → Y)) : Prop :=
  ∃ α : (GLv (Fin n) v → Y) →ₗ[ℂ] Fa K n, (∀ F ∈ P, α F ∈ V ∧ ∀ g, α (rt g F) = rt (finitePlaceEmbeddingGL v g) (α F)) ∧ ∃ F ∈ P, α F ∉ W
end defs
def CuspidalAveraging : Prop := AutomorphicRepComparison.All fun K _ _ n => ∀ (π : Cusp K (Fin n)) (u : Pl K), (π.loc u).Sph →
  (∀ L : Subgroup (GLv (Fin n) u), IsOpen (L : Set (GLv (Fin n) u)) → ∃ s : Finset (GLv (Fin n) u), ∀ φ ∈ AutomorphicRepComparison.fin π,
    (∀ l ∈ L, rt (finitePlaceEmbeddingGL u l) φ = φ) → (∀ x ∈ s, av (localRightTranslationRep u) (C := SymplecticTransfer.IntegralGLSubgroup u (Fin n)) SymplecticTransfer.integralGLSubgroup_compact (rt (finitePlaceEmbeddingGL u x) φ) = 0) → φ = 0) ∧
  ∀ x, ∃ c : ℂ, ∀ φ ∈ AutomorphicRepComparison.fin π, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), rt (finitePlaceEmbeddingGL u k) φ = φ) →
    av (localRightTranslationRep u) (C := SymplecticTransfer.IntegralGLSubgroup u (Fin n)) SymplecticTransfer.integralGLSubgroup_compact (rt (finitePlaceEmbeddingGL u x) φ) = c • φ
def CuspidalAveragingOfFiniteDim : Prop := IdempotentOperatorsFiniteSpan → CuspidalAveraging
def TensorAveraging : Prop := InducedModule.ForAllCuspidalTuples fun K _ _ r m h π => ∀ u : Pl K, finiteVectorTensor π ≤ SmV (leviRightTranslation m u) ∧ Inv (leviRightTranslation m u) (finiteVectorTensor π) ∧
  ((∀ i, ((π i).loc u).Sph) →
    (∀ L : ∀ i, Subgroup (GLv (Fin (m i)) u), (∀ i, IsOpen (L i : Set (GLv (Fin (m i)) u))) →
      ∃ s : ∀ i, Finset (GLv (Fin (m i)) u), ∀ Φ ∈ finiteVectorTensor π, (∀ i, ∀ l ∈ L i, leviRightTranslation m u (Pi.mulSingle i l) Φ = Φ) →
        (∀ y, (∀ i, y i ∈ s i) → av (leviRightTranslation m u) (isCompact_KM₂ m u) (leviRightTranslation m u y Φ) = 0) → Φ = 0) ∧
    ∀ y, ∃ c : ℂ, ∀ Φ ∈ finiteVectorTensor π, (∀ k ∈ IntegralLeviSubgroup₂ m u, leviRightTranslation m u k Φ = Φ) → av (leviRightTranslation m u) (isCompact_KM₂ m u) (leviRightTranslation m u y Φ) = c • Φ)
def TensorAveragingOfProductCuspidal : Prop := ProductAveraging → CuspidalAveraging → TensorAveraging
def Beta : Prop := InducedModule.ForAllCuspidalTuples fun K _ _ r m h π => ∀ u : Pl K, ∃ β : Fa K (∑ i, m i) →ₗ[ℂ] Fa K (∑ i, m i), ∀ f ∈ globalInducedModule π,
  β f ∈ globalInducedModule π ∧ (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (∑ i, m i)), rt (finitePlaceEmbeddingGL u k) (β f) = β f) ∧ (∀ A ∈ OperatorsAwayFrom (∑ i, m i) u, β (A f) = A (β f)) ∧
  ∀ k ∈ StandardMaximalCompactAdelic K (∑ i, m i), finitePlaceProjection u k = 1 → slc (rt k (β f)) = av (leviRightTranslation m u) (isCompact_KM₂ m u) (slc (rt k f))
def BetaOfTensorAveraging : Prop := TensorAveraging → Beta
def SphericalReplacementOfAbstract : Prop := IdempotentOperatorsFiniteSpan → AbstractComponentReplacement → TensorAveraging → Beta → SphericalComponentReplacement
def SmoothOfClosedUnderRightDerivs : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (𝓕 : Submodule ℂ (Fa K n)), (∀ φ ∈ 𝓕, Continuous φ) →
  (InducedModule.AtInfinitePlacesWithProjection (K := K) fun 𝕜 _ J R => ∀ φ ∈ 𝓕, (∀ X, lieDerivativeAlong (J n) X φ ∈ 𝓕 ∧
      ∀ g, HasDerivAt (fun t : ℝ => φ (g * J n (matrixExpGL X t))) (lieDerivativeAlong (J n) X φ g) 0) ∧
    ∃ l : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Fa K n, ∀ X, lieDerivativeAlong (J n) X φ = l X) → ∀ φ ∈ 𝓕, RankinSelbergTheory.Sm φ
def SlotEx : Prop := ∀ (k : Fld) [NumberField k] (N : ℕ) (S : Finset (AutomorphicTensorProduct.Pl k)) (Pf : LocalFunctionSpaces S N) 𝒲 T
  (P : RP k → Submodule ℂ (GL (Fin N) ℝ → ℂ)) (Q : CP k → Submodule ℂ (GL (Fin N) ℂ → ℂ)) J,
  (∀ w, IsGK (P w)) → (∀ w, IsGK (Q w)) → LocFam Pf → EquivariantAutomorphicBilinearMap S 𝒲 Pf T → JMap (ArchimedeanTensorSubmodule P Q) 𝒲 J → ∃ B, Slots S (ArchimedeanTensorSubmodule P Q) Pf B
def AsSl : Prop := SmoothOfClosedUnderRightDerivs → SlotEx
def ExistsIrreducibleSlotQuotient : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (S : Finset (Pl K)) (Pf : LocalFunctionSpaces S N)
  (P : RP K → Submodule ℂ (GL (Fin N) ℝ → ℂ)) (Q : CP K → Submodule ℂ (GL (Fin N) ℂ → ℂ)) B,
  (∀ w, IsGK (P w) ∧ IsFinitelyGeneratedGK (P w) ∧ ∀ z, ∃ c : ℂ, ∀ f ∈ P w, capelli (.id _) z f = c • f) →
  (∀ w, IsGK (Q w) ∧ IsFinitelyGeneratedGK (Q w) ∧ ∀ z, ∃ c c' : ℂ, ∀ f ∈ Q w, capelli (.id _) z f = c • f ∧ capelli (cj N) z f = c' • f) →
  LocFam Pf → (∀ v, ∃ s : Set _, s.Finite ∧ GenBy (Pf v) s) → Slots S (ArchimedeanTensorSubmodule P Q) Pf B →
  ∃ W V : Submodule ℂ (Fa K N), IsRep W V ∧ (∀ w, SubquotientReceivesModule W V (jR w) (P w)) ∧ (∀ w, SubquotientReceivesModule W V (jC w) (Q w)) ∧
    ∀ v : SymplecticTransfer.Pf K S, Rcf W V v.1 (Pf v)
def LocalComponentIsQuotientOfInduced : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (W V : Submodule ℂ (Fa K N)) (v : Pl K) (β : SymplecticTransfer.Blocks N)
  (Δ : ∀ i, Rp (GLv (β.B i) v)), (∀ i, (Δ i).Good) → IsIrreducibleAdelicSubquotient W V → (∀ φ ∈ V, Fin' φ) → Rcf W V v (ParabolicInducedSpace β Δ 0) →
  ∃ ρ : Rp (GLv (Fin N) v), ρ.Good ∧ IsSubquotientLocalComponent W V v ρ.π ∧ Quo (ParabolicInducedSpace β Δ 0) ρ
def LanglandsQuotientProperties : Prop := SupercuspidalCorrespondenceExists → ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) x.v)), IsLanglandsType β Δ →
  (∀ i, (Δ i).Good) ∧ ∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → Quo (ParabolicInducedSpace β Δ 0) ρ → rec' x _ ρ = ∑ i, rec' x _ (Δ i)
def AsEx : Prop := SlotEx → ExistsIrreducibleSlotQuotient → LocalComponentIsQuotientOfInduced → LanglandsQuotientProperties → ExactU
end FontaineMazurTheory
