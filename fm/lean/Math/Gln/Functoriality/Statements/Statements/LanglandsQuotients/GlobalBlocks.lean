import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SmoothRepresentations
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Classical TensorProduct
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent InIndI Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsSubquotientLocalComponent SubquotientReceivesModule InducedModuleAdmissible)
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.Lr (IsQuasiCharacter₂)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)
section blocks
variable {r : ℕ} {m : Fin r → ℕ}
theorem finSigmaFinEquiv_val (i : Fin r) (a : Fin (m i)) :
    (finSigmaFinEquiv (n := m) ⟨i, a⟩ : ℕ) = ∑ t ∈ Finset.range i, (if h : t < r then m ⟨t, h⟩ else 0) + a := by
  rw [finSigmaFinEquiv_apply, Finset.sum_range]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [dif_pos (t.2.trans i.2)]; rfl
theorem finSigmaFinEquiv_lt_of_lt {i j : Fin r} (h : i < j) (a : Fin (m i)) (b : Fin (m j)) :
    finSigmaFinEquiv (n := m) ⟨i, a⟩ < finSigmaFinEquiv (n := m) ⟨j, b⟩ := by
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  have h1 := Finset.sum_le_sum_of_subset (f := fun t => if h : t < r then m ⟨t, h⟩ else 0)
    (Finset.range_subset_range.2 (Nat.succ_le_of_lt h))
  rw [Finset.sum_range_succ, dif_pos i.2] at h1
  have := a.2
  simp only [Fin.eta] at h1
  omega
abbrev blks (h : ∀ i, 0 < m i) : SymplecticTransfer.Blocks (∑ i, m i) where
  r := r
  blk a := (finSigmaFinEquiv.symm a).1
  mono a b l := by
    obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    simp only [Equiv.symm_apply_apply]
    exact not_lt.1 fun c => (finSigmaFinEquiv_lt_of_lt c b a).not_ge l
  surj i := ⟨finSigmaFinEquiv ⟨i, ⟨0, h i⟩⟩, by simp⟩
def blockOrderIso (h : ∀ i, 0 < m i) (i : Fin r) : Fin (m i) ≃o (blks h).B i :=
  StrictMono.orderIsoOfSurjective (fun a => ⟨finSigmaFinEquiv (n := m) ⟨i, a⟩, by simp⟩)
    (fun a b l => by
      show finSigmaFinEquiv (n := m) ⟨i, a⟩ < finSigmaFinEquiv (n := m) ⟨i, b⟩
      rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]; exact Nat.add_lt_add_left l _)
    (by
      rintro ⟨x, rfl⟩
      exact ⟨(finSigmaFinEquiv.symm x).2, Subtype.ext (finSigmaFinEquiv.apply_symm_apply x)⟩)
theorem ords_val_eq_finSigmaFinEquiv (h : ∀ i, 0 < m i) (i) (a) : (blockOrderIso h i a).1 = finSigmaFinEquiv (n := m) ⟨i, a⟩ := rfl
def leviBlockDiagonalHom {A : Type} [CommRing A] : (∀ i, GL (Fin (m i)) A) →* GL (Fin (∑ i, m i)) A :=
  (Units.map (((Matrix.reindexAlgEquiv A A finSigmaFinEquiv).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun i => Fin (m i)) A)).toMonoidHom)).comp MulEquiv.piUnits.symm.toMonoidHom
end blocks
section defs
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} {m : Fin r → ℕ}
abbrev AdelicLevi (K : Type) [Field K] [NumberField K] (m : Fin r → ℕ) := ∀ i, GK K (m i)
abbrev AdelicLeviFunction (K : Type) [Field K] [NumberField K] (m : Fin r → ℕ) := AdelicLevi K m → ℂ
def adelicBlockDiagonal₂ (y : AdelicLevi K m) : GK K (∑ i, m i) :=
  ((fun w => leviBlockDiagonalHom fun i => (y i).1.1 w, fun w => leviBlockDiagonalHom fun i => (y i).1.2 w), leviBlockDiagonalHom fun i => (y i).2)
def dlt (y : AdelicLevi K m) : ℂ := (∏ i, abI (adelicDet (y i)) ^ rho m i : ℝ)
def slc : Fa K (∑ i, m i) →ₗ[ℂ] AdelicLeviFunction K m where
  toFun f y := (dlt y)⁻¹ * f (adelicBlockDiagonal₂ y)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
variable (π : ∀ i, Cusp K (Fin (m i)))
def finiteVectorTensor : Submodule ℂ (AdelicLeviFunction K m) := prods fun i => (π i).fin
def globalInducedModule : Submodule ℂ (Fa K (∑ i, m i)) := Submodule.span ℂ {f | InIndI π f}
def pRe (w : RP K) : GK K n →* GLn n ℝ := (Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
def complexPlaceProjection (w : CP K) : GK K n →* GLn n ℂ := (Pi.evalMonoidHom _ w).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))
def finitePlaceProjection (v : Pl K) : GK K n →* GLv (Fin n) v := (GeneralLinearGroup.map (ev v)).comp (MonoidHom.snd _ _)
structure PlaceInclusionData {A : Type} [CommRing A] [TopologicalSpace A] (J : ∀ n, GL (Fin n) A →* GK K n) (R : ∀ n, GK K n →* GL (Fin n) A)
    (C : ∀ n, Subgroup (GL (Fin n) A)) : Prop where
  cJ : ∀ n, Continuous (J n)
  cR : ∀ n, Continuous (R n)
  sec : ∀ n a, R n (J n a) = a
  commuteOfEqOne₂ : ∀ n a g, R n g = 1 → J n a * g = g * J n a
  kJ : ∀ n, ∀ a ∈ C n, J n a ∈ StandardMaximalCompactAdelic K n
  kR : ∀ n, ∀ k ∈ StandardMaximalCompactAdelic K n, R n k ∈ C n
  levJ : ∀ r (m : Fin r → ℕ) p (y : ∀ i, GL (Fin (m i)) A), HasLeviBlocks p y → HasAdelicLeviComponent (J _ p) fun i => J _ (y i)
  levR : ∀ r (m : Fin r → ℕ) p (y : AdelicLevi K m), HasAdelicLeviComponent p y → HasLeviBlocks (R _ p) fun i => R _ (y i)
  fin : ∀ n (φ : Fa K n), Fin' φ → Fin' fun g => φ (g * (J n (R n g))⁻¹)
def AtInfinitePlacesWithProjection (Q : ∀ (𝕜 : Type) [RCLike 𝕜], (∀ n, GLn n 𝕜 →* GK K n) → (∀ n, GK K n →* GLn n 𝕜) → Prop) : Prop :=
  (∀ w, Q ℝ (fun _ => jR w) fun _ => pRe w) ∧ ∀ w, Q ℂ (fun _ => jC w) fun _ => complexPlaceProjection w
section ker
variable {A : Type} [CommRing A] (J : ∀ n, GL (Fin n) A →* GK K n) (R : ∀ n, GK K n →* GL (Fin n) A)
def Bic (B : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m) : Prop := (∀ u ∈ finiteVectorTensor π, B u ∈ finiteVectorTensor π) ∧ ∀ D : AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m,
  (∀ u ∈ finiteVectorTensor π, D u ∈ finiteVectorTensor π ∧ ∀ y : AdelicLevi K m, (∀ i, y i ∈ StandardMaximalCompactAdelic K _ ∧ R _ (y i) = 1) → D (rt y u) = rt y (D u)) →
  ∀ u ∈ finiteVectorTensor π, B (D u) = D (B u)
structure Kern (Q : GK K (∑ i, m i) → AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m) : Prop where
  rep : ∃ (s : ℕ) (c : Fin s → Fa K (∑ i, m i)) (B : Fin s → AdelicLeviFunction K m →ₗ[ℂ] AdelicLeviFunction K m),
    (∀ b, Fin' (c b) ∧ (∀ g a, c b (g * J _ a) = c b g) ∧ Bic π R (B b)) ∧ ∀ g, Q g = ∑ b, c b g • B b
  eqv : ∀ κ ∈ StandardMaximalCompactAdelic K _, ∀ y, HasAdelicLeviComponent κ y → R _ κ = 1 → ∀ k ∈ StandardMaximalCompactAdelic K _, ∀ u ∈ finiteVectorTensor π, Q (κ * k) u = rt y (Q k u)
end ker
def locR (h : ∀ i, 0 < m i) (v : Pl K) (i : Fin r) : Rp (GLv ((blks h).B i) v) :=
  reidx (blockOrderIso h i).symm.toEquiv ((π i).loc v)
abbrev localInducedModule (h : ∀ i, 0 < m i) (v : Pl K) := ParabolicInducedSpace (blks h) (locR π h v) 0
def IsFinitePlaceInducedMap (h : ∀ i, 0 < m i) (v : Pl K)
    (α : (GLv (Fin (∑ i, m i)) v → ⨂[ℂ] i, (locR π h v i).Y) →ₗ[ℂ] Fa K (∑ i, m i)) : Prop :=
  ∀ F ∈ localInducedModule π h v, α F ∈ globalInducedModule π ∧ ∀ g, α (rt g F) = rt (finitePlaceEmbeddingGL v g) (α F)
def IsArchimedeanModuleMap {𝕜 : Type} [RCLike 𝕜] (j : GLn n 𝕜 →* GK K n) (P : Submodule ℂ (GLFunction n 𝕜)) (V : Submodule ℂ (Fa K n))
    (T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n) : Prop := ∀ F ∈ P, T F ∈ V ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T (rt k F) = rt (j k) (T F)) ∧
  ∀ X, T (lieDerivativeAlong (.id _) X F) = lieDerivativeAlong j X (T F)
def IsSpannedByArchimedeanImages {𝕜 : Type} [RCLike 𝕜] (j : GLn n 𝕜 →* GK K n) (P : Submodule ℂ (GLFunction n 𝕜)) (V : Submodule ℂ (Fa K n)) : Prop :=
  V ≤ Submodule.span ℂ {φ | ∃ T, IsArchimedeanModuleMap j P V T ∧ φ ∈ P.map T}
def IsSpannedByFinitePlaceImages (h : ∀ i, 0 < m i) (v : Pl K) : Prop := globalInducedModule π ≤ Submodule.span ℂ {φ | ∃ α, IsFinitePlaceInducedMap π h v α ∧ φ ∈ (localInducedModule π h v).map α}
def GenBy {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (P : Submodule ℂ (H → X)) (S : Set (H → X)) : Prop :=
  S ⊆ P ∧ ∀ Q ≤ P, SymplecticTransfer.IsRightInvariantSpace Q → S ⊆ Q → Q = P
def actF {H : Type} [Group H] (x : H →₀ ℂ) (φ : H → ℂ) : H → ℂ := x.sum fun c a => a • rt c φ
end defs
def ForAllCuspidalTuples (P : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ), (∀ i, 0 < m i) → (∀ i, Cusp K (Fin (m i))) → Prop) :
    Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) h π, P K r m h π
def Grp : Prop := ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ),
  (∀ (A : Type) [CommRing A] (y : ∀ i, GL (Fin (m i)) A), HasLeviBlocks (leviBlockDiagonalHom y) y) ∧ (∀ y : AdelicLevi K m, HasAdelicLeviComponent (adelicBlockDiagonal₂ y) y) ∧
  (∀ y y' : AdelicLevi K m, adelicBlockDiagonal₂ (y * y') = adelicBlockDiagonal₂ y * adelicBlockDiagonal₂ y' ∧ dlt (y * y') = dlt y * dlt y' ∧ dlt y ≠ 0) ∧
  adelicBlockDiagonal₂ (1 : AdelicLevi K m) = 1 ∧ Continuous (adelicBlockDiagonal₂ : AdelicLevi K m → _) ∧ Continuous (dlt : AdelicLevi K m → ℂ) ∧
  (∀ (p p' : GK K (∑ i, m i)) y y', HasAdelicLeviComponent p y → HasAdelicLeviComponent p' y' → HasAdelicLeviComponent (p * p') (y * y')) ∧
  (∀ (p : GK K (∑ i, m i)) y, HasAdelicLeviComponent p y → HasAdelicLeviComponent p⁻¹ y⁻¹ ∧ (∀ y', HasAdelicLeviComponent p y' → y = y') ∧
    (p ∈ StandardMaximalCompactAdelic K _ → (∀ i, y i ∈ StandardMaximalCompactAdelic K _) ∧ dlt y = 1)) ∧
  (∀ y : AdelicLevi K m, (∀ i, y i ∈ StandardMaximalCompactAdelic K _) → adelicBlockDiagonal₂ y ∈ StandardMaximalCompactAdelic K _) ∧
  (∀ g : GK K (∑ i, m i), ∃ p y, ∃ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y ∧ g = p * k) ∧
  IsClosed {p : GK K (∑ i, m i) | ∃ y, HasAdelicLeviComponent p y} ∧
  (∃ l : GK K (∑ i, m i) → AdelicLevi K m, ContinuousOn l {p | ∃ y, HasAdelicLeviComponent p y} ∧ ∀ p y, HasAdelicLeviComponent p y → l p = y) ∧
  ∀ n, IsCompact (StandardMaximalCompactAdelic K n : Set (GK K n))
def SmoothKFiniteClosure₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  (∀ φ ψ : Fa K n, Fin' φ → Fin' ψ → Fin' (φ + ψ) ∧ Fin' (φ * ψ)) ∧ (∀ c : ℂ, Fin' fun _ : GK K n => c) ∧
  (∀ φ : Fa K n, Fin' φ → Continuous φ ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K n) φ ∧ (∀ a : GK K n, Fin' fun g : GK K n => φ (a * g)) ∧ (∀ k ∈ StandardMaximalCompactAdelic K n, Fin' (rt k φ)) ∧
    (∀ h, Fin' (rt ((1, h) : GK K n) φ)) ∧ AutomorphicRepComparison.AtI fun _ _ j => ∀ X, Fin' (lieDerivativeAlong j X φ) ∧
      ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0) ∧
  (AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ d : GLFunction n 𝕜, SmoothG d → IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) d → Fin' fun g : GK K n => d (R n g)) ∧
  ∀ (v : Pl K) (d : GLv (Fin n) v → ℂ), SymplecticTransfer.FSmooth d → Fin' fun g : GK K n => d (finitePlaceProjection v g)
def PlaceStructureHolds : Prop := ∀ (K : Type) [Field K] [NumberField K], (AtInfinitePlacesWithProjection (K := K) fun 𝕜 _ J R => PlaceInclusionData J R fun n => UnitaryMaximalCompact 𝕜 (Fin n)) ∧
  ∀ v : Pl K, PlaceInclusionData (fun _ => finitePlaceEmbeddingGL v) (fun _ => finitePlaceProjection v) fun n => SymplecticTransfer.IntegralGLSubgroup v (Fin n)
def InducedModuleBasicProperties : Prop := ForAllCuspidalTuples fun K _ _ r m h π => (∀ f, f ∈ globalInducedModule π ↔ InIndI π f) ∧
  (∀ f ∈ globalInducedModule π, ∀ k ∈ StandardMaximalCompactAdelic K _, rt k f ∈ globalInducedModule π ∧ slc (rt k f) ∈ finiteVectorTensor π ∧ ∀ p y, HasAdelicLeviComponent p y → f (p * k) = dlt y * slc (rt k f) y) ∧
  (∀ f ∈ globalInducedModule π, ∀ p y, HasAdelicLeviComponent p y → ∀ g, f (p * g) = f (adelicBlockDiagonal₂ y * g)) ∧
  (∀ f ∈ globalInducedModule π, (∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = 0) → f = 0) ∧ (∀ f ∈ globalInducedModule π, ∀ g, rt ((1, g) : GK K _) f ∈ globalInducedModule π) ∧
  (∀ u ∈ finiteVectorTensor π, Continuous u ∧ IsRightTranslationFinite {y : AdelicLevi K m | ∀ i, y i ∈ StandardMaximalCompactAdelic K _} u ∧
    ∀ y : AdelicLevi K m, (∀ i, y i ∈ StandardMaximalCompactAdelic K _ ∨ (y i).1 = 1) → rt y u ∈ finiteVectorTensor π)
def InducedBasicsOfKFiniteClosure : Prop := Grp → SmoothKFiniteClosure₂ → InducedModuleBasicProperties
def IndSt : Prop := ForAllCuspidalTuples fun K _ _ r m h π => IsAdelicLieCompactSubmodule (globalInducedModule π)
def AsSt : Prop := Grp → SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → IndSt
def InducedSectionExtension : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ (s : ℕ) (c : Fin s → Fa K (∑ i, m i)) (u : Fin s → AdelicLeviFunction K m),
  (∀ a, Fin' (c a) ∧ u a ∈ finiteVectorTensor π) →
  (∀ κ ∈ StandardMaximalCompactAdelic K _, ∀ y, HasAdelicLeviComponent κ y → ∀ k ∈ StandardMaximalCompactAdelic K _, ∑ a, c a (κ * k) • u a = rt y (∑ a, c a k • u a)) →
  ∃ f ∈ globalInducedModule π, ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = ∑ a, c a k • u a
def AsEx : Prop := Grp → SmoothKFiniteClosure₂ → InducedModuleBasicProperties → InducedSectionExtension
def AveragingAwayFromPlace : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ (A : Type) [CommRing A] [TopologicalSpace A] [T2Space A]
  (J : ∀ n, GL (Fin n) A →* GK K n) R C, PlaceInclusionData J R C → ∀ f ∈ globalInducedModule π,
  ∃ (s : ℕ) (φ : Fin s → Fa K (∑ i, m i)) (Q : Fin s → _), (∀ a, φ a ∈ globalInducedModule π ∧ Kern π J R (Q a)) ∧
    ∀ k ∈ StandardMaximalCompactAdelic K _, slc (rt k f) = ∑ a, Q a k (slc (rt (J _ (R _ k)) (φ a)))
def AveragingImplication : Prop := Grp → SmoothKFiniteClosure₂ → InducedModuleBasicProperties → AveragingAwayFromPlace
def FinitePlaceSpanning : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ v, IsSpannedByFinitePlaceImages π h v
def AsFs : Prop := Grp → SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → InducedSectionExtension → AveragingAwayFromPlace → FinitePlaceSpanning
def InfinitePlaceSpanning : Prop := ForAllCuspidalTuples fun K _ _ r m h π => AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∀ P : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜),
  (∀ i, IsGK (P i) ∧ Maps (J _) (P i) (π i).1) → IsSpannedByArchimedeanImages (J _) (InducedFromLeviSubmodule (β := blks h) (blockOrderIso h) (tn (β := blks h) P)) (globalInducedModule π)
def AsIs : Prop := Grp → SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → IndSt → InducedSectionExtension → AveragingAwayFromPlace → InfinitePlaceSpanning
def Proj : Prop := ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (C : Subgroup H)
  (I : Submodule ℂ (H → ℂ)), IsCompact (C : Set H) → (∀ φ ∈ I, Continuous φ ∧ IsRightTranslationFinite C φ ∧ ∀ c ∈ C, rt c φ ∈ I) → ∀ f ∈ I,
  ∃ e : (H → ℂ) →ₗ[ℂ] (H → ℂ), e f = f ∧ (∀ φ ∈ I, e φ ∈ I) ∧
    (∀ D : (H → ℂ) →ₗ[ℂ] (H → ℂ), (∀ φ ∈ I, D φ ∈ I ∧ ∀ c ∈ C, D (rt c φ) = rt c (D φ)) → ∀ φ ∈ I, e (D φ) = D (e φ)) ∧
    ∀ x : H →₀ ℂ, (∀ c ∈ x.support, c ∈ C) → (∀ c ∈ C, actF x (rt c f) = 0) → ∀ φ ∈ I, actF x (e φ) = 0
def InducedHasIrreducibleQuotient : Prop := ForAllCuspidalTuples fun K _ _ r m h π => globalInducedModule π ≠ ⊥ →
  (∀ v, IsSpannedByFinitePlaceImages π h v ∧ ∃ S : Set _, S.Finite ∧ GenBy (localInducedModule π h v) S) →
  (∀ᶠ v in cofinite, GenBy (localInducedModule π h v) {F | F ∈ localInducedModule π h v ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, rt k F = F}) →
  (AtInfinitePlacesWithProjection fun 𝕜 _ J R => ∃ P, IsGK P ∧ IsFinitelyGeneratedGK P ∧ IsSpannedByArchimedeanImages (J _) P (globalInducedModule π)) → ∃ V₀, IsIrreducibleAdelicSubquotient V₀ (globalInducedModule π)
def MaximalQuotientImplication : Prop := Grp → SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → IndSt → Proj → InducedModuleAdmissible → InducedHasIrreducibleQuotient
def LocFin : Prop := ForAllCuspidalTuples fun K _ _ r m h π => ∀ v V₀ V₁, IsSpannedByFinitePlaceImages π h v → IsIrreducibleAdelicSubquotient V₀ V₁ → V₁ ≤ globalInducedModule π →
  ∃ ρ : Rp (GLv (Fin (∑ i, m i)) v), ρ.Good ∧ IsSubquotientLocalComponent V₀ V₁ v ρ.π ∧ IsSubquotientRep (localInducedModule π h v) ρ ∧ (V₁ = globalInducedModule π → Quo (localInducedModule π h v) ρ)
def LocalFiniteImplication : Prop := SmoothKFiniteClosure₂ → PlaceStructureHolds → InducedModuleBasicProperties → LocFin
def FgFin : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Pl K) (n : ℕ) (β : SymplecticTransfer.Blocks n) (ρ : ∀ i, Rp (GLv (β.B i) v)),
  (∀ i, (ρ i).Good) → (∃ S : Set _, S.Finite ∧ GenBy (ParabolicInducedSpace β ρ 0) S) ∧
    ((∀ τ : Rp (GLv (Fin n) v), τ.Good → Quo (ParabolicInducedSpace β ρ 0) τ → τ.Sph) →
      GenBy (ParabolicInducedSpace β ρ 0) {F | F ∈ ParabolicInducedSpace β ρ 0 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, rt k F = F})
def FinitePlaceLanglandsQuotient : Prop := WeilGroupTheorems → LocalGLRepresentationTheorems → ∀ (x : WeilDeligneTheory.Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (ρ : ∀ i, Rp (GLv (β.B i) x.v)),
  (∀ i, (ρ i).Good ∧ SymmetricPowerDeduction.Loc.Unlinked (rec' x _ (ρ i))) →
  (∀ i j, i < j → ∀ a ∈ rec' x _ (ρ i), ∀ b ∈ rec' x _ (ρ j), ¬ SymmetricPowerDeduction.Loc.ZelevinskySegmentPrecedes (l := WeilDeligneTheory.locOf x) a b) →
  ∀ τ : Rp (GLv (Fin n) x.v), τ.Good → Quo (ParabolicInducedSpace β ρ 0) τ → rec' x _ τ = ∑ i, rec' x _ (ρ i)
end InducedModule
