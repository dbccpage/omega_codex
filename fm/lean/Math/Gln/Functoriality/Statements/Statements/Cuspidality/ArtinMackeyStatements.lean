import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
section
variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [NumberField L] [Algebra F L]
def FrobOver (v : Pl F) (σ : Gal(L/F)) : Prop := ∃ w : Pl L, w.under (𝓞 F) = v ∧
  ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ w.asIdeal
variable {L}
def MatchesFrobeniusPowers (θ : Gal(L/F) → ℂ) (b : Fam F) : Prop :=
  ∀ᶠ v in cofinite, ∀ σ, FrobOver L v σ → ∀ k : ℕ, θ (σ ^ k) = ((b v).map (· ^ k)).sum
def trc {G : Type} [Group G] {N : ℕ} (ρ : G →* GL (Fin N) ℂ) : G → ℂ := fun g => (ρ g).val.trace
def GalSol (b : Fam F) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (N : ℕ)
  (ρ : Gal(L/F) →* GL (Fin N) ℂ), IsGalois F L ∧ Group.IsSolvable Gal(L/F) ∧ MatchesFrobeniusPowers (trc ρ) b
def FinOrd (b : Fam F) : Prop := ∃ N : ℕ, 0 < N ∧ ∀ᶠ v in cofinite, ∀ z ∈ b v, z ^ N = 1
end
def ForAllGaloisExtensions (P : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L], Prop) : Prop :=
  Ext fun F L _ _ _ _ _ => IsGalois F L → P F L
def Tower (P : ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L], Prop) : Prop :=
  ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L], P F K L
def FiniteGaloisCharacterReciprocity : Prop := ForAllGaloisExtensions fun F L _ _ _ _ _ => ∀ χ : Gal(L/F) →* ℂˣ, ∃ c, IsUnitaryHeckeCharacter₂ c ∧ MatchesFrobeniusPowers (fun g => (χ g : ℂ)) (sing c)
def FiniteOrderCharacterIsGalois : Prop := All fun F _ _ => ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → FinOrd (sing c) →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (χ : Gal(L/F) →* ℂˣ),
    IsAbelianGalois F L ∧ MatchesFrobeniusPowers (fun g => (χ g : ℂ)) (sing c)
structure ClassFunctionMatchingOver (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] : Prop where
  frob : ∀ v : Pl F, ∃ σ : Gal(L/F), FrobOver L v σ
  conj : ∀ᶠ v : Pl F in cofinite, ∀ σ τ : Gal(L/F), FrobOver L v σ → FrobOver L v τ → IsConj σ τ
  uniq : ∀ (θ : Gal(L/F) → ℂ) (b b' : Fam F), MatchesFrobeniusPowers θ b → (MatchesFrobeniusPowers θ b' ↔ Iso b b')
  add : ∀ (θ θ' : Gal(L/F) → ℂ) (b b' : Fam F), MatchesFrobeniusPowers θ b → MatchesFrobeniusPowers θ' b' → MatchesFrobeniusPowers (θ + θ') (b + b')
  mul : ∀ (θ θ' : Gal(L/F) → ℂ) (b b' : Fam F), MatchesFrobeniusPowers θ b → MatchesFrobeniusPowers θ' b' → MatchesFrobeniusPowers (θ * θ') (tensorSatake b b')
  zero : MatchesFrobeniusPowers (0 : Gal(L/F) → ℂ) 0
  one : MatchesFrobeniusPowers (1 : Gal(L/F) → ℂ) triv
  ex : ∀ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ), ∃ b, MatchesFrobeniusPowers (trc ρ) b
  roots : ∀ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (b : Fam F), MatchesFrobeniusPowers (trc ρ) b ↔
    ∀ᶠ v in cofinite, ∀ σ, FrobOver L v σ → b v = (ρ σ).val.charpoly.roots
  du : ∀ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (b : Fam F), MatchesFrobeniusPowers (trc ρ) b →
    MatchesFrobeniusPowers (fun g => trc ρ g⁻¹) (dual b) ∧ Rank b N ∧ FinOrd b
  conjugation₂ : ∀ (θ : Gal(L/F) → ℂ) (b : Fam F), MatchesFrobeniusPowers θ b → ∀ x : Gal(L/F), MatchesFrobeniusPowers (fun g => θ (x * g * x⁻¹)) b
def ClassFunctionMatching : Prop := ForAllGaloisExtensions ClassFunctionMatchingOver
def MatchingFunctoriality : Prop := Tower fun F K L _ _ _ _ _ _ _ _ _ _ => IsGalois F L →
  (∀ (θ : Gal(L/F) → ℂ) (a : Fam F), MatchesFrobeniusPowers θ a → MatchesFrobeniusPowers (fun g : Gal(L/K) => θ (g.restrictScalars F)) (bc K a)) ∧
  (∀ (θ : Gal(L/K) → ℂ) (b : Fam K), (∀ x g, θ (x * g * x⁻¹) = θ g) → MatchesFrobeniusPowers θ b →
    MatchesFrobeniusPowers (fun g : Gal(L/F) => (Module.finrank K L : ℂ)⁻¹ * ∑ x : Gal(L/F), ∑ y : Gal(L/K),
      if y.restrictScalars F = x⁻¹ * g * x then θ y else 0) (automorphicInductionSatake F b)) ∧
  (∀ [Normal F K] (θ : Gal(K/F) → ℂ) (a : Fam F), MatchesFrobeniusPowers θ a ↔ MatchesFrobeniusPowers (fun g : Gal(L/F) => θ (g.restrictNormal K)) a) ∧
  ∀ [Normal F K] (θ θ' : Gal(L/K) → ℂ) (b b' : Fam K) (x : Gal(L/F)),
    (∀ y y' : Gal(L/K), y'.restrictScalars F = x * y.restrictScalars F * x⁻¹ → θ' y = θ y') →
    MatchesFrobeniusPowers θ b → IsGaloisConjugate (x.restrictNormal K) b b' → MatchesFrobeniusPowers θ' b'
def ArtinPoleOrderFormula : Prop := ForAllGaloisExtensions fun F L _ _ _ _ _ => ∀ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (x : Fam F) (m : ℕ),
  MatchesFrobeniusPowers (trc ρ) x → Pole x m → (Nat.card Gal(L/F) : ℂ) * m = ∑ g, trc ρ g
def ArtinGaloisTypePairing : Prop := ForAllGaloisExtensions fun F L _ _ _ _ _ => ∀ (N N' : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (ρ' : Gal(L/F) →* GL (Fin N') ℂ) (a b : Fam F),
  MatchesFrobeniusPowers (trc ρ) a → MatchesFrobeniusPowers (trc ρ') b → Aut a → Aut b → (Nat.card Gal(L/F) : ℂ) * homPoleOrder a b = ∑ g, trc ρ g * trc ρ' g⁻¹
def FiniteGroupCharacterTheory₂ : Prop := ∀ (G : Type) [Group G] [Fintype G] (N : ℕ) (ρ ρ' : G →* GL (Fin N) ℂ),
  ((∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧ 0 < N ↔
    ∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card G) ∧
  (∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card G → ∑ g, trc ρ' g * trc ρ' g⁻¹ = Nat.card G → ∑ g, trc ρ g * trc ρ' g⁻¹ ≠ 0 →
    ∃ X : GL (Fin N) ℂ, ∀ g, X * ρ g = ρ' g * X)
def FiniteLevelGaloisComparison : Prop := All fun F _ _ => ∀ (N : ℕ),
  (∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ, Continuous ρ →
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : NumberField L) (_ : IsGalois F L) (ρ' : Gal(L/F) →* GL (Fin N) ℂ),
      ∀ g, ρ g = ρ' (g.restrictNormal L)) ∧
  ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [Algebra L (AlgebraicClosure F)]
    [IsScalarTower F L (AlgebraicClosure F)] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (ρ' : Gal(L/F) →* GL (Fin N) ℂ),
    (∀ g, ρ g = ρ' (g.restrictNormal L)) → Continuous ρ ∧ ρ.range = ρ'.range ∧ ∀ b, OfGal ρ b ↔ MatchesFrobeniusPowers (trc ρ') b
def InvariantIrreducibleExtends : Prop := ∀ (G H : Type) [Group G] [Finite G] [Group H] (i : H →* G) (N : ℕ) (ρ : H →* GL (Fin N) ℂ),
  Function.Injective i → i.range.Normal → i.range.index.Prime →
  (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) →
  (∀ x : G, ∃ X : GL (Fin N) ℂ, ∀ y y' : H, i y' = x * i y * x⁻¹ → X * ρ y = ρ y' * X) →
  ∃ ρ' : G →* GL (Fin N) ℂ, ∀ y, ρ' (i y) = ρ y
def InducedRepresentationExists : Prop := ∀ (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H] (i : H →* G) (N : ℕ) (ρ : H →* GL (Fin N) ℂ),
  Function.Injective i → ∃ ρ' : G →* GL (Fin (N * i.range.index)) ℂ, ∀ g, trc ρ' g =
    (Nat.card H : ℂ)⁻¹ * ∑ x : G, ∑ y : H, if i y = x⁻¹ * g * x then trc ρ y else 0
def SolubleTowerClosure : Prop := Ext fun F K _ _ _ _ _ => IsGalois F K → Group.IsSolvable Gal(K/F) →
  ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], IsGalois K L → Group.IsSolvable Gal(L/K) →
  ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (_ : Algebra K M) (_ : Algebra L M) (_ : IsScalarTower F K M)
    (_ : IsScalarTower K L M), IsGalois F M ∧ Group.IsSolvable Gal(M/F)
def SolubleGaloisTypeClosure : Prop := (All fun F _ _ => (∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → FinOrd (sing c) → GalSol (sing c)) ∧
    (∀ a b : Fam F, GalSol a → GalSol b → GalSol (tensorSatake a b)) ∧ (∀ a b : Fam F, Iso a b → GalSol a → GalSol b) ∧
    ∀ α β : Pl F → ℂ, GalSol (two α β) →
      ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) ∧ Group.IsSolvable ρ.range) ∧
  Ext fun F K _ _ _ _ _ => IsGalois F K → Group.IsSolvable Gal(K/F) → ∀ b : Fam K, GalSol b → GalSol (automorphicInductionSatake F b)
def StrongArtinSoluble : Prop := Adm fun F _ _ => SolubleTowers.ArtinIf F fun _ ρ => Group.IsSolvable ρ.range
def AdmissibleOfPrimeCyclic : Prop := Ext fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime → SolubleTowers.Admissible F → SolubleTowers.Admissible K
def GaloisTypePrimeDescent : Prop := Ext fun F K _ _ _ _ _ => SolubleTowers.Admissible F → IsGalois F K → (Module.finrank F K).Prime →
  ∀ a : Fam F, IsCuspidalFamily a → IsCuspidalFamily (bc K a) → GalSol (bc K a) → GalSol a
def LocalMackeyFormula : Prop := ∀ (F K K' : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra F K]
  [Algebra F K'], ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (T : Finset ((K →ₐ[F] L) × (K' →ₐ[F] L))),
  IsGalois F L ∧ Nonempty (K →ₐ[F] L) ∧ Nonempty (K' →ₐ[F] L) ∧
  (∀ p : (K →ₐ[F] L) × (K' →ₐ[F] L), ∃! t, t ∈ T ∧ ∃ g : Gal(L/F), g.toAlgHom.comp t.1 = p.1 ∧ g.toAlgHom.comp t.2 = p.2) ∧
  ∀ (M : T → Type) [∀ t, Field (M t)] [∀ t, NumberField (M t)] [∀ t, Algebra F (M t)] (i : ∀ t, K →ₐ[F] M t) (j : ∀ t, K' →ₐ[F] M t)
    (e : ∀ t, M t →ₐ[F] L), (∀ t, (i t).fieldRange ⊔ (j t).fieldRange = ⊤ ∧ (e t).comp (i t) = t.1.1 ∧ (e t).comp (j t) = t.1.2) →
    ∀ (b : Fam K) (b' : Fam K'), Iso (tensorSatake (automorphicInductionSatake F b) (automorphicInductionSatake F b')) (∑ t : T, automorphicInductionSatake F (tensorSatake
      (@bc K _ _ (M t) _ _ (i t).toRingHom.toAlgebra b) (@bc K' _ _ (M t) _ _ (j t).toRingHom.toAlgebra b')))
def BaseChangeInductionTransitive : Prop := Tower fun F K L _ _ _ _ _ _ _ _ _ _ => (∀ a : Fam F, bc L (bc K a) = bc L a) ∧ ∀ b : Fam L, automorphicInductionSatake F (automorphicInductionSatake K b) = automorphicInductionSatake F b
end TransferCuspidality
