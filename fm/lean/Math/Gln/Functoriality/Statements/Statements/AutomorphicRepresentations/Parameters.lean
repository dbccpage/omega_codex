import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Functoriality
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.Statements.ArchimedeanParameters.CharacterDefs
import Gln.Functoriality.Statements.Statements.AdmissibleFields.ComplexPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison)
open CharactersWithLocalConditions (Fld Gal)
open LocalCorrespondence (lf)
open AutomorphicComparison (Rp GLv)
open WeilDeligneDictionary (FinPar ptOf ForAllNumberFieldModels IsGaloisRepTransport)
open ArchimedeanWeilGroup (Cls trR trC RealParameter₃ ComplexParameter₄ IsStandardRealParameter IsStandardComplexParameter)
open AdmissibleField.In (atEm cjC IndFin IndInf ResFin ResInf IsArtinInfiniteComponent)
section defs
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {n : ℕ}
def famC (π : Cusp k (Fin n)) : TotallyRealAndCMFunctoriality.Fam k := ⟨fun v => π.par (WeilDeligneTheory.ptV k v), π.parR, π.parC⟩
def sumParameterFamily {r : ℕ} (φ : Fin r → TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam k := ⟨fun v => ∑ i, (φ i).fin v, fun w => ∑ i, (φ i).re w, fun w => ∑ i, (φ i).co w⟩
def InfPar (t : k →+* ℂ) {Γ : Subgroup (Quaternion ℝ)ˣ} (a : Representation ℂ Γ (Fin n → ℂ)) (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop :=
  (∀ h : (InfinitePlace.mk t).IsReal, Cls a (trR (φ.re ⟨_, h⟩))) ∧ (¬ (InfinitePlace.mk t).IsReal → Cls a (trC (atEm φ t)))
def FamPar (σ : k ≃+* K) (ψ : Fam K n) (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop :=
  (∀ v, FinPar σ v (ψ.fin v) (φ.fin (plE σ v))) ∧ ∀ τ, InfPar (τ.comp σ.toRingHom) (ψ.inf τ) φ
def atK (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) (τ : K →+* ℂ) : ComplexParameter₄ :=
  if h : (InfinitePlace.mk τ).IsReal then restrictRealParameterToComplex (re ⟨_, h⟩) else
  if τ = (InfinitePlace.mk τ).embedding then co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else cjC (co ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩)
def MatchI (σ : k ≃+* K) (φ : TotallyRealAndCMFunctoriality.Fam k) (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) : Prop :=
  (∀ (w : RP K) (w' : RP k), w.1.comap σ.toRingHom = w'.1 → φ.re w' = re w) ∧ ∀ τ, atEm φ (τ.comp σ.toRingHom) = atK re co τ
def StdAt (W V : Submodule ℂ (Fa K n)) (w : InfinitePlace K) (re : RP K → RealParameter₃) (co : CP K → ComplexParameter₄) : Prop :=
  (∀ h : w.IsReal, IsStandardRealParameter (SubquotientReceivesModule W V (jR ⟨w, h⟩)) (re ⟨w, h⟩)) ∧ ∀ h : w.IsComplex, IsStandardComplexParameter (SubquotientReceivesModule W V (jC ⟨w, h⟩)) (co ⟨w, h⟩)
def HasDeterminantExponent (π : Cusp K (Fin n)) (x : ℝ) : Prop := (π.twAbs (-x : ℝ)).Unitary
def IsSumOfCuspidalParameters (ψ : TotallyRealAndCMFunctoriality.Fam k) (N : ℕ) (u : Set ℝ) : Prop := ∃ (r : ℕ) (m : Fin r → ℕ) (ρ : ∀ i, Cusp k (Fin (m i))) (y : Fin r → ℝ),
  N = ∑ i, m i ∧ (∀ i, 0 < m i ∧ HasDeterminantExponent (ρ i) (y i) ∧ y i ∈ u) ∧ ψ = sumParameterFamily fun i => famC (ρ i)
def IsTemperedFamily (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop := (∀ v, ∀ a ∈ φ.fin v, a.2 = 0) ∧ (∀ w, ∀ a ∈ φ.re w, a.2 = 0) ∧ ∀ w, ∀ a ∈ φ.co w, a.2.re = 0
def IsSymmetricPowerFamily (j : ℕ) (φ ψ : TotallyRealAndCMFunctoriality.Fam k) : Prop := (∀ v, TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace (WeilDeligneTheory.ptV k v) j (φ.fin v) (ψ.fin v)) ∧
  (∀ w, TotallyRealAndCMFunctoriality.IsSymPowerRealPlace j (φ.re w) (ψ.re w)) ∧ ∀ w, AdmissibleField.In.IsSymC j (φ.co w) (ψ.co w)
def IsArtinFamily {N : ℕ} (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (φ : TotallyRealAndCMFunctoriality.Fam k) : Prop :=
  ∀ v, ∃ V : WeilDeligneTheory.WeilDeligneRep₂ k (WeilDeligneTheory.ptV k v).P ℂ N, V.N = 0 ∧ (∀ w (g : Gal k), (g : CharactersWithLocalConditions.G) = w.1 → V.ρ w = ρ g) ∧ φ.fin v = V.par
end defs
def IEx : Prop := ∀ (k : Fld) [NumberField k] (K : Type) [Field K] (τ : K →+* ℂ) (t : k →+* ℂ) (n : ℕ) (φ : TotallyRealAndCMFunctoriality.Fam k),
  (ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk t).IsReal) →
  ((atEm φ t).card = n → ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), InfPar t a φ) ∧
  ∀ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), InfPar t a φ → (∀ b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ),
    InfPar t b φ ↔ Nonempty (a.Equiv b)) ∧ (∀ x, HasExponentRealPart a x ↔ ∀ p ∈ atEm φ t, p.2.re = x) ∧
    ∀ b l s, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l s → atEm φ t = Finset.univ.val.map fun i => (l i, s i)
def ITr : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (π' : Cusp k (Fin n)) (π : Cusp K (Fin n)), IsConj σ π' π →
  MatchI σ (famC π') π.parR π.parC ∧ ∀ t, (atEm (famC π') t).card = n
def ArchimedeanStandardModuleCompat : Prop := E0 → E2 → ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (ρ : Rep K n) W V φ re co τ a, IsAdelicModelComparison e →
  ρ.W = pl e W → ρ.V = pl e V → MatchI σ φ re co → InfPar (τ.comp σ.toRingHom) a φ → StdAt W V (.mk τ) re co → ρ.RecAt τ a
def IRec : Prop := E0 → E2 → FiniteVectorModuleTransfer → ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (ρ : Rep K n) π π' τ a, 0 < n → IsAdelicModelComparison e →
  IsFiniteVectorModuleOf e ρ π → IsConj σ π' π → (ρ.RecAt τ a ↔ InfPar (τ.comp σ.toRingHom) a (famC π'))
def ArchimedeanLocalParameterCompat : Prop := ForAllNumberFieldModels fun k _ K _ _ σ => ∀ τ : K →+* ℂ,
  (∀ r (m : Fin r → ℕ) n (a : ∀ i, Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin (m i) → ℂ)) (b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) φ,
    (∀ i, InfPar (τ.comp σ.toRingHom) (a i) (φ i)) →
    (InfPar (τ.comp σ.toRingHom) b (sumParameterFamily φ) ↔ Nonempty (b.Equiv (Representation.directSum a)))) ∧
  (∀ n n' l (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (a' : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n' → ℂ))
    (b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin l → ℂ)) φ φ' ψ, InfPar (τ.comp σ.toRingHom) a φ → InfPar (τ.comp σ.toRingHom) a' φ' →
    InfPar (τ.comp σ.toRingHom) b ψ → AdmissibleField.In.IsTensorFamily₂ φ φ' ψ → Nonempty (b.Equiv (a.tprod a'))) ∧
  ∀ j (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 2 → ℂ)) (b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin (j + 1) → ℂ)) φ ψ,
    InfPar (τ.comp σ.toRingHom) a φ → InfPar (τ.comp σ.toRingHom) b ψ → IsSymmetricPowerFamily j φ ψ → ArchimedeanLanglandsParameter.IsSym j a b
def ArchimedeanRestrictionCompat : Prop := WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => ∀ n (φ : Fam F n) (ψ : Fam K n) φ' ψ', FamPar s φ φ' → FamPar σ ψ ψ' →
  ResInf h φ' ψ' → ∀ τ, Nonempty ((ψ.inf τ).Equiv ((φ.inf (τ.comp (algebraMap F K))).comp (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le rfl))))
def ArchimedeanInductionCompat : Prop := WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => ∀ n l (φ : Fam K n) (ψ : Fam F l) φ' ψ', FamPar σ φ φ' → FamPar s ψ ψ' →
  IndInf h φ' ψ' → ∀ (τ : F →+* ℂ) (t : {w : InfinitePlace K // w.comap (algebraMap F K) = .mk τ} → K →+* ℂ)
    (h : ∀ w, (t w).comp (algebraMap F K) = τ), (∀ w, InfinitePlace.mk (t w) = w.1) → Nonempty ((ψ.inf τ).Equiv
      (Representation.directSum fun w => Representation.coind (Subgroup.inclusion (ArchimedeanLanglandsParameter.W_le (h w))) (φ.inf (t w))))
def GaloisArchimedeanArtinCompat : Prop := ForAllNumberFieldModels fun k _ F _ _ σ => ∀ N r j (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (φ : Fam F N) φ', IsGaloisRepTransport σ j r ρ → FamPar σ φ φ' →
  IsArtinInfiniteComponent ρ φ' → ∀ θ : AlgebraicClosure F →+* ℂ, ∃ X : GL (Fin N) ℂ, ∀ (w : ArchimedeanLanglandsParameter.W (θ.comp (algebraMap F _))) g,
    (∀ y, (θ (g y) : Quaternion ℝ) * w.1.val = w.1.val * θ y) → ∀ z, φ.inf _ w (X.val *ᵥ z) = X.val *ᵥ (r g).val *ᵥ z
structure ArchimedeanDictionary : Prop where
  ex : IEx
  tr : ITr
  std : ArchimedeanStandardModuleCompat
  rc : IRec
  lc : ArchimedeanLocalParameterCompat
  res : ArchimedeanRestrictionCompat
  ind : ArchimedeanInductionCompat
  gal : GaloisArchimedeanArtinCompat
def ExtendsToCompletion {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (v : Pl K)
    (c : (ptOf σ v).K ≃+* (lf v).K) : Prop := AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c ∧ ∀ a : (ptOf σ v).k, ∀ b : k, (a : CharactersWithLocalConditions.Qb) = b →
      c (algebraMap _ _ a) = algebraMap K (lf v).K (σ b)
def CompletionExtensionClauses : Prop := (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ForAllNumberFieldModels fun k _ K _ _ σ => ∀ v, (∃ c, ExtendsToCompletion σ v c) ∧ ∀ c n (τ : LocalCorrespondence.Irr (lf v) n),
    ExtendsToCompletion σ v c → FinPar σ v (r _ _ τ) (rec' (ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c τ.rp))) ∧
  (ForAllNumberFieldModels fun k _ K _ _ σ => ∀ v n (V : LocalCorrespondence.WD (lf v) n) φ t, FinPar σ v V φ → V.IsEssentiallyDiscreteParameter t → ∃ a, φ = {(a, t)}) ∧
  ∀ (x : LocalCorrespondence.LF) n, (∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → ∃ τ : LocalCorrespondence.Irr x n, τ.rp = ρ) ∧ ∀ τ : LocalCorrespondence.Irr x n, τ.rp.Good
section
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp K (Fin (m i)))
  (V₀ V₁ : Submodule ℂ (Fa K (∑ i, m i)))
def FinitePlaceQuotientCondition : Prop := ∀ (k : Fld) [NumberField k] (σ : k ≃+* K) (π' : ∀ i, Cusp k (Fin (m i))) v c,
  (∀ i, IsConj σ (π' i) (π i)) → ExtendsToCompletion σ v c → ∃ ρ : Rp (GLv (Fin (∑ i, m i)) v), ρ.Good ∧ IsSubquotientLocalComponent V₀ V₁ v ρ.π ∧
    rec' (ptOf σ v) _ (AutomorphicRepresentationsGL.Ld.pull c ρ) = ∑ i, (π' i).par (ptOf σ v)
def InfinitePlaceQuotientCondition (w : InfinitePlace K) : Prop := StdAt V₀ V₁ w (fun w => ∑ i, (π i).parR w) fun w => ∑ i, (π i).parC w
def InfinityQuotientOfConstantRealPart : Prop := ∀ (τ : K →+* ℂ) (y : ℝ),
  (∀ p ∈ atK (fun w => ∑ i, (π i).parR w) (fun w => ∑ i, (π i).parC w) τ, p.2.re = y) → InfinitePlaceQuotientCondition π V₀ V₁ (.mk τ)
end
def ExQ (P : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ), (∀ i, Cusp K (Fin (m i))) →
    Submodule ℂ (Fa K (∑ i, m i)) → Submodule ℂ (Fa K (∑ i, m i)) → Prop) : Prop :=
  SupercuspidalCorrespondenceExists → ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) (x : Fin r → ℝ),
    (∀ i, 0 < m i ∧ HasDeterminantExponent (π i) (x i)) → Antitone x → ∃ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ ∧ (∀ f, f ∈ V₁ ↔ InIndI π f) ∧ P K r m π V₀ V₁
def LanglandsQuotientFinitePlaces : Prop := ExQ fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁
def LanglandsQuotientConstantRealPart : Prop := ExQ fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁ ∧ InfinityQuotientOfConstantRealPart π V₀ V₁
def LanglandsQuotientAllPlaces : Prop := ExQ fun _ _ _ _ _ π V₀ V₁ => FinitePlaceQuotientCondition π V₀ V₁ ∧ ∀ w, InfinitePlaceQuotientCondition π V₀ V₁ w
def L2I : Prop := SupercuspidalCorrespondenceExists → ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))) (x : ℝ) V₀ V₁,
  (∀ i, 0 < m i ∧ HasDeterminantExponent (π i) x) → IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → FinitePlaceQuotientCondition π V₀ V₁
end AutomorphicRepComparison
