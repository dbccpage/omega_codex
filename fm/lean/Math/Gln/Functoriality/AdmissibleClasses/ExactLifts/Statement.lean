import Gln.Functoriality.TensorProducts.Assembly.MainWeakLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Gln.Functoriality.AdmissibleClasses.ExactLifts.Defs
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (WhittakerFamily)
open CyclicBaseChange.C (ArchEntireContinuation IAb OrderLeInCriticalStrip)
open SolubleTowers.N (wS IndS CharacterSystemRestriction IsExactInduction IsExactBaseChange₂ AIx BCx)
open AdmissibleField.In (isobaricFamily ResInf)
structure Cls (𝒞 : Fld → Prop) : Prop where
  up : ∀ (k K : Fld) [NumberField k] (n : ℕ), 𝒞 k → SolubleTowers.PrimeCyclicTowerLe n k K → 𝒞 K
  tp : ∀ (k : Fld) [NumberField k], 𝒞 k → SolubleTowers.N.TPx k
  span : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ P hP, LocalLanglandsCorrespondence.Span (LocalLanglandsCorrespondence.Fam k P hP)
  isobaricMultisetCondition : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ (A : Isob k) (R R' : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver k)),
    LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR R P - LocalLanglandsCorrespondence.RR R' P) → ∀ P, P.IsMaximal → wS A P + LocalLanglandsCorrespondence.RR R' P = LocalLanglandsCorrespondence.RR R P
  xc : Cyc fun k k' _ _ _ _ _ _ C => 𝒞 k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
    (WBC C.le A A' → IsExactBaseChange₂ k' A A') ∧ (IsWeakAutomorphicInduction C.le A' A → IsExactInduction k A' A)
  tmp : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ σ : CF k, σ.f.Unitary → (∃ u, Cu (localComponentClass σ.f u)) → ∀ v, ∀ a ∈ σ.f.par (ptV k v), a.2 = 0
def ClsAdm : Prop := UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → Cls SolubleTowers.Adm
variable (𝒞 : Fld → Prop)
def WeakAutomorphicInductionBase : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => 𝒞 F → ∀ (m : ℕ) (hm : 2 ≤ m), m.Coprime 30 →
  ∃ (N : Fld) (_ : NumberField N) (Z : Finset (AutomorphicTensorProduct.Pl Q0)), GalOver F N ∧
    ∀ (k K' L' : Fld) [NumberField k] [NumberField K'] [NumberField L'] (h : F ≤ k) (a : k ≤ K') (b : k ≤ L') (n : ℕ),
      SolubleTowers.PrimeCyclicTowerLe n F k → IsTotallyComplex k → K' = K ⊔ k → L' = L ⊔ k → (∀ P hP, (PolarisedDeformation.pt Q0 P hP).v ∈ Z → Dec P ⊓ Gal k ≤ Gal N) →
      TypedCuspidalWeakInduction a L' m (by omega) Z fun σ => ∀ w, SplitIn b (und a w) ∨ (σ.loc w).Sph
def A5F : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => GalOver F L ∧ F.relfinrank K = 12 ∧ F.relfinrank L = 60 ∧
  (∃ s σ η, CycExt K L 5 s σ η) ∧ ∀ (k : Fld) [NumberField k] (n : ℕ), SolubleTowers.PrimeCyclicTowerLe n F k →
    (∀ g ∈ Gal F, ∃ a ∈ Gal L, a⁻¹ * g ∈ Gal k) ∧ ∃ Y : A5 k (K ⊔ k) (L ⊔ k), Y.c = X.c ∧
      ∀ (g : Gal k) (g' : Gal F), (g : G) = g' → Y.φ g = X.φ g'
def RegularInductionAutomorphic : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => 𝒞 F → ∀ (E : Fld) [NumberField E] (h : F ≤ E), E ≤ L →
  ∃ R : Isob F, AutomorphicTensorProduct.Unit R ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric (Hecke.one E)) R
section
variable {k : Fld} [NumberField k] {n : ℕ}
def AreRegularTameCharacters {x : Pt} (lam : Fin n → Chr x) : Prop := (∀ j, Tame (lam j)) ∧ ∀ i j, EqU (lam i) (lam j) → i = j
def PrincipalSeriesInertialSupport (ρ : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (lam : Fin n → Chr (ptV k v)) (l : ℂ) : Prop := ∃ μ : Fin n → Chr (ptV k v),
  (∀ j, Continuous (μ j) ∧ EqU (μ j) (lam j)) ∧ supp (localComponentClass ρ v) = (Finset.univ.val.map fun j => ch (μ j)) ∧
    l = ∏ j, (μ j (SymplecticTransfer.unif v) : ℂ)
def NiceTypedTwists {S₁ S₂ : Finset (AutomorphicTensorProduct.Pl k)} (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (lam : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → Chr (ptV k v))
    (φ : CD (S₁ ∪ S₂) (n + 1)) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (x₀ : ℝ) : Prop := ∃ (c : ℂ) (f : AutomorphicTensorProduct.Pl k → ℤ), c ≠ 0 ∧
  ∀ ρ l, TotallyRealFunctoriality.TwS S₁ t ρ l → (∀ v ∈ S₂, PrincipalSeriesInertialSupport ρ v (lam v) (l v)) → ∃ a b E Ed : ℂ → ℂ,
  ArchEntireContinuation 𝒲 ρ a b ∧ IAb a b ∧ OrderLeInCriticalStrip a E ∧ Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
  ∀ P Pd ε, φ.LE ρ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re →
      HasProd (fun v : {v // v ∉ S₁ ∪ S₂} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : {v // v ∉ S₁ ∪ S₂} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (Ed s)) ∧
    MeromorphicEq (fun s => E s * b s) fun s => c * ((∏ u ∈ S₁, (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u) *
      ∏ v ∈ S₂, (l v * (SymplecticTransfer.qv v : ℂ) ^ (-(n * s))) ^ f v) * a s *
      (∏ᶠ v : {v // v ∉ S₁ ∪ S₂}, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
end
def CuspFormPrescribedLocalTypes : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (S₁ S₂ : Finset (AutomorphicTensorProduct.Pl k)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n)
  (lam : ∀ v : AutomorphicTensorProduct.Pl k, Fin n → Chr (ptV k v)) (φ : CD (S₁ ∪ S₂) (n + 1)) (ω : Hecke k) (𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)) (x₀ : ℝ),
  2 ≤ n → S₁.Nonempty → Disjoint S₁ S₂ → (∀ v ∈ S₂, AreRegularTameCharacters (lam v)) → UH ω →
  (∀ v ∉ S₁ ∪ S₂, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v) → WhittakerFamily ω 𝒲 → NiceTypedTwists t lam φ 𝒲 x₀ →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ S₁ ∪ S₂, isobaricSupport A v = (φ.D v).bind supp ∧ (UnrS (φ.D v) → SphI A v)
def SimpleTypeTransport : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (m : ℕ) (u : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u m), 0 < m →
  (∀ (π : Cusp k (Fin m)) l, InC t (localComponentClass π u) l ↔ t.In (π.loc u) l) ∧
  ∀ w e, IsSplitCompletionIso (incl h) u w e → ∃ t' : SimpleTraceFormula.SimpleSupercuspidalType w m, ∀ a l, InC t' a l ↔ InC t (pull e.toRingHom a) l
def TypedFormInduction : Prop := ForAllAlternatingExtensions fun k K L _ _ _ X => 𝒞 k → IsTotallyComplex k → ∀ (m : ℕ) (hm : 2 ≤ m), m.Coprime 30 →
  ∃ Z, TypedCuspidalWeakInduction X.kK L m (by omega) Z fun _ => True
def T3 : Prop := ∀ 𝒞, Cls 𝒞 → A5F → SimpleTypeTransport → WeakAutomorphicInductionBase 𝒞 → TypedFormInduction 𝒞
section
variable {k K : Fld} [NumberField k] [NumberField K]
def HasCharacterSupports (A : Isob k) : Prop := ∀ v, ∀ a ∈ isobaricSupport A v, ∃ χ : Chr (ptV k v), Continuous χ ∧ a = ch χ
def BCw (h : k ≤ K) : Prop := ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ WBC h A A'
end
def BC0 : Prop := ForAllAlternatingExtensions fun k K L _ _ _ X => 𝒞 k → IsTotallyComplex k → ∀ A : Isob k, AutomorphicTensorProduct.Unit A → HasCharacterSupports A →
  ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧ rank A' = rank A ∧ ∀ w, UnrIn X.kK (und X.kK w) → SphI A (und X.kK w) →
    SphI A' w ∧ satI A' w = (satI A (und X.kK w)).map (· ^ fd X.kK w)
def BaseChangeZeroReduction : Prop := ∀ 𝒞, Cls 𝒞 → A5F → RegularInductionAutomorphic 𝒞 → CuspFormPrescribedLocalTypes → SimpleTypeTransport → TypedFormInduction 𝒞 → BC0 𝒞
def WeakBaseChangeOnClass : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => 𝒞 F → BCw X.kK
def BaseChangeDescent : Prop := ∀ 𝒞, Cls 𝒞 → A5F → BC0 𝒞 → WeakBaseChangeOnClass 𝒞
def ExactBaseChangeOnClass : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => 𝒞 F → BCx F K ∧ BCx F L ∧ (IsTotallyComplex F →
  ∀ (E : Fld) [NumberField E] (h : F ≤ E), E = K ∨ E = L → ∀ A A', AutomorphicTensorProduct.Unit A → IsExactBaseChange₂ E A A' → ResInf h (isobaricFamily A) (isobaricFamily A'))
def ExactBaseChangeReduction : Prop := ∀ 𝒞, Cls 𝒞 → A5F → RegularInductionAutomorphic 𝒞 → WeakBaseChangeOnClass 𝒞 → ExactBaseChangeOnClass 𝒞
def AIc : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K), 𝒞 k → IsTotallyComplex k → 3 ≤ k.relfinrank K →
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', IsExactBaseChange₂ K A A' ∧ ResInf h (isobaricFamily A) (isobaricFamily A')) → AIx k K
def AutomorphicInductionClauseOfClass : Prop := ∀ 𝒞, Cls 𝒞 → AIc 𝒞
def InductionDescent : Prop := ∀ (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K), 𝒞 F →
  (∀ (k K' : Fld) [NumberField k] [NumberField K'] (n : ℕ), SolubleTowers.PrimeCyclicTowerLe n F k → IsTotallyComplex k → K' = K ⊔ k →
    (∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal k) ∧ AIx k K') → AIx F K
def InductionDescentOfClass : Prop := ∀ 𝒞, Cls 𝒞 → InductionDescent 𝒞
def ThmA : Prop := ForAllAlternatingExtensions fun F K L _ _ _ X => 𝒞 F → (AIx F K ∧ BCx F K) ∧ AIx F L ∧ BCx F L
theorem automorphicInduction_of_class_of_base (f : A5F) (cp : CuspFormPrescribedLocalTypes) (st : SimpleTypeTransport) (t3 : T3) (b0 : BaseChangeZeroReduction) (bd : BaseChangeDescent) (be : ExactBaseChangeReduction) (ac : AutomorphicInductionClauseOfClass) (ad : InductionDescentOfClass)
    (C : Cls 𝒞) (rg : RegularInductionAutomorphic 𝒞) (a0 : WeakAutomorphicInductionBase 𝒞) : ThmA 𝒞 := by
  have E := be 𝒞 C f rg (bd 𝒞 C f (b0 𝒞 C f rg cp st (t3 𝒞 C f st a0)))
  intro F K L _ _ _ X hF
  obtain ⟨-, -, -, -, tw⟩ := f F K L X
  have key : ∀ (k K' L' : Fld) [NumberField k] [NumberField K'] [NumberField L'] (n : ℕ), SolubleTowers.PrimeCyclicTowerLe n F k → IsTotallyComplex k →
      K' = K ⊔ k → L' = L ⊔ k → AIx k K' ∧ AIx k L' := by
    intro k K' L' _ _ _ n t tc e e'
    subst e e'
    obtain ⟨-, Y, -⟩ := tw k n t
    obtain ⟨-, r12, r60, -, -⟩ := f k _ _ Y
    have hk := C.up F k n hF t
    obtain ⟨b1, b2, b3⟩ := E k _ _ Y hk
    refine ⟨ac 𝒞 C k _ Y.kK hk tc (by omega) fun A u => ?_, ac 𝒞 C k _ Y.kL hk tc (by omega) fun A u => ?_⟩
    · obtain ⟨A', x⟩ := b1 A u
      exact ⟨A', x, b3 tc _ _ (.inl rfl) A A' u x⟩
    · obtain ⟨A', x⟩ := b2 A u
      exact ⟨A', x, b3 tc _ _ (.inr rfl) A A' u x⟩
  have nf : ∀ (k E : Fld) [NumberField k] [NumberField E], NumberField (E ⊔ k : Fld) := fun k E _ _ =>
    (SolubleTowers.twF.2.2.2.2.2.2 E k).choose
  obtain ⟨b1, b2, -⟩ := E F K L X hF
  refine ⟨⟨ad 𝒞 C F K X.kK hF fun k K' _ _ n t tc e => ⟨fun g hg => ?_, ?_⟩, b1⟩,
    ad 𝒞 C F L X.kL hF fun k L' _ _ n t tc e => ⟨(tw k n t).1, ?_⟩, b2⟩
  · obtain ⟨a, ha, hb⟩ := (tw k n t).1 g hg
    exact ⟨a, IntermediateField.fixingSubgroup_le X.KL ha, hb⟩
  · have := nf k L
    exact (key k K' _ n t tc e rfl).1
  · have := nf k K
    exact (key k _ L' n t tc rfl e).2
end AdmissibleClasses.E
