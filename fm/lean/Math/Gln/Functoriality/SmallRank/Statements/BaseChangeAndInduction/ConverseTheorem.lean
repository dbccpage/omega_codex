import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.TameDivisionAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
structure CD (S : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ) where
  D : ∀ v : AutomorphicTensorProduct.Pl k, Multiset (Cl (ptV k v))
  gen : ∀ v ∉ S, (∀ a ∈ D v, 0 < dm a ∧ IsGenericClass (ψv v) a) ∧ rk (D v) = n
  unr : ∃ b : ℝ, ∀ᶠ v in cofinite, ∀ a ∈ D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)
variable {S : Finset (AutomorphicTensorProduct.Pl k)} {n N : ℕ}
def CD.Bd (φ : CD S n) (b : ℝ) : Prop := ∀ v ∉ S, ∀ a ∈ φ.D v, ∀ c ∈ supp a, ∃ t : ℝ, |t| ≤ b ∧
  ∀ u, ‖(cc c u : ℂ)‖ = ‖(u : (ptV k v).K)‖ ^ (dm c * t)
def CD.LE (φ : CD S n) (τ : Cusp k (Fin N)) (P Pd : ∀ v, Cl (ptV k v) → Polynomial ℂ) (ε : ∀ v, Cl (ptV k v) → ℂ → ℂ) :
    Prop := ∀ v ∉ S, ∀ a ∈ φ.D v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (P v a) (Pd v a) (ε v a)
def CD.SatisfiesTwistedFunctionalEquation (φ : CD S n) (x₀ : ℝ) (τ : Cusp k (Fin N)) (g E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧
  ∀ P Pd ε, φ.LE τ P Pd ε → ∀ s : ℂ, x₀ ≤ s.re → ∃ d,
    HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s) ∧
    HasProd (fun v : {v // v ∉ S} => ((φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) d ∧
    E (1 - s) = g s * (∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a (1 - s)).prod) * d
def IsNiceConverseDatum [IsCMField k] {m : ℕ} (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k) (φ : CD T.S n) (x₀ : ℝ) : Prop :=
  ∃ (g : ℂ → ℂ) (κ : AutomorphicTensorProduct.Pl k → ℤ), ∀ τ z, TwZ T l τ z →
    ∃ E, φ.SatisfiesTwistedFunctionalEquation x₀ τ (fun s => g s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(κ w * z w))) E
def IrrM {x : Pt} (ψ : AddChar x.K Circle) (D : Multiset (Cl x)) : Prop :=
  ∀ L : List (Cl x), (L : Multiset (Cl x)) = D → ∀ a, ClassSubquotientOfProduct a L → IsGenericClass ψ a
def CD.Concl (φ : CD S n) (A : Isob k) : Prop := ∀ v ∉ S, isobaricSupport A v = (φ.D v).bind supp ∧
  (UnrS (φ.D v) → SphI A v) ∧ (AutomorphicTensorProduct.Unit A → IrrM (ψv v) (φ.D v))
def Strong [IsCMField k] (h : k ≤ k') : Prop := ∀ v, ¬ SplitIn h v → Split v
def HasBaseChange (h : k ≤ k') (A : Isob k) : Prop := ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' ∧ IsExactAtSplitPlaces h A A'
def HasAutomorphicInduction (h : k ≤ k') (B : Isob k') : Prop := ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h B A ∧ ExactInductionAtSplit h B A
def Formal {d s σ η} (C : CycExt k k' d s σ η) : Prop :=
  (∀ (a : CF k) (A' : Isob k'), AutomorphicTensorProduct.Unit {a} → AutomorphicTensorProduct.Unit A' → WBC C.le {a} A' → (twI η {a} ≠ {a} → A'.card = 1) ∧
    (twI η {a} = {a} → ∃ b : CF k', AutomorphicTensorProduct.Unit {b} ∧ A' = orb σ d {b} ∧ cjI σ {b} ≠ {b} ∧ IsWeakAutomorphicInduction C.le {b} {a})) ∧
  (∀ (b : CF k') (A : Isob k), AutomorphicTensorProduct.Unit {b} → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction C.le {b} A → (cjI σ {b} ≠ {b} → A.card = 1) ∧
    (cjI σ {b} = {b} → ∃ a : CF k, AutomorphicTensorProduct.Unit {a} ∧ A = twistOrbitSum η d {a} ∧ WBC C.le {a} {b})) ∧
  (∀ A' : Isob k', AutomorphicTensorProduct.Unit A' → cjI σ A' = A' → ∃ A, AutomorphicTensorProduct.Unit A ∧ WBC C.le A A') ∧
  (∀ A : Isob k, AutomorphicTensorProduct.Unit A → twI η A = A → ∃ B, AutomorphicTensorProduct.Unit B ∧ IsWeakAutomorphicInduction C.le B A) ∧
  ∀ (a a' : CF k) (b : CF k'), AutomorphicTensorProduct.Unit {a} → AutomorphicTensorProduct.Unit {a'} → AutomorphicTensorProduct.Unit {b} → WBC C.le {a} {b} → WBC C.le {a'} {b} →
    ∃ j : ℕ, ({a'} : Isob k) = twI (η.pow j) {a}
end
def ForallCyclicUnramifiedCM (P : ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (d : ℕ) s σ η,
    CycExt k k' d s σ η → Prop) : Prop :=
  Cyc fun k k' _ _ d s σ η C => ∀ [IsCMField k] [IsCMField k'], IsUnramifiedCMField k → IsUnramifiedCMField k' → P k k' d s σ η C
def I1c : Prop := Cyc fun k k' _ _ _ _ _ _ C => IsTotallyComplex k → ∀ (n : ℕ) (hn : 0 < n) (τ : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k)
  (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (l : ℂ), Odd n → τ.Unitary → SplitIn C.le v → t.In (τ.loc v) l →
  ∃ T : Cusp k' (Fin n), T.Unitary ∧ WBC C.le {cf τ hn} {cf T hn} ∧ IsExactAtSplitPlaces C.le {cf τ hn} {cf T hn}
def SupercuspidalGlobalisation : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyComplex k] (v : AutomorphicTensorProduct.Pl k) (a : Cl (ptV k v)), Cu a →
  ∃ (π : CF k) (z : ℂ), π.f.Unitary ∧ localComponentClass π.f v = tw (nu _ z) a
def ConverseTheoremClassForm : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (m n : ℕ) (T : Types k (2 * m + 1)) (b x₀ : ℝ),
  IsUnramifiedCMField k → 1 ≤ n → n ≤ m → (2 * m + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ f, κ0 ≤ l.st f) → ∀ φ : CD T.S n, φ.Bd b →
  IsNiceConverseDatum T l φ x₀ → ∃ A : Isob k, rank A = n ∧ φ.Concl A
def BdEx : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (n : ℕ) (φ : CD S n), ∃ b, φ.Bd b
def TwistComponentsAgree : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (m : ℕ) (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k) τ z τ' z',
  TwZ T l τ z → TwZ T l τ' z' → RankinSelbergTheory.SameInf τ τ' ∧ ∀ w ∈ T.S1, SymplecticTransfer.qv (cv w) = SymplecticTransfer.qv w ∧ Cu (localComponentClass τ (cv w)) ∧
    localComponentClass τ' (cv w) = tw (nu _ (z w - z' w)) (localComponentClass τ (cv w))
def QEx : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d _ _ _ C => ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ (k₁ k₁' : Fld) (_ : NumberField k₁)
  (_ : NumberField k₁') (_ : IsCMField k₁) (_ : IsCMField k₁') (s₁ : _) (σ₁ : _) (η₁ : _) (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁)
  (s₂ : _) (σ₂ : _) (η₂ : _) (C₂ : CycExt k' k₁' 2 s₂ σ₂ η₂) (s₃ : _) (σ₃ : _) (η₃ : _) (_ : CycExt k₁ k₁' d s₃ σ₃ η₃),
  IsUnramifiedCMField k₁ ∧ IsUnramifiedCMField k₁' ∧ Strong C₁.le ∧ Strong C₂.le ∧ (∀ v ∈ B, SplitIn C₁.le v) ∧ (∀ v₁, und C₁.le v₁ ∈ B → Split v₁) ∧
  ∀ w, und C.le w ∈ B → SplitIn C₂.le w
def InductionExistsSplitOrSpherical : Prop := ForallCyclicUnramifiedCM fun _ k' _ _ _ _ _ _ _ _ C => ∀ b : CF k', b.f.Unitary →
  (∀ v w, ov C.le v = {w} → Split v ∨ (b.f.loc w).Sph) → HasAutomorphicInduction C.le {b}
def BC0 : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ _ _ _ _ C => (∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}) → ∀ a : CF k, a.f.Unitary →
  (∀ v, ¬ SplitIn C.le v → Split v ∨ (a.f.loc v).Sph) → HasBaseChange C.le {a}
def CyclicLiftsFromCuspidalCase : Prop := Cyc fun k k' _ _ _ _ _ _ C => (∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}) →
  (∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) → Formal C
def PatchI : Prop := ∀ (k : Fld) [NumberField k] (G : Set (AutomorphicTensorProduct.Pl k)) (D : ∀ v : AutomorphicTensorProduct.Pl k, Multiset (Cl (ptV k v)))
  (t : AutomorphicTensorProduct.Pl k → Multiset ℂ), (∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ (k₁ : Fld) (_ : NumberField k₁) (s₁ : _) (σ₁ : _) (η₁ : _)
    (C₁ : CycExt k k₁ 2 s₁ σ₁ η₁) (A₁ : Isob k₁), Formal C₁ ∧ (∀ A, AutomorphicTensorProduct.Unit A → HasBaseChange C₁.le A) ∧ AutomorphicTensorProduct.Unit A₁ ∧
    (∀ᶠ w in cofinite, satI A₁ w = (t (und C₁.le w)).map (· ^ fd C₁.le w)) ∧
    ∀ v ∈ B, v ∈ G → SplitIn C₁.le v ∧ ∀ w e, IsSplitCompletionIso (incl C₁.le) v w e → isobaricSupport A₁ w = (D v).map (pull e.symm.toRingHom)) →
  ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ ∀ v ∈ G, isobaricSupport A v = D v
def BCw : Prop := ForallCyclicUnramifiedCM fun k _ _ _ _ _ _ _ _ _ C => ∀ A : Isob k, AutomorphicTensorProduct.Unit A → HasBaseChange C.le A
def AIw : Prop := ForallCyclicUnramifiedCM fun _ k' _ _ _ _ _ _ _ _ C => ∀ B : Isob k', AutomorphicTensorProduct.Unit B → HasAutomorphicInduction C.le B
def Desc : Prop := ForallCyclicUnramifiedCM fun _ _ _ _ _ _ _ _ _ _ C => Formal C
def WeakLiftSplitExactness : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ _ _ _ η C => ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (IsWeakAutomorphicInduction C.le A' A → ExactInductionAtSplit C.le A' A) ∧ (WBC C.le A A' → IsExactAtSplitPlaces C.le A A' ∧ ∀ w, (SphI A (und C.le w) → SphI A' w ∧
    satI A' w = (satI A (und C.le w)).map (· ^ fd C.le w)) ∧ (η.Unr (und C.le w) → SphI A' w → SphI A (und C.le w)) ∧
    (UnrS (isobaricSupport A (und C.le w)) → UnrS (isobaricSupport A' w)) ∧ (η.Unr (und C.le w) → UnrS (isobaricSupport A' w) → UnrS (isobaricSupport A (und C.le w))))
def LocalBaseChangeOfSupports : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ d _ _ η C => ∀ (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), ov C.le v = {w} →
  ∃ B : Cl (ptV k v) → Multiset (Cl (ptV k' w)),
    (∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B) ∧
    (∀ a, Cu a → AllCuspidal (B a) ∧ rk (B a) = dm a ∧ ∀ χ : Chr (ptV k v), Continuous χ → B (tw χ a) = (B a).map (tw (cN C.le w χ))) ∧
    (∀ a b, Cu a → Cu b → ip (B a) (B b) = ((Finset.range d).filter fun j => a = tw (lch η v ^ j) b).card) ∧
    ∀ χ : Chr (ptV k v), Continuous χ → B (ch χ) = {ch (cN C.le w χ)}
def TameGL : Prop := ∀ (x : Pt) (a : Cl x), Cu a → 1 < dm a → dm a ∣ Ideal.absNorm x.v.asIdeal - 1 →
  ∃ η : Chr x, Continuous η ∧ (orderOf η).Prime ∧ orderOf η ∣ dm a ∧ tw η a = a
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
def isobaricInfinitesimalCharacter {k : Fld} [NumberField k] (A : Isob k) (φ : k →+* ℂ) : Multiset ℂ := A.bind fun π => π.f.inf φ
def GammaComparisonNonunitary : Prop := ∀ (k : Fld) [NumberField k] (X Z A : Isob k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z A →
  ∃ c : AutomorphicTensorProduct.Pl k → ℂ, ∀ v, c v ≠ 0 ∧ ∀ χ : Chr (ptV k v), Continuous χ →
    MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c v * isobaricTwistedLocalGamma X Z v χ s
def InfOfGam : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B →
  (∀ (μ : Hecke k) g g', UH μ → IsIsobaricArchimedeanGamma (twI μ A) (oneI k) g → IsIsobaricArchimedeanGamma (twI μ B) (oneI k) g' →
    ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq g fun s => c * g' s) → ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter B φ
def InfinitesimalCharacterOfLifts : Prop := Cyc fun k k' _ _ _ _ _ _ C => IsCMField k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC C.le A A' → ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl C.le))) ∧
  (IsWeakAutomorphicInduction C.le A' A → ∀ φ, isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = φ), isobaricInfinitesimalCharacter A' φ')
def MaassBC : Prop := ∀ (π : Cusp MaassForm.RatAsTotallyRealField.K (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ) (Q : Finset (AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K)), π.Unitary →
  RankinSelbergTheory.MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → ∃ (k : Fld) (_ : NumberField k) (_ : IsCMField k) (π' : Cusp k (Fin 2)),
    Base k ∧ π'.Unitary ∧ (RankinSelbergTheory.MaassInf π' 0 u₁ u₂ ∨ RankinSelbergTheory.MaassInf π' 0 u₂ u₁) ∧ (∀ w, Split w ∨ (π'.loc w).Sph) ∧
    ∀ v ∈ Q, SplitIn (k := MaassForm.RatAsTotallyRealField.K) (k' := k) bot_le v ∧ ∀ w : AutomorphicTensorProduct.Pl k, und (k := MaassForm.RatAsTotallyRealField.K) bot_le w = v →
      Split w ∧ SymplecticTransfer.qv w = SymplecticTransfer.qv v ∧ ∀ α, HeckeM (π.loc v) α → HeckeM (π'.loc w) α
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL CharactersWithLocalConditions WeilDeligneTheory
section
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem finiteAdeleGaloisMap_mul (σ τ : K ≃+* K) (x : FiniteAdeles₄ K) : afH σ (afH τ x) = afH (σ * τ) x :=
  congrFun (AutomorphicRepresentationsGL.ring_ext (f := fun x => afH σ (afH τ x)) (continuous_finiteAdeleTransport.comp continuous_finiteAdeleTransport) continuous_finiteAdeleTransport fun a => by
    simp only [finiteAdeleTransport_algebraMap]; rfl) x
theorem finiteAdeleGaloisMap_one (x : FiniteAdeles₄ K) : afH (1 : K ≃+* K) x = x :=
  congrFun (AutomorphicRepresentationsGL.ring_ext (f := fun x => afH (1 : K ≃+* K) x) continuous_finiteAdeleTransport continuous_id fun a => by
    simp only [finiteAdeleTransport_algebraMap]; rfl) x
theorem adelicGLGaloisConj_mul (σ τ : K ≃+* K) (g : GA K ι) : cjG σ (cjG τ g) = cjG (σ * τ) g :=
  congrFun (AutomorphicRepresentationsGL.hom_ext (f := fun g => cjG σ (cjG τ g)) (f' := cjG (σ * τ)) (fun a b => by rw [adelicTransport_mul, adelicTransport_mul])
    (adelicTransport_mul _) ((continuous_adelicTransport _).comp (continuous_adelicTransport _)) (continuous_adelicTransport _) (fun γ => by
      show cjG σ (cjG τ ((rationalToAdelicGL₄ K ι γ).1, 1)) = _
      rw [adelicTransport_rational_infinite, adelicTransport_rational_infinite, adelicTransport_rational_infinite]; rfl) fun h => by
      show cjG σ (cjG τ (1, h)) = _
      rw [adelicTransport_finite, adelicTransport_finite, adelicTransport_finite]
      exact Prod.ext rfl (Units.ext (Matrix.ext fun _ _ => finiteAdeleGaloisMap_mul _ _ _))) g
theorem adelicGLGaloisConj_one (g : GA K ι) : cjG (1 : K ≃+* K) g = g :=
  congrFun (AutomorphicRepresentationsGL.hom_ext (f := cjG (1 : K ≃+* K)) (f' := id) (adelicTransport_mul _) (fun _ _ => rfl) (continuous_adelicTransport _) continuous_id
    (fun γ => by rw [adelicTransport_rational_infinite]; rfl) fun h => by
      rw [adelicTransport_finite]
      exact Prod.ext rfl (Units.ext (Matrix.ext fun _ _ => finiteAdeleGaloisMap_one _))) g
end
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cusp_conj_conj (π : Cusp K (Fin n)) (σ τ : K ≃+* K) : (π.cj τ).cj σ = π.cj (τ * σ) := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val, ArthurClozelStrongLifting.cusp_conj_val, ArthurClozelStrongLifting.cusp_conj_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [LinearMap.funLeft_apply, adelicGLGaloisConj_mul])
theorem cusp_conj_one (π : Cusp K (Fin n)) : π.cj 1 = π := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val]
  exact (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by
    simp [LinearMap.funLeft_apply, adelicGLGaloisConj_one])).trans (Submodule.map_id _))
theorem tw_pow_add (π : Cusp K (Fin n)) (η : Hecke K) (a b : ℕ) :
    (π.tw (η.pow a)).tw (η.pow b) = π.tw (η.pow ((a + b : ℕ) : ℤ)) := by
  rw [← PotentialAutomorphyCyclicTowers.tw_iter, ← PotentialAutomorphyCyclicTowers.tw_iter, ← PotentialAutomorphyCyclicTowers.tw_iter, add_comm, Function.iterate_add_apply]
theorem tw_pow_zero (π : Cusp K (Fin n)) (η : Hecke K) : π.tw (η.pow ((0 : ℕ) : ℤ)) = π := by
  rw [← PotentialAutomorphyCyclicTowers.tw_iter]; rfl
theorem tw_inj (η : Hecke K) {π π' : Cusp K (Fin n)} (h : π.tw η = π'.tw η) : π = π' := by
  have e : ∀ ρ : Cusp K (Fin n), (ρ.tw η).tw (η.pow (-1)) = ρ := fun ρ => by
    rw [PotentialAutomorphyCyclicTowers.tw_tw]; exact PotentialAutomorphyCyclicTowers.tw_one _ fun x => by simp [Hecke.pow, Hecke.mul]
  rw [← e π, h, e]
theorem hecke_unitary_of_twist_pow_eq_self (hn : 0 < n) (η : Hecke K) {π : Cusp K (Fin n)} {j : ℕ} (hj : 0 < j)
    (h : π.tw (η.pow (j : ℤ)) = π) : η.cusp.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  obtain ⟨z, hz⟩ := η.exp
  have hz' : ∀ t : ℝ, ((η.pow (j : ℤ)).χ (aI t) : ℂ) = Complex.exp ((j * z) * t) := fun t => by
    show ((η.χ ^ (j : ℤ)) (aI t) : ℂ) = _
    have e1 : ((η.χ ^ (j : ℤ)) (aI t) : ℂ) = (η.χ (aI t) : ℂ) ^ j := by
      simp
    rw [e1, hz, ← Complex.exp_nat_mul]; ring_nf
  have c := π.cen_tw (η.pow (j : ℤ)) hs hz'
  rw [h] at c
  have e := π.cen_unique hs c
  have hz0 : z = 0 := by
    have : (n : ℂ) * (j * z) = 0 := by rw [Fintype.card_fin] at e; linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (by exact_mod_cast hj.ne')
    exact h
  exact ⟨z, by simp [hz0], Hecke.cen η hz⟩
theorem hecke_unitary_of_unitary_twist (hn : 0 < n) (η : Hecke K) {π : Cusp K (Fin n)} (u : π.Unitary) (u' : (π.tw η).Unitary) :
    η.cusp.Unitary := by
  obtain ⟨s, hs0, hs⟩ := u
  obtain ⟨s', hs'0, hs'⟩ := u'
  obtain ⟨z, hz⟩ := η.exp
  have e := (π.tw η).cen_unique hs' (π.cen_tw η hs hz)
  have hre : (n : ℝ) * z.re = 0 := by
    have e2 := congrArg Complex.re e
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Fintype.card_fin] at e2
    rw [hs0, hs'0] at e2; linarith
  have : z.re = 0 := by
    rcases mul_eq_zero.1 hre with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact h
  exact ⟨z, this, Hecke.cen η hz⟩
theorem unitary_twist_pow (η : Hecke K) (hη : η.cusp.Unitary) {π : Cusp K (Fin n)} (u : π.Unitary) (k : ℕ) :
    (π.tw (η.pow (k : ℤ))).Unitary := by
  rw [← PotentialAutomorphyCyclicTowers.tw_iter]
  induction k with
  | zero => exact u
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.tw hη
end
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
theorem sig_pow {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) :
    σ ^ d = 1 := by
  have pw : s ^ d ∈ Gal k' := by
    obtain ⟨ξ, h, h1⟩ := C.hom
    have := (h (⟨s, C.mem⟩ ^ d)).1 (by rw [map_pow, h1, ← ofAdd_nsmul]; simp)
    simpa using this
  have τp : ∀ (i : ℕ) (a : k'), ((σ ^ i : k' ≃+* k') a : Qb) = (s ^ i) a := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro a; rw [pow_succ, pow_succ, RingAut.mul_apply, ih, C.res]; rfl
  refine RingEquiv.ext fun a => Subtype.ext ?_
  rw [τp]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 pw _ a.2
section per
variable {α : Type} (T : ℕ → α → α) (hT : ∀ k l x, T (k + l) x = T l (T k x)) (h0 : ∀ x, T 0 x = x)
include hT h0
theorem per_mul {b : α} {j : ℕ} (hj : T j b = b) (u : ℕ) : T (j * u) b = b := by
  induction u with
  | zero => simpa using h0 b
  | succ u ih => rw [Nat.mul_succ, hT, ih, hj]
theorem per_one {d : ℕ} (hd : d.Prime) {b : α} (hb : T d b = b) {j : ℕ} (hj : T j b = b) (hj0 : ¬ d ∣ j) :
    T 1 b = b := by
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((Nat.Prime.coprime_iff_not_dvd hd).2 hj0).symm
    hd.one_lt
  have e : j * u = d * (j * u / d) + 1 := by rw [← hu]; exact (Nat.div_add_mod _ _).symm
  have := per_mul T hT h0 hj u
  rw [e, hT, per_mul T hT h0 hb] at this; exact this
theorem per_inj {d : ℕ} (hd : d.Prime) {b : α} (hb : T d b = b) (h1 : T 1 b ≠ b) :
    ∀ i < d, ∀ j < d, T i b = T j b → i = j := by
  have key : ∀ i j, i < j → j < d → T i b ≠ T j b := fun i j hij hjd e => h1 (by
    have e2 : T (i + (d - j)) b = b := by
      rw [hT, e, ← hT, Nat.add_sub_of_le hjd.le, hb]
    refine per_one T hT h0 hd hb e2 fun hdv => ?_
    have p1 : 0 < i + (d - j) := by omega
    have p2 : i + (d - j) < d := by omega
    exact absurd (Nat.le_of_dvd p1 hdv) (by omega))
  intro i hi j hj e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (key i j h hj)
  · exact h
  · exact absurd e.symm (key j i h hi)
end per
section ms
variable {α : Type}
theorem card_le_sum_count (A : Multiset α) : Multiset.card A ≤ (A.map fun a => A.count a).sum :=
  calc Multiset.card A = (A.map fun _ => 1).sum := by simp
    _ ≤ _ := Multiset.sum_map_le_sum_map _ _ fun a ha => Multiset.one_le_count_iff_mem.2 ha
theorem orbit_eq (g : ℕ → α) {d : ℕ} (A : Multiset α) (hinj : ∀ i < d, ∀ j < d, g i = g j → i = j)
    (hmem : ∀ i < d, g i ∈ A) (hip : (A.map fun a => A.count a).sum ≤ d) : A = (Multiset.range d).map g := by
  have nd : ((Multiset.range d).map g).Nodup := Multiset.Nodup.map_on
    (fun i hi j hj e => hinj i (Multiset.mem_range.1 hi) j (Multiset.mem_range.1 hj) e) (Multiset.nodup_range d)
  have le : (Multiset.range d).map g ≤ A := (Multiset.le_iff_subset nd).2 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx; exact hmem i (Multiset.mem_range.1 hi)
  have c1 := card_le_sum_count A
  refine (Multiset.eq_of_le_of_card_le le ?_).symm
  simp; omega
theorem sum_range_single (g : ℕ → α) (d : ℕ) :
    ∑ j ∈ Finset.range d, ({g j} : Multiset α) = (Multiset.range d).map g := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih, Multiset.range_succ, Multiset.map_cons, add_comm, Multiset.singleton_add]
end ms
section act
variable {K : Fld} [NumberField K]
theorem isobaricInner_singleton (x : CF K) (B : Isob K) : ipI {x} B = B.count x := by simp [ipI]
theorem isobaricScalarProduct_singleton_right (A : Isob K) (x : CF K) : ipI A {x} = A.count x := by
  induction A using Multiset.induction with
  | empty => simp [ipI]
  | cons a A ih =>
    have e : ipI (a ::ₘ A) {x} = ({x} : Multiset (CF K)).count a + ipI A {x} := by simp [ipI]
    rw [e, ih, Multiset.count_cons, Multiset.count_singleton]
    by_cases h : a = x
    · subst h; simp; omega
    · simp [h, Ne.symm h]
def Tc (σ : K ≃+* K) (k : ℕ) (b : CF K) : CF K := cf (b.f.cj (σ ^ k)) b.2
def HeckePowerTwist (η : Hecke K) (k : ℕ) (a : CF K) : CF K := cf (a.f.tw (η.pow (k : ℤ))) a.2
theorem galoisPowerConjugate_add (σ : K ≃+* K) (k l : ℕ) (b : CF K) : Tc σ (k + l) b = Tc σ l (Tc σ k b) := by
  show cf _ _ = cf ((b.f.cj (σ ^ k)).cj (σ ^ l)) b.2
  rw [cusp_conj_conj, ← pow_add]
theorem Tt_add (η : Hecke K) (k l : ℕ) (a : CF K) : HeckePowerTwist η (k + l) a = HeckePowerTwist η l (HeckePowerTwist η k a) := by
  show cf _ _ = cf ((a.f.tw (η.pow (k : ℤ))).tw (η.pow (l : ℤ))) a.2
  rw [tw_pow_add]
theorem galoisPowerConjugate_zero (σ : K ≃+* K) (b : CF K) : Tc σ 0 b = b := by
  show cf (b.f.cj (σ ^ 0)) b.2 = b
  rw [pow_zero, cusp_conj_one]; rfl
theorem Tt_zero (η : Hecke K) (a : CF K) : HeckePowerTwist η 0 a = a := by
  show cf (a.f.tw (η.pow ((0 : ℕ) : ℤ))) a.2 = a
  rw [tw_pow_zero]; rfl
theorem pow_one' (η : Hecke K) : η.pow ((1 : ℕ) : ℤ) = η := Hecke.ext' fun x => by simp [Hecke.pow]
theorem isobaricConj_eq_map (σ : K ≃+* K) (A : Isob K) : cjI σ A = A.map (Tc σ 1) := by
  exact Multiset.map_congr rfl fun π _ => by simp only [Tc, pow_one]
theorem isobaricTwist_eq_map (η : Hecke K) (A : Isob K) : twI η A = A.map (HeckePowerTwist η 1) := by
  exact Multiset.map_congr rfl fun π _ => by simp only [HeckePowerTwist, pow_one']
theorem orb_single (σ : K ≃+* K) (d : ℕ) (b : CF K) : orb σ d {b} = (Multiset.range d).map fun j => Tc σ j b := by
  rw [← sum_range_single]; simp only [orb, cjI, Multiset.map_singleton]; rfl
theorem twistOrbitSum_singleton (η : Hecke K) (d : ℕ) (a : CF K) :
    twistOrbitSum η d {a} = (Multiset.range d).map fun j => HeckePowerTwist η j a := by
  rw [← sum_range_single]; simp only [twistOrbitSum, twI, Multiset.map_singleton]; rfl
theorem Tc_mem_of_conj_invariant {σ : K ≃+* K} {A : Isob K} (h : cjI σ A = A) {b : CF K} (hb : b ∈ A) (j : ℕ) : Tc σ j b ∈ A := by
  induction j with
  | zero => rwa [galoisPowerConjugate_zero]
  | succ j ih => rw [galoisPowerConjugate_add, ← h, isobaricConj_eq_map]; exact Multiset.mem_map_of_mem _ ih
theorem Tt_mem {η : Hecke K} {A : Isob K} (h : twI η A = A) {a : CF K} (ha : a ∈ A) (j : ℕ) : HeckePowerTwist η j a ∈ A := by
  induction j with
  | zero => rwa [Tt_zero]
  | succ j ih => rw [Tt_add, ← h, isobaricTwist_eq_map]; exact Multiset.mem_map_of_mem _ ih
end act
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
section gen
variable {α : Type}
theorem shift_eq (g : ℕ → α) (d : ℕ) :
    (Multiset.range (d + 1)).map g = g 0 ::ₘ (Multiset.range d).map fun j => g (j + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Multiset.range_succ, Multiset.map_cons, ih, Multiset.range_succ, Multiset.map_cons, Multiset.cons_swap]
theorem shift_iff (g : ℕ → α) (d : ℕ) :
    (Multiset.range d).map (fun j => g (j + 1)) = (Multiset.range d).map g ↔ g d = g 0 := by
  have e1 : (Multiset.range (d + 1)).map g = g d ::ₘ (Multiset.range d).map g := by
    rw [Multiset.range_succ, Multiset.map_cons]
  rw [shift_eq] at e1
  constructor
  · intro h; rw [h] at e1; exact ((Multiset.cons_inj_left _).1 e1).symm
  · intro h; rw [h] at e1; exact (Multiset.cons_inj_right _).1 e1
theorem count_orbit (g : ℕ → α) {d : ℕ} (hd : 0 < d) (h : ∀ j, 0 < j → j < d → g j ≠ g 0) :
    ((Multiset.range d).map g).count (g 0) = 1 := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [shift_eq, Multiset.count_cons_self, Multiset.count_eq_zero.2]
  intro hm
  obtain ⟨j, hj, e⟩ := Multiset.mem_map.1 hm
  exact h (j + 1) (by omega) (by have := Multiset.mem_range.1 hj; omega) e
theorem map_sub_inj {β : Type} {f : α → β} (hf : Function.Injective f) (s t : Multiset α) :
    (s - t).map f = s.map f - t.map f := by
  ext y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Multiset.count_sub, Multiset.count_map_eq_count' f _ hf, Multiset.count_map_eq_count' f _ hf,
      Multiset.count_map_eq_count' f _ hf, Multiset.count_sub]
  · simp only [not_exists] at hy
    have z : ∀ u : Multiset α, (u.map f).count y = 0 := fun u => Multiset.count_eq_zero.2 fun hm => by
      obtain ⟨x, -, e⟩ := Multiset.mem_map.1 hm; exact hy x e
    rw [Multiset.count_sub, z, z, z]
end gen
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unit_single {K : Fld} [NumberField K] (a : CF K) : AutomorphicTensorProduct.Unit {a} ↔ a.f.Unitary := by simp [AutomorphicTensorProduct.Unit]
theorem unit_add {K : Fld} [NumberField K] {A B : Isob K} (hA : AutomorphicTensorProduct.Unit A) (hB : AutomorphicTensorProduct.Unit B) : AutomorphicTensorProduct.Unit (A + B) :=
  fun π h => (Multiset.mem_add.1 h).elim (hA π) (hB π)
theorem unit_le {K : Fld} [NumberField K] {A B : Isob K} (hB : AutomorphicTensorProduct.Unit B) (h : A ≤ B) : AutomorphicTensorProduct.Unit A :=
  fun π hπ => hB π (Multiset.mem_of_le h hπ)
theorem unitary_isobaricConj₃ (σ' : k' ≃+* k') {A : Isob k'} (h : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (cjI σ' A) := fun π hπ => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hπ; exact ArthurClozelStrongLifting.unitary_cj_of_unitary (h x hx) _
theorem unit_orb (σ' : k' ≃+* k') (d : ℕ) {A : Isob k'} (h : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (orb σ' d A) := fun π hπ => by
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hπ; exact unitary_isobaricConj₃ _ h π hj
theorem unitary_twistOrbitSum_singleton (hη : η.cusp.Unitary) (d : ℕ) {a : CF k} (h : a.f.Unitary) : AutomorphicTensorProduct.Unit (twistOrbitSum η d {a}) := fun π hπ => by
  rw [twistOrbitSum_singleton] at hπ
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hπ; exact unitary_twist_pow η hη h j
theorem unit_rep {K : Fld} [NumberField K] {a : CF K} (h : a.f.Unitary) (n : ℕ) : AutomorphicTensorProduct.Unit (Multiset.replicate n a) :=
  fun π hπ => by rw [Multiset.eq_of_mem_replicate hπ]; exact h
theorem weakBaseChange_unique₄ (hS : UnitaryIsobaricStrongMultiplicityOne) (h : k ≤ k') {A : Isob k} {X Y : Isob k'} (uX : AutomorphicTensorProduct.Unit X) (uY : AutomorphicTensorProduct.Unit Y)
    (hX : WBC h A X) (hY : WBC h A Y) : X = Y :=
  hS k' X Y uX uY (by filter_upwards [hX, hY] with w e1 e2 using e1.trans e2.symm)
theorem weakBaseChange_zero₃ (h : k ≤ k') : WBC h (0 : Isob k) (0 : Isob k') := by
  unfold WBC; simp [satI]
theorem isWeakInduction_zero (h : k ≤ k') : IsWeakAutomorphicInduction h (0 : Isob k') (0 : Isob k) := by
  unfold IsWeakAutomorphicInduction; simp [satI, eulerPolynomial₂]
variable (C : CycExt k k' d s σ η) (hd : d.Prime) (hP : P1)
include C hd hP
theorem weakBaseChange_conj_stable {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') : cjI σ A' = A' :=
  ((hP k k' d s σ η C hd A A A' A' uA uA uA' uA').1 h).1
theorem scalarProduct_weakBaseChange {A B : Isob k} {A' B' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B')
    (h : WBC C.le A A') (h' : WBC C.le B B') : ipI A' B' = ipI A (twistOrbitSum η d B) :=
  ((hP k k' d s σ η C hd A B A' B' uA uB uA' uB').1 h).2.2.1 h'
theorem twistOrbitSum_eq_of_same_weakBaseChange {A B : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A')
    (h : WBC C.le A A') (h' : WBC C.le B A') : twistOrbitSum η d A = twistOrbitSum η d B :=
  ((hP k k' d s σ η C hd A B A' A' uA uB uA' uA').1 h).2.2.2.1 h'
theorem weakBaseChange_isWeakInduction_twistOrbitSum {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (h : WBC C.le A A') :
    IsWeakAutomorphicInduction C.le A' (twistOrbitSum η d A) :=
  ((hP k k' d s σ η C hd A A A' A' uA uA uA' uA').1 h).2.2.2.2
theorem predicate_iff_characterization {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') :
    IsWeakAutomorphicInduction C.le A' A ↔ WBC C.le A (orb σ d A') ∧ twI η A = A :=
  (hP k k' d s σ η C hd A A A' A' uA uA uA' uA').2.1
theorem scalarProduct_induction_baseChange_adjoint {A B : Isob k} {A' B' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A')
    (uB' : AutomorphicTensorProduct.Unit B') (h : IsWeakAutomorphicInduction C.le A' A) (h' : WBC C.le B B') : ipI A B = ipI A' B' :=
  ((hP k k' d s σ η C hd A B A' B' uA uB uA' uB').2.2 h).1 h'
theorem scalarProduct_isWeakInduction {A B : Isob k} {A' B' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A')
    (uB' : AutomorphicTensorProduct.Unit B') (h : IsWeakAutomorphicInduction C.le A' A) (h' : IsWeakAutomorphicInduction C.le B' B) : ipI A B = ipI A' (orb σ d B') :=
  ((hP k k' d s σ η C hd A B A' B' uA uB uA' uB').2.2 h).2 h'
theorem eta_per (hBC : ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) (hη : η.cusp.Unitary) {a : CF k}
    (u : a.f.Unitary) : HeckePowerTwist η d a = a := by
  obtain ⟨A'', uA'', w, -⟩ := hBC a u
  have ua := (unit_single a).2 u
  have h := ((predicate_iff_characterization C hd hP (unitary_twistOrbitSum_singleton hη d u) uA'').1 (weakBaseChange_isWeakInduction_twistOrbitSum C hd hP ua uA'' w)).2
  rw [twistOrbitSum_singleton, isobaricTwist_eq_map, Multiset.map_map] at h
  have h2 : (Multiset.range d).map (fun j => HeckePowerTwist η (j + 1) a) = (Multiset.range d).map fun j => HeckePowerTwist η j a := by
    rw [← h]; exact Multiset.map_congr rfl fun j _ => Tt_add η j 1 a
  exact ((shift_iff (fun j => HeckePowerTwist η j a) d).1 h2).trans (Tt_zero η a)
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl)
namespace Ai
section euler
variable {ι β : Type*}
theorem hasProd_group (p : ι → β) (F : β → Finset ι) (hF : ∀ i b, i ∈ F b ↔ p i = b) {x : ι → ℂ} {a : ℂ}
    (h : HasProd x a) : HasProd (fun b => ∏ i ∈ F b, x i) a := by
  unfold HasProd at *
  have ht : Tendsto (fun T : Finset β => T.biUnion F) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun s => ⟨s.image p, fun T hT i hi => ?_⟩
    exact Finset.mem_biUnion.2 ⟨p i, hT (Finset.mem_image_of_mem p hi), (hF i _).2 rfl⟩
  refine (h.comp ht).congr fun T => ?_
  simp only [Function.comp]
  rw [Finset.prod_biUnion]
  intro b _ b' _ hbb'
  refine Finset.disjoint_left.2 fun i h1 h2 => hbb' ?_
  rw [← (hF i b).1 h1, (hF i b').1 h2]
theorem hasProd_ungroup (p : ι → β) (F : β → Finset ι) (hF : ∀ i b, i ∈ F b ↔ p i = b) {x : ι → ℂ} {a : ℂ}
    (hm : Multipliable x) (h : HasProd (fun b => ∏ i ∈ F b, x i) a) : HasProd x a := by
  have h1 := hasProd_group p F hF hm.hasProd
  rw [h.unique h1]; exact hm.hasProd
theorem hasProd_compl (s : Finset ι) {x : ι → ℂ} {a : ℂ} (hx : ∀ i ∈ s, x i ≠ 0) (h : HasProd x a) :
    HasProd (fun i : {i // i ∉ s} => x i) (a * ∏ i ∈ s, (x i)⁻¹) := by
  have hy : HasProd (fun i => if i ∈ s then (x i)⁻¹ else 1) (∏ i ∈ s, (x i)⁻¹) := by
    have := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ι)
      (f := fun i => if i ∈ s then (x i)⁻¹ else 1) (s := s) (fun b hb => by simp [hb])
    rwa [Finset.prod_congr rfl fun b hb => if_pos hb] at this
  have h2 := h.mul hy
  have h3 : (fun i => x i * if i ∈ s then (x i)⁻¹ else 1) = Set.mulIndicator {i | i ∉ s} x := by
    funext i
    by_cases hi : i ∈ s
    · simp [hi, hx i hi]
    · simp [hi]
  rw [h3] at h2
  exact (hasProd_subtype_iff_mulIndicator (s := {i | i ∉ s})).2 h2
end euler
section nice
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {n N : ℕ}
def TwistedLocalLFactor (φ : CD S n) (P : ∀ v, Cl (ptV k v) → Polynomial ℂ) (s : ℂ) (v : {v // v ∉ S}) : ℂ :=
  ((φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹
def PartialEpsilonFactor (φ : CD S n) (ε : ∀ v, Cl (ptV k v) → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∏ᶠ v : {v // v ∉ S}, ((φ.D v).map fun a => ε v a s).prod
def FunctionalEquationCondition (φ : CD S n) (x₀ : ℝ) (τ : Cusp k (Fin N)) (aa bb H E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧
  ∀ P Pd ε, φ.LE τ P Pd ε → ∃ D Ep : ℂ → ℂ, ContinuousOn D {s | x₀ ≤ s.re} ∧ ContinuousOn Ep {s | x₀ ≤ s.re} ∧
    ∀ s : ℂ, x₀ ≤ s.re → D s ≠ 0 ∧ Ep s ≠ 0 ∧ Ep s = PartialEpsilonFactor φ ε (1 - s) ∧ HasProd (TwistedLocalLFactor φ P s) (E s) ∧
      HasProd (TwistedLocalLFactor φ Pd s) (D s) ∧ E (1 - s) * bb (1 - s) = aa (1 - s) * H s * Ep s * D s
def gLim (aa bb H : ℂ → ℂ) (s : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t : ℝ => aa (1 - (s + t)) * H (s + t) / bb (1 - (s + t))
theorem ev_ne {bb : ℂ → ℂ} (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (s : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), bb (1 - (s + t)) ≠ 0 := by
  have hz : ∀ z, ∀ᶠ u in 𝓝[≠] z, bb u ≠ 0 := by
    intro z
    rcases (hb.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso; apply hb0
      have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := bb) (U := Set.univ)
        (fun w _ => hb.analyticAt w) isPreconnected_univ (Set.mem_univ z) h
      funext w; exact this (Set.mem_univ w)
    · exact h
  have ht : Tendsto (fun t : ℝ => 1 - (s + t)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (1 - s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun t : ℝ => 1 - (s + (t : ℂ)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, sub_right_inj, add_eq_left, Complex.ofReal_eq_zero]
      exact ht.ne'
  exact ht.eventually (hz _)
theorem of_FEw {φ : CD S n} {x₀ : ℝ} {τ : Cusp k (Fin N)} {aa bb H E : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (h : FunctionalEquationCondition φ x₀ τ aa bb (fun s => H s * c) E) :
    φ.SatisfiesTwistedFunctionalEquation x₀ τ (fun s => gLim aa bb H s * c) E := by
  obtain ⟨hE, hEp, h⟩ := h
  refine ⟨hE, hEp, fun P Pd ε hl s hs => ?_⟩
  obtain ⟨D, Ep, hD, hEc, h⟩ := h P Pd ε hl
  obtain ⟨hD0, hEp0, hEpe, h1, h2, h3⟩ := h s hs
  refine ⟨D s, h1, h2, ?_⟩
  set R : ℂ → ℂ := fun u => E (1 - u) / (Ep u * D u) with hR
  have hRc : ContinuousWithinAt (fun t : ℝ => R (s + t)) (Set.Ioi 0) 0 := by
    have hRo : ContinuousOn R {s | x₀ ≤ s.re} := by
      refine ContinuousOn.div ?_ (hEc.mul hD) fun u hu => mul_ne_zero (h u hu).2.1 (h u hu).1
      exact (hE.continuous.comp (by fun_prop : Continuous fun u : ℂ => 1 - u)).continuousOn
    have hm : Set.MapsTo (fun t : ℝ => s + t) (Set.Ioi 0) {s | x₀ ≤ s.re} := fun t (ht : 0 < t) => by
      simp only [Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re]; linarith
    have hs' : s + ((0 : ℝ) : ℂ) ∈ {s | x₀ ≤ s.re} := by simpa using hs
    have hc : ContinuousWithinAt (fun t : ℝ => s + (t : ℂ)) (Set.Ioi 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ => s + (t : ℂ)).continuousWithinAt
    exact ContinuousWithinAt.comp (g := R) (hRo _ hs') hc hm
  have hlim : Tendsto (fun t : ℝ => aa (1 - (s + t)) * H (s + t) / bb (1 - (s + t))) (𝓝[>] (0 : ℝ)) (𝓝 (R s / c)) := by
    have hR0 : Tendsto (fun t : ℝ => R (s + t) / c) (𝓝[>] (0 : ℝ)) (𝓝 (R s / c)) := by
      have := hRc.tendsto.div_const c
      simpa using this
    refine hR0.congr' ?_
    filter_upwards [ev_ne hb hb0 s, self_mem_nhdsWithin] with t hbt (ht : 0 < t)
    have hst : x₀ ≤ (s + t).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    obtain ⟨hD1, hEp1, -, -, -, h4⟩ := h (s + t) hst
    simp only [hR]
    field_simp
    linear_combination h4
  have hg : gLim aa bb H s = R s / c := hlim.limUnder_eq
  have he : PartialEpsilonFactor φ ε (1 - s) = Ep s := hEpe.symm
  unfold PartialEpsilonFactor at he
  show E (1 - s) = gLim aa bb H s * c * _ * D s
  rw [hg, he]
  simp only [hR]
  field_simp
theorem isNiceConverseDatum_of_functionalEquation [IsCMField k] {m n : ℕ} (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k) (φ : CD T.S n) (x₀ : ℝ)
    (aa bb H : ℂ → ℂ) (κ : AutomorphicTensorProduct.Pl k → ℤ) (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0)
    (h : ∀ τ z, TwZ T l τ z → ∃ E, FunctionalEquationCondition φ x₀ τ aa bb (fun s => H s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(κ w * z w))) E) :
    IsNiceConverseDatum T l φ x₀ := by
  refine ⟨gLim aa bb H, κ, fun τ z hz => ?_⟩
  obtain ⟨E, hE⟩ := h τ z hz
  refine ⟨E, of_FEw ?_ hb hb0 hE⟩
  refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => SymplecticTransfer.residueCard_ne_zero₄ w (by exact_mod_cast h.1)
def FunctionalEquationOffDiscrete (φ : CD S n) (x₀ : ℝ) (τ : Cusp k (Fin N)) (aa bb H E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧
  ∀ P Pd ε, φ.LE τ P Pd ε → ∃ D Ep : ℂ → ℂ, ContinuousOn D {s | x₀ ≤ s.re} ∧ ContinuousOn Ep {s | x₀ ≤ s.re} ∧
    (∀ s : ℂ, x₀ ≤ s.re → D s ≠ 0 ∧ Ep s ≠ 0 ∧ Ep s = PartialEpsilonFactor φ ε (1 - s) ∧ HasProd (TwistedLocalLFactor φ P s) (E s) ∧
      HasProd (TwistedLocalLFactor φ Pd s) (D s)) ∧
    ∀ᶠ s in codiscrete ℂ, x₀ ≤ s.re → E (1 - s) * bb (1 - s) = aa (1 - s) * H s * Ep s * D s
theorem FunctionalEquationCondition.w {φ : CD S n} {x₀ : ℝ} {τ : Cusp k (Fin N)} {aa bb H E : ℂ → ℂ} (h : FunctionalEquationCondition φ x₀ τ aa bb H E) :
    FunctionalEquationOffDiscrete φ x₀ τ aa bb H E := by
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, fun P Pd ε hl => ?_⟩
  obtain ⟨D, Ep, hD, hE, h⟩ := h P Pd ε hl
  refine ⟨D, Ep, hD, hE, fun s hs => ?_, Eventually.of_forall fun s hs => (h s hs).2.2.2.2.2⟩
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h s hs
  exact ⟨a1, a2, a3, a4, a5⟩
theorem ev_ne_of_codiscrete {P : ℂ → Prop} (h : ∀ᶠ u in codiscrete ℂ, P u) (x : ℂ) : ∀ᶠ u in 𝓝[≠] x, P u := by
  have := (mem_codiscreteWithin.1 h) x (Set.mem_univ x)
  rw [Filter.disjoint_principal_right] at this
  filter_upwards [this] with u hu
  by_contra hP; exact hu ⟨Set.mem_univ u, hP⟩
theorem ev_right {P : ℂ → Prop} (h : ∀ᶠ u in codiscrete ℂ, P u) (s : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P (s + t) := by
  have ht : Tendsto (fun t : ℝ => s + t) (𝓝[>] (0 : ℝ)) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun t : ℝ => s + (t : ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
      exact ht.ne'
  exact ht.eventually (ev_ne_of_codiscrete h s)
theorem of_FEw' {φ : CD S n} {x₀ : ℝ} {τ : Cusp k (Fin N)} {aa bb H E : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (h : FunctionalEquationOffDiscrete φ x₀ τ aa bb (fun s => H s * c) E) :
    φ.SatisfiesTwistedFunctionalEquation x₀ τ (fun s => gLim aa bb H s * c) E := by
  obtain ⟨hE, hEp, h⟩ := h
  refine ⟨hE, hEp, fun P Pd ε hl s hs => ?_⟩
  obtain ⟨D, Ep, hD, hEc, h, hev⟩ := h P Pd ε hl
  obtain ⟨hD0, hEp0, hEpe, h1, h2⟩ := h s hs
  refine ⟨D s, h1, h2, ?_⟩
  set R : ℂ → ℂ := fun u => E (1 - u) / (Ep u * D u) with hR
  have hRc : ContinuousWithinAt (fun t : ℝ => R (s + t)) (Set.Ioi 0) 0 := by
    have hRo : ContinuousOn R {s | x₀ ≤ s.re} := by
      refine ContinuousOn.div ?_ (hEc.mul hD) fun u hu => mul_ne_zero (h u hu).2.1 (h u hu).1
      exact (hE.continuous.comp (by fun_prop : Continuous fun u : ℂ => 1 - u)).continuousOn
    have hm : Set.MapsTo (fun t : ℝ => s + t) (Set.Ioi 0) {s | x₀ ≤ s.re} := fun t (ht : 0 < t) => by
      simp only [Set.mem_setOf_eq, Complex.add_re, Complex.ofReal_re]; linarith
    have hs' : s + ((0 : ℝ) : ℂ) ∈ {s | x₀ ≤ s.re} := by simpa using hs
    have hc : ContinuousWithinAt (fun t : ℝ => s + (t : ℂ)) (Set.Ioi 0) 0 :=
      (by fun_prop : Continuous fun t : ℝ => s + (t : ℂ)).continuousWithinAt
    exact ContinuousWithinAt.comp (g := R) (hRo _ hs') hc hm
  have hlim : Tendsto (fun t : ℝ => aa (1 - (s + t)) * H (s + t) / bb (1 - (s + t))) (𝓝[>] (0 : ℝ)) (𝓝 (R s / c)) := by
    have hR0 : Tendsto (fun t : ℝ => R (s + t) / c) (𝓝[>] (0 : ℝ)) (𝓝 (R s / c)) := by
      have := hRc.tendsto.div_const c
      simpa using this
    refine hR0.congr' ?_
    filter_upwards [ev_ne hb hb0 s, self_mem_nhdsWithin, ev_right hev s] with t hbt (ht : 0 < t) h4
    have hst : x₀ ≤ (s + t).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    obtain ⟨hD1, hEp1, -, -, -⟩ := h (s + t) hst
    have h4 := h4 hst
    simp only [hR]
    field_simp
    linear_combination h4
  have hg : gLim aa bb H s = R s / c := hlim.limUnder_eq
  have he : PartialEpsilonFactor φ ε (1 - s) = Ep s := hEpe.symm
  unfold PartialEpsilonFactor at he
  show E (1 - s) = gLim aa bb H s * c * _ * D s
  rw [hg, he]
  simp only [hR]
  field_simp
theorem isNiceConverseDatum_of_functionalEquationOffDiscrete [IsCMField k] {m n : ℕ} (T : Types k (2 * m + 1)) (l : ArithProgressionWeights k) (φ : CD T.S n) (x₀ : ℝ)
    (aa bb H : ℂ → ℂ) (κ : AutomorphicTensorProduct.Pl k → ℤ) (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0)
    (h : ∀ τ z, TwZ T l τ z → ∃ E, FunctionalEquationOffDiscrete φ x₀ τ aa bb (fun s => H s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(κ w * z w))) E) :
    IsNiceConverseDatum T l φ x₀ := by
  refine ⟨gLim aa bb H, κ, fun τ z hz => ?_⟩
  obtain ⟨E, hE⟩ := h τ z hz
  refine ⟨E, of_FEw' ?_ hb hb0 hE⟩
  refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => SymplecticTransfer.residueCard_ne_zero₄ w (by exact_mod_cast h.1)
end nice
end Ai
end BaseChangeAndInduction
end
end
section
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
variable {α : Type}
def ipM (A B : Multiset α) : ℕ := (A.map fun a => B.count a).sum
theorem multisetInner_eq_sum (A B : Multiset α) :
    ipM A B = ∑ z ∈ (A + B).toFinset, A.count z * B.count z := by
  unfold ipM
  rw [Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]
  exact Finset.sum_subset (fun z hz => by
    rw [Multiset.mem_toFinset] at hz ⊢; exact Multiset.mem_add.2 (Or.inl hz)) (fun z _ hz => by
    rw [Multiset.mem_toFinset] at hz; simp [Multiset.count_eq_zero.2 hz])
theorem multisetInner_comm (A B : Multiset α) : ipM A B = ipM B A := by
  rw [multisetInner_eq_sum, multisetInner_eq_sum, add_comm A B]; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
theorem multisetInner_add_left (A A' B : Multiset α) : ipM (A + A') B = ipM A B + ipM A' B := by
  simp [ipM, Multiset.map_add]
theorem multisetInner_add_right (A B B' : Multiset α) : ipM A (B + B') = ipM A B + ipM A B' := by
  rw [multisetInner_comm, multisetInner_add_left, multisetInner_comm B, multisetInner_comm B']
theorem multisetInner_map {f : α → α} (hf : Function.Injective f) (A B : Multiset α) : ipM (A.map f) (B.map f) = ipM A B := by
  simp only [ipM, Multiset.map_map, Function.comp_def, Multiset.count_map_eq_count' f _ hf]
theorem multisetInner_sum_left {ι : Type} (s : Finset ι) (F : ι → Multiset α) (B : Multiset α) :
    ipM (∑ i ∈ s, F i) B = ∑ i ∈ s, ipM (F i) B := by
  induction s using Finset.induction_on with
  | empty => simp [ipM]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multisetInner_add_left, ih]
theorem multisetInner_sum_right {ι : Type} (s : Finset ι) (A : Multiset α) (F : ι → Multiset α) :
    ipM A (∑ i ∈ s, F i) = ∑ i ∈ s, ipM A (F i) := by
  rw [multisetInner_comm, multisetInner_sum_left]; exact Finset.sum_congr rfl fun i _ => multisetInner_comm _ _
theorem eq_of_multisetInner {P Q : Multiset α} (h : ipM P P + ipM Q Q = ipM P Q + ipM Q P) : P = Q := by
  rw [multisetInner_comm Q P] at h
  have e : ∀ z ∈ (P + Q).toFinset, ((P.count z : ℤ) - Q.count z) ^ 2 = 0 := by
    have hs : ∑ z ∈ (P + Q).toFinset, ((P.count z : ℤ) - Q.count z) ^ 2 = 0 := by
      have h0 : ipM P P + ipM Q Q = 2 * ipM P Q := by rw [h]; ring
      have h' : (ipM P P : ℤ) + ipM Q Q = 2 * ipM P Q := by exact_mod_cast h0
      have e1 := multisetInner_eq_sum P P; have e2 := multisetInner_eq_sum Q Q; have e3 := multisetInner_eq_sum P Q
      have s1 : (P + P).toFinset = (P + Q).toFinset ∨ True := Or.inr trivial
      clear s1
      have sub : ∀ A B : Multiset α, A.toFinset ⊆ (P + Q).toFinset → B.toFinset ⊆ (P + Q).toFinset →
          ∑ z ∈ (A + B).toFinset, A.count z * B.count z = ∑ z ∈ (P + Q).toFinset, A.count z * B.count z :=
        fun A B hA hB => Finset.sum_subset (fun z hz => by
          rw [Multiset.toFinset_add, Finset.mem_union] at hz; exact hz.elim (fun h => hA h) fun h => hB h)
          fun z _ hz => by
            rw [Multiset.toFinset_add, Finset.mem_union, not_or, Multiset.mem_toFinset, Multiset.mem_toFinset] at hz
            simp [Multiset.count_eq_zero.2 hz.1]
      have hP : P.toFinset ⊆ (P + Q).toFinset := fun z hz => by simp at hz ⊢; exact Or.inl hz
      have hQ : Q.toFinset ⊆ (P + Q).toFinset := fun z hz => by simp at hz ⊢; exact Or.inr hz
      rw [sub P P hP hP] at e1; rw [sub Q Q hQ hQ] at e2; rw [sub P Q hP hQ] at e3
      have : ∑ z ∈ (P + Q).toFinset, ((P.count z : ℤ) - Q.count z) ^ 2 =
          (ipM P P : ℤ) + ipM Q Q - 2 * ipM P Q := by
        rw [e1, e2, e3]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [this, h']; ring
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).1 hs
  ext z
  by_cases hz : z ∈ (P + Q).toFinset
  · have := e z hz
    have : (P.count z : ℤ) = Q.count z := by nlinarith [sq_nonneg ((P.count z : ℤ) - Q.count z)]
    exact_mod_cast this
  · rw [Multiset.toFinset_add, Finset.mem_union, not_or, Multiset.mem_toFinset, Multiset.mem_toFinset] at hz
    rw [Multiset.count_eq_zero.2 hz.1, Multiset.count_eq_zero.2 hz.2]
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
abbrev G4 := ZMod 2 × ZMod 2
theorem kleinFour_add_self (g : G4) : g + g = 0 := by revert g; decide
theorem card_kleinFour : Fintype.card G4 = 4 := by simp
variable {α : Type} (act : G4 → α → α)
def OrbitSum₃ (A : Multiset α) : Multiset α := ∑ g : G4, A.map (act g)
def NN (X Y : Multiset α) : ℕ := ∑ g : G4, ipM X (Y.map (act g))
theorem orbitSum_add₃ (A B : Multiset α) : OrbitSum₃ act (A + B) = OrbitSum₃ act A + OrbitSum₃ act B := by
  simp [OrbitSum₃, Multiset.map_add, Finset.sum_add_distrib]
variable (h0 : ∀ x, act 0 x = x) (hA : ∀ g h x, act h (act g x) = act (g + h) x)
include h0 in
theorem le_orbitSum (A : Multiset α) : A ≤ OrbitSum₃ act A := by
  have e : A.map (act 0) = A := (Multiset.map_congr rfl fun x _ => h0 x).trans (Multiset.map_id' A)
  calc A = A.map (act 0) := e.symm
    _ ≤ OrbitSum₃ act A := Finset.single_le_sum (f := fun g => A.map (act g)) (fun _ _ => Multiset.zero_le _)
      (Finset.mem_univ 0)
include hA in
theorem orbitSum_singleton_act (g : G4) (y : α) : OrbitSum₃ act {act g y} = OrbitSum₃ act {y} := by
  simp only [OrbitSum₃, Multiset.map_singleton, hA]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => rfl
include hA in
theorem ipM_Gs_eq_four_mul_NN (hinj : ∀ g, Function.Injective (act g)) (X Y : Multiset α) :
    ipM (OrbitSum₃ act X) (OrbitSum₃ act Y) = 4 * NN act X Y := by
  unfold OrbitSum₃ NN
  rw [multisetInner_sum_left]
  simp_rw [multisetInner_sum_right]
  have key : ∀ g h, ipM (X.map (act g)) (Y.map (act h)) = ipM X (Y.map (act (h - g))) := fun g h => by
    rw [← multisetInner_map (hinj g) X (Y.map (act (h - g))), Multiset.map_map]
    congr 2; funext y; simp [Function.comp, hA]
  simp_rw [key]
  have : ∀ g : G4, ∑ h : G4, ipM X (Y.map (act (h - g))) = ∑ h : G4, ipM X (Y.map (act h)) := fun g =>
    Fintype.sum_equiv (Equiv.subRight g) _ _ fun h => rfl
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, card_kleinFour, smul_eq_mul]
include hA in
theorem orbitSum_eq_of_inner (hinj : ∀ g, Function.Injective (act g)) {X Y : Multiset α}
    (h : NN act X X + NN act Y Y = NN act X Y + NN act Y X) : OrbitSum₃ act X = OrbitSum₃ act Y :=
  eq_of_multisetInner (by rw [ipM_Gs_eq_four_mul_NN act hA hinj, ipM_Gs_eq_four_mul_NN act hA hinj, ipM_Gs_eq_four_mul_NN act hA hinj, ipM_Gs_eq_four_mul_NN act hA hinj]; omega)
include h0 hA in
theorem match_ (X : Multiset α) : ∀ Y : Multiset α, OrbitSum₃ act X = OrbitSum₃ act Y →
    ∃ M : Multiset (α × G4), M.map Prod.fst = X ∧ M.map (fun p => act p.2 p.1) = Y := by
  induction X using Multiset.induction_on with
  | empty =>
    intro Y hY
    have : Y = 0 := Multiset.le_zero.1 (by
      have := le_orbitSum act h0 Y; rw [← hY] at this; simpa [OrbitSum₃] using this)
    exact ⟨0, by simp, by simp [this]⟩
  | cons x X ih =>
    intro Y hY
    have hx : x ∈ OrbitSum₃ act Y := hY ▸ Multiset.mem_of_le (le_orbitSum act h0 _) (Multiset.mem_cons_self x X)
    obtain ⟨g, -, hg⟩ := Multiset.mem_sum.1 hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hg
    have e1 : OrbitSum₃ act (act g y ::ₘ X) = OrbitSum₃ act {y} + OrbitSum₃ act X := by
      rw [← Multiset.singleton_add, orbitSum_add₃, orbitSum_singleton_act act hA]
    have e2 : OrbitSum₃ act Y = OrbitSum₃ act {y} + OrbitSum₃ act (Y.erase y) := by
      rw [← orbitSum_add₃, Multiset.singleton_add, Multiset.cons_erase hy]
    rw [e1, e2] at hY
    obtain ⟨M, m1, m2⟩ := ih _ (add_left_cancel hY)
    refine ⟨(act g y, g) ::ₘ M, by simp [m1], ?_⟩
    rw [Multiset.map_cons, m2, hA, kleinFour_add_self, h0, Multiset.cons_erase hy]
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicTensorProduct
def pm (z : ℂ) : Multiset ℂ := {z, -z}
theorem plusMinus_eq_of_sq_eq {z w : ℂ} (h : z ^ 2 = w ^ 2) : pm z = pm w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · rfl
  · simp only [pm, neg_neg]; exact Multiset.pair_comm _ _
theorem tens_add (S A B : Multiset ℂ) : tens S (A + B) = tens S A + tens S B := by
  simp [tens, Multiset.map_add, Multiset.bind_add]
theorem tens_nsmul (S A : Multiset ℂ) (n : ℕ) : tens S (n • A) = n • tens S A := by
  induction n with
  | zero => simp [tens]
  | succ n ih => rw [succ_nsmul, tens_add, ih, succ_nsmul]
theorem tensor_add_map_neg (S U : Multiset ℂ) :
    tens S (U + U.map Neg.neg) = (S.map (· ^ 2)).bind fun x => (U.map (· ^ 2)).bind fun y =>
      pm ((x * y) ^ ((2 : ℂ)⁻¹)) := by
  rw [Multiset.bind_map]
  unfold tens
  refine Multiset.bind_congr fun a _ => ?_
  rw [Multiset.bind_map, Multiset.map_add, Multiset.map_map]
  have e : ∀ u, pm ((a ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)) = pm (a * u) := fun u => plusMinus_eq_of_sq_eq (by
    rw [Complex.cpow_ofNat_inv_pow]; ring)
  simp only [e]
  induction U using Multiset.induction_on with
  | empty => simp
  | cons u U ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, Function.comp, pm] at ih ⊢
    rw [← ih]
    simp only [Multiset.insert_eq_cons, mul_neg, Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons]
    exact Multiset.cons_swap _ _ _
theorem tensor_add_map_neg_eq_of_sq {S S' U U' : Multiset ℂ} (hS : S.map (· ^ 2) = S'.map (· ^ 2)) (hU : U.map (· ^ 2) = U'.map (· ^ 2)) :
    tens S (U + U.map Neg.neg) = tens S' (U' + U'.map Neg.neg) := by
  rw [tensor_add_map_neg, tensor_add_map_neg, hS, hU]
theorem sq_inv (S : Multiset ℂ) : (S.map (·⁻¹)).map (· ^ 2) = (S.map (· ^ 2)).map (·⁻¹) := by
  simp [Multiset.map_map, inv_pow]
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
section h
variable {K : Fld} [NumberField K]
theorem cf_inj₂ {n : ℕ} {π π' : Cusp K (Fin n)} (h h' : 0 < n) : cf π h = cf π' h' ↔ π = π' :=
  ⟨fun e => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val e)).2, fun e => by subst e; rfl⟩
theorem Tt_fix_iff (η : Hecke K) (j : ℕ) (a : CF K) : HeckePowerTwist η j a = a ↔ a.f.tw (η.pow (j : ℤ)) = a.f :=
  cf_inj₂ (π := a.f.tw _) (π' := a.f) a.2 a.2
theorem Tt_inj (η : Hecke K) : Function.Injective (HeckePowerTwist η 1 : CF K → CF K) := by
  rintro ⟨⟨n, π⟩, h⟩ ⟨⟨n', π'⟩, h'⟩ e
  have e' := congrArg Subtype.val e
  obtain ⟨rfl, e2⟩ := Sigma.mk.inj_iff.1 e'
  have := tw_inj _ (eq_of_heq e2)
  subst this; rfl
theorem isobaricTwist_pow_eq_map (η : Hecke K) (j : ℕ) (M : Isob K) : twI (η.pow (j : ℤ)) M = M.map (HeckePowerTwist η j) := rfl
theorem twistOrbitSum_of_twist_stable {η : Hecke K} {M : Isob K} (h : twI η M = M) (d : ℕ) : twistOrbitSum η d M = d • M := by
  have e : ∀ j : ℕ, M.map (HeckePowerTwist η j) = M := fun j => by
    induction j with
    | zero => exact (Multiset.map_congr rfl fun x _ => Tt_zero η x).trans (Multiset.map_id' M)
    | succ j ih =>
      rw [show HeckePowerTwist η (j + 1) = HeckePowerTwist η 1 ∘ HeckePowerTwist η j from funext fun x => Tt_add η j 1 x, ← Multiset.map_map, ih,
        ← isobaricTwist_eq_map, h]
  simp only [twistOrbitSum, isobaricTwist_pow_eq_map, e, Finset.sum_const, Finset.card_range]
theorem nsmul_cancel {α : Type} {n : ℕ} (hn : 0 < n) {X Y : Multiset α} (h : n • X = n • Y) : X = Y :=
  Multiset.ext.2 fun a => Nat.eq_of_mul_eq_mul_left hn (by
    rw [← Multiset.count_nsmul, ← Multiset.count_nsmul, h])
theorem card_le_isobaricInner (A : Isob K) : Multiset.card A ≤ ipI A A := card_le_sum_count A
theorem isobaricInner_replicate (a : CF K) (m : ℕ) : ipI (Multiset.replicate m a) (Multiset.replicate m a) = m * m := by
  simp [ipI, Multiset.map_replicate]
theorem unit_sum {L : Fld} [NumberField L] {F : CF L → Isob K} {M : Isob L} (h : ∀ y ∈ M, AutomorphicTensorProduct.Unit (F y)) :
    AutomorphicTensorProduct.Unit (M.map F).sum := fun π hπ => by
  obtain ⟨X, hX, hπX⟩ := Multiset.mem_join.1 hπ
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hX
  exact h y hy π hπX
end h
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem isWeakInduction_sum₂ (hW : WeakLiftFormalProperties) (h : k ≤ k') (F : CF k' → Isob k) (M : Isob k') (hF : ∀ y ∈ M, IsWeakAutomorphicInduction h {y} (F y)) :
    M ≠ 0 → IsWeakAutomorphicInduction h M (M.map F).sum := by
  induction M using Multiset.induction with
  | empty => intro h0; exact absurd rfl h0
  | cons y M ih =>
    intro _
    rw [Multiset.map_cons, Multiset.sum_cons, ← Multiset.singleton_add]
    by_cases hM : M = 0
    · subst hM; simpa using hF y (Multiset.mem_cons_self _ _)
    · exact ((hW k k' h (F y) _ {y} M).1 (hF y (Multiset.mem_cons_self _ _))).1
        (ih (fun z hz => hF z (Multiset.mem_cons_of_mem hz)) hM)
theorem Tc_degree_eq_self (C : CycExt k k' d s σ η) (b : CF k') : Tc σ d b = b := by
  show cf (b.f.cj (σ ^ d)) b.2 = b
  rw [sig_pow C, cusp_conj_one]; rfl
theorem Tc_one_injective (C : CycExt k k' d s σ η) (hd : d.Prime) : Function.Injective (Tc σ 1 : CF k' → CF k') := fun y y' e => by
  have k1 : ∀ z, Tc σ (d - 1) (Tc σ 1 z) = z := fun z => by
    rw [← galoisPowerConjugate_add, Nat.add_sub_of_le hd.one_lt.le, Tc_degree_eq_self C]
  rw [← k1 y, e, k1]
theorem orb_fix {σ' : k' ≃+* k'} {b : CF k'} (h : Tc σ' 1 b = b) (d : ℕ) : orb σ' d {b} = Multiset.replicate d b := by
  have fx : ∀ j, Tc σ' j b = b := fun j => by
    simpa using per_mul (fun j => Tc σ' j) (galoisPowerConjugate_add σ') (galoisPowerConjugate_zero σ') h j
  rw [orb_single]; simp [fx]
theorem count_galoisOrbit_eq_one (C : CycExt k k' d s σ η) (hd : d.Prime) {b : CF k'} (hb1 : Tc σ 1 b ≠ b) :
    (orb σ d {b}).count b = 1 := by
  have inj := per_inj (fun j => Tc σ j) (galoisPowerConjugate_add σ) (galoisPowerConjugate_zero σ) hd (Tc_degree_eq_self C b) hb1
  have := count_orbit (fun j => Tc σ j b) hd.pos fun j hj hjd e => by have := inj j hjd 0 hd.pos e; omega
  rw [orb_single]; simpa [galoisPowerConjugate_zero] using this
variable (C : CycExt k k' d s σ η) (hd : d.Prime) (hP : P1)
include C hd hP
theorem cl1 (hW : WeakLiftFormalProperties) (hAI : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b})
    (hBC : ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) (a : CF k) (A' : Isob k') (ua : AutomorphicTensorProduct.Unit {a}) (uA' : AutomorphicTensorProduct.Unit A')
    (w : WBC C.le {a} A') : (twI η {a} ≠ {a} → A'.card = 1) ∧ (twI η {a} = {a} → ∃ b : CF k', AutomorphicTensorProduct.Unit {b} ∧
      A' = orb σ d {b} ∧ cjI σ {b} ≠ {b} ∧ IsWeakAutomorphicInduction C.le {b} {a}) := by
  have u := (unit_single a).1 ua
  have hip : ipI A' A' = ((Multiset.range d).map fun j => HeckePowerTwist η j a).count a := by
    rw [scalarProduct_weakBaseChange C hd hP ua ua uA' uA' w w, twistOrbitSum_singleton, isobaricInner_singleton]
  have tw1 : twI η {a} = {a} ↔ HeckePowerTwist η 1 a = a := by rw [isobaricTwist_eq_map, Multiset.map_singleton, Multiset.singleton_inj]
  have hT := Tt_add η
  have h0 := Tt_zero η
  constructor
  · intro hne
    rw [Ne, tw1] at hne
    have nf : ∀ j, 0 < j → j < d → HeckePowerTwist η j a ≠ a := fun j hj hjd e => hne (by
      have hη := hecke_unitary_of_twist_pow_eq_self a.2 η hj ((Tt_fix_iff η j a).1 e)
      have hp := eta_per C hd hP hBC hη u
      exact per_one (fun j => HeckePowerTwist η j) hT h0 hd hp e fun hdv => by have := Nat.le_of_dvd hj hdv; omega)
    have c1 : ipI A' A' = 1 := by
      rw [hip]
      have := count_orbit (fun j => HeckePowerTwist η j a) hd.pos fun j hj hjd => by simpa [h0] using nf j hj hjd
      simpa [h0] using this
    have cl := card_le_isobaricInner A'
    have ne : A' ≠ 0 := by rintro rfl; rw [show ipI (0 : Isob k') 0 = 0 from rfl] at c1; omega
    have := Multiset.card_pos.2 ne; omega
  · intro heq
    have fx : ∀ j, HeckePowerTwist η j a = a := fun j => by simpa using per_mul (fun j => HeckePowerTwist η j) hT h0 (tw1.1 heq) j
    have orbT_eq : twistOrbitSum η d {a} = Multiset.replicate d a := by rw [twistOrbitSum_singleton]; simp [fx]
    have hipd : ipI A' A' = d := by rw [scalarProduct_weakBaseChange C hd hP ua ua uA' uA' w w, orbT_eq, isobaricInner_singleton, Multiset.count_replicate_self]
    have stab := weakBaseChange_conj_stable C hd hP ua uA' w
    by_cases hx : ∃ b ∈ A', Tc σ 1 b ≠ b
    · obtain ⟨b, hb, hb1⟩ := hx
      have inj := per_inj (fun j => Tc σ j) (galoisPowerConjugate_add σ) (galoisPowerConjugate_zero σ) hd (Tc_degree_eq_self C b) hb1
      have hA' : A' = orb σ d {b} := by
        rw [orb_single]
        exact orbit_eq (fun j => Tc σ j b) A' inj (fun i _ => Tc_mem_of_conj_invariant stab hb i) (le_of_eq hipd)
      have ub : b.f.Unitary := uA' b hb
      have ub' := (unit_single b).2 ub
      refine ⟨b, ub', hA', fun e => hb1 ?_, ?_⟩
      · rw [isobaricConj_eq_map, Multiset.map_singleton, Multiset.singleton_inj] at e; exact e
      · obtain ⟨Ab, uAb, wb, -⟩ := hAI b ub
        have c1 : ipI Ab {a} = 1 := by
          rw [scalarProduct_induction_baseChange_adjoint C hd hP uAb ua ub' uA' wb w, isobaricInner_singleton, hA', count_galoisOrbit_eq_one C hd hb1]
        have c2 : ipI Ab Ab = 1 := by
          rw [scalarProduct_isWeakInduction C hd hP uAb uAb ub' ub' wb wb, isobaricInner_singleton, count_galoisOrbit_eq_one C hd hb1]
        rw [isobaricScalarProduct_singleton_right] at c1
        have ha : a ∈ Ab := Multiset.count_pos.1 (by omega)
        have : Ab = {a} := by
          have cp := Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩
          have hc1 : Multiset.card Ab = 1 := by have := (card_le_isobaricInner Ab).trans c2.le; omega
          obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 hc1
          rw [hx] at ha ⊢; rw [Multiset.mem_singleton.1 ha]
        rw [← this]; exact wb
    · exfalso
      simp only [not_exists, not_and, not_not] at hx
      let F : CF k' → Isob k := fun y => if h : y.f.Unitary then (hAI y h).choose else 0
      have hF : ∀ y ∈ A', AutomorphicTensorProduct.Unit (F y) ∧ IsWeakAutomorphicInduction C.le {y} (F y) := fun y hy => by
        have e : F y = (hAI y (uA' y hy)).choose := dif_pos (uA' y hy)
        rw [e]; exact ⟨(hAI y (uA' y hy)).choose_spec.1, (hAI y (uA' y hy)).choose_spec.2.1⟩
      have ne : A' ≠ 0 := by
        have := hd.pos; rintro rfl; rw [show ipI (0 : Isob k') 0 = 0 from rfl] at hipd; omega
      have wS := isWeakInduction_sum₂ hW C.le F A' (fun y hy => (hF y hy).2) ne
      have uS := unit_sum fun y hy => (hF y hy).1
      have uR := unit_rep u d
      have uO := unit_orb σ d uA'
      have wR : IsWeakAutomorphicInduction C.le A' (Multiset.replicate d a) := orbT_eq ▸ weakBaseChange_isWeakInduction_twistOrbitSum C hd hP ua uA' w
      obtain ⟨bS, sS⟩ := (predicate_iff_characterization C hd hP uS uA').1 wS
      obtain ⟨bR, sR⟩ := (predicate_iff_characterization C hd hP uR uA').1 wR
      have e := twistOrbitSum_eq_of_same_weakBaseChange C hd hP uS uR uO bS bR
      rw [twistOrbitSum_of_twist_stable sS, twistOrbitSum_of_twist_stable sR] at e
      have eS := nsmul_cancel hd.pos e
      obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero ne
      have le : F y ≤ Multiset.replicate d a := eS ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem F hy)
      obtain ⟨m, -, hm⟩ := Multiset.le_replicate_iff.1 le
      have uy := (unit_single y).2 (uA' y hy)
      have c := scalarProduct_isWeakInduction C hd hP (hF y hy).1 (hF y hy).1 uy uy (hF y hy).2 (hF y hy).2
      rw [isobaricInner_singleton, orb_fix (hx y hy), Multiset.count_replicate_self, hm, isobaricInner_replicate] at c
      rcases Nat.prime_mul_iff.1 (c ▸ hd) with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> exact Nat.not_prime_one hp
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem card_orb (σ' : k' ≃+* k') (d : ℕ) (M : Isob k') : Multiset.card (orb σ' d M) = d * Multiset.card M := by
  induction d with
  | zero => simp [orb]
  | succ d ih =>
    simp only [orb] at ih ⊢
    rw [Finset.sum_range_succ, Multiset.card_add, ih]; simp [cjI]; ring
theorem le_orb (σ' : k' ≃+* k') {d : ℕ} (hd : 0 < d) (M : Isob k') : M ≤ orb σ' d M := by
  have e : cjI (σ' ^ 0) M = M := by
    rw [pow_zero]
    exact (Multiset.map_congr rfl fun π _ => by rw [cusp_conj_one]; rfl).trans (Multiset.map_id' M)
  calc M = cjI (σ' ^ 0) M := e.symm
    _ ≤ orb σ' d M := Finset.single_le_sum (f := fun j => cjI (σ' ^ j) M) (fun _ _ => Multiset.zero_le _)
      (Finset.mem_range.2 hd)
theorem tw_one_unit {a : CF k} (u : (HeckePowerTwist η 1 a).f.Unitary) : (a.f.tw η).Unitary := by
  change (a.f.tw (η.pow ((1 : ℕ) : ℤ))).Unitary at u; rwa [pow_one'] at u
variable (C : CycExt k k' d s σ η) (hd : d.Prime) (hP : P1)
include C hd hP
theorem cl2 (hS : UnitaryIsobaricStrongMultiplicityOne) (hW : WeakLiftFormalProperties) (hAI : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b})
    (hBC : ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) (b : CF k') (A : Isob k) (ub' : AutomorphicTensorProduct.Unit {b}) (uA : AutomorphicTensorProduct.Unit A)
    (w : IsWeakAutomorphicInduction C.le {b} A) : (cjI σ {b} ≠ {b} → A.card = 1) ∧ (cjI σ {b} = {b} → ∃ a : CF k, AutomorphicTensorProduct.Unit {a} ∧
      A = twistOrbitSum η d {a} ∧ WBC C.le {a} {b}) := by
  have ub := (unit_single b).1 ub'
  have hip : ipI A A = (orb σ d {b}).count b := by rw [scalarProduct_isWeakInduction C hd hP uA uA ub' ub' w w, isobaricInner_singleton]
  have stab : twI η A = A := ((predicate_iff_characterization C hd hP uA ub').1 w).2
  have cj1 : cjI σ {b} = {b} ↔ Tc σ 1 b = b := by rw [isobaricConj_eq_map, Multiset.map_singleton, Multiset.singleton_inj]
  constructor
  · intro hne
    rw [Ne, cj1] at hne
    have c1 : ipI A A = 1 := by rw [hip, count_galoisOrbit_eq_one C hd hne]
    have cl := card_le_isobaricInner A
    have ne : A ≠ 0 := by rintro rfl; rw [show ipI (0 : Isob k) 0 = 0 from rfl] at c1; omega
    have := Multiset.card_pos.2 ne; omega
  · intro heq
    have hb1 := cj1.1 heq
    have hipd : ipI A A = d := by rw [hip, orb_fix hb1, Multiset.count_replicate_self]
    have ne : A ≠ 0 := by
      have := hd.pos; rintro rfl; rw [show ipI (0 : Isob k) 0 = 0 from rfl] at hipd; omega
    by_cases hx : ∃ a ∈ A, HeckePowerTwist η 1 a ≠ a
    · obtain ⟨a, ha, ha1⟩ := hx
      have ua := uA a ha
      have ua' := (unit_single a).2 ua
      have hη := hecke_unitary_of_unitary_twist a.2 η ua (tw_one_unit (uA _ (Tt_mem stab ha 1)))
      have per := eta_per C hd hP hBC hη ua
      have inj := per_inj (fun j => HeckePowerTwist η j) (Tt_add η) (Tt_zero η) hd per ha1
      have hA : A = twistOrbitSum η d {a} := by
        rw [twistOrbitSum_singleton]; exact orbit_eq _ A inj (fun i _ => Tt_mem stab ha i) (le_of_eq hipd)
      refine ⟨a, ua', hA, ?_⟩
      obtain ⟨A'', uA'', w'', -⟩ := hBC a ua
      have wa : IsWeakAutomorphicInduction C.le A'' A := hA ▸ weakBaseChange_isWeakInduction_twistOrbitSum C hd hP ua' uA'' w''
      have b1 := ((predicate_iff_characterization C hd hP uA uA'').1 wa).1
      have b2 := ((predicate_iff_characterization C hd hP uA ub').1 w).1
      rw [orb_fix hb1] at b2
      have e := weakBaseChange_unique₄ hS C.le (unit_orb σ d uA'') (unit_rep ub d) b1 b2
      obtain ⟨m, -, hm⟩ := Multiset.le_replicate_iff.1 (e ▸ le_orb σ hd.pos A'')
      have cm := congrArg Multiset.card e
      rw [card_orb, hm, Multiset.card_replicate, Multiset.card_replicate] at cm
      have m1 : m = 1 := by
        have := hd.pos
        exact (Nat.mul_eq_left this.ne').1 cm
      rw [hm, m1, Multiset.replicate_one] at w''; exact w''
    · exfalso
      simp only [not_exists, not_and, not_not] at hx
      obtain ⟨x, hx0⟩ := Multiset.exists_mem_of_ne_zero ne
      have ux := uA x hx0
      have ux' := (unit_single x).2 ux
      obtain ⟨A'', uA'', wx, -⟩ := hBC x ux
      have tx : twI η {x} = {x} := by rw [isobaricTwist_eq_map, Multiset.map_singleton, hx x hx0]
      obtain ⟨c, -, hc, hc1, -⟩ := (cl1 C hd hP hW hAI hBC x A'' ux' uA'' wx).2 tx
      have e := scalarProduct_induction_baseChange_adjoint C hd hP uA ux' ub' uA'' w wx
      rw [isobaricScalarProduct_singleton_right, isobaricInner_singleton, hc, orb_single] at e
      have : b ∈ (Multiset.range d).map fun j => Tc σ j c :=
        Multiset.count_pos.1 (by rw [← e]; exact Multiset.count_pos.2 hx0)
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 this
      have hjd := Multiset.mem_range.1 hj
      have e1 : Tc σ (j + 1) c = Tc σ j c := by rw [galoisPowerConjugate_add]; exact hb1
      have e2 := congrArg (Tc σ (d - j)) e1
      rw [← galoisPowerConjugate_add, ← galoisPowerConjugate_add, show j + 1 + (d - j) = d + 1 by omega, show j + (d - j) = d by omega, galoisPowerConjugate_add,
        Tc_degree_eq_self C] at e2
      exact hc1 (by rw [isobaricConj_eq_map, Multiset.map_singleton, e2])
theorem cl5 (a a' : CF k) (b : CF k') (ua : AutomorphicTensorProduct.Unit {a}) (ua' : AutomorphicTensorProduct.Unit {a'}) (ub : AutomorphicTensorProduct.Unit {b})
    (w : WBC C.le {a} {b}) (w' : WBC C.le {a'} {b}) : ∃ j : ℕ, ({a'} : Isob k) = twI (η.pow j) {a} := by
  have e := twistOrbitSum_eq_of_same_weakBaseChange C hd hP ua ua' ub w w'
  have : a' ∈ twistOrbitSum η d {a} := by
    rw [e, twistOrbitSum_singleton]; exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hd.pos, Tt_zero η a'⟩
  rw [twistOrbitSum_singleton] at this
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
  exact ⟨j, by rw [isobaricTwist_pow_eq_map, Multiset.map_singleton, hj]⟩
end BaseChangeAndInduction.TwistActionPoleCount
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable (C : CycExt k k' d s σ η) (hd : d.Prime) (hP : P1)
include C hd hP
theorem cl3 (hS : UnitaryIsobaricStrongMultiplicityOne) (hW : WeakLiftFormalProperties) (hAI : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b})
    (hBC : ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) (n : ℕ) : ∀ A' : Isob k', Multiset.card A' = n → AutomorphicTensorProduct.Unit A' →
    cjI σ A' = A' → ∃ A, AutomorphicTensorProduct.Unit A ∧ WBC C.le A A' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A' hn uA' st
  by_cases h0 : A' = 0
  · exact ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), h0 ▸ weakBaseChange_zero₃ C.le⟩
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
  have ux := uA' x hx
  have ux' := (unit_single x).2 ux
  have cp := Multiset.card_pos.2 h0
  obtain ⟨Ax, uAx, wx, -⟩ := hAI x ux
  by_cases hx1 : Tc σ 1 x = x
  · have cjx : cjI σ {x} = {x} := by rw [isobaricConj_eq_map, Multiset.map_singleton, hx1]
    obtain ⟨a, ua, -, wa⟩ := (cl2 C hd hP hS hW hAI hBC x Ax ux' uAx wx).2 cjx
    have stR : cjI σ (A'.erase x) = A'.erase x := by
      rw [isobaricConj_eq_map, Multiset.map_erase _ (Tc_one_injective C hd), ← isobaricConj_eq_map, st, hx1]
    have cR : Multiset.card (A'.erase x) < n := by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega
    obtain ⟨A0, u0, w0⟩ := ih _ cR _ rfl (unit_le uA' (Multiset.erase_le x A')) stR
    refine ⟨{a} + A0, unit_add ua u0, ?_⟩
    have := ((hW k k' C.le {a} A0 {x} (A'.erase x)).2 wa).1 w0
    have e : ({x} : Isob k') + A'.erase x = A' := by rw [Multiset.singleton_add, Multiset.cons_erase hx]
    rwa [e] at this
  · have inj := per_inj (fun j => Tc σ j) (galoisPowerConjugate_add σ) (galoisPowerConjugate_zero σ) hd (Tc_degree_eq_self C x) hx1
    have nd : ((Multiset.range d).map fun j => Tc σ j x).Nodup := Multiset.Nodup.map_on
      (fun i hi j hj e => inj i (Multiset.mem_range.1 hi) j (Multiset.mem_range.1 hj) e) (Multiset.nodup_range d)
    have le : ((Multiset.range d).map fun j => Tc σ j x) ≤ A' := (Multiset.le_iff_subset nd).2 fun y hy => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy; exact Tc_mem_of_conj_invariant st hx i
    have stO : ((Multiset.range d).map fun j => Tc σ j x).map (Tc σ 1) = (Multiset.range d).map fun j => Tc σ j x := by
      rw [Multiset.map_map, ← (shift_iff (fun j => Tc σ j x) d).2 (by rw [Tc_degree_eq_self C, galoisPowerConjugate_zero])]
      exact Multiset.map_congr rfl fun j _ => (galoisPowerConjugate_add σ j 1 x).symm
    have stR : cjI σ (A' - (Multiset.range d).map fun j => Tc σ j x) = A' - (Multiset.range d).map fun j => Tc σ j x := by
      rw [isobaricConj_eq_map, map_sub_inj (Tc_one_injective C hd), ← isobaricConj_eq_map, st, stO]
    have cR : Multiset.card (A' - (Multiset.range d).map fun j => Tc σ j x) < n := by
      have := Multiset.card_le_card le
      rw [Multiset.card_sub le]; simp only [Multiset.card_map, Multiset.card_range] at this ⊢
      have := hd.pos; omega
    obtain ⟨A0, u0, w0⟩ := ih _ cR _ rfl (unit_le uA' (Multiset.sub_le_self _ _)) stR
    have wO := ((predicate_iff_characterization C hd hP uAx ux').1 wx).1
    rw [orb_single] at wO
    refine ⟨Ax + A0, unit_add uAx u0, ?_⟩
    have := ((hW k k' C.le Ax A0 _ _).2 wO).1 w0
    rwa [add_tsub_cancel_of_le le] at this
theorem cl4 (hW : WeakLiftFormalProperties) (hAI : ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b})
    (hBC : ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}) (n : ℕ) : ∀ A : Isob k, Multiset.card A = n → AutomorphicTensorProduct.Unit A →
    twI η A = A → ∃ B, AutomorphicTensorProduct.Unit B ∧ IsWeakAutomorphicInduction C.le B A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn uA st
  by_cases h0 : A = 0
  · exact ⟨0, fun _ h => absurd h (Multiset.notMem_zero _), h0 ▸ isWeakInduction_zero C.le⟩
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
  have ux := uA x hx
  have ux' := (unit_single x).2 ux
  have cp := Multiset.card_pos.2 h0
  obtain ⟨A'', uA'', wx, -⟩ := hBC x ux
  by_cases hx1 : HeckePowerTwist η 1 x = x
  · have tx : twI η {x} = {x} := by rw [isobaricTwist_eq_map, Multiset.map_singleton, hx1]
    obtain ⟨b, ub, -, -, wb⟩ := (cl1 C hd hP hW hAI hBC x A'' ux' uA'' wx).2 tx
    have stR : twI η (A.erase x) = A.erase x := by
      rw [isobaricTwist_eq_map, Multiset.map_erase _ (Tt_inj η), ← isobaricTwist_eq_map, st, hx1]
    have cR : Multiset.card (A.erase x) < n := by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega
    obtain ⟨B0, u0, w0⟩ := ih _ cR _ rfl (unit_le uA (Multiset.erase_le x A)) stR
    refine ⟨{b} + B0, unit_add ub u0, ?_⟩
    have := ((hW k k' C.le {x} (A.erase x) {b} B0).1 wb).1 w0
    have e : ({x} : Isob k) + A.erase x = A := by rw [Multiset.singleton_add, Multiset.cons_erase hx]
    rwa [e] at this
  · have hη := hecke_unitary_of_unitary_twist x.2 η ux (tw_one_unit (uA _ (Tt_mem st hx 1)))
    have per := eta_per C hd hP hBC hη ux
    have inj := per_inj (fun j => HeckePowerTwist η j) (Tt_add η) (Tt_zero η) hd per hx1
    have nd : ((Multiset.range d).map fun j => HeckePowerTwist η j x).Nodup := Multiset.Nodup.map_on
      (fun i hi j hj e => inj i (Multiset.mem_range.1 hi) j (Multiset.mem_range.1 hj) e) (Multiset.nodup_range d)
    have le : ((Multiset.range d).map fun j => HeckePowerTwist η j x) ≤ A := (Multiset.le_iff_subset nd).2 fun y hy => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy; exact Tt_mem st hx i
    have stO : ((Multiset.range d).map fun j => HeckePowerTwist η j x).map (HeckePowerTwist η 1) = (Multiset.range d).map fun j => HeckePowerTwist η j x := by
      rw [Multiset.map_map, ← (shift_iff (fun j => HeckePowerTwist η j x) d).2 (by rw [per, Tt_zero])]
      exact Multiset.map_congr rfl fun j _ => (Tt_add η j 1 x).symm
    have stR : twI η (A - (Multiset.range d).map fun j => HeckePowerTwist η j x) = A - (Multiset.range d).map fun j => HeckePowerTwist η j x := by
      rw [isobaricTwist_eq_map, map_sub_inj (Tt_inj η), ← isobaricTwist_eq_map, st, stO]
    have cR : Multiset.card (A - (Multiset.range d).map fun j => HeckePowerTwist η j x) < n := by
      have := Multiset.card_le_card le
      rw [Multiset.card_sub le]; simp only [Multiset.card_map, Multiset.card_range] at this ⊢
      have := hd.pos; omega
    obtain ⟨B0, u0, w0⟩ := ih _ cR _ rfl (unit_le uA (Multiset.sub_le_self _ _)) stR
    have wO := weakBaseChange_isWeakInduction_twistOrbitSum C hd hP ux' uA'' wx
    rw [twistOrbitSum_singleton] at wO
    refine ⟨A'' + B0, unit_add uA'' u0, ?_⟩
    have := ((hW k k' C.le _ _ A'' B0).1 wO).1 w0
    rwa [add_tsub_cancel_of_le le] at this
end BaseChangeAndInduction.TwistActionPoleCount
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicTensorProduct TwistActionPoleCount
theorem f33 : P1 → UnitaryIsobaricStrongMultiplicityOne → WeakLiftFormalProperties → Glob → CyclicLiftsFromCuspidalCase := by
  intro hP hS hW _ k k' _ _ d s σ η C hd hAI hBC
  exact ⟨fun a A' ua uA' w => cl1 C hd hP hW hAI hBC a A' ua uA' w,
    fun b A ub uA w => cl2 C hd hP hS hW hAI hBC b A ub uA w,
    fun A' uA' st => cl3 C hd hP hS hW hAI hBC _ A' rfl uA' st,
    fun A uA st => cl4 C hd hP hW hAI hBC _ A rfl uA st,
    fun a a' b ua ua' ub w w' => cl5 C hd hP a a' b ua ua' ub w w'⟩
end BaseChangeAndInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
namespace CyclicBaseChange₃
open WeilDeligneTheory

theorem exists_pow_ne {K : Type*} [Field K] [Infinite K] (e : K ≃+* K) (he : e ≠ RingEquiv.refl K) {N : ℕ}
    (hN : 0 < N) : ∃ g : K, g ≠ 0 ∧ e g ^ N ≠ g ^ N := by
  by_contra! H
  set R := (Polynomial.nthRoots N (1 : K)).toFinset
  have hR : ∀ x : K, x ≠ 0 → e x / x ∈ R := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hN, div_pow, H x hx, div_self (pow_ne_zero _ hx)]
  set F : Finset K := {0, -1} ∪ (R ×ˢ R).image fun p => (1 - p.1) / (p.1 - p.2)
  have hF : ∀ x : K, e x ≠ x → x ∈ F := by
    intro x hx
    by_cases h0 : x = 0
    · simp [F, h0]
    by_cases h1 : x + 1 = 0
    · have : x = -1 := by linear_combination h1
      simp [F, this]
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e (x + 1) / (x + 1), e x / x),
      Finset.mem_product.2 ⟨hR _ h1, hR _ h0⟩, ?_⟩)
    set α := e (x + 1) / (x + 1)
    set β := e x / x
    have hα : α * (x + 1) = e x + 1 := by simp only [α]; rw [div_mul_cancel₀ _ h1, map_add, map_one]
    have hβ : β * x = e x := by simp only [β]; rw [div_mul_cancel₀ _ h0]
    have hb1 : β ≠ 1 := fun e1 => hx (by rw [← hβ, e1, one_mul])
    have hab : α - β ≠ 0 := by
      intro e2
      have h3 : α = β := sub_eq_zero.1 e2
      have h4 : α = 1 := by linear_combination hα - hβ - x * h3
      exact hb1 (h3 ▸ h4)
    show (1 - α) / (α - β) = x
    rw [div_eq_iff hab]
    linear_combination hβ - hα
  apply he
  ext y
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F ∪ F.image fun t => t - y)
  rw [Finset.mem_union, not_or, Finset.mem_image, not_exists] at hx
  have e1 : e x = x := by by_contra h; exact hx.1 (hF x h)
  have e2 : e (x + y) = x + y := by
    by_contra h
    exact hx.2 (x + y) ⟨hF _ h, by ring⟩
  rw [map_add, e1] at e2
  simpa using e2

variable {x : Pt}

def U1 (x : Pt) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : Subgroup x.Kˣ where
  carrier := {u | ‖(u : x.K) - 1‖ < r}
  one_mem' := by simpa using h0
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    have na : ‖(a : x.K)‖ = 1 := by
      have : (a : x.K) = ((a : x.K) - 1) + 1 := by ring
      rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith)]
      simp only [norm_one]; exact max_eq_right (by linarith)
    have : (a : x.K) * b - 1 = a * (b - 1) + (a - 1) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ha)
    rw [norm_mul, na, one_mul]; exact hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have na : ‖(a : x.K)‖ = 1 := by
      have : (a : x.K) = ((a : x.K) - 1) + 1 := by ring
      rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; linarith)]
      simp only [norm_one]; exact max_eq_right (by linarith)
    have : ((a⁻¹ : x.Kˣ) : x.K) - 1 = (a⁻¹ : x.Kˣ) * (1 - a) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rw [this, norm_mul, norm_sub_rev]
    have : ‖((a⁻¹ : x.Kˣ) : x.K)‖ = 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv, na, inv_one]
    rw [this, one_mul]; exact ha

theorem U1_open (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : IsOpen (U1 x r h0 h1 : Set x.Kˣ) := by
  show IsOpen {u : x.Kˣ | ‖(u : x.K) - 1‖ < r}
  exact isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const

def fQ : ℚ →+ Additive ℂˣ where
  toFun q := Additive.ofMul (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) (Complex.exp_ne_zero _))
  map_zero' := by apply Additive.toMul.injective; ext; simp
  map_add' a b := by apply Additive.toMul.injective; ext; simp [mul_add, Complex.exp_add]

theorem coe_fQ_eq_exp (q : ℚ) : ((Additive.toMul (fQ q) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) := rfl

theorem fQ_intCast (n : ℤ) : fQ n = 0 := by
  apply Additive.toMul.injective; ext
  rw [coe_fQ_eq_exp]; simp only [Rat.cast_intCast, toMul_zero, Units.val_one]
  rw [Complex.exp_eq_one_iff]; exact ⟨n, by ring⟩

def eQ : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _ fQ (fun q hq => by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hq
      simpa using fQ_intCast n)

theorem eQ_mk (q : ℚ) : eQ (q : AddCircle (1 : ℚ)) = fQ q := rfl

theorem eQ_ne {c : AddCircle (1 : ℚ)} (hc : c ≠ 0) : Additive.toMul (eQ c) ≠ 1 := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective c
  intro e
  apply hc
  have e' := congrArg Units.val e
  rw [show (QuotientAddGroup.mk q : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ)) from rfl, eQ_mk, coe_fQ_eq_exp,
    Units.val_one] at e'
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e'
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (q : ℂ) = n := mul_left_cancel₀ h2 (by rw [hn]; ring)
  have hq : q = n := by exact_mod_cast this
  show (q : AddCircle (1 : ℚ)) = 0
  rw [hq, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩

theorem exists_chr_ne (h : x.Kˣ) (h1 : h ≠ 1) : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ χ h ≠ 1 := by
  have hp : 0 < ‖(h : x.K) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => h1 (Units.ext e))
  set r := min ‖(h : x.K) - 1‖ 1
  have r0 : 0 < r := lt_min hp one_pos
  have r1 : r ≤ 1 := min_le_right _ _
  set H := U1 x r r0 r1
  have hH : h ∉ H := fun m => by
    have : ‖(h : x.K) - 1‖ < r := m
    exact absurd (lt_of_lt_of_le this (min_le_left _ _)) (lt_irrefl _)
  set a : Additive (x.Kˣ ⧸ H) := Additive.ofMul (QuotientGroup.mk h)
  have ha : a ≠ 0 := fun e => hH ((QuotientGroup.eq_one_iff h).1 (congrArg Additive.toMul e))
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := Additive (x.Kˣ ⧸ H)) (a := a) (by exact ha)
  let χ : x.Kˣ →* ℂˣ := MonoidHom.mk' (fun u => Additive.toMul (eQ (c (Additive.ofMul (QuotientGroup.mk u : x.Kˣ ⧸ H)))))
    (fun u v => by rw [QuotientGroup.mk_mul, ofMul_mul, map_add, map_add, toMul_add])
  refine ⟨χ, ?_, eQ_ne hc⟩
  refine continuous_of_continuousAt_one χ ?_
  have hn : (H : Set x.Kˣ) ∈ 𝓝 (1 : x.Kˣ) := (U1_open r r0 r1).mem_nhds H.one_mem
  refine (continuousAt_const (y := χ 1)).congr ?_
  filter_upwards [hn] with u hu
  show χ 1 = χ u
  rw [map_one]
  show 1 = Additive.toMul (eQ (c (Additive.ofMul (QuotientGroup.mk u : x.Kˣ ⧸ H))))
  rw [(QuotientGroup.eq_one_iff u).2 hu, ofMul_one, map_zero, map_zero, toMul_zero]

theorem exists_chr_pow (e : x.K ≃+* x.K) (he : e ≠ RingEquiv.refl _) {N : ℕ} (hN : 0 < N) :
    ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ (χ.comp (Units.map e.toMonoidHom)) ^ N ≠ χ ^ N := by
  have : Infinite x.K := Infinite.of_injective (Nat.cast : ℕ → x.K) Nat.cast_injective
  obtain ⟨g, g0, hg⟩ := exists_pow_ne e he hN
  set gu : x.Kˣ := Units.mk0 g g0
  set h : x.Kˣ := (Units.map e.toMonoidHom gu) ^ N / gu ^ N
  have h1 : h ≠ 1 := by
    intro e1
    apply hg
    have := congrArg Units.val (div_eq_one.1 e1)
    simpa [gu] using this
  obtain ⟨χ, hc, hχ⟩ := exists_chr_ne h h1
  refine ⟨χ, hc, fun e2 => hχ ?_⟩
  have := DFunLike.congr_fun e2 gu
  simp only [MonoidHom.pow_apply, MonoidHom.comp_apply] at this
  simp only [h, map_div, map_pow, this, div_self']
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
def AIc : Prop := ForallCyclicUnramifiedCM fun _ k' _ _ _ _ _ _ _ _ C => ∀ b : CF k', b.f.Unitary → HasAutomorphicInduction C.le {b}
def BCc : Prop := ForallCyclicUnramifiedCM fun k _ _ _ _ _ _ _ _ _ C => ∀ a : CF k, a.f.Unitary → HasBaseChange C.le {a}
def LocSph : Prop := ForallCyclicUnramifiedCM fun k k' _ _ _ _ _ _ _ η C => ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  WBC C.le A A' → IsExactAtSplitPlaces C.le A A' → ∀ w, (SphI A (und C.le w) → SphI A' w ∧
    satI A' w = (satI A (und C.le w)).map (· ^ fd C.le w)) ∧ (η.Unr (und C.le w) → SphI A' w → SphI A (und C.le w)) ∧
    (UnrS (isobaricSupport A (und C.le w)) → UnrS (isobaricSupport A' w)) ∧ (η.Unr (und C.le w) → UnrS (isobaricSupport A' w) → UnrS (isobaricSupport A (und C.le w)))
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
namespace CyclicBaseChange₃
variable {k k' : Fld} [NumberField k] [NumberField k']
def ExOut (h : k ≤ k') (A : Isob k) (A' : Isob k') (X : Set (AutomorphicTensorProduct.Pl k)) : Prop := ∀ v w e, v ∉ X →
  IsSplitCompletionIso (incl h) v w e → isobaricSupport A' w = (isobaricSupport A v).map (pull e.symm.toRingHom)
theorem eq_of_weakBaseChange (hS : UnitaryIsobaricStrongMultiplicityOne) {h : k ≤ k'} {A : Isob k} {A₁ A₂ : Isob k'} (u1 : AutomorphicTensorProduct.Unit A₁) (u2 : AutomorphicTensorProduct.Unit A₂)
    (w1 : WBC h A A₁) (w2 : WBC h A A₂) : A₁ = A₂ :=
  hS k' A₁ A₂ u1 u2 (by filter_upwards [w1, w2] with w h1 h2; rw [h1, h2])
theorem hasBaseChange_of_two (hS : UnitaryIsobaricStrongMultiplicityOne) {h : k ≤ k'} {A : Isob k} {A₁ A₂ : Isob k'} {X₁ X₂ : Set (AutomorphicTensorProduct.Pl k)}
    (hd : Disjoint X₁ X₂) (u1 : AutomorphicTensorProduct.Unit A₁) (u2 : AutomorphicTensorProduct.Unit A₂) (w1 : WBC h A A₁) (w2 : WBC h A A₂)
    (e1 : ExOut h A A₁ X₁) (e2 : ExOut h A A₂ X₂) : HasBaseChange h A := by
  have he := eq_of_weakBaseChange hS u1 u2 w1 w2
  refine ⟨A₁, u1, w1, fun v w e hv => ?_⟩
  by_cases h1 : v ∈ X₁
  · have h2 : v ∉ X₂ := fun h2 => Set.disjoint_left.1 hd h1 h2
    rw [he]; exact e2 v w e h2 hv
  · exact e1 v w e h1 hv
end CyclicBaseChange₃
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.TwistActionPoleCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
section
variable {K : Type} [Field K] [NumberField K]
theorem hecke_val_pow (η : Hecke K) (n : ℕ) (x) : ((η.pow (n : ℤ)).χ x : ℂ) = (η.χ x : ℂ) ^ n := by
  show ((η.χ ^ (n : ℤ)) x : ℂ) = _; simp
theorem eta_norm {η : Hecke K} {d : ℕ} (hd : 0 < d) (h : ∀ x, (η.χ x : ℂ) ^ d = 1) (x) : ‖(η.χ x : ℂ)‖ = 1 := by
  have := congrArg (fun z : ℂ => ‖z‖) (h x)
  simp only [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 this
theorem hecke_cusp_unitary_of_norm_eq_one {η : Hecke K} (h : ∀ x, ‖(η.χ x : ℂ)‖ = 1) : η.cusp.Unitary := by
  obtain ⟨z, hz⟩ := η.exp
  have e := h (aI 1)
  rw [hz, Complex.norm_exp] at e
  have : z.re = 0 := by simpa using e
  exact ⟨z, this, Hecke.cen η hz⟩
end
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem eta_pow (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (x) : (η.χ x : ℂ) ^ d = 1 := by
  have e : η.pow (d : ℤ) = Hecke.one k := LocalCoefficients.Lift.heckeChar_eq_of_loc_eq ∅ fun v _ y => by
    rw [LocalCoefficients.Lift.pow_loc, Hecke.loc_apply (Hecke.one k)]
    have h1 := (hPl k k' d s σ η C hd v).2.2.2.2.1
    have h2 := DFunLike.congr_fun h1 y
    rw [MonoidHom.pow_apply] at h2
    rw [zpow_natCast]; exact h2.trans rfl
  have := congrArg (fun χ : Hecke k => (χ.χ x : ℂ)) e
  simp only [hecke_val_pow] at this
  exact this.trans rfl
theorem eta_unit (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (x) : ‖(η.χ x : ℂ)‖ = 1 :=
  eta_norm hd.pos (eta_pow hPl C hd) x
theorem eta_cusp (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) : η.cusp.Unitary :=
  hecke_cusp_unitary_of_norm_eq_one (eta_unit hPl C hd)
end BaseChangeAndInduction.TwistActionPoleCount
end
end
