import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.ArtinRepresentations.QuadraticTwist
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ConeCombinatorics
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def ExD : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (n : ℕ), 0 < n →
  ∃ (D : Type) (_ : Ring D) (_ : Algebra (AdelicSymplecticBasics.Fv F v) D) (_ : FiniteDimensional (AdelicSymplecticBasics.Fv F v) D) (_ : TopologicalSpace D)
    (_ : IsModuleTopology (AdelicSymplecticBasics.Fv F v) D), (∀ x : D, x ≠ 0 → IsUnit x) ∧ Algebra.IsCentral (AdelicSymplecticBasics.Fv F v) D ∧
    Module.finrank (AdelicSymplecticBasics.Fv F v) D = n ^ 2
def BaseChangeOfLift : Prop := ∀ (F K F' : Fld) [NumberField F] [NumberField K] [NumberField F'] (π' : CF F') (π₀ : CF K) (χ : Gal F' →* ℂˣ),
  F ≤ K → K ≤ F' → GalOver F F' → AgreeAtAlmostAllPrimes F (inF F' * tf K {π₀}) (exF (fun g => (χ g : ℂ)) * tf F' {π'}) →
  ∀ n (θ : Gal K →* Mat n), ScG θ χ⁻¹ → ∀ (h : F ≤ F') (t : AutomorphicTensorProduct.Pl F → Multiset ℂ), EventuallyNonzeroParameters t → AgreeAtAlmostAllPrimes F (multisetTrace F t) (lift F π₀ θ) →
  ∀ᶠ w in cofinite, K.relfinrank F' • (t (und h w)).map (· ^ fd h w) =
    (n * fd h w) • ∑ᶠ w' ∈ {w' | und h w' = und h w}, satI {π'} w'
def FsT : Prop := ∀ (F k : Fld) [NumberField F] [NumberField k], F ≤ k → ∀ (n : ℕ) (θ : Gal k →* Mat n), SolubleTowers.HasFiniteLevel₅ θ →
  ∃ t : AutomorphicTensorProduct.Pl k → Multiset ℂ, EventuallyNonzeroParameters t ∧ AgreeAtAlmostAllPrimes F (multisetTrace k t) (exF fun g => (θ g).trace) ∧
    ∀ᶠ v in cofinite, ∀ P hP (φ : Gal k), (PolarisedDeformation.pt k P hP).v = v → IsFrob k P φ → (θ φ).charpoly.roots = t v
def FsC : Prop := ∀ (F k : Fld) [NumberField F] [NumberField k], F ≤ k → ∀ χ : Gal k →* ℂˣ, SolubleTowers.HasFiniteLevel₅ χ →
  ∃ z : AutomorphicTensorProduct.Pl k → ℂˣ, AgreeAtAlmostAllPrimes F (multisetTrace k fun v => {(z v : ℂ)}) (exF fun g => (χ g : ℂ)) ∧
    ∀ᶠ v in cofinite, ∀ P hP (φ : Gal k), (PolarisedDeformation.pt k P hP).v = v → IsFrob k P φ → χ φ = z v
def FsN : Prop := ∀ (F k k' : Fld) [NumberField F] [NumberField k] [NumberField k'] (h : k ≤ k'), F ≤ k →
  ∀ t' : AutomorphicTensorProduct.Pl k' → Multiset ℂ, EventuallyNonzeroParameters t' →
  EventuallyNonzeroParameters (fun v => ∑ᶠ w ∈ {w | und h w = v}, (t' w).bind (Polynomial.nthRoots (fd h w))) ∧
  AgreeAtAlmostAllPrimes F (multisetTrace k fun v => ∑ᶠ w ∈ {w | und h w = v}, (t' w).bind (Polynomial.nthRoots (fd h w))) (inducedWeilFunction k k' (multisetTrace k' t'))
structure SubfieldModel₂ {Ω : Type} [Field Ω] (ι : Ω ≃+* Qb) (K : Type) [Field K] [NumberField K] [Algebra K Ω] where
  k : Fld
  [nf : NumberField k]
  s : k ≃+* K
  γ : (Ω ≃ₐ[K] Ω) ≃* Gal k
  pl : RamanujanSelberg.Pl K ≃ AutomorphicTensorProduct.Pl k
  hs : ∀ x : k, ι (algebraMap K Ω (s x)) = x
  hγ : ∀ σ x, ((γ σ : Gal k) : G) (ι x) = ι (σ x)
  hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (s : k →+* K) x ∈ v.asIdeal
attribute [instance] SubfieldModel₂.nf
def AllΩ (P : ∀ (Ω : Type) [Field Ω], (Ω ≃+* Qb) → Prop) : Prop := ∀ (Ω : Type) [Field Ω] (ι : Ω ≃+* Qb), P Ω ι
def SubfieldModelExists : Prop := (∀ (L : Type) [Field L] [NumberField L], Nonempty (AlgebraicClosure L ≃+* Qb)) ∧
  AllΩ fun Ω _ ι => ∀ (K : Type) [Field K] [NumberField K] [Algebra K Ω], Nonempty (SubfieldModel₂ ι K) ∧ ∀ m : SubfieldModel₂ ι K,
    (IsTotallyReal K ∨ IsCMField K → TotallyRealFunctoriality.IsTotallyRealOrCM₂ m.k) ∧
    (∀ χ : (Ω ≃ₐ[K] Ω) →* ℂˣ, (Continuous χ ↔ SolubleTowers.HasFiniteLevel₅ (χ.comp m.γ.symm.toMonoidHom)) ∧ (Continuous χ → IsOfFinOrder χ)) ∧
    (∀ (e : ℕ) (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ),
      Continuous θ ↔ SolubleTowers.HasFiniteLevel₅ ((Units.coeHom _).comp (θ.comp m.γ.symm.toMonoidHom))) ∧
    (∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt m.k P hP).v = m.pl v ∧ IsFrob m.k P (m.γ σ)) ∧ ∀ v : RamanujanSelberg.Pl K, ∃ σ : Ω ≃ₐ[K] Ω, IsFrobeniusOverPlace₂ v σ
def SubfieldModelExtension : Prop := AllΩ fun Ω _ ι => ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Algebra K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L), ∃ h : m.k ≤ m'.k,
    m.k.relfinrank m'.k = Module.finrank K L ∧
    (∀ w : RamanujanSelberg.Pl L, und h (m'.pl w) = m.pl (w.under (𝓞 K)) ∧ fd h (m'.pl w) = w.asIdeal.inertiaDeg (𝓞 K)) ∧
    (∀ σ : Ω ≃ₐ[L] Ω, ((m.γ (σ.restrictScalars K) : Gal m.k) : G) = (m'.γ σ : Gal m'.k)) ∧
    (∀ χ : (Ω ≃ₐ[L] Ω) →* ℂˣ, Invariant K χ ↔ IsConjInvariantGaloisChar m.k (χ.comp m'.γ.symm.toMonoidHom)) ∧
    (IsGalois K L → GalOver m.k m'.k ∧ (∀ g : L ≃ₐ[K] L, ∃ s ∈ Gal m.k, ∀ x : m'.k, ((m'.s.symm (g (m'.s x)) : m'.k) : Qb) = s x) ∧
      ∀ s ∈ Gal m.k, ∃ g : L ≃ₐ[K] L, (∀ x : m'.k, ((m'.s.symm (g (m'.s x)) : m'.k) : Qb) = s x)) ∧
    ∀ (g : L ≃ₐ[K] L) (s : G), s ∈ Gal m.k → (∀ x : m'.k, ((m'.s.symm (g (m'.s x)) : m'.k) : Qb) = s x) →
      ∀ t : AutomorphicTensorProduct.Pl m'.k → Multiset ℂ, EventuallyNonzeroParameters t → (AgreeAtAlmostAllPrimes m.k (cjF s (multisetTrace m'.k t)) (multisetTrace m'.k t) ↔ ∀ᶠ w : RamanujanSelberg.Pl L in cofinite,
        ∀ w' : RamanujanSelberg.Pl L, (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) → t (m'.pl w) = t (m'.pl w')) ∧
      ∀ w : RamanujanSelberg.Pl L, ∃! w' : RamanujanSelberg.Pl L, ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal
def FormsTransferToModel : Prop := AllΩ fun Ω _ ι => ∀ (K : Type) [Field K] [NumberField K] [Algebra K Ω] (m : SubfieldModel₂ ι K),
  (∀ f : RamanujanSelberg.Form K, ∃ π : CF m.k, π.f.Unitary ∧ π.rk = f.n ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → satI {π} (m.pl v) = a) ∧
    ∀ v, Super v f.φ → AutomorphicRepresentationsGL.SCusp (π.f.loc (m.pl v))) ∧
  (∀ π : CF m.k, π.f.Unitary → ∃ f : RamanujanSelberg.Form K, f.n = π.rk ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (satI {π} (m.pl v))) ∧
  ∀ S : RamanujanSelberg.RealIsobaricSum K, S.Unitary → ∃ A : Isob m.k, AutomorphicTensorProduct.Unit A ∧ ∀ v a, S.HasIsobaricSatakeParameters v a → satI A (m.pl v) = a
def NumberFieldDescent : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  IsTotallyReal L ∨ IsCMField L → Descent F L
def EndT : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  IsTotallyReal L ∨ IsCMField L → Twists F L
def NumberFieldFibres : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L],
  IsTotallyReal L ∨ IsCMField L →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K L] [IsScalarTower F K L], Fibres F L K
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementIdentification
theorem ae_mul {F : Fld} {A A' : Fn} (C : Fn) (e : AgreeAtAlmostAllPrimes F A A') : AgreeAtAlmostAllPrimes F (A * C) (A' * C) := by
  obtain ⟨B, hB⟩ := e
  exact ⟨B, fun P hP o g hg => by simp only [Pi.mul_apply]; rw [hB P hP o g hg]⟩
theorem eventually_cofinite_placeUnder {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k → Prop}
    (e : ∀ᶠ v in cofinite, p v) : ∀ᶠ w in cofinite, p (und h w) := by
  rw [Filter.eventually_cofinite] at *
  exact (e.biUnion fun v _ => finite_places_above₂ h v).subset fun w hw => Set.mem_biUnion hw rfl
theorem ident (hA : FsA) (hR : FsR) (hU : AuA) {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
    (π : CF k) (π' : CF k') (χ : Gal k' →* ℂˣ) (z : AutomorphicTensorProduct.Pl k' → ℂˣ)
    (hz : AgreeAtAlmostAllPrimes k (multisetTrace k' fun v => {(z v : ℂ)}) (exF fun g => (χ g : ℂ)))
    (e : AgreeAtAlmostAllPrimes k (inF k' * tf k {π}) (exF (fun g => (χ g : ℂ)) * tf k' {π'})) :
    ∀ᶠ w in cofinite, (satI {π} (und h w)).map (· ^ fd h w) = (satI {π'} w).map ((z w : ℂ) * ·) := by
  obtain ⟨eq, -, -, -, -, T⟩ := hA k k' h
  have R := (hR k k k' le_rfl (satI {π})).1 h
  have M := ae_mul (tf k' {π'}) hz
  have E : AgreeAtAlmostAllPrimes k (multisetTrace k' fun w => (satI {π} (und h w)).map (· ^ fd h w))
      (multisetTrace k' fun v => tens {(z v : ℂ)} (satI {π'} v)) := by
    rw [(T (fun v => {(z v : ℂ)}) (satI {π'})).2.1]
    exact eq.trans R (eq.trans e (eq.symm M))
  have N1 : EventuallyNonzeroParameters fun w => (satI {π} (und h w)).map (· ^ fd h w) := by
    filter_upwards [eventually_cofinite_placeUnder h ((hU k).1 {π}).1] with w hw hm
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 hm
    obtain rfl := (pow_eq_zero_iff'.1 h0).1
    exact hw ha
  have N2 : EventuallyNonzeroParameters fun v => tens {(z v : ℂ)} (satI {π'} v) := by
    filter_upwards [((hU k').1 {π'}).1] with v hv hm
    exact hv (by simpa [tens] using hm)
  have L := (T (fun w => (satI {π} (und h w)).map (· ^ fd h w)) fun v => tens {(z v : ℂ)} (satI {π'} v)).2.2.2.2.2.2.2.2 N1 N2 E
  filter_upwards [L] with w hw
  rw [hw]; simp [tens]
end EndStatementIdentification
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem numberFieldDescent_holds (hD : CuspFormDescent₂) (hM : SubfieldModelExists) (hP : SubfieldModelExtension) (hF : FormsTransferToModel) (hC : FsC) (hA : FsA) (hR : FsR) (hU : AuA) : NumberFieldDescent := by
  intro F L _ _ _ _ _ _ hL Pi hfix hs
  obtain ⟨ι⟩ := hM.1 L
  obtain ⟨⟨mF⟩, -⟩ := hM.2 (AlgebraicClosure L) ι F
  obtain ⟨⟨mL⟩, BL⟩ := hM.2 (AlgebraicClosure L) ι L
  obtain ⟨hTR, hχ, -, hFrob, -⟩ := BL mL
  obtain ⟨h, hdeg, hpl, -, hinv, hgal, hconj⟩ := hP (AlgebraicClosure L) ι F L mF mL
  obtain ⟨hup, -, -⟩ := hF _ ι L mL
  obtain ⟨-, hdown, -⟩ := hF _ ι F mF
  obtain ⟨π', pU, pn, pS, pC⟩ := hup Pi
  obtain ⟨hGO, -, hsurj⟩ := hgal inferInstance
  have inv : ∀ s ∈ Gal mF.k, AgreeAtAlmostAllPrimes mF.k (cjF s (tf mL.k {π'})) (tf mL.k {π'}) := by
    intro s hs'
    obtain ⟨g, hg⟩ := hsurj s hs'
    refine (hconj g s hs' hg (satI {π'}) ((hU mL.k).1 {π'}).1).1.2 ?_
    filter_upwards [hfix g] with w hw w' hr
    obtain ⟨a, h1, h2⟩ := hw w' hr
    rw [pS w a h1, pS w' a h2]
  have hcase : (∃ w, SCusp (π'.f.loc w)) ∨ π'.rk.Coprime (mF.k.relfinrank mL.k) := by
    rcases hs with ⟨w, hw⟩ | hc
    · exact .inl ⟨_, pC w hw⟩
    · right; rw [pn, hdeg]; exact hc
  obtain ⟨χ', π, hfl, hiv, πU, πn, hae⟩ := hD mF.k mL.k π' hGO (hTR hL) pU inv hcase
  obtain ⟨z, hz, hzf⟩ := hC mF.k mL.k h χ' hfl
  obtain ⟨f, fn, fS⟩ := hdown π πU
  have comp : (χ'.comp mL.γ.toMonoidHom).comp mL.γ.symm.toMonoidHom = χ' := by ext; simp
  have hcont : Continuous (χ'.comp mL.γ.toMonoidHom) := (hχ _).1.2 (by rw [comp]; exact hfl)
  refine ⟨χ'.comp mL.γ.toMonoidHom, f, hcont, (hχ _).2 hcont, (hinv _).2 (by rw [comp]; exact hiv),
    fn.trans (πn.trans pn), ?_⟩
  have hT : ∀ {p : RamanujanSelberg.Pl F → Prop}, (∀ᶠ v in cofinite, p v) → ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, p (w.under (𝓞 F)) := by
    intro p e
    have e1 : ∀ᶠ u in cofinite, p (mF.pl.symm u) := mF.pl.symm.injective.tendsto_cofinite.eventually e
    have e3 := mL.pl.injective.tendsto_cofinite.eventually (EndStatementIdentification.eventually_cofinite_placeUnder h e1)
    filter_upwards [e3] with w hw
    rwa [(hpl w).1, Equiv.symm_apply_apply] at hw
  have S2 : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∃ b, RamanujanSelberg.Sat w Pi.φ b := by
    filter_upwards [hfix 1] with w hw
    obtain ⟨a, h1, -⟩ := hw w (fun x => by simp)
    exact ⟨a, h1⟩
  have I' := mL.pl.injective.tendsto_cofinite.eventually (EndStatementIdentification.ident hA hR hU h π π' χ' z hz hae)
  have Z' := mL.pl.injective.tendsto_cofinite.eventually hzf
  filter_upwards [hT fS, S2, I', Z'] with w h1 h2 h3 h4
  obtain ⟨b, hb⟩ := h2
  refine ⟨_, b, h1, hb, fun σ hσ => ?_⟩
  obtain ⟨P, hP', e1, e2⟩ := (hFrob w σ).1 hσ
  have hz' := h4 P hP' (mL.γ σ) e1 e2
  rw [(hpl w).1, (hpl w).2, pS w b hb, ← hz'] at h3
  simpa using h3
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementReindexing

theorem ae_refl {F : Fld} (Θ : Fn) : AgreeAtAlmostAllPrimes F Θ Θ := ⟨∅, fun _ _ _ _ _ => rfl⟩
theorem ae_mul {F : Fld} {A A' B B' : Fn} (e : AgreeAtAlmostAllPrimes F A A') (e' : AgreeAtAlmostAllPrimes F B B') : AgreeAtAlmostAllPrimes F (A * B) (A' * B') := by
  obtain ⟨S, hS⟩ := e
  obtain ⟨T, hT⟩ := e'
  refine ⟨S ∪ T, fun P hP o g hg => ?_⟩
  simp only [Pi.mul_apply]
  rw [hS P hP (fun p hp => o p (Finset.mem_union_left _ hp)) g hg,
    hT P hP (fun p hp => o p (Finset.mem_union_right _ hp)) g hg]
theorem ae_add {F : Fld} {A A' B B' : Fn} (e : AgreeAtAlmostAllPrimes F A A') (e' : AgreeAtAlmostAllPrimes F B B') : AgreeAtAlmostAllPrimes F (A + B) (A' + B') := by
  obtain ⟨S, hS⟩ := e
  obtain ⟨T, hT⟩ := e'
  refine ⟨S ∪ T, fun P hP o g hg => ?_⟩
  simp only [Pi.add_apply]
  rw [hS P hP (fun p hp => o p (Finset.mem_union_left _ hp)) g hg,
    hT P hP (fun p hp => o p (Finset.mem_union_right _ hp)) g hg]
theorem ae_sum {F : Fld} {ι : Type} (s : Finset ι) {Θ Θ' : ι → Fn} (e : ∀ i ∈ s, AgreeAtAlmostAllPrimes F (Θ i) (Θ' i)) :
    AgreeAtAlmostAllPrimes F (∑ i ∈ s, Θ i) (∑ i ∈ s, Θ' i) := by
  induction s using Finset.induction_on with
  | empty => exact ae_refl _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ae_add (e a (Finset.mem_insert_self _ _)) (ih fun i hi => e i (Finset.mem_insert_of_mem hi))
theorem fin_q (hl : Fl) {F k : Fld} [NumberField F] [NumberField k] (h : F ≤ k) :
    Finite (Gal F ⧸ (Gal k).subgroupOf (Gal F)) := by
  have e := (hl.2.1 F k h).2
  have h0 : F.relfinrank k ≠ 0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le h]
    have : FiniteDimensional ℚ (IntermediateField.extendScalars h) := (inferInstance : FiniteDimensional ℚ k)
    have : Module.Finite F (IntermediateField.extendScalars h) := Module.Finite.of_restrictScalars_finite ℚ F _
    exact Module.finrank_pos.ne'
  rw [← e] at h0
  exact Nat.finite_of_card_ne_zero h0
theorem agreeAtAlmostAllPrimes_inducedWeilFunction (hA : FsA) (hl : Fl) {F k : Fld} [NumberField F] [NumberField k] (h : F ≤ k) {Θ Θ' : Fn}
    (e : AgreeAtAlmostAllPrimes F Θ Θ') : AgreeAtAlmostAllPrimes F (inducedWeilFunction F k Θ) (inducedWeilFunction F k Θ') := by
  have := fin_q hl h
  have := Fintype.ofFinite (Gal F ⧸ (Gal k).subgroupOf (Gal F))
  obtain ⟨B, hB⟩ := ae_sum (F := F) Finset.univ
    (fun (t : Gal F ⧸ (Gal k).subgroupOf (Gal F)) _ => (hA F k h).2.2.1 _ t.out.2 Θ Θ' e)
  refine ⟨B, fun P hP o g hg => ?_⟩
  have := hB P hP o g hg
  simp only [Finset.sum_apply] at this
  simp only [inducedWeilFunction, finsum_eq_sum_of_fintype]
  exact this
theorem nz_tens {k : Fld} [NumberField k] {s t : AutomorphicTensorProduct.Pl k → Multiset ℂ} (hs : EventuallyNonzeroParameters s) (ht : EventuallyNonzeroParameters t) :
    EventuallyNonzeroParameters fun v => tens (s v) (t v) := by
  filter_upwards [hs, ht] with v a b m
  simp only [tens, Multiset.mem_bind, Multiset.mem_map] at m
  obtain ⟨x, hx, y, hy, e⟩ := m
  rcases mul_eq_zero.1 e with e | e
  · exact a (e ▸ hx)
  · exact b (e ▸ hy)
theorem ev_eq {α β : Type} (e : α ≃ β) {p : β → Prop} (h : ∀ᶠ b in cofinite, p b) : ∀ᶠ a in cofinite, p (e a) :=
  e.injective.tendsto_cofinite.eventually h
theorem ev_symm {α β : Type} (e : α ≃ β) {p : β → Prop} (h : ∀ᶠ a in cofinite, p (e a)) : ∀ᶠ b in cofinite, p b := by
  have := e.symm.injective.tendsto_cofinite.eventually h
  simpa using this
theorem tens_single (z : ℂ) (s : Multiset ℂ) : tens {z} s = s.map (z * ·) := by simp [tens]

section bc
variable {Ω : Type} [Field Ω] {ι : Ω ≃+* Qb} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω]
theorem satake_pow_eq_of_isTwistedBaseChange (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L) (h : m.k ≤ m'.k)
    (hu : ∀ w : RamanujanSelberg.Pl L, und h (m'.pl w) = m.pl (w.under (𝓞 K)) ∧ fd h (m'.pl w) = w.asIdeal.inertiaDeg (𝓞 K))
    (hfr : ∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt m'.k P hP).v = m'.pl v ∧ IsFrob m'.k P (m'.γ σ))
    (hex : ∀ v : RamanujanSelberg.Pl L, ∃ σ : Ω ≃ₐ[L] Ω, IsFrobeniusOverPlace₂ v σ)
    (π : RamanujanSelberg.Form K) (Pi : RamanujanSelberg.Form L) (p : CF m.k) (p' : CF m'.k)
    (hp : ∀ v a, RamanujanSelberg.Sat v π.φ a → satI {p} (m.pl v) = a) (hp' : ∀ v a, RamanujanSelberg.Sat v Pi.φ a → satI {p'} (m'.pl v) = a)
    (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) (z : AutomorphicTensorProduct.Pl m'.k → ℂˣ)
    (hz : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal m'.k), (PolarisedDeformation.pt m'.k P hP).v = v → IsFrob m'.k P φ →
      χ.comp m'.γ.symm.toMonoidHom φ = z v) (hb : IsTwistedBaseChange π Pi χ) :
    ∀ᶠ w in cofinite, (satI {p} (und h w)).map (· ^ fd h w) = (satI {p'} w).map ((z w : ℂ) * ·) := by
  refine ev_symm m'.pl ?_
  filter_upwards [hb, ev_eq m'.pl hz] with w ⟨a, b, ha, hb', e⟩ hzw
  obtain ⟨σ, hσ⟩ := hex w
  obtain ⟨P, hP, e1, e2⟩ := (hfr w σ).1 hσ
  have := hzw P hP (m'.γ σ) e1 e2
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  rw [(hu w).1, (hu w).2, hp _ _ ha, hp' _ _ hb', e σ hσ, ← this]
theorem of_fam (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L) (h : m.k ≤ m'.k)
    (hu : ∀ w : RamanujanSelberg.Pl L, und h (m'.pl w) = m.pl (w.under (𝓞 K)) ∧ fd h (m'.pl w) = w.asIdeal.inertiaDeg (𝓞 K))
    (hfr : ∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt m'.k P hP).v = m'.pl v ∧ IsFrob m'.k P (m'.γ σ))
    (π : RamanujanSelberg.Form K) (Pi : RamanujanSelberg.Form L) (p : CF m.k) (p' : CF m'.k)
    (hp : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, RamanujanSelberg.Sat (w.under (𝓞 K)) π.φ (satI {p} (m.pl (w.under (𝓞 K)))))
    (hp' : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w Pi.φ (satI {p'} (m'.pl w)))
    (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) (z : AutomorphicTensorProduct.Pl m'.k → ℂˣ)
    (hz : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal m'.k), (PolarisedDeformation.pt m'.k P hP).v = v → IsFrob m'.k P φ →
      χ.comp m'.γ.symm.toMonoidHom φ = z v)
    (e : ∀ᶠ w in cofinite, (satI {p} (und h w)).map (· ^ fd h w) = (satI {p'} w).map ((z w : ℂ) * ·)) :
    IsTwistedBaseChange π Pi χ := by
  filter_upwards [hp, hp', ev_eq m'.pl hz, ev_eq m'.pl e] with w a b hzw ew
  refine ⟨_, _, a, b, fun σ hσ => ?_⟩
  obtain ⟨P, hP, e1, e2⟩ := (hfr w σ).1 hσ
  have := hzw P hP (m'.γ σ) e1 e2
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
  rw [(hu w).1, (hu w).2] at ew
  rw [ew, this]
end bc
theorem ae_of_fam (hA : FsA) (hR : FsR) {f k l : Fld} [NumberField f] [NumberField k] [NumberField l] (hf : f ≤ k)
    (h : k ≤ l) (p : CF k) (p' : CF l) (χ : Gal l →* ℂˣ) (z : AutomorphicTensorProduct.Pl l → ℂˣ)
    (hz : AgreeAtAlmostAllPrimes f (multisetTrace l fun v => {(z v : ℂ)}) (exF fun g => (χ g : ℂ)))
    (e : ∀ᶠ w in cofinite, (satI {p} (und h w)).map (· ^ fd h w) = (satI {p'} w).map ((z w : ℂ) * ·)) :
    AgreeAtAlmostAllPrimes f (inF l * tf k {p}) (exF (fun g => (χ g : ℂ)) * tf l {p'}) := by
  obtain ⟨eq, -, -, -, -, T⟩ := hA f l (hf.trans h)
  have R := (hR f k l hf (satI {p})).1 h
  have E : AgreeAtAlmostAllPrimes f (multisetTrace l fun w => (satI {p} (und h w)).map (· ^ fd h w))
      (multisetTrace l fun v => tens {(z v : ℂ)} (satI {p'} v)) := by
    refine (T _ _).2.2.2.2.2.2.2.1 ?_
    filter_upwards [e] with w hw
    rw [hw, tens_single]
  rw [(T (fun v => {(z v : ℂ)}) (satI {p'})).2.1] at E
  exact eq.trans (eq.symm R) (eq.trans E (ae_mul hz (ae_refl _)))
theorem fam_of_ae (hA : FsA) (hR : FsR) (hU : AuA) {f k l : Fld} [NumberField f] [NumberField k] [NumberField l]
    (hf : f ≤ k) (h : k ≤ l) (p : CF k) (p' : CF l) (χ : Gal l →* ℂˣ) (z : AutomorphicTensorProduct.Pl l → ℂˣ)
    (hz : AgreeAtAlmostAllPrimes f (multisetTrace l fun v => {(z v : ℂ)}) (exF fun g => (χ g : ℂ)))
    (e : AgreeAtAlmostAllPrimes f (inF l * tf k {p}) (exF (fun g => (χ g : ℂ)) * tf l {p'})) :
    ∀ᶠ w in cofinite, (satI {p} (und h w)).map (· ^ fd h w) = (satI {p'} w).map ((z w : ℂ) * ·) := by
  obtain ⟨eq, -, -, -, -, T⟩ := hA f l (hf.trans h)
  have R := (hR f k l hf (satI {p})).1 h
  have E : AgreeAtAlmostAllPrimes f (multisetTrace l fun w => (satI {p} (und h w)).map (· ^ fd h w))
      (multisetTrace l fun v => tens {(z v : ℂ)} (satI {p'} v)) := by
    rw [(T (fun v => {(z v : ℂ)}) (satI {p'})).2.1]
    exact eq.trans R (eq.trans e (ae_mul (eq.symm hz) (ae_refl _)))
  have N1 : EventuallyNonzeroParameters fun w => (satI {p} (und h w)).map (· ^ fd h w) := by
    have n := ((hU k).1 {p}).1
    rw [EventuallyNonzeroParameters, eventually_cofinite] at n ⊢
    refine (n.biUnion fun v _ => finite_places_above₂ h v).subset fun w hw => Set.mem_biUnion (x := und h w) ?_ rfl
    simp only [Set.mem_ofPred_eq, not_not] at hw ⊢
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 hw
    exact (pow_eq_zero_iff'.1 e).1 ▸ hx
  have N2 : EventuallyNonzeroParameters fun v => tens {(z v : ℂ)} (satI {p'} v) := by
    filter_upwards [((hU l).1 {p'}).1] with v hv m
    rw [tens_single] at m
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 m
    exact hv (by rcases mul_eq_zero.1 e with e | e; exact absurd e (z v).ne_zero; exact e ▸ hx)
  have L := (T _ _).2.2.2.2.2.2.2.2 N1 N2 E
  filter_upwards [L] with w hw
  rw [hw, tens_single]

def fT {f k : Fld} [NumberField f] [NumberField k] (h : f ≤ k) (p : CF k) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (v : AutomorphicTensorProduct.Pl f) :
    Multiset ℂ := ∑ᶠ w ∈ {w | und h w = v}, (tens (satI {p} w) (t w)).bind (Polynomial.nthRoots (fd h w))
theorem lift_T (hA : FsA) (hN : FsN) (hl : Fl) (hU : AuA) {f k : Fld} [NumberField f] [NumberField k] (h : f ≤ k)
    (p : CF k) {n : ℕ} (θ : Gal k →* Mat n) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) (ht : EventuallyNonzeroParameters t)
    (ht' : AgreeAtAlmostAllPrimes f (multisetTrace k t) (exF fun g => (θ g).trace)) : EventuallyNonzeroParameters (fT h p t) ∧ AgreeAtAlmostAllPrimes f (multisetTrace f (fT h p t)) (lift f p θ) := by
  obtain ⟨n1, e1⟩ := hN f f k h le_rfl (fun w => tens (satI {p} w) (t w)) (nz_tens ((hU k).1 {p}).1 ht)
  refine ⟨n1, (hA f k h).1.trans e1 (agreeAtAlmostAllPrimes_inducedWeilFunction hA hl h ?_)⟩
  rw [((hA f k h).2.2.2.2.2 (satI {p}) t).2.1, mul_comm]
  exact ae_mul ht' (ae_refl _)
section lift
variable {Ω : Type} [Field Ω] {ι : Ω ≃+* Qb} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra K Ω]
theorem ev_under {p : RamanujanSelberg.Pl K → Prop} (e : ∀ᶠ u in cofinite, p u) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 F) = v → p u := by
  rw [eventually_cofinite] at *
  refine (e.image fun u => u.under (𝓞 F)).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨u, hu, hp⟩ := hv
  exact ⟨u, hp, hu⟩
theorem key {mF : Fld} [NumberField mF] (plF : RamanujanSelberg.Pl F ≃ AutomorphicTensorProduct.Pl mF) (mK : SubfieldModel₂ ι K) (h : mF ≤ mK.k)
    (hu : ∀ w : RamanujanSelberg.Pl K, und h (mK.pl w) = plF (w.under (𝓞 F)) ∧ fd h (mK.pl w) = w.asIdeal.inertiaDeg (𝓞 F))
    (hfr : ∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt mK.k P hP).v = mK.pl v ∧ IsFrob mK.k P (mK.γ σ))
    (π₀ : RamanujanSelberg.Form K) (p : CF mK.k) (hp : ∀ v a, RamanujanSelberg.Sat v π₀.φ a → satI {p} (mK.pl v) = a)
    {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (t : AutomorphicTensorProduct.Pl mK.k → Multiset ℂ)
    (ht : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal mK.k), (PolarisedDeformation.pt mK.k P hP).v = v → IsFrob mK.k P φ →
      (((Units.coeHom _).comp (θ.comp mK.γ.symm.toMonoidHom)) φ).charpoly.roots = t v) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ (a : RamanujanSelberg.Pl K → Multiset ℂ) (σ : RamanujanSelberg.Pl K → Ω ≃ₐ[K] Ω),
      (∀ u : RamanujanSelberg.Pl K, u.under (𝓞 F) = v → RamanujanSelberg.Sat u π₀.φ (a u) ∧ IsFrobeniusOverPlace₂ u (σ u)) →
      ∑ᶠ u ∈ {u : RamanujanSelberg.Pl K | u.under (𝓞 F) = v}, ((a u).bind fun z => (θ (σ u)).val.charpoly.roots.map (z * ·)).bind
        (Polynomial.nthRoots (u.asIdeal.inertiaDeg (𝓞 F))) = fT h p t (plF v) := by
  filter_upwards [ev_under (F := F) (ev_eq mK.pl ht)] with v hv a σ hyp
  unfold fT
  refine finsum_mem_eq_of_bijOn mK.pl ⟨fun u hu' => ?_, mK.pl.injective.injOn, fun w hw => ?_⟩ fun u hu' => ?_
  · show und h (mK.pl u) = plF v
    rw [(hu u).1, show u.under (𝓞 F) = v from hu']
  · refine ⟨mK.pl.symm w, ?_, mK.pl.apply_symm_apply w⟩
    show (mK.pl.symm w).under (𝓞 F) = v
    apply plF.injective
    rw [← (hu _).1, mK.pl.apply_symm_apply]
    exact hw
  · obtain ⟨P, hP, e1, e2⟩ := (hfr u (σ u)).1 (hyp u hu').2
    have r := hv u hu' P hP (mK.γ (σ u)) e1 e2
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Units.coeHom_apply] at r
    rw [(hu u).2, ← r, hp _ _ (hyp u hu').1]
    rfl
theorem isLift_of {mF : Fld} [NumberField mF] (plF : RamanujanSelberg.Pl F ≃ AutomorphicTensorProduct.Pl mF) (mK : SubfieldModel₂ ι K) (h : mF ≤ mK.k)
    (hu : ∀ w : RamanujanSelberg.Pl K, und h (mK.pl w) = plF (w.under (𝓞 F)) ∧ fd h (mK.pl w) = w.asIdeal.inertiaDeg (𝓞 F))
    (hfr : ∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt mK.k P hP).v = mK.pl v ∧ IsFrob mK.k P (mK.γ σ))
    (π₀ : RamanujanSelberg.Form K) (p : CF mK.k) (hp : ∀ v a, RamanujanSelberg.Sat v π₀.φ a → satI {p} (mK.pl v) = a)
    {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (t : AutomorphicTensorProduct.Pl mK.k → Multiset ℂ)
    (ht : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal mK.k), (PolarisedDeformation.pt mK.k P hP).v = v → IsFrob mK.k P φ →
      (((Units.coeHom _).comp (θ.comp mK.γ.symm.toMonoidHom)) φ).charpoly.roots = t v)
    (π : RamanujanSelberg.Form F) (q : CF mF) (hq : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v π.φ (satI {q} (plF v)))
    (eq : ∀ᶠ x in cofinite, fT h p t x = satI {q} x) : IsLift π₀ θ π := by
  filter_upwards [key plF mK h hu hfr π₀ p hp θ t ht, hq, ev_eq plF eq] with v k1 k2 k3 a σ hyp
  rw [k1 a σ hyp, k3]
  exact k2
theorem fT_of_isLift {mF : Fld} [NumberField mF] (plF : RamanujanSelberg.Pl F ≃ AutomorphicTensorProduct.Pl mF) (mK : SubfieldModel₂ ι K) (h : mF ≤ mK.k)
    (hu : ∀ w : RamanujanSelberg.Pl K, und h (mK.pl w) = plF (w.under (𝓞 F)) ∧ fd h (mK.pl w) = w.asIdeal.inertiaDeg (𝓞 F))
    (hfr : ∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt mK.k P hP).v = mK.pl v ∧ IsFrob mK.k P (mK.γ σ))
    (hex : ∀ u : RamanujanSelberg.Pl K, ∃ σ : Ω ≃ₐ[K] Ω, IsFrobeniusOverPlace₂ u σ)
    (π₀ : RamanujanSelberg.Form K) (p : CF mK.k) (hp : ∀ v a, RamanujanSelberg.Sat v π₀.φ a → satI {p} (mK.pl v) = a)
    (hun : ∀ᶠ u : RamanujanSelberg.Pl K in cofinite, ∃ a, RamanujanSelberg.Sat u π₀.φ a)
    {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (t : AutomorphicTensorProduct.Pl mK.k → Multiset ℂ)
    (ht : ∀ᶠ v in cofinite, ∀ P hP (φ : Gal mK.k), (PolarisedDeformation.pt mK.k P hP).v = v → IsFrob mK.k P φ →
      (((Units.coeHom _).comp (θ.comp mK.γ.symm.toMonoidHom)) φ).charpoly.roots = t v)
    (π : RamanujanSelberg.Form F) (q : CF mF) (hq : ∀ v a, RamanujanSelberg.Sat v π.φ a → satI {q} (plF v) = a) (hL : IsLift π₀ θ π) :
    ∀ᶠ x in cofinite, fT h p t x = satI {q} x := by
  refine ev_symm plF ?_
  filter_upwards [key plF mK h hu hfr π₀ p hp θ t ht, ev_under (F := F) hun, hL] with v k1 k2 k3
  let a : RamanujanSelberg.Pl K → Multiset ℂ := fun u => if hh : ∃ a, RamanujanSelberg.Sat u π₀.φ a then hh.choose else 0
  let σ : RamanujanSelberg.Pl K → Ω ≃ₐ[K] Ω := fun u => (hex u).choose
  have hyp : ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 F) = v → RamanujanSelberg.Sat u π₀.φ (a u) ∧ IsFrobeniusOverPlace₂ u (σ u) := fun u hu' =>
    ⟨by dsimp only [a]; rw [dif_pos (k2 u hu')]; exact (k2 u hu').choose_spec, (hex u).choose_spec⟩
  rw [← k1 a σ hyp]
  exact (hq _ _ (k3 a σ hyp)).symm
end lift
end EndStatementReindexing
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementReindexing

section
variable {Ω : Type} [Field Ω] {ι : Ω ≃+* Qb} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
abbrev th (m : SubfieldModel₂ ι K) {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) : Gal m.k →* Mat e :=
  (Units.coeHom _).comp (θ.comp m.γ.symm.toMonoidHom)
theorem th_app (m : SubfieldModel₂ ι K) {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) (σ : Ω ≃ₐ[K] Ω) :
    th m θ (m.γ σ) = (θ σ).val := by simp [th]
theorem th_units (m : SubfieldModel₂ ι K) {e : ℕ} (θ : Gal m.k →* Mat e) :
    th m (MonoidHom.toHomUnits (θ.comp m.γ.toMonoidHom)) = θ := by
  ext g : 1
  simp [th]
theorem irr_iff (m : SubfieldModel₂ ι K) {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ) : Irr (th m θ) ↔
    0 < e ∧ ∀ W : Submodule ℂ (Fin e → ℂ), (∀ σ, ∀ y ∈ W, Matrix.mulVec (θ σ).val y ∈ W) → W = ⊥ ∨ W = ⊤ := by
  refine and_congr Iff.rfl (forall_congr' fun W => imp_congr_left ⟨fun H σ y hy => ?_, fun H g y hy => ?_⟩)
  · have := H (m.γ σ) y hy
    rwa [th_app] at this
  · have := H (m.γ.symm g) y hy
    rwa [← th_app, MulEquiv.apply_symm_apply] at this
theorem sc_to (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L)
    (hγ : ∀ σ : Ω ≃ₐ[L] Ω, ((m.γ (σ.restrictScalars K) : Gal m.k) : G) = (m'.γ σ : Gal m'.k))
    (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ)
    (H : ∀ σ : Ω ≃ₐ[L] Ω, (θ (σ.restrictScalars K)).val = ((χ σ)⁻¹ : ℂ) • 1) :
    ScG (th m θ) (χ.comp m'.γ.symm.toMonoidHom)⁻¹ := by
  intro x y hxy
  have hy : m.γ ((m'.γ.symm x).restrictScalars K) = y :=
    Subtype.ext (by rw [hγ, MulEquiv.apply_symm_apply]; exact hxy.symm)
  rw [← hy, th_app, H]
  simp
theorem sc_of (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L)
    (hγ : ∀ σ : Ω ≃ₐ[L] Ω, ((m.γ (σ.restrictScalars K) : Gal m.k) : G) = (m'.γ σ : Gal m'.k))
    (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) {e : ℕ} (θ : (Ω ≃ₐ[K] Ω) →* GL (Fin e) ℂ)
    (H : ScG (th m θ) (χ.comp m'.γ.symm.toMonoidHom)⁻¹) (σ : Ω ≃ₐ[L] Ω) :
    (θ (σ.restrictScalars K)).val = ((χ σ)⁻¹ : ℂ) • 1 := by
  have := H (m'.γ σ) (m.γ (σ.restrictScalars K)) (hγ σ)
  rw [th_app] at this
  rw [this]
  simp
theorem ex_over (m : SubfieldModel₂ ι K) (m' : SubfieldModel₂ ι L) (h : m.k ≤ m'.k)
    (hu : ∀ w : RamanujanSelberg.Pl L, und h (m'.pl w) = m.pl (w.under (𝓞 K)) ∧ fd h (m'.pl w) = w.asIdeal.inertiaDeg (𝓞 K))
    (u : RamanujanSelberg.Pl K) : ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 K) = u := by
  obtain ⟨x, hx⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h (m.pl u)
  refine ⟨m'.pl.symm x, m.pl.injective ?_⟩
  rw [← (hu _).1, Equiv.apply_symm_apply, hx]
theorem ev_down (hs : ∀ u : RamanujanSelberg.Pl K, ∃ w : RamanujanSelberg.Pl L, w.under (𝓞 K) = u) {p : RamanujanSelberg.Pl K → Prop}
    (e : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, p (w.under (𝓞 K))) : ∀ᶠ u in cofinite, p u := by
  rw [eventually_cofinite] at *
  refine (e.image fun w => w.under (𝓞 K)).subset fun u hu => ?_
  obtain ⟨w, rfl⟩ := hs u
  exact ⟨w, hu, rfl⟩
end
theorem reidx {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {f k : Fld}
    [NumberField f] [NumberField k] (plF : RamanujanSelberg.Pl F ≃ AutomorphicTensorProduct.Pl f) (plK : RamanujanSelberg.Pl K ≃ AutomorphicTensorProduct.Pl k) (h : f ≤ k)
    (hu : ∀ w : RamanujanSelberg.Pl K, und h (plK w) = plF (w.under (𝓞 F))) {M : Type} [AddCommMonoid M] (v : RamanujanSelberg.Pl F)
    (a : RamanujanSelberg.Pl K → M) (b : AutomorphicTensorProduct.Pl k → M) (hab : ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 F) = v → a u = b (plK u)) :
    ∑ᶠ u ∈ {u : RamanujanSelberg.Pl K | u.under (𝓞 F) = v}, a u = ∑ᶠ w ∈ {w | und h w = plF v}, b w := by
  refine finsum_mem_eq_of_bijOn plK ⟨fun u hu' => ?_, plK.injective.injOn, fun w hw => ?_⟩ fun u hu' => hab u hu'
  · show und h (plK u) = plF v
    rw [hu u, show u.under (𝓞 F) = v from hu']
  · refine ⟨plK.symm w, ?_, plK.apply_symm_apply w⟩
    show (plK.symm w).under (𝓞 F) = v
    apply plF.injective
    rw [← hu, plK.apply_symm_apply]
    exact hw

theorem stab {Ω : Type} [Field Ω] {ι : Ω ≃+* Qb} {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra F L] [Algebra K L] [Algebra F Ω] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] (mF : SubfieldModel₂ ι F) (mK : SubfieldModel₂ ι K) (mL : SubfieldModel₂ ι L) (hKL : mK.k ≤ mL.k)
    (hU : AuA) (Pi : RamanujanSelberg.Form L) (p' : CF mL.k) (hPiU : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w Pi.φ (satI {p'} (mL.pl w)))
    (hst : ∀ g : L ≃ₐ[F] L, FixedBy g Pi → ∀ x : K, g (algebraMap K L x) = algebraMap K L x)
    (hex : ∀ s ∈ Gal mF.k, ∃ g : L ≃ₐ[F] L, ∀ x : mL.k, ((mL.s.symm (g (mL.s x)) : mL.k) : Qb) = s x)
    (hlast : ∀ (g : L ≃ₐ[F] L) (s : G), s ∈ Gal mF.k → (∀ x : mL.k, ((mL.s.symm (g (mL.s x)) : mL.k) : Qb) = s x) →
      ∀ t : AutomorphicTensorProduct.Pl mL.k → Multiset ℂ, EventuallyNonzeroParameters t → (AgreeAtAlmostAllPrimes mF.k (cjF s (multisetTrace mL.k t)) (multisetTrace mL.k t) ↔ ∀ᶠ w : RamanujanSelberg.Pl L in cofinite,
        ∀ w' : RamanujanSelberg.Pl L, (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) → t (mL.pl w) = t (mL.pl w')) ∧
      ∀ w : RamanujanSelberg.Pl L, ∃! w' : RamanujanSelberg.Pl L, ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) :
    ∀ s ∈ Gal mF.k, AgreeAtAlmostAllPrimes mF.k (cjF s (tf mL.k {p'})) (tf mL.k {p'}) → s ∈ Gal mK.k := by
  intro s hs hae
  obtain ⟨g, hg⟩ := hex s hs
  have E := ((hlast g s hs hg (satI {p'}) ((hU mL.k).1 {p'}).1).1).1 hae
  have fin : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∀ w', (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal) →
      RamanujanSelberg.Sat w' Pi.φ (satI {p'} (mL.pl w')) := by
    rw [eventually_cofinite] at hPiU ⊢
    refine (hPiU.biUnion fun w' _ => Set.Subsingleton.finite
      (s := {w : RamanujanSelberg.Pl L | ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ g • x ∈ w'.asIdeal}) ?_).subset ?_
    · intro w1 h1 w2 h2
      exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h1 x).trans (h2 x).symm)
    · intro w hw
      simp only [Set.mem_ofPred_eq, not_forall] at hw
      obtain ⟨w', r, b⟩ := hw
      exact Set.mem_biUnion b r
  have fix : FixedBy g Pi := by
    filter_upwards [E, hPiU, fin] with w e1 e2 e3 w' r
    exact ⟨_, e2, by rw [e1 w' r]; exact e3 w' r⟩
  have hK := hst g fix
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have ey : mL.s ⟨x, hKL hx⟩ = algebraMap K L (mK.s ⟨x, hx⟩) := by
    apply (algebraMap L Ω).injective
    apply ι.injective
    rw [mL.hs, ← IsScalarTower.algebraMap_apply K L Ω, mK.hs]
  have := hg ⟨x, hKL hx⟩
  rw [ey, hK, ← ey, RingEquiv.symm_apply_apply] at this
  exact this.symm
end EndStatementReindexing
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

open EndStatementReindexing in
theorem numberFieldFibres_holds (hD : CuspFormFibres) (hB : BaseChangeOfLift) (hM : SubfieldModelExists) (hP : SubfieldModelExtension) (hF : FormsTransferToModel) (hT : FsT) (hC : FsC) (hN : FsN) (hA : FsA)
    (hR : FsR) (hU : AuA) (hl : Fl) : NumberFieldFibres := by
  intro F L _ _ _ _ _ _ hTR K _ _ _ _ _ Pi π₀ χ hχ hinv hbc hst
  obtain ⟨ι⟩ := hM.1 L
  obtain ⟨⟨mF⟩, -⟩ := hM.2 (AlgebraicClosure L) ι F
  obtain ⟨⟨mK⟩, hmK'⟩ := hM.2 (AlgebraicClosure L) ι K
  obtain ⟨⟨mL⟩, hmL'⟩ := hM.2 (AlgebraicClosure L) ι L
  obtain ⟨-, -, hθK, hfrK, hexK⟩ := hmK' mK
  obtain ⟨hTRL, hχL, -, hfrL, hexL⟩ := hmL' mL
  obtain ⟨hFK, rFK, huFK, -, -, -, -⟩ := hP (AlgebraicClosure L) ι F K mF mK
  obtain ⟨hKL, rKL, huKL, hγKL, hinvKL, -, -⟩ := hP (AlgebraicClosure L) ι K L mK mL
  obtain ⟨hFL, -, huFL, -, -, hgal, hlast⟩ := hP (AlgebraicClosure L) ι F L mF mL
  obtain ⟨hGal, -, hexg⟩ := hgal inferInstance
  obtain ⟨p', p'u, p'rk, hp', -⟩ := (hF _ ι L mL).1 Pi
  obtain ⟨p, pu, prk, hp, -⟩ := (hF _ ι K mK).1 π₀
  have χFL : SolubleTowers.HasFiniteLevel₅ (χ.comp mL.γ.symm.toMonoidHom) := (hχL χ).1.1 hχ
  obtain ⟨z, hz1, hz2⟩ := hC mF.k mL.k hFL _ χFL
  have Obj5 := ae_of_fam hA hR hFK hKL p p' _ z hz1 (satake_pow_eq_of_isTwistedBaseChange mK mL hKL huKL hfrL hexL π₀ Pi p p' hp hp' χ z hz2 hbc)
  have hPiU : ∀ᶠ w in cofinite, RamanujanSelberg.Sat w Pi.φ (satI {p'} (mL.pl w)) := by
    filter_upwards [hbc] with w ⟨a, b, _, hb, _⟩
    rwa [hp' w b hb]
  have hunr : ∀ᶠ u : RamanujanSelberg.Pl K in cofinite, ∃ a, RamanujanSelberg.Sat u π₀.φ a :=
    ev_down (ex_over mK mL hKL huKL) (by filter_upwards [hbc] with w ⟨a, b, ha, _⟩; exact ⟨a, ha⟩)
  have hstab := stab mF mK mL hKL hU Pi p' hPiU hst hexg hlast
  obtain ⟨D1, D2⟩ := hD mF.k mK.k mL.k p' p _ hFK hKL hGal (hTRL hTR) p'u pu hstab χFL ((hinvKL χ).1 hinv) Obj5
  have liftAe : ∀ (e : ℕ) (θ : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* GL (Fin e) ℂ), Continuous θ →
      ∀ (π : RamanujanSelberg.Form F) (q : CF mF.k), (∀ v a, RamanujanSelberg.Sat v π.φ a → satI {q} (mF.pl v) = a) → IsLift π₀ θ π →
      AgreeAtAlmostAllPrimes mF.k (tf mF.k {q}) (lift mF.k p (th mK θ)) := by
    intro e θ hc π q hq hL
    obtain ⟨t, tnz, tae, tfr⟩ := hT mF.k mK.k hFK e (th mK θ) ((hθK e θ).1 hc)
    obtain ⟨n1, e1⟩ := lift_T hA hN hl hU hFK p (th mK θ) t tnz tae
    have E := fT_of_isLift mF.pl mK hFK huFK hfrK hexK π₀ p hp hunr θ t tfr π q hq hL
    exact (hA mF.k mF.k le_rfl).1.trans
      (((hA _ _ le_rfl).2.2.2.2.2 _ _).2.2.2.2.2.2.2.1 (E.mono fun x hx => hx.symm)) e1
  have isL : ∀ (e : ℕ) (θ : (AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L) →* GL (Fin e) ℂ), Continuous θ →
      ∀ (π : RamanujanSelberg.Form F) (q : CF mF.k), (∀ᶠ v in cofinite, RamanujanSelberg.Sat v π.φ (satI {q} (mF.pl v))) →
      AgreeAtAlmostAllPrimes mF.k (tf mF.k {q}) (lift mF.k p (th mK θ)) → IsLift π₀ θ π := by
    intro e θ hc π q hq hae
    obtain ⟨t, tnz, tae, tfr⟩ := hT mF.k mK.k hFK e (th mK θ) ((hθK e θ).1 hc)
    obtain ⟨n1, e1⟩ := lift_T hA hN hl hU hFK p (th mK θ) t tnz tae
    have E : ∀ᶠ x in cofinite, fT hFK p t x = satI {q} x :=
      ((hA _ _ le_rfl).2.2.2.2.2 _ _).2.2.2.2.2.2.2.2 n1 ((hU mF.k).1 {q}).1
        ((hA _ _ le_rfl).1.trans e1 ((hA _ _ le_rfl).1.symm hae))
    exact isLift_of mF.pl mK hFK huFK hfrK π₀ p hp θ t tfr π q hq E
  refine ⟨fun e θ hO => ?_, fun π hS => ?_⟩
  · have sc := sc_to mK mL hγKL χ θ hO.2.2.2
    have fl := (hθK e θ).1 hO.1
    have ir := (irr_iff mK θ).2 ⟨hO.2.1, hO.2.2.1⟩
    obtain ⟨⟨q, qu, qrk, qae⟩, D2'⟩ := D1 e (th mK θ) fl ir sc
    refine ⟨?_, fun π hL => ⟨?_, fun e' θ' hO' hL' σ => ?_⟩⟩
    · obtain ⟨π, πn, hπ⟩ := (hF _ ι F mF).2.1 q qu
      refine ⟨π, ?_, isL e θ hO.1 π q hπ qae⟩
      rw [πn, qrk, p'rk, rFK]
    · obtain ⟨q, -, -, hq, -⟩ := (hF _ ι F mF).1 π
      have O := hB mF.k mK.k mL.k p' p _ hFK hKL hGal Obj5 e (th mK θ) sc hFL (satI {q}) ((hU mF.k).1 {q}).1
        (liftAe e θ hO.1 π q hq hL)
      filter_upwards [ev_eq mL.pl O] with w hw a b ha hb
      rw [(huFL w).1, (huFL w).2, rKL, hq _ _ ha] at hw
      have R := reidx mF.pl mL.pl hFL (fun w => (huFL w).1) (w.under (𝓞 F)) b (satI {p'})
        (fun u hu => (hp' u _ (hb u hu)).symm)
      exact hw.trans (congrArg _ R.symm)
    · obtain ⟨q, -, -, hq, -⟩ := (hF _ ι F mF).1 π
      have fl' := (hθK e' θ').1 hO'.1
      have ir' := (irr_iff mK θ').2 ⟨hO'.2.1, hO'.2.2.1⟩
      have := D2' e' (th mK θ') fl' ir' (sc_to mK mL hγKL χ θ' hO'.2.2.2)
        ((hA _ _ le_rfl).1.trans ((hA _ _ le_rfl).1.symm (liftAe e θ hO.1 π q hq hL)) (liftAe e' θ' hO'.1 π q hq hL'))
        (mK.γ σ)
      rwa [th_app, th_app] at this
  · obtain ⟨S, Su, hS⟩ := hS
    obtain ⟨A', A'u, hA'⟩ := (hF _ ι L mL).2.2 S Su
    obtain ⟨q, qu, qrk, hq, -⟩ := (hF _ ι F mF).1 π
    have fam2 : ∀ᶠ w in cofinite, (satI {q} (und hFL w)).map (· ^ fd hFL w) = satI ({p'} + A') w := by
      refine ev_symm mL.pl ?_
      filter_upwards [hS] with w ⟨a, b, c, ha, hb, hc, e⟩
      have sadd : satI ({p'} + A') (mL.pl w) = satI {p'} (mL.pl w) + satI A' (mL.pl w) := Multiset.add_bind _ _ _
      rw [(huFL w).1, (huFL w).2, hq _ _ ha, e, sadd, hp' _ _ hb, hA' _ _ hc]
    have ae2 : AgreeAtAlmostAllPrimes mF.k (inF mL.k * tf mF.k {q}) (tf mL.k ({p'} + A')) :=
      (hA _ _ hFL).1.trans ((hA _ _ hFL).1.symm ((hR mF.k mF.k mL.k le_rfl (satI {q})).1 hFL))
        (((hA _ _ hFL).2.2.2.2.2 _ _).2.2.2.2.2.2.2.1 fam2)
    obtain ⟨n, θ0, FL0, Irr0, Sc0, ae0⟩ := D2 q A' qu A'u ae2
    have hth : th mK (MonoidHom.toHomUnits (θ0.comp mK.γ.toMonoidHom)) = θ0 := th_units mK θ0
    have hc : Continuous (MonoidHom.toHomUnits (θ0.comp mK.γ.toMonoidHom)) := (hθK n _).2 (by show SolubleTowers.HasFiniteLevel₅ (th mK _); rw [hth]; exact FL0)
    have hπU : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v π.φ (satI {q} (mF.pl v)) :=
      ev_down (ex_over mF mL hFL huFL) (by filter_upwards [hS] with w ⟨a, b, c, ha, _⟩; rwa [hq _ _ ha])
    refine ⟨n, MonoidHom.toHomUnits (θ0.comp mK.γ.toMonoidHom), ⟨hc, Irr0.1, ?_, ?_⟩, ?_⟩
    · exact ((irr_iff mK _).1 (by rw [hth]; exact Irr0)).2
    · exact sc_of mK mL hγKL χ _ (by rw [hth]; exact Sc0)
    · exact isL n _ hc π q hπU (by rw [hth]; exact ae0)

end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementTwisting
variable {F k k' : Fld} [NumberField F] [NumberField k] [NumberField k']

theorem ae_mul {Θ Θ' Ψ Ψ' : Fn} (e : AgreeAtAlmostAllPrimes F Θ Θ') (e' : AgreeAtAlmostAllPrimes F Ψ Ψ') : AgreeAtAlmostAllPrimes F (Θ * Ψ) (Θ' * Ψ') := by
  obtain ⟨B, hB⟩ := e; obtain ⟨C, hC⟩ := e'
  refine ⟨B ∪ C, fun P hP o g hg => ?_⟩
  simp only [Pi.mul_apply]
  rw [hB P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg,
    hC P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg]

theorem ae_smul {Θ Θ' : Fn} (c : ℂ) (e : AgreeAtAlmostAllPrimes F Θ Θ') : AgreeAtAlmostAllPrimes F (c • Θ) (c • Θ') := by
  obtain ⟨B, hB⟩ := e
  exact ⟨B, fun P hP o g hg => by simp only [Pi.smul_apply, hB P hP o g hg]⟩

theorem ae_nat (hA : FsA) {a b : ℕ} (e : AgreeAtAlmostAllPrimes F ((a : ℂ) • uF) ((b : ℂ) • uF)) : a = b := by
  by_contra hne
  apply (hA F F le_rfl).2.2.2.2.1
  obtain ⟨B, hB⟩ := e
  refine ⟨B, fun P hP o g hg => ?_⟩
  have := hB P hP o g hg
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  have h2 : ((a : ℂ) - b) * uF P g = 0 := by rw [sub_mul, this, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by exact_mod_cast hne))

theorem eventually_placeUnder_of_eventually (h : k ≤ k') {Q : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ v in cofinite, Q v) : ∀ᶠ w in cofinite, Q (und h w) :=
  (Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => finite_places_above₂ h v).eventually H

theorem ev_down (h : k ≤ k') {Q : AutomorphicTensorProduct.Pl k → Prop} (H : ∀ᶠ w in cofinite, Q (und h w)) : ∀ᶠ v in cofinite, Q v := by
  rw [Filter.eventually_cofinite] at H ⊢
  refine (H.image (und h)).subset fun v hv => ?_
  obtain ⟨w, rfl⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h v
  exact ⟨w, hv, rfl⟩

theorem conjFn_extend_trace_of_mem {n : ℕ} (θ : Gal k →* Mat n) {s : G} (hs : s ∈ Gal k) :
    cjF s (exF fun g => (θ g).trace) = exF fun g => (θ g).trace := by
  funext P g
  simp only [cjF, exF, WeilDeligneTheory.subgroupExtendByZero₃]
  by_cases hg : g ∈ Gal k
  · have h2 : s⁻¹ * g * s ∈ Gal k := (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hs) hg) hs
    rw [dif_pos h2, dif_pos hg]
    have e : (⟨s⁻¹ * g * s, h2⟩ : Gal k) = (⟨s, hs⟩ : Gal k)⁻¹ * ⟨g, hg⟩ * ⟨s, hs⟩ := rfl
    rw [e, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, mul_inv_cancel, map_one, one_mul]
  · have h2 : s⁻¹ * g * s ∉ Gal k := fun m => hg (by
      have := (Gal k).mul_mem ((Gal k).mul_mem hs m) ((Gal k).inv_mem hs)
      have e : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
      rwa [e] at this)
    rw [dif_neg h2, dif_neg hg]

theorem lift_eq (hA : FsA) (π₀ : CF k) {n : ℕ} (θ : Gal k →* Mat n) :
    lift k π₀ θ = exF (fun g => (θ g).trace) * tf k {π₀} := by
  have hc : ∀ s ∈ Gal k, cjF s (exF (fun g => (θ g).trace) * tf k {π₀}) = exF (fun g => (θ g).trace) * tf k {π₀} := by
    intro s hs
    have e : cjF s (exF (fun g => (θ g).trace) * tf k {π₀}) =
        cjF s (exF (fun g => (θ g).trace)) * cjF s (tf k {π₀}) := rfl
    rw [e, conjFn_extend_trace_of_mem θ hs]
    exact congrArg (fun X => exF (fun g => (θ g).trace) * X) (((hA k k le_rfl).2.2.2.2.2 (satI {π₀}) (satI {π₀})).2.2.2.2.2.1 s hs)
  have hs : Subsingleton (Gal k ⧸ (Gal k).subgroupOf (Gal k)) := ⟨fun a b => by
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (x⁻¹ * y).2)⟩
  funext P g
  simp only [lift, inducedWeilFunction]
  rw [finsum_eq_single _ (QuotientGroup.mk (1 : Gal k) : Gal k ⧸ (Gal k).subgroupOf (Gal k))
    fun x hx => absurd (Subsingleton.elim x _) hx,
    hc _ (Quotient.out (QuotientGroup.mk (1 : Gal k) : Gal k ⧸ (Gal k).subgroupOf (Gal k))).2]

theorem uF_mul_exF_trace_mul {n : ℕ} (θ : Gal k →* Mat n) (Θ : Fn) :
    uF * (exF (fun g => (θ g).trace) * Θ) = (n : ℂ) • (uF * Θ) := by
  funext P g
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, uF]
  split_ifs with hg
  · subst hg
    have : exF (fun g => (θ g).trace) P 1 = n := by
      simp only [exF, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos (Gal k).one_mem]
      have : (⟨1, (Gal k).one_mem⟩ : Gal k) = 1 := rfl
      rw [this, map_one, Matrix.trace_one, Fintype.card_fin]
    rw [this]; ring
  · ring

theorem uF_mul_inF_mul (X : Fn) : uF * (inF k' * X) = uF * X := by
  funext P g
  simp only [Pi.mul_apply, uF, inF]
  by_cases hg : g = 1
  · subst hg; simp [(Gal k').one_mem]
  · simp [hg]

theorem rk_of (hA : FsA) (hU : AuA) (p : CF k) : AgreeAtAlmostAllPrimes k (uF * tf k {p}) ((p.rk : ℂ) • uF) := by
  refine ((hA k k le_rfl).2.2.2.2.2 (satI {p}) (satI {p})).2.2.2.2.2.2.1 p.rk ?_
  filter_upwards [((hU k).1 {p}).2.1] with v hv
  rw [hv]; simp [rank]

theorem rank_eq_of_satake_baseChange (hA : FsA) (hR : FsR) (hU : AuA) (h : k ≤ k') (p : CF k) (t : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (n : ℕ)
    (ht : ∀ᶠ w in cofinite, (t w).card = n)
    (e : ∀ᶠ w in cofinite, (satI {p} (und h w)).map (· ^ fd h w) = t w) : p.rk = n := by
  have E := (hA k k' h).1
  have e1 := (hR k k k' le_rfl (satI {p})).1 h
  have e2 : AgreeAtAlmostAllPrimes k (multisetTrace k' fun w => (satI {p} (und h w)).map (· ^ fd h w)) (multisetTrace k' t) :=
    ((hA k k' h).2.2.2.2.2 _ t).2.2.2.2.2.2.2.1 e
  have e3 : AgreeAtAlmostAllPrimes k (inF k' * tf k {p}) (multisetTrace k' t) := E.trans (E.symm e1) e2
  have e4 := ae_mul (E.refl uF) e3
  rw [uF_mul_inF_mul] at e4
  exact ae_nat hA (E.trans (E.symm (rk_of hA hU p)) (E.trans e4 (((hA k k' h).2.2.2.2.2 t t).2.2.2.2.2.2.1 n ht)))

end EndStatementTwisting
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementTwisting
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem tens_one (a : ℂ) (s : Multiset ℂ) : tens {a} s = s.map (a * ·) := by simp [tens]

theorem twist (hU : AuA) (hG : AuG) (hA : FsA) (pF : CF k) (hu : pF.f.Unitary) (ξ : Gal k →* ℂˣ) (hξ : SolubleTowers.HasFiniteLevel₅ ξ)
    (z : AutomorphicTensorProduct.Pl k → ℂˣ) (hz : AgreeAtAlmostAllPrimes k (multisetTrace k fun v => {(z v : ℂ)}) (exF fun g => (ξ g : ℂ))) :
    ∃ q : CF k, q.f.Unitary ∧ q.rk = pF.rk ∧ ∀ᶠ v in cofinite, satI {q} v = (satI {pF} v).map ((z v : ℂ) * ·) := by
  obtain ⟨η, hη, he⟩ := (hG k k le_rfl).1 ξ hξ
  have E := (hA k k le_rfl).1
  have B := (hA k k le_rfl).2.2.2.2.2
  refine ⟨cf (pF.f.tw η) pF.2, ((hU k).2.2.2.1 pF hu).2.2.1 η hη, rfl, ?_⟩
  have nz : EventuallyNonzeroParameters (fun v => ({(z v : ℂ)} : Multiset ℂ)) := Eventually.of_forall fun v => by
    simp only [Multiset.mem_singleton]; exact fun e => Units.ne_zero _ e.symm
  have e1 := (B (satI {o1 η}) (fun v => {(z v : ℂ)})).2.2.2.2.2.2.2.2 ((hU k).1 _).1 nz (E.trans he (E.symm hz))
  filter_upwards [e1, ((hU k).2.1 η).1, ((hU k).1 {pF}).2.2.2 η] with v h1 h2 h3
  have h4 : val η v = z v := by rw [h2] at h1; simpa using h1
  rw [← h4, ← h3]; simp [twI]

theorem in_ex (hl : Fl) (h : k ≤ k') (ξ : Gal k →* ℂˣ) (χ : Gal k' →* ℂˣ)
    (hr : ∀ (x : Gal k') (y : Gal k), (y : G) = x → ξ y = (χ x)⁻¹) :
    inF k' * exF (fun g => (ξ g : ℂ)) = stF (exF fun g => (χ g : ℂ)) := by
  funext P g
  simp only [Pi.mul_apply, inF, stF, exF, WeilDeligneTheory.subgroupExtendByZero₃]
  by_cases hg : g ∈ Gal k'
  · have hk : g ∈ Gal k := (hl.1 k k').1 h hg
    rw [if_pos hg, dif_pos hk, dif_pos ((Gal k').inv_mem hg), one_mul, hr ⟨g, hg⟩ ⟨g, hk⟩ rfl]
    have : (⟨g⁻¹, (Gal k').inv_mem hg⟩ : Gal k') = (⟨g, hg⟩ : Gal k')⁻¹ := rfl
    rw [this, map_inv]
  · rw [if_neg hg, zero_mul, dif_neg (fun m => hg (by simpa using (Gal k').inv_mem m))]

theorem restr (hA : FsA) (hR : FsR) (h : k ≤ k') (ξ : Gal k →* ℂˣ) (χ : Gal k' →* ℂˣ)
    (hin : inF k' * exF (fun g => (ξ g : ℂ)) = stF (exF fun g => (χ g : ℂ)))
    (z0 : AutomorphicTensorProduct.Pl k → ℂˣ) (hz0 : AgreeAtAlmostAllPrimes k (multisetTrace k fun v => {(z0 v : ℂ)}) (exF fun g => (ξ g : ℂ)))
    (z : AutomorphicTensorProduct.Pl k' → ℂˣ) (hz : AgreeAtAlmostAllPrimes k (multisetTrace k' fun v => {(z v : ℂ)}) (exF fun g => (χ g : ℂ))) :
    ∀ᶠ w in cofinite, ((z w : ℂ))⁻¹ = (z0 (und h w) : ℂ) ^ fd h w := by
  have E := (hA k k' h).1
  have B := (hA k k' h).2.2.2.2.2
  have e1 := (hR k k k' le_rfl fun v => {(z0 v : ℂ)}).1 h
  have e2 := ae_mul (E.refl (inF k')) hz0
  rw [hin] at e2
  have e3 : AgreeAtAlmostAllPrimes k (multisetTrace k' fun w => ({(z w : ℂ)} : Multiset ℂ).map (·⁻¹)) (stF (exF fun g => (χ g : ℂ))) :=
    E.trans ((B (fun v => {(z v : ℂ)}) 0).2.2.1) ((hA k k' h).2.2.2.1 _ _ hz)
  have e4 := E.trans e1 (E.trans e2 (E.symm e3))
  have nz1 : EventuallyNonzeroParameters (fun w => ({(z0 (und h w) : ℂ)} : Multiset ℂ).map (· ^ fd h w)) := Eventually.of_forall fun w => by
    simp only [Multiset.map_singleton, Multiset.mem_singleton]; exact fun e => pow_ne_zero _ (Units.ne_zero _) e.symm
  have nz2 : EventuallyNonzeroParameters (fun w => ({(z w : ℂ)} : Multiset ℂ).map (·⁻¹)) := Eventually.of_forall fun w => by
    simp only [Multiset.map_singleton, Multiset.mem_singleton]; exact fun e => inv_ne_zero (Units.ne_zero _) e.symm
  filter_upwards [(B _ _).2.2.2.2.2.2.2.2 nz1 nz2 e4] with w hw
  simp at hw; exact hw.symm

theorem satake_baseChange_of_twist (h : k ≤ k') (p q : CF k) (pL : CF k') (z0 : AutomorphicTensorProduct.Pl k → ℂˣ) (z : AutomorphicTensorProduct.Pl k' → ℂˣ)
    (hq : ∀ᶠ v in cofinite, satI {q} v = (satI {p} v).map ((z0 v : ℂ) * ·))
    (e1 : ∀ᶠ w in cofinite, (satI {p} (und h w)).map (· ^ fd h w) = (satI {pL} w).map ((z w : ℂ) * ·))
    (hr : ∀ᶠ w in cofinite, ((z w : ℂ))⁻¹ = (z0 (und h w) : ℂ) ^ fd h w) :
    ∀ᶠ w in cofinite, (satI {q} (und h w)).map (· ^ fd h w) = satI {pL} w := by
  filter_upwards [eventually_placeUnder_of_eventually h hq, e1, hr] with w a b c
  have f1 : ((· ^ fd h w) ∘ ((z0 (und h w) : ℂ) * ·)) = (((z0 (und h w) : ℂ) ^ fd h w * ·) ∘ (· ^ fd h w)) :=
    funext fun x => by simp [mul_pow]
  rw [a, Multiset.map_map, f1, ← Multiset.map_map, b, ← c, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (satI {pL} w)]
  congr 1; funext y; simp

theorem ae_tw (hA : FsA) (hU : AuA) (p q : CF k) (ξ : Gal k →* ℂˣ) (z0 : AutomorphicTensorProduct.Pl k → ℂˣ)
    (hz0 : AgreeAtAlmostAllPrimes k (multisetTrace k fun v => {(z0 v : ℂ)}) (exF fun g => (ξ g : ℂ))) :
    AgreeAtAlmostAllPrimes k (tf k {q}) (exF (fun g => (ξ g : ℂ)) * tf k {p}) ↔
      ∀ᶠ v in cofinite, satI {q} v = (satI {p} v).map ((z0 v : ℂ) * ·) := by
  have E := (hA k k le_rfl).1
  have B := (hA k k le_rfl).2.2.2.2.2
  have T : multisetTrace k (fun v => tens {(z0 v : ℂ)} (satI {p} v)) = multisetTrace k (fun v => {(z0 v : ℂ)}) * tf k {p} :=
    (B (fun v => {(z0 v : ℂ)}) (satI {p})).2.1
  have M : AgreeAtAlmostAllPrimes k (multisetTrace k (fun v => tens {(z0 v : ℂ)} (satI {p} v))) (exF (fun g => (ξ g : ℂ)) * tf k {p}) := by
    rw [T]; exact ae_mul hz0 (E.refl _)
  constructor
  · intro e
    have e' := E.trans e (E.symm M)
    have nz2 : EventuallyNonzeroParameters fun v => tens {(z0 v : ℂ)} (satI {p} v) := by
      filter_upwards [((hU k).1 {p}).1] with v hv
      rw [tens_one]; simp only [Multiset.mem_map, not_exists, not_and]; intro x hx e0
      have := (mul_eq_zero.1 e0).resolve_left (Units.ne_zero _)
      exact hv (this ▸ hx)
    filter_upwards [(B _ _).2.2.2.2.2.2.2.2 ((hU k).1 {q}).1 nz2 e'] with v hv
    rw [hv, tens_one]
  · intro e
    refine E.trans ((B _ _).2.2.2.2.2.2.2.1 ?_) M
    filter_upwards [e] with v hv; rw [hv, tens_one]

def toX (θ : Gal k →* Mat 1) : Gal k →* ℂˣ := (Units.map (Matrix.detMonoidHom : Mat 1 →* ℂ)).comp θ.toHomUnits
theorem toChar_val_eq_trace (θ : Gal k →* Mat 1) (g : Gal k) : (toX θ g : ℂ) = (θ g).trace := by
  simp [toX, Matrix.det_unique, Matrix.trace_fin_one]
def ofX (ξ : Gal k →* ℂˣ) : Gal k →* Mat 1 :=
  (Matrix.scalar (Fin 1) : ℂ →+* Mat 1).toMonoidHom.comp ((Units.coeHom ℂ).comp ξ)
theorem trace_ofChar (ξ : Gal k →* ℂˣ) (g : Gal k) : (ofX ξ g).trace = ξ g := by
  simp [ofX, Matrix.trace_fin_one]

theorem sub1 (V : Submodule ℂ (Fin 1 → ℂ)) : V = ⊥ ∨ V = ⊤ := by
  by_cases hV : V = ⊥
  · exact Or.inl hV
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have h0 : v 0 ≠ 0 := fun e => hv0 (funext fun i => by rw [Subsingleton.elim i 0, e]; rfl)
    rw [eq_top_iff]; intro w _
    have : w = (w 0 / v 0) • v := funext fun i => by
      rw [Subsingleton.elim i 0]; simp [div_mul_cancel₀ _ h0]
    rw [this]; exact V.smul_mem _ hv

end EndStatementTwisting
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementTwisting
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem part2 (hD : CuspFormFibres) (hA : FsA) (hR : FsR) (hU : AuA) (h : k ≤ k') (hg : GalOver k k') (htr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k')
    (pF qF : CF k) (pL : CF k') (up : pF.f.Unitary) (uq : qF.f.Unitary) (uL : pL.f.Unitary)
    (χ : Gal k' →* ℂˣ) (hχ : SolubleTowers.HasFiniteLevel₅ χ) (hi : IsConjInvariantGaloisChar k χ) (z : AutomorphicTensorProduct.Pl k' → ℂˣ)
    (hz : AgreeAtAlmostAllPrimes k (multisetTrace k' fun v => {(z v : ℂ)}) (exF fun g => (χ g : ℂ)))
    (e1 : ∀ᶠ w in cofinite, (satI {pF} (und h w)).map (· ^ fd h w) = (satI {pL} w).map ((z w : ℂ) * ·))
    (e2 : ∀ᶠ w in cofinite, (satI {qF} (und h w)).map (· ^ fd h w) = satI {pL} w) :
    (∃ ξ : Gal k →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ξ ∧ (∀ (x : Gal k') (y : Gal k), (y : G) = x → ξ y = (χ x)⁻¹) ∧
      AgreeAtAlmostAllPrimes k (tf k {qF}) (exF (fun g => (ξ g : ℂ)) * tf k {pF})) ∧
    ∀ ξ ξ' : Gal k →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ξ → (∀ (x : Gal k') (y : Gal k), (y : G) = x → ξ y = (χ x)⁻¹) →
      AgreeAtAlmostAllPrimes k (tf k {qF}) (exF (fun g => (ξ g : ℂ)) * tf k {pF}) →
      SolubleTowers.HasFiniteLevel₅ ξ' → (∀ (x : Gal k') (y : Gal k), (y : G) = x → ξ' y = (χ x)⁻¹) →
      AgreeAtAlmostAllPrimes k (tf k {qF}) (exF (fun g => (ξ' g : ℂ)) * tf k {pF}) → ξ = ξ' := by
  have E := (hA k k' h).1
  have B := (hA k k' h).2.2.2.2.2
  have hbc : AgreeAtAlmostAllPrimes k (inF k' * tf k {pF}) (exF (fun g => (χ g : ℂ)) * tf k' {pL}) := by
    have a1 := (hR k k k' le_rfl (satI {pF})).1 h
    have a2 : AgreeAtAlmostAllPrimes k (multisetTrace k' fun w => (satI {pF} (und h w)).map (· ^ fd h w))
        (multisetTrace k' fun w => tens {(z w : ℂ)} (satI {pL} w)) :=
      (B _ _).2.2.2.2.2.2.2.1 (by filter_upwards [e1] with w hw; rw [hw, tens_one])
    have a3 : multisetTrace k' (fun w => tens {(z w : ℂ)} (satI {pL} w)) = multisetTrace k' (fun w => {(z w : ℂ)}) * tf k' {pL} :=
      (B (fun w => {(z w : ℂ)}) (satI {pL})).2.1
    rw [a3] at a2
    exact E.trans (E.symm a1) (E.trans a2 (ae_mul hz (E.refl _)))
  have F0 := hD k k k' pL pF χ le_rfl h hg htr uL up (fun s hs _ => hs) hχ hi hbc
  have hq : AgreeAtAlmostAllPrimes k (inF k' * tf k {qF}) (tf k' ({pL} + 0)) := by
    have a1 := (hR k k k' le_rfl (satI {qF})).1 h
    have a2 : AgreeAtAlmostAllPrimes k (multisetTrace k' fun w => (satI {qF} (und h w)).map (· ^ fd h w)) (multisetTrace k' (satI {pL})) :=
      (B _ _).2.2.2.2.2.2.2.1 e2
    rw [add_zero]; exact E.trans (E.symm a1) a2
  obtain ⟨n, θ, hθ, hirr, hsc, hl⟩ := F0.2 qF 0 uq (fun π hπ => absurd hπ (Multiset.notMem_zero π)) hq
  rw [lift_eq hA] at hl
  have rp : pF.rk = pL.rk := by
    refine rank_eq_of_satake_baseChange hA hR hU h pF _ pL.rk ?_ e1
    filter_upwards [((hU k').1 {pL}).2.1] with w hw
    rw [Multiset.card_map, hw]; simp [rank]
  have rq : qF.rk = pL.rk := by
    refine rank_eq_of_satake_baseChange hA hR hU h qF _ pL.rk ?_ e2
    filter_upwards [((hU k').1 {pL}).2.1] with w hw
    rw [hw]; simp [rank]
  have rn : qF.rk = n * pF.rk := by
    have a := ae_mul (E.refl uF) hl
    rw [uF_mul_exF_trace_mul] at a
    have b := E.trans (E.symm (rk_of hA hU qF)) (E.trans a (ae_smul (n : ℂ) (rk_of hA hU pF)))
    rw [smul_smul, show ((n : ℂ) * (pF.rk : ℂ)) = ((n * pF.rk : ℕ) : ℂ) by push_cast; ring] at b
    exact ae_nat hA b
  obtain rfl : n = 1 := by
    have : 1 * pF.rk = n * pF.rk := by rw [one_mul, ← rn, rq, rp]
    exact (Nat.eq_of_mul_eq_mul_right pF.2 this).symm
  have key : ∀ ξ : Gal k →* ℂˣ, (∀ (x : Gal k') (y : Gal k), (y : G) = x → ξ y = (χ x)⁻¹) → ScG (ofX ξ) χ⁻¹ := by
    intro ξ hr x y hxy
    simp [ofX, hr x y hxy, Matrix.smul_one_eq_diagonal]
  have irr : ∀ ξ : Gal k →* ℂˣ, Irr (ofX ξ) := fun ξ => ⟨one_pos, fun V _ => sub1 V⟩
  have fl : ∀ ξ : Gal k →* ℂˣ, SolubleTowers.HasFiniteLevel₅ ξ → SolubleTowers.HasFiniteLevel₅ (ofX ξ) := by
    rintro ξ ⟨N, hN, h1⟩; exact ⟨N, hN, fun g hg => by simp [ofX, h1 g hg]⟩
  have ex : ∀ ξ : Gal k →* ℂˣ, exF (fun g => (ofX ξ g).trace) = exF (fun g => (ξ g : ℂ)) := fun ξ => by
    simp only [trace_ofChar]
  refine ⟨⟨toX θ, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨N, hN, h1⟩ := hθ
    exact ⟨N, hN, fun g hg => Units.ext (by rw [toChar_val_eq_trace, h1 g hg]; simp)⟩
  · intro x y hxy
    apply Units.ext
    rw [toChar_val_eq_trace, hsc x y hxy]; simp
  · have : (fun g => (toX θ g : ℂ)) = fun g => (θ g).trace := funext (toChar_val_eq_trace θ)
    rw [this]; exact hl
  · intro ξ ξ' f r a f' r' a'
    have t := (F0.1 1 (ofX ξ) (fl ξ f) (irr ξ) (key ξ r)).2 1 (ofX ξ') (fl ξ' f') (irr ξ') (key ξ' r')
      (by rw [lift_eq hA, lift_eq hA, ex, ex]; exact E.trans (E.symm a) a')
    ext g
    have := t g
    rwa [trace_ofChar, trace_ofChar] at this

end EndStatementTwisting
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace EndStatementTwisting
section
variable {Ω : Type} [Field Ω] {ι : Ω ≃+* Qb}

theorem frob_z (hC : FsC) {K : Type} [Field K] [NumberField K] [Algebra K Ω] (m : SubfieldModel₂ ι K)
    (hfr : ∀ v σ, IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt m.k P hP).v = m.pl v ∧ IsFrob m.k P (m.γ σ))
    {k0 : Fld} [NumberField k0] (hk : k0 ≤ m.k) (ξ : (Ω ≃ₐ[K] Ω) →* ℂˣ) (hξ : SolubleTowers.HasFiniteLevel₅ (ξ.comp m.γ.symm.toMonoidHom)) :
    ∃ z : AutomorphicTensorProduct.Pl m.k → ℂˣ, AgreeAtAlmostAllPrimes k0 (multisetTrace m.k fun v => {(z v : ℂ)}) (exF fun g => ((ξ.comp m.γ.symm.toMonoidHom) g : ℂ)) ∧
      ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusOverPlace₂ v σ → ξ σ = z (m.pl v) := by
  obtain ⟨z, hz, hf⟩ := hC k0 m.k hk _ hξ
  refine ⟨z, hz, ?_⟩
  filter_upwards [m.pl.injective.tendsto_cofinite.eventually hf] with v hv σ hσ
  obtain ⟨P, hP, e, hF⟩ := (hfr v σ).1 hσ
  have := hv P hP (m.γ σ) e hF
  simpa using this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
  (mF : SubfieldModel₂ ι F) (mL : SubfieldModel₂ ι L) (h : mF.k ≤ mL.k)
  (hpl : ∀ w : RamanujanSelberg.Pl L, und h (mL.pl w) = mF.pl (w.under (𝓞 F)) ∧ fd h (mL.pl w) = w.asIdeal.inertiaDeg (𝓞 F))
include hpl

theorem satake_baseChange_twist_in_model (hex : ∀ w : RamanujanSelberg.Pl L, ∃ σ : Ω ≃ₐ[L] Ω, IsFrobeniusOverPlace₂ w σ)
    {π : RamanujanSelberg.Form F} {Pi : RamanujanSelberg.Form L} {χ : (Ω ≃ₐ[L] Ω) →* ℂˣ} (hbc : IsTwistedBaseChange π Pi χ)
    (pF : CF mF.k) (pL : CF mL.k) (spF : ∀ v a, RamanujanSelberg.Sat v π.φ a → satI {pF} (mF.pl v) = a)
    (spL : ∀ v a, RamanujanSelberg.Sat v Pi.φ a → satI {pL} (mL.pl v) = a)
    (z : AutomorphicTensorProduct.Pl mL.k → ℂˣ) (hz : ∀ᶠ w in cofinite, ∀ σ, IsFrobeniusOverPlace₂ w σ → χ σ = z (mL.pl w)) :
    ∀ᶠ w in cofinite, (satI {pF} (und h w)).map (· ^ fd h w) = (satI {pL} w).map ((z w : ℂ) * ·) := by
  have H : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, (satI {pF} (und h (mL.pl w))).map (· ^ fd h (mL.pl w)) =
      (satI {pL} (mL.pl w)).map ((z (mL.pl w) : ℂ) * ·) := by
    filter_upwards [hbc, hz] with w ⟨a, b, ha, hb, hab⟩ hzw
    obtain ⟨σ, hσ⟩ := hex w
    rw [(hpl w).1, (hpl w).2, spF _ _ ha, spL _ _ hb, ← hzw σ hσ]
    exact hab σ hσ
  filter_upwards [mL.pl.symm.injective.tendsto_cofinite.eventually H] with w hw
  rwa [Equiv.apply_symm_apply] at hw

theorem sat_ex {π : RamanujanSelberg.Form F} {Pi : RamanujanSelberg.Form L} {χ : (Ω ≃ₐ[L] Ω) →* ℂˣ} (hbc : IsTwistedBaseChange π Pi χ) :
    ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v π.φ a := by
  have H : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, ∃ a, RamanujanSelberg.Sat (w.under (𝓞 F)) π.φ a := by
    filter_upwards [hbc] with w ⟨a, b, ha, _⟩; exact ⟨a, ha⟩
  have H2 : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat (mF.pl.symm (und h w)) π.φ a := by
    filter_upwards [mL.pl.symm.injective.tendsto_cofinite.eventually H] with w hw
    have := (hpl (mL.pl.symm w)).1
    rw [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]; exact hw
  filter_upwards [mF.pl.injective.tendsto_cofinite.eventually
    (ev_down h (Q := fun v => ∃ a, RamanujanSelberg.Sat (mF.pl.symm v) π.φ a) H2)] with v hv
  simpa using hv

theorem isTwistedBaseChange_one_of_satake {π : RamanujanSelberg.Form F} {Pi : RamanujanSelberg.Form L} {χ : (Ω ≃ₐ[L] Ω) →* ℂˣ} (hbc : IsTwistedBaseChange π Pi χ) {pL : CF mL.k}
    (spL : ∀ v a, RamanujanSelberg.Sat v Pi.φ a → satI {pL} (mL.pl v) = a) {f' : RamanujanSelberg.Form F} (q : CF mF.k)
    (hf' : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f'.φ (satI {q} (mF.pl v)))
    (e : ∀ᶠ w in cofinite, (satI {q} (und h w)).map (· ^ fd h w) = satI {pL} w) :
    IsTwistedBaseChange f' Pi (1 : (Ω ≃ₐ[L] Ω) →* ℂˣ) := by
  have H1 : ∀ᶠ w : RamanujanSelberg.Pl L in cofinite, RamanujanSelberg.Sat (w.under (𝓞 F)) f'.φ (satI {q} (mF.pl (w.under (𝓞 F)))) := by
    have := eventually_placeUnder_of_eventually h (mF.pl.symm.injective.tendsto_cofinite.eventually hf')
    filter_upwards [mL.pl.injective.tendsto_cofinite.eventually this] with w hw
    rw [(hpl w).1] at hw; simpa using hw
  filter_upwards [H1, hbc, mL.pl.injective.tendsto_cofinite.eventually e] with w h1 ⟨a, b, ha, hb, _⟩ h3
  refine ⟨_, b, h1, hb, fun σ _ => ?_⟩
  rw [← (hpl w).1, ← (hpl w).2, h3, spL _ _ hb]; simp
omit hpl

theorem twist_of {π f' : RamanujanSelberg.Form F} {ξ : (Ω ≃ₐ[F] Ω) →* ℂˣ} (pF q : CF mF.k)
    (spF : ∀ v a, RamanujanSelberg.Sat v π.φ a → satI {pF} (mF.pl v) = a) (hs : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v π.φ a)
    (hf' : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f'.φ (satI {q} (mF.pl v)))
    (z0 : AutomorphicTensorProduct.Pl mF.k → ℂˣ) (hz0F : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusOverPlace₂ v σ → ξ σ = z0 (mF.pl v))
    (hq : ∀ᶠ v in cofinite, satI {q} v = (satI {pF} v).map ((z0 v : ℂ) * ·)) : IsTwist π ξ f' := by
  filter_upwards [hs, hf', hz0F, mF.pl.injective.tendsto_cofinite.eventually hq] with v ⟨a, ha⟩ h1 h2 h3
  refine ⟨a, ha, fun σ hσ => ?_⟩
  rw [h2 σ hσ, ← spF _ _ ha, ← h3]; exact h1

theorem twist_to (hexF : ∀ v : RamanujanSelberg.Pl F, ∃ σ : Ω ≃ₐ[F] Ω, IsFrobeniusOverPlace₂ v σ) {π π' : RamanujanSelberg.Form F} {ξ : (Ω ≃ₐ[F] Ω) →* ℂˣ}
    (pF qF : CF mF.k) (spF : ∀ v a, RamanujanSelberg.Sat v π.φ a → satI {pF} (mF.pl v) = a)
    (spQ : ∀ v a, RamanujanSelberg.Sat v π'.φ a → satI {qF} (mF.pl v) = a)
    (z0 : AutomorphicTensorProduct.Pl mF.k → ℂˣ) (hz0F : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusOverPlace₂ v σ → ξ σ = z0 (mF.pl v)) (ht : IsTwist π ξ π') :
    ∀ᶠ v in cofinite, satI {qF} v = (satI {pF} v).map ((z0 v : ℂ) * ·) := by
  have H : ∀ᶠ v in cofinite, satI {qF} (mF.pl v) = (satI {pF} (mF.pl v)).map ((z0 (mF.pl v) : ℂ) * ·) := by
    filter_upwards [ht, hz0F] with v ⟨a, ha, hσ⟩ hzv
    obtain ⟨σ, hs⟩ := hexF v
    rw [spQ _ _ (hσ σ hs), spF _ _ ha, hzv σ hs]
  filter_upwards [mF.pl.symm.injective.tendsto_cofinite.eventually H] with v hv
  rwa [Equiv.apply_symm_apply] at hv

theorem res_g [IsScalarTower F L Ω]
    (hγ : ∀ σ : Ω ≃ₐ[L] Ω, ((mF.γ (σ.restrictScalars F) : Gal mF.k) : G) = (mL.γ σ : Gal mL.k))
    (ξ : (Ω ≃ₐ[F] Ω) →* ℂˣ) (χ : (Ω ≃ₐ[L] Ω) →* ℂˣ) :
    (∀ σ, ξ (σ.restrictScalars F) = (χ σ)⁻¹) ↔ ∀ (x : Gal mL.k) (y : Gal mF.k), (y : G) = x →
      (ξ.comp mF.γ.symm.toMonoidHom) y = ((χ.comp mL.γ.symm.toMonoidHom) x)⁻¹ := by
  constructor
  · intro hres x y hxy
    have e : mF.γ ((mL.γ.symm x).restrictScalars F) = y :=
      Subtype.ext (by rw [hγ, MulEquiv.apply_symm_apply, hxy])
    subst e
    simp [hres]
  · intro hr σ
    have := hr (mL.γ σ) (mF.γ (σ.restrictScalars F)) (hγ σ)
    simpa using this
end
end EndStatementTwisting
end NonSolubleDescent
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory hiding Mat
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open EndStatementTwisting in
theorem endT (hM : SubfieldModelExists) (hP : SubfieldModelExtension) (hF : FormsTransferToModel) (hC : FsC) (hA : FsA) (hR : FsR) (hU : AuA) (hG : AuG)
    (hD : CuspFormFibres) (hl : Fl) : EndT := by
  intro F L _ _ _ _ _ _ hL
  unfold Twists
  intro Pi π χ hχc hχi hbc
  obtain ⟨ι⟩ := hM.1 L
  obtain ⟨mF⟩ := (hM.2 _ ι F).1
  obtain ⟨mL⟩ := (hM.2 _ ι L).1
  obtain ⟨-, hcF, -, hfrF, hexF⟩ := (hM.2 _ ι F).2 mF
  obtain ⟨htrL, hcL, -, hfrL, hexL⟩ := (hM.2 _ ι L).2 mL
  obtain ⟨h, -, hpl, hγ, hinv, hgal, -⟩ := hP _ ι F L mF mL
  have hgo := (hgal inferInstance).1
  have hχF : SolubleTowers.HasFiniteLevel₅ (χ.comp mL.γ.symm.toMonoidHom) := ((hcL χ).1).1 hχc
  have hχI : IsConjInvariantGaloisChar mF.k (χ.comp mL.γ.symm.toMonoidHom) := (hinv χ).1 hχi
  obtain ⟨z, hz, hzF⟩ := frob_z hC mL hfrL h χ hχF
  obtain ⟨pF, upF, -, spF, -⟩ := (hF _ ι F mF).1 π
  obtain ⟨pL, upL, -, spL, -⟩ := (hF _ ι L mL).1 Pi
  have e1 := satake_baseChange_twist_in_model mF mL h hpl hexL hbc pF pL spF spL z hzF
  have hsπ := sat_ex mF mL h hpl hbc
  refine ⟨fun ξ hξc hres => ?_, fun π' hbc' => ?_⟩
  · have hξF : SolubleTowers.HasFiniteLevel₅ (ξ.comp mF.γ.symm.toMonoidHom) := ((hcF ξ).1).1 hξc
    obtain ⟨z0, hz0, hz0F⟩ := frob_z hC mF hfrF le_rfl ξ hξF
    obtain ⟨q, uq, rq, hq⟩ := twist hU hG hA pF upF _ hξF z0 hz0
    obtain ⟨f', -, hf'⟩ := (hF _ ι F mF).2.1 q uq
    have hr := (res_g mF mL hγ ξ χ).1 hres
    have hrz := restr hA hR h _ _ (in_ex hl h _ _ hr) z0 hz0 z hz
    exact ⟨f', twist_of mF pF q spF hsπ hf' z0 hz0F hq,
      isTwistedBaseChange_one_of_satake mF mL h hpl hbc spL q hf' (satake_baseChange_of_twist h pF q pL z0 z hq e1 hrz)⟩
  · obtain ⟨qF, uqF, -, spQ, -⟩ := (hF _ ι F mF).1 π'
    have e2 : ∀ᶠ w in cofinite, (satI {qF} (und h w)).map (· ^ fd h w) = satI {pL} w := by
      have := satake_baseChange_twist_in_model mF mL h hpl hexL hbc' qF pL spQ spL (fun _ => 1) (Eventually.of_forall fun w σ _ => rfl)
      filter_upwards [this] with w hw; rw [hw]; simp
    obtain ⟨⟨ξ0, f0, r0, a0⟩, uniq⟩ :=
      part2 hD hA hR hU h hgo (htrL hL) pF qF pL upF uqF upL _ hχF hχI z hz e1 e2
    have hsq := sat_ex mF mL h hpl hbc'
    have hfq : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v π'.φ (satI {qF} (mF.pl v)) := by
      filter_upwards [hsq] with v ⟨a, ha⟩; rwa [spQ _ _ ha]
    obtain ⟨ξ, hξd⟩ : ∃ ξ : (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) →* ℂˣ,
      ξ = ξ0.comp mF.γ.toMonoidHom := ⟨_, rfl⟩
    have hc : ξ.comp mF.γ.symm.toMonoidHom = ξ0 := by ext g; simp [hξd]
    have good : ∀ ξ' : (AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L) →* ℂˣ, Continuous ξ' →
        (∀ σ, ξ' (σ.restrictScalars F) = (χ σ)⁻¹) → IsTwist π ξ' π' → ξ'.comp mF.γ.symm.toMonoidHom = ξ0 := by
      intro ξ' c r t
      have f := ((hcF ξ').1).1 c
      obtain ⟨z1, hz1, hz1F⟩ := frob_z hC mF hfrF le_rfl ξ' f
      exact (uniq ξ0 _ f0 r0 a0 f ((res_g mF mL hγ ξ' χ).1 r)
        ((ae_tw hA hU pF qF _ z1 hz1).2 (twist_to mF hexF pF qF spF spQ z1 hz1F t))).symm
    have cξ : Continuous ξ := ((hcF ξ).1).2 (by rw [hc]; exact f0)
    have rξ : ∀ σ, ξ (σ.restrictScalars F) = (χ σ)⁻¹ := (res_g mF mL hγ ξ χ).2 (by rw [hc]; exact r0)
    obtain ⟨z0, hz0, hz0F⟩ := frob_z hC mF hfrF le_rfl ξ (by rw [hc]; exact f0)
    rw [hc] at hz0
    have tξ : IsTwist π ξ π' := twist_of mF pF qF spF hsπ hfq z0 hz0F ((ae_tw hA hU pF qF ξ0 z0 hz0).1 a0)
    refine ⟨ξ, ⟨cξ, rξ, tξ⟩, fun ξ' hξ' => ?_⟩
    have e := (good ξ' hξ'.1 hξ'.2.1 hξ'.2.2).trans hc.symm
    refine MonoidHom.ext fun σ => ?_
    have := congrArg (fun f => f (mF.γ σ)) e
    simpa using this
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open CharactersWithLocalConditions
namespace SatakeModelComparison
variable {Ω : Type} [Field Ω] (ι : Ω ≃+* Qb) {K : Type} [Field K] [NumberField K] [Algebra K Ω]

include ι in
theorem charZero_ambient : CharZero Ω := charZero_of_injective_ringHom (ι.symm : Qb →+* Ω).injective

include ι in
theorem isAlgClosed_ambient : IsAlgClosed Ω := IsAlgClosed.of_ringEquiv Qb Ω ι.symm

include ι in
theorem alg : Algebra.IsAlgebraic K Ω := by
  have := charZero_ambient ι
  have : Algebra.IsAlgebraic ℚ Ω :=
    Algebra.IsAlgebraic.of_injective (ι : Ω →+* Qb).toRatAlgHom (ι : Ω →+* Qb).injective
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) K

include ι in
theorem gal : IsGalois K Ω := by
  have := charZero_ambient ι
  have := alg ι (K := K)
  have := isAlgClosed_ambient ι
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois K Ω

theorem mem_fix {F L : Type} [Field F] [Field L] [Algebra F L] (S : Set L) (σ : L ≃ₐ[F] L)
    (h : ∀ s ∈ S, σ s = s) : σ ∈ (IntermediateField.adjoin F S).fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simp [hx]
  | mul x y _ _ hx hy => simp [hx, hy]

theorem le_adj {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) [FiniteDimensional F E] :
    E ≤ IntermediateField.adjoin F (Set.range fun i => ((Module.finBasis F E i : E) : L)) := by
  intro x hx
  have e := congrArg Subtype.val ((Module.finBasis F E).sum_repr ⟨x, hx⟩)
  change _ = x at e
  rw [← e, AddSubmonoidClass.coe_finsetSum]
  exact IntermediateField.sum_mem _ fun i _ => by
    rw [SetLike.val_smul]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin F _ (Set.mem_range_self i))

theorem fix_le {F L : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) [FiniteDimensional F E]
    (σ : L ≃ₐ[F] L) (h : ∀ i, σ ((Module.finBasis F E i : E) : L) = ((Module.finBasis F E i : E) : L)) :
    σ ∈ E.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (mem_fix _ σ (by rintro _ ⟨i, rfl⟩; exact h i)) x (le_adj E hx)

variable (m : SubfieldModel₂ ι K)

theorem finiteLevel_iff_exists_fixingSubgroup {A : Type} [Monoid A] (ρ : (Ω ≃ₐ[K] Ω) →* A) :
    SolubleTowers.HasFiniteLevel₅ (ρ.comp m.γ.symm.toMonoidHom) ↔
      ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ ∀ σ ∈ E.fixingSubgroup, ρ σ = 1 := by
  have := alg ι (K := K)
  constructor
  · rintro ⟨N, hN, h⟩
    let S : Set Qb := Set.range fun i => ((Module.finBasis ℚ N i : N) : Qb)
    have : Finite (ι.symm '' S) := ((Set.finite_range _).image _).to_subtype
    refine ⟨IntermediateField.adjoin K (ι.symm '' S),
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun σ hσ => ?_⟩
    have e := h (m.γ σ) (fix_le N _ fun i => by
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ (ι.symm _)
        (IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, rfl⟩, rfl⟩)
      rw [← ι.apply_symm_apply ((Module.finBasis ℚ N i : N) : Qb), m.hγ, this])
    simpa using e
  · rintro ⟨E, hE, h⟩
    let S : Set Ω := Set.range fun i => ((Module.finBasis K E i : E) : Ω)
    have : Finite (ι '' S) := ((Set.finite_range _).image _).to_subtype
    refine ⟨IntermediateField.adjoin ℚ (ι '' S),
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g hg => ?_⟩
    refine h _ (fix_le E _ fun i => ι.injective ?_)
    have := m.hγ (m.γ.symm g) ((Module.finBasis K E i : E) : Ω)
    rw [MulEquiv.apply_symm_apply] at this
    show ι ((m.γ.symm g) _) = _
    rw [← this]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, rfl⟩, rfl⟩)

theorem exists_finite_ext_trivial_of_continuous_rep {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (ρ : (Ω ≃ₐ[K] Ω) →* A) (h : Continuous ρ) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ ∀ σ ∈ E.fixingSubgroup, ρ σ = 1 := by
  have : ρ ⁻¹' Metric.closedBall 1 (1 / 2) ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω) :=
    h.continuousAt.preimage_mem_nhds (by rw [map_one]; exact Metric.closedBall_mem_nhds _ (by norm_num))
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 this
  refine ⟨E, hE, fun σ hσ => AutomorphicRepresentationsGL.ArtinLocalParameters₂.nss fun k => ?_⟩
  have := hs (pow_mem hσ k)
  rwa [Set.mem_preimage, map_pow, mem_closedBall_iff_norm] at this

theorem cont_of {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (ρ : (Ω ≃ₐ[K] Ω) →* B)
    (h : ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ ∀ σ ∈ E.fixingSubgroup, ρ σ = 1) : Continuous ρ := by
  obtain ⟨E, hE, h⟩ := h
  refine continuous_of_continuousAt_one ρ fun U hU => ?_
  rw [map_one] at hU
  rw [Filter.mem_map]
  have : ((E.fixingSubgroup : Subgroup (Ω ≃ₐ[K] Ω)) : Set (Ω ≃ₐ[K] Ω)) ∈ 𝓝 (1 : Ω ≃ₐ[K] Ω) :=
    (krullTopology_mem_nhds_one_iff K Ω _).2 ⟨E, hE, le_rfl⟩
  refine mem_of_superset this fun σ hσ => ?_
  rw [Set.mem_preimage, h σ hσ]
  exact mem_of_mem_nhds hU

include ι in
theorem isOfFinOrder_of_trivial_on_fixingSubgroup (χ : (Ω ≃ₐ[K] Ω) →* ℂˣ) (E : IntermediateField K Ω) (hE : FiniteDimensional K E)
    (h : ∀ σ ∈ E.fixingSubgroup, χ σ = 1) : IsOfFinOrder χ := by
  have := gal ι (K := K)
  have ho : IsOpen (χ.ker : Set (Ω ≃ₐ[K] Ω)) :=
    Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) (fun σ hσ => h σ hσ) E.fixingSubgroup_isOpen
  have : Finite ((Ω ≃ₐ[K] Ω) ⧸ χ.ker) := Subgroup.quotient_finite_of_isOpen _ ho
  have : χ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨χ.ker.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  ext σ
  have := Subgroup.pow_index_mem χ.ker σ
  rw [MonoidHom.mem_ker] at this
  rw [MonoidHom.pow_apply, ← map_pow, this, MonoidHom.one_apply]
end SatakeModelComparison
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open CharactersWithLocalConditions
namespace SatakeModelComparison
variable {Ω : Type} [Field Ω] (ι : Ω ≃+* Qb) {K : Type} [Field K] [NumberField K] [Algebra K Ω]

def toG (σ : Ω ≃ₐ[K] Ω) : G := AlgEquiv.ofRingEquiv (f := ι.symm.trans (σ.toRingEquiv.trans ι)) fun x => by simp

theorem toGalois_apply_embedding (σ : Ω ≃ₐ[K] Ω) (x : Ω) : toG ι σ (ι x) = ι (σ x) := by simp [toG]

theorem nonempty_subfieldModel : Nonempty (SubfieldModel₂ ι K) := by
  let j : K →ₐ[ℚ] Qb := ((ι : Ω →+* Qb).comp (algebraMap K Ω)).toRatAlgHom
  let e : K ≃ₐ[ℚ] j.fieldRange := AlgEquiv.ofInjectiveField j
  let k : Fld := j.fieldRange
  let s : k ≃+* K := e.toRingEquiv.symm
  have : NumberField k := NumberField.of_ringEquiv K _ e.toRingEquiv
  obtain ⟨pl, hpl, -⟩ := RamanujanSelberg.tr k K s
  have hs : ∀ x : k, ι (algebraMap K Ω (s x)) = x := fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    change ι (algebraMap K Ω (e.symm (e y))) = (e y : Qb)
    rw [e.symm_apply_apply]; rfl
  have fixk : ∀ g ∈ Gal k, ∀ y : K, (g : G) (ι (algebraMap K Ω y)) = ι (algebraMap K Ω y) := fun g hg y =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨y, rfl⟩
  let ofG : Gal k → (Ω ≃ₐ[K] Ω) := fun g => AlgEquiv.ofRingEquiv (f := ι.trans ((g : G).toRingEquiv.trans ι.symm))
    fun y => by
      apply ι.injective
      simpa using fixk g g.2 y
  have memk : ∀ σ : Ω ≃ₐ[K] Ω, toG ι σ ∈ Gal k := fun σ => by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 ?_
    rintro _ ⟨y, rfl⟩
    change toG ι σ (ι (algebraMap K Ω y)) = ι (algebraMap K Ω y)
    rw [toGalois_apply_embedding, σ.commutes]
  let γ : (Ω ≃ₐ[K] Ω) ≃* Gal k :=
    { toFun := fun σ => ⟨toG ι σ, memk σ⟩
      invFun := ofG
      left_inv := fun σ => by ext x; simp [ofG, toG]
      right_inv := fun g => by ext x; simp [ofG, toG]
      map_mul' := fun a b => by ext x; simp [toG] }
  exact ⟨{ k := k, s := s, γ := γ, pl := pl, hs := hs, hγ := fun σ x => toGalois_apply_embedding ι σ x, hpl := hpl }⟩

variable (m : SubfieldModel₂ ι K)

abbrev T : 𝓞 Ω ≃+* Zb := RingOfIntegers.mapRingEquiv ι

theorem T_smul (σ : Ω ≃ₐ[K] Ω) (x : 𝓞 Ω) : T ι (σ • x) = ((m.γ σ : Gal m.k) : G) • T ι x :=
  Subtype.ext (m.hγ σ x).symm

theorem T_alg (x : 𝓞 m.k) : T ι (algebraMap (𝓞 K) (𝓞 Ω) (RingOfIntegers.mapRingHom (m.s : m.k →+* K) x)) =
    algebraMap (𝓞 m.k) Zb x :=
  Subtype.ext (m.hs x)

theorem card (v : RamanujanSelberg.Pl K) : Nat.card (𝓞 m.k ⧸ (m.pl v).asIdeal) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv m.s) ?_).toEquiv
  have : (m.pl v).asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingEquiv m.s : 𝓞 m.k →+* 𝓞 K) :=
    Ideal.ext (m.hpl v)
  rw [this]
  exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv m.s : 𝓞 m.k →+* 𝓞 K)
    (RingOfIntegers.mapRingEquiv m.s).surjective _).symm

theorem under_iff {P : Ideal (𝓞 Ω)} {Q : Ideal Zb} (hQ : ∀ x, T ι x ∈ Q ↔ x ∈ P) (v : RamanujanSelberg.Pl K) :
    P.under (𝓞 K) = v.asIdeal ↔ Q.under (𝓞 m.k) = (m.pl v).asIdeal := by
  have e : ∀ x : 𝓞 m.k, algebraMap _ Zb x ∈ Q ↔
      algebraMap (𝓞 K) (𝓞 Ω) (RingOfIntegers.mapRingHom (m.s : m.k →+* K) x) ∈ P := fun x => by
    rw [← hQ, T_alg]
  constructor
  · intro h
    ext x
    change algebraMap _ Zb x ∈ Q ↔ _
    rw [e, m.hpl, ← h]; rfl
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := (RingOfIntegers.mapRingEquiv m.s).surjective y
    change algebraMap (𝓞 K) (𝓞 Ω) (RingOfIntegers.mapRingHom (m.s : m.k →+* K) x) ∈ P ↔
      RingOfIntegers.mapRingHom (m.s : m.k →+* K) x ∈ v.asIdeal
    rw [← e, ← m.hpl, ← h]; rfl

theorem frob_iff (v : RamanujanSelberg.Pl K) (σ : Ω ≃ₐ[K] Ω) :
    IsFrobeniusOverPlace₂ v σ ↔ ∃ P hP, (PolarisedDeformation.pt m.k P hP).v = m.pl v ∧ IsFrob m.k P (m.γ σ) := by
  constructor
  · rintro ⟨P, hP, hu, hx⟩
    let Q : Ideal Zb := P.comap (T ι).symm.toRingHom
    have hQ : ∀ x, T ι x ∈ Q ↔ x ∈ P := fun x => by simp [Q, Ideal.mem_comap]
    have hQu := (under_iff ι m hQ v).1 hu
    have : Q.IsPrime := Ideal.comap_isPrime _ _
    have hm : Q.IsMaximal := by
      refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 m.k) Q ?_
      change (Q.under (𝓞 m.k)).IsMaximal
      rw [hQu]; exact (m.pl v).isMaximal
    refine ⟨Q, hm, HeightOneSpectrum.ext hQu, (m.γ σ).2, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (T ι).surjective y
    rw [hQu, card, ← T_smul ι m, ← map_pow, ← map_sub, hQ]
    exact hx x
  · rintro ⟨Q, hQm, hv, -, hF⟩
    have hQu : Q.under (𝓞 m.k) = (m.pl v).asIdeal := congrArg HeightOneSpectrum.asIdeal hv
    let P : Ideal (𝓞 Ω) := Q.comap (T ι).toRingHom
    have hQ : ∀ x, T ι x ∈ Q ↔ x ∈ P := fun x => Iff.rfl
    refine ⟨P, Ideal.comap_isPrime _ _, (under_iff ι m hQ v).2 hQu, fun x => ?_⟩
    rw [← hQ, map_sub, map_pow, T_smul ι m]
    have := hF (T ι x)
    rwa [hQu, card] at this

include m in
theorem ex_frob (v : RamanujanSelberg.Pl K) : ∃ σ : Ω ≃ₐ[K] Ω, IsFrobeniusOverPlace₂ v σ := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over m.k (m.pl v)
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob m.k P
  refine ⟨m.γ.symm ⟨φ, hφ.1⟩, (frob_iff ι m v _).2 ⟨P, hP, HeightOneSpectrum.ext e, ?_⟩⟩
  rw [MulEquiv.apply_symm_apply]
  exact hφ
end SatakeModelComparison
end NonSolubleDescent
end
end
section
open scoped NumberField Topology ENNReal Classical
open MeasureTheory Filter Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent.FiniteFieldGeneratorConjugates
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
theorem nz_of {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (μ : Measure G) [IsTwoSidedHaarMeasure μ]
    (χ : G → ℂ) (g : G) (hχ : χ g ≠ 0) (E : Set G) (hW : ∀ᶠ x in 𝓝 g, x ∈ E ∧ χ x = χ g) (V : Set G) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ U : Subgroup G, IsCompactOpenSubgroup₄ U ∧ (U : Set G) ⊆ V ∧ IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ U g) ∧ BiInv U (doubleCosetIndicator₄ U g) ∧ (∀ x ∈ tsupport (doubleCosetIndicator₄ U g), x ∈ E) ∧
      ∫ x, doubleCosetIndicator₄ U g x * χ x ∂μ ≠ 0 := by
  have hcont : Continuous fun p : G × G => p.1 * g * p.2 :=
    (continuous_fst.mul continuous_const).mul continuous_snd
  have hT : Tendsto (fun p : G × G => p.1 * g * p.2) (𝓝 (1, 1)) (𝓝 g) := by
    simpa using hcont.tendsto (1, 1)
  obtain ⟨N₁, h1, N₂, h2, hN⟩ := mem_nhds_prod_iff.1 (hT hW)
  obtain ⟨U, hUo, hUc, hUs⟩ := lg (N₁ ∩ N₂ ∩ V) (inter_mem (inter_mem h1 h2) hV)
  have hCO : IsCompactOpenSubgroup₄ U := ⟨hUo, hUc⟩
  have hl : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ U g) := doubleCoset_locConstCompact hCO g
  have hS : ∀ x, doubleCosetIndicator₄ U g x ≠ 0 → x ∈ E ∧ χ x = χ g := fun x hx => by
    have : ∃ a ∈ U, ∃ b ∈ U, x = a * g * b := by
      by_contra h
      exact hx (if_neg h)
    obtain ⟨a, ha', b, hb, rfl⟩ := this
    exact hN (Set.mk_mem_prod (hUs ha').1.1 (hUs hb).1.2)
  let S : Set G := Function.support (doubleCosetIndicator₄ U g)
  have hSc : IsClosed S := by
    have := hl.1.isOpen_fiber 0
    rw [← isOpen_compl_iff]
    convert this using 1
    ext x
    simp [S]
  have hSo : IsOpen S := by
    have := (hl.1.isClosed_fiber 0).isOpen_compl
    convert this using 1
    ext x
    simp [S]
  have hts : tsupport (doubleCosetIndicator₄ U g) = S := hSc.closure_eq
  have hSk : IsCompact S := hts ▸ hl.2
  have h1S : g ∈ S := by
    change doubleCosetIndicator₄ U g g ≠ 0
    rw [doubleCosetIndicator₄, if_pos ⟨1, U.one_mem, 1, U.one_mem, by simp⟩]
    exact one_ne_zero
  have hind : doubleCosetIndicator₄ U g = S.indicator 1 := by
    ext x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      have : doubleCosetIndicator₄ U g x ≠ 0 := h
      unfold doubleCosetIndicator₄ at this ⊢
      split_ifs at this ⊢ with e
      · rfl
      · exact absurd rfl this
    · rw [Set.indicator_of_notMem h]
      exact Function.notMem_support.1 h
  refine ⟨U, hCO, fun x hx => (hUs hx).2, hl, doubleCosetIndicator_biInvariant g, fun x hx => (hS x (by rw [hts] at hx; exact hx)).1, ?_⟩
  have e : (fun x => doubleCosetIndicator₄ U g x * χ x) = fun x => doubleCosetIndicator₄ U g x * χ g := by
    ext x
    by_cases h : doubleCosetIndicator₄ U g x = 0
    · simp [h]
    · rw [(hS x h).2]
  have hi : ∫ x, S.indicator (1 : G → ℂ) x ∂μ = (μ.real S : ℂ) := by
    have := integral_indicator_const (μ := μ) (1 : ℂ) hSo.measurableSet
    simpa [Pi.one_def] using this
  rw [e, integral_mul_const, hind, hi]
  refine mul_ne_zero ?_ hχ
  have h0 : μ.real S ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨(hSo.measure_pos μ ⟨g, h1S⟩).ne', hSk.measure_lt_top.ne⟩
  exact_mod_cast h0
section
variable {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (n : ℕ)
  (D : Type) [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D]
  [IsModuleTopology (Fv F v) D]
theorem ex_tr (hn : 0 < n) (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hz : Algebra.IsCentral (Fv F v) D)
    (hd : Module.finrank (Fv F v) D = n ^ 2) {d : ℕ} (r : Dˣ →* WeilDeligneTheory.Mat d ℂ) (hr : IsIrreducibleSmoothDivisionRep r) :
    ∃ (g : AutomorphicComparison.GLv (Fin n) v) (g' : Dˣ), DefiniteUnitaryGroup.Match g g' ∧ Ell g ∧ (r g').trace ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hM, hex, hlin⟩ := SimpleTraceFormula.div F v n D hn hdiv hz hd
  have hne : ∃ g' : Dˣ, IsEllipticRegularDivision v n g' ∧ (r g').trace ≠ 0 := by
    by_contra hc
    push Not at hc
    have := hlin Unit (fun _ => d) (fun _ => r) (fun _ => 1) (fun _ => hr) (fun _ _ _ => rfl)
      (fun g hg => by simp [hc g hg])
    exact one_ne_zero (congrFun this ())
  obtain ⟨g', hg', ht⟩ := hne
  obtain ⟨g, hm⟩ := hex g' hg'
  exact ⟨g, g', hm, (hM g g' hm).1, ht⟩
theorem ex_chr (hj : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hn : 0 < n) (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hz : Algebra.IsCentral (Fv F v) D)
    (hd : Module.finrank (Fv F v) D = n ^ 2) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) (hρ : AutomorphicRepresentationsGL.SC ρ)
    (H : ∀ g : AutomorphicComparison.GLv (Fin n) v, Ell g → ∀ c, DefiniteUnitaryGroup.HasChar ρ g c → c = chr ρ g) :
    ∃ g : AutomorphicComparison.GLv (Fin n) v, Ell g ∧ chr ρ g ≠ 0 := by
  obtain ⟨d, r, hr, ⟨a, ha, hjs⟩, -⟩ := hj F v n D hn hdiv hz hd ρ hρ
  obtain ⟨g, g', hm, hE, ht⟩ := ex_tr v n D hn hdiv hz hd r hr
  refine ⟨g, hE, ?_⟩
  rw [← H g hE _ (hjs g g' hm)]
  refine mul_ne_zero ?_ ht
  rintro rfl
  simp at ha
end
theorem ell_D (hj : SimpleTraceFormula.LocalJacquetLanglandsTransfer) {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (n : ℕ)
    [MeasurableSpace (AutomorphicComparison.GLv (Fin n) v)] [LG (AutomorphicComparison.GLv (Fin n) v)] (μ : Measure (AutomorphicComparison.GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ] (hn : 0 < n)
    (D : Type) [Ring D] [Algebra (Fv F v) D] [FiniteDimensional (Fv F v) D] [TopologicalSpace D]
    [IsModuleTopology (Fv F v) D] (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hz : Algebra.IsCentral (Fv F v) D)
    (hd : Module.finrank (Fv F v) D = n ^ 2) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)) (hρ : AutomorphicRepresentationsGL.SC ρ)
    (V : Set (AutomorphicComparison.GLv (Fin n) v)) (hV : V ∈ 𝓝 (1 : AutomorphicComparison.GLv (Fin n) v)) :
    ∃ (U : Subgroup (AutomorphicComparison.GLv (Fin n) v)) (f : AutomorphicComparison.GLv (Fin n) v → ℂ), IsCompactOpenSubgroup₄ U ∧ (U : Set _) ⊆ V ∧ IsLocallyConstantCompactSupport₂ f ∧ BiInv U f ∧
      trR μ ρ f ≠ 0 ∧ ∀ x, f x ≠ 0 → Ell x := by
  obtain ⟨-, hs⟩ := SimpleTraceFormula.supercuspidalCoefficients_holds F v n μ hn
  obtain ⟨-, -, hc, htr, -⟩ := hs ρ hρ
  obtain ⟨g, hE, hchr⟩ := ex_chr v n D hj hn hdiv hz hd ρ hρ fun g hg => (hc g hg).2.1
  have hop : IsOpen {g : AutomorphicComparison.GLv (Fin n) v | Ell g} := (SimpleTraceFormula.conjugationProperFinitePlace_holds F v n hn).2.1
  obtain ⟨U, hCO, hUV, hl, hb, hsup, hne⟩ := nz_of lGrp_GLv μ (chr ρ) g hchr {g | Ell g}
    ((hop.eventually_mem hE).and (hc g hE).2.2) V hV
  refine ⟨U, doubleCosetIndicator₄ U g, hCO, hUV, hl, hb, ?_, fun x hx => hsup x (subset_tsupport _ hx)⟩
  rw [htr _ hl hsup]
  exact hne
end NonSolubleDescent.FiniteFieldGeneratorConjugates
end
end
section
namespace NonSolubleDescent
theorem ell (hj : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (he : ExD) : EllipticFunctionNonzeroTrace := fun F _ _ v n _ _ μ _ hn ρ hρ V hV => by
  obtain ⟨D, _, _, _, _, _, hdiv, hz, hd⟩ := he F v n hn
  exact FiniteFieldGeneratorConjugates.ell_D hj v n μ hn D hdiv hz hd ρ hρ V hV
end NonSolubleDescent
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
open CharactersWithLocalConditions AutomorphicTensorProduct
namespace SatakeModelComparison
variable {Ω : Type} [Field Ω] (ι : Ω ≃+* Qb) {K : Type} [Field K] [NumberField K] [Algebra K Ω] (m : SubfieldModel₂ ι K)

theorem placeEquiv_eq_model_place (pl : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl m.k)
    (hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (m.s : m.k →+* K) x ∈ v.asIdeal) (v : RamanujanSelberg.Pl K) :
    pl v = m.pl v :=
  HeightOneSpectrum.ext (Ideal.ext fun x => (hpl v x).trans (m.hpl v x).symm)

theorem bf1 (f : RamanujanSelberg.Form K) : ∃ π : CF m.k, π.f.Unitary ∧ π.rk = f.n ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → satI {π} (m.pl v) = a) ∧
    ∀ v, Super v f.φ → AutomorphicRepresentationsGL.SCusp (π.f.loc (m.pl v)) := by
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down K f
  let p : AutomorphicRepresentationsGL.UC K := ⟨⟨f.n, π⟩, f.pos, hu⟩
  obtain ⟨pl, hpl, htr⟩ := RamanujanSelberg.tr m.k K m.s
  obtain ⟨p', hn, -, hv⟩ := htr p
  refine ⟨TotallyRealFunctoriality.ofUnitaryCusp p', p'.2.2, hn, fun v a ha => ?_, fun v hs => ?_⟩
  · have h1 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K f.n f.φ π v hl).1 a ha
    rw [← placeEquiv_eq_model_place ι m pl hpl v, satI, Multiset.singleton_bind]
    exact ((hv v).2.1 h1.1).trans h1.2
  · rw [← placeEquiv_eq_model_place ι m pl hpl v]
    exact (hv v).2.2.1.2 ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K f.n f.φ π v hl).2.1 hs)

theorem bf2 (π : CF m.k) (hu : π.f.Unitary) :
    ∃ f : RamanujanSelberg.Form K, f.n = π.rk ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (satI {π} (m.pl v)) := by
  let p : AutomorphicRepresentationsGL.UC m.k := ⟨π.1, π.2, hu⟩
  obtain ⟨pl', hpl', htr'⟩ := RamanujanSelberg.tr K m.k m.s.symm
  have e : ∀ w, m.pl (pl' w) = w := fun w =>
    HeightOneSpectrum.ext (Ideal.ext fun x => by
      rw [m.hpl, hpl']
      have : RingOfIntegers.mapRingHom (m.s.symm : K →+* m.k) (RingOfIntegers.mapRingHom (m.s : m.k →+* K) x) = x :=
        Subtype.ext (m.s.symm_apply_apply _)
      rw [this])
  obtain ⟨p', hn, -, hv⟩ := htr' p
  obtain ⟨f, hfn, hf, -⟩ := RamanujanSelberg.up K p'
  refine ⟨f, hfn.trans hn, ?_⟩
  have hs : ∀ᶠ w in cofinite, (π.f.loc w).Sph :=
    (LocalHarmonicAnalysis.flathAll m.k π.rk π.f).unr.mono fun w h => h _ (RamanujanSelberg.satakeLocalComponentProperties_holds m.k π.rk π.f w).2.1
  have hs' : ∀ᶠ v in cofinite, (π.f.loc (m.pl v)).Sph := m.pl.injective.tendsto_cofinite.eventually hs
  filter_upwards [hs'] with v h
  have ev : pl' (m.pl v) = v := m.pl.injective (e _)
  have h2 := (hv (m.pl v)).2.1 h
  have h3 := hf v (by rw [← ev]; exact (hv _).1.2 h)
  rw [ev] at h2
  rw [satI, Multiset.singleton_bind]
  convert h3 using 1
  exact h2.symm

theorem bf3 (S : RamanujanSelberg.RealIsobaricSum K) (hS : S.Unitary) :
    ∃ A : Isob m.k, AutomorphicTensorProduct.Unit A ∧ ∀ v a, S.HasIsobaricSatakeParameters v a → satI A (m.pl v) = a := by
  choose π hu hn hsat hsc using fun i => bf1 ι m (S.f i)
  refine ⟨Finset.univ.val.map π, fun p hp => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exact hu i
  · rintro v a ⟨b, hb, rfl⟩
    simp only [Finset.sum_eq_multiset_sum]
    unfold satI
    rw [Multiset.bind_map]
    rw [Multiset.bind, Multiset.join]
    refine congrArg (Multiset.sum (M := Multiset ℂ)) (Multiset.map_congr rfl fun i _ => ?_)
    have := hsat i v (b i) (hb i)
    rw [satI, Multiset.singleton_bind] at this
    rw [this, hS i]
    simp
end SatakeModelComparison
end NonSolubleDescent
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open CharactersWithLocalConditions AutomorphicTensorProduct SatakeModelComparison

theorem formsTransferToModel_holds : FormsTransferToModel := fun Ω _ ι K _ _ _ m => ⟨bf1 ι m, fun π hu => bf2 ι m π hu, fun S hS => bf3 ι m S hS⟩

open scoped Matrix.Norms.Operator in
theorem bM : SubfieldModelExists := by
  refine ⟨fun L _ _ => ?_, fun Ω _ ι K _ _ _ => ⟨nonempty_subfieldModel ι, fun m => ⟨?_, fun χ => ⟨?_, ?_⟩, fun e θ => ?_,
    fun v σ => frob_iff ι m v σ, fun v => ex_frob ι m v⟩⟩⟩
  · obtain ⟨f, θ, -, -⟩ := RamanujanSelberg.AlgebraicClosureModel.ex_model L
    exact ⟨θ⟩
  · rintro (h | h)
    · exact Or.inl (IsTotallyReal.ofRingEquiv m.s.symm)
    · exact Or.inr (GT.Tr.cm_of m.s)
  · rw [finiteLevel_iff_exists_fixingSubgroup ι m χ]
    constructor
    · intro hc
      obtain ⟨E, hE, h⟩ := exists_finite_ext_trivial_of_continuous_rep ((Units.coeHom ℂ).comp χ) (Units.continuous_val.comp hc)
      exact ⟨E, hE, fun σ hσ => Units.ext (h σ hσ)⟩
    · exact cont_of χ
  · intro hc
    obtain ⟨E, hE, h⟩ := exists_finite_ext_trivial_of_continuous_rep ((Units.coeHom ℂ).comp χ) (Units.continuous_val.comp hc)
    exact isOfFinOrder_of_trivial_on_fixingSubgroup ι χ E hE fun σ hσ => Units.ext (h σ hσ)
  · rw [show (Units.coeHom _).comp (θ.comp m.γ.symm.toMonoidHom) =
      ((Units.coeHom _).comp θ).comp m.γ.symm.toMonoidHom from rfl, finiteLevel_iff_exists_fixingSubgroup ι m]
    constructor
    · intro hc
      exact exists_finite_ext_trivial_of_continuous_rep ((Units.coeHom _).comp θ) (Units.continuous_val.comp hc)
    · rintro ⟨E, hE, h⟩
      exact cont_of θ ⟨E, hE, fun σ hσ => Units.ext (h σ hσ)⟩

end NonSolubleDescent
end
end
