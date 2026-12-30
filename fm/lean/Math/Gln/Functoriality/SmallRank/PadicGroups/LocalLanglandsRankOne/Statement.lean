import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
noncomputable section
namespace LocalCoefficients
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
structure IsLocalLanglandsRankOne (x : Pt) (s : Rp (GLv (Fin 1) x.v) → (x.W →* Mat 1 ℂ)) : Prop where
  irr : ∀ ρ, SC ρ → Smooth (s ρ) ∧ Irred (s ρ)
  inj : ∀ ρ ρ', SC ρ → SC ρ' → (IsIsomorphicRep ρ ρ' ↔ ch (s ρ) = ch (s ρ'))
  surj : ∀ (τ : x.W →* Mat 1 ℂ), Smooth τ → Irred τ → ∃ ρ, SC ρ ∧ ch (s ρ) = ch τ
  tw : ∀ ρ (χ : x.Kˣ →* ℂˣ), SC ρ → Continuous χ →
    ch (s (twC ρ (χ.comp GeneralLinearGroup.det))) = ch (s ρ) * chQ x χ
  cc : ∀ ρ ω, SC ρ → IsLocalCentralCharacter ρ ω → ∀ w, (s ρ w).det = ω (weilReciprocityMap x w)
  dual : ∀ ρ ρ', SC ρ → SC ρ' → IsDual ρ ρ' → ∀ g, ch (s ρ') g = ch (s ρ) g⁻¹
  pairL : ∀ ρ ρ' ψ P, SC ρ → SC ρ' → GoodPsi x ψ → LF ρ ρ' ψ P →
    ∀ z, evq x.v P z = ParameterLFactorInv (parameterOfCharacter x (ch (s ρ) * ch (s ρ'))) z
  pairE : ∀ ρ ρ' ψ P Pd ε, SC ρ → SC ρ' → GoodPsi x ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε →
    ∀ z, ε z = epsPsi x ψ (parameterOfCharacter x (ch (s ρ) * ch (s ρ'))) z
theorem isSch_link {x s} (h : IsSch x s) : IsLocalLanglandsRankOne x (s 1) :=
  ⟨h.irr 1, h.inj 1, h.surj 1, h.tw 1, h.cc 1, h.dual 1, h.pairL 1 1, h.pairE 1 1⟩
def LocalLanglandsRankOne : Prop := ∀ x : Pt, ∃ s, IsLocalLanglandsRankOne x s
theorem scholze_localLanglandsRankOne_of_supercuspidal (h : SupercuspidalCorrespondenceExists) : LocalLanglandsRankOne := fun x => let ⟨_, h⟩ := h x; ⟨_, isSch_link h⟩
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup UnitaryTraceComparison Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
def LocalJacquetLanglandsRank (n : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (D : Type) [Ring D]
  [Algebra (Ew E w) D] [FiniteDimensional (Ew E w) D] [TopologicalSpace D] [IsModuleTopology (Ew E w) D],
  0 < n → (∀ x : D, x ≠ 0 → IsUnit x) → Algebra.IsCentral (Ew E w) D → Module.finrank (Ew E w) D = n ^ 2 →
  ∀ (d : ℕ) (ρ : Dˣ →* Mat d ℂ), IsOpen {g | ρ g = 1} → WeilDeligneTheory.Irred ρ →
    ∃ σ : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (fun g => (ρ g).trace) σ ∧
      ∀ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (fun g => (ρ g).trace) σ' → AutomorphicRepresentationsGL.IsIsomorphicRep σ σ'
def BadulescuJacquetLanglandsRank (n : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 →
  ∀ (A : Arch n (E := E) B) (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)), IsDiscreteSeriesDivisionAlgebra A σ →
    ∃ V : Submodule ℂ (AutomorphicRepresentationsGL.GA E (Fin n) → ℂ), DiscGL V ∧
      ∀ (w : Pl E) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentGL V w ρ
def BadS_ (n : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin n)),
  AutomorphicRepresentationsGL.Cen Pi.1 0 → (∀ w : Pl E, IsEmpty (Spl B n w) → ∃ ρ, Pi.IsLoc w ρ ∧ EssSq ρ) →
  ∀ (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
    ∃ σ, SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ ∧ (∀ (w : Pl E) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplitPlace σ ψ ρ ∧ Pi.IsLoc w ρ) ∧
      (∀ w : Pl E, (∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), IsFiniteDimLocalComponent σ w r ∧
        ∃ ρ, Pi.IsLoc w ρ ∧ IsJacquetLanglandsTransfer₂ (fun g => (r g).trace) ρ) ∧
      ∃ X, IsArchimedeanComponent μ D σ X ∧ ArchGL A Pi X
def BadB_ (n : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B)
  (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
  ∀ σ σ', SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ → SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ' → ∀ X : SymplecticTransfer.URep (AdelicAlgebraUnits A),
    (OccursIn X id σ fun f => eLpNorm f 2 (μ.restrict D)) → (OccursIn X id σ' fun f => eLpNorm f 2 (μ.restrict D)) → σ = σ'
def BadC_ (n : ℕ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B], 0 < n →
  Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ∀ (A : Arch n (E := E) B)
  (μ : Measure (AdelicAlgebraUnits A)) (D : Set (AdelicAlgebraUnits A)), μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Gam A) D μ →
  ∀ σ σ', SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ → SymplecticTransfer.CuspRep (Gam A) ∅ μ D σ' →
    (∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B n w) (ρ : Rp (AutomorphicComparison.GLv (Fin n) w)), IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentSplitPlace σ' ψ ρ) →
    (∀ (w : Pl E) (ψ : Spl B n w) ρ, IsLocalComponentSplitPlace σ ψ ρ → IsLocalComponentSplitPlace σ' ψ ρ) ∧
    (∀ (w : Pl E) (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ), IsFiniteDimLocalComponent σ w r → IsFiniteDimLocalComponent σ' w r) ∧
    ∀ X, IsArchimedeanComponent μ D σ X → IsArchimedeanComponent μ D σ' X
theorem deligneKazhdanVigneras_localJacquetLanglands_iff_rank : LocalJacquetLanglands ↔ ∀ n, LocalJacquetLanglandsRank n := Iff.rfl
theorem badulescu_jacquetLanglands_iff_forall_rank : BadulescuGlobalJacquetLanglands ↔ ∀ n, BadulescuJacquetLanglandsRank n := Iff.rfl
theorem badS_link : BadS ↔ ∀ n, BadS_ n := Iff.rfl
theorem badB_link : BadulescuMultiplicityOne ↔ ∀ n, BadB_ n := Iff.rfl
theorem badC_link : BadulescuStrongMultiplicityOne ↔ ∀ n, BadC_ n := Iff.rfl
end
end LocalCoefficients
