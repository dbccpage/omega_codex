import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp Hecke ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
section defs
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L] (C : AdConj L)
variable (F L) in
def bcI : (FiniteAdeles₄ F)ˣ →* (FiniteAdeles₄ L)ˣ := Units.map (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).toMonoidHom
variable (F) in
def NormDeterminantSubgroup : Subgroup (FiniteAdelicGL2 F) := ((MonoidHom.id _ * C.u).range.comap (bcI F L)).comap GeneralLinearGroup.det
def RestrictionToNormDetInjective (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) : Prop := ∀ f ∈ σ, (∀ d ∈ NormDeterminantSubgroup F C, f d = 0) → f = 0
def locU (χ : Hecke L) {v : Pl F} {w : Pl L} (e : Fv F v ≃+* Fv L w) (ρ : Rp (GLv (Fin 2) v)) : Rp (GLv (Fin 2) w) :=
  AutomorphicRepresentationsGL.twC ⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map e.symm.toRingHom)⟩ ((χ.loc w).comp GeneralLinearGroup.det)
variable (F) in
def IsSplitPlaceComponent (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (χ : Hecke L) (w : Pl L) (τ : Rp (GLv (Fin 2) w)) : Prop :=
  ∃ (v : Pl F) (e : Fv F v ≃+* Fv L w) (ρ : Rp (GLv (Fin 2) v)), WeilDeligneTheory.F.Ex (algebraMap F L) (v := v) (w := w) e.toRingHom ∧
    Loc σ v ρ ∧ τ = locU χ e ρ
def InSph (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (χ : Hecke L) (w : Pl L) : Prop :=
  ∃ (v : Pl F) (ρ : Rp (GLv (Fin 2) v)) (μ : (Fv F v)ˣ →* ℂˣ), WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w ∧ Loc σ v ρ ∧ Continuous μ ∧
    (AutomorphicRepresentationsGL.twC ρ (μ.comp GeneralLinearGroup.det)).Sph ∧ ∀ (z : (Fv L w)ˣ) (t : (Fv F v)ˣ), Valued.v z.val = 1 →
      (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 * C.u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 = bcI F L (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v t).2 → χ.loc w z = μ t
structure IsUnitaryBaseChange (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (χ : Hecke L) (P : Cusp L (Fin 2)) : Prop where
  unit : P.Unitary
  par : ∀ w, P.parC w = {(1, 0), (-1, 0)}
  wt : P.Wt 0
  conjSelfDual₂ : P.cj (IsCMField.complexConj L).toRingEquiv = P.dual
  split : ∀ w, conjPlace L w ≠ w → ∀ τ, IsSplitPlaceComponent F σ χ w τ → P.IsLoc w τ
  inert : ∀ w, conjPlace L w = w → (InSph C σ χ w ↔ (P.loc w).Sph)
end defs
def ForAllCMExtensions (P : ∀ (F L : Fld) [NumberField F] [NumberField L] [IsCMField L] [Algebra F L], AdConj L → Quat F → Prop) : Prop :=
  ∀ (F L : Fld) [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] [Algebra F L] (C : AdConj L) (Q : Quat F),
    (∀ a : F, ((algebraMap F L a : L) : Qb) = a) → Module.finrank F L = 2 → P F L C Q
def AdelicHilbert90 : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => Continuous C.c ∧ Continuous (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) ∧
  Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L) ∧ (∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ F L).range) ∧
  (∀ V ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∃ V' ∈ 𝓝 (1 : (FiniteAdeles₄ F)ˣ), ∀ t ∈ V', (∃ z, bcI F L t = z * C.u z) → ∃ z ∈ V, bcI F L t = z * C.u z) ∧
  IsOpen (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F)) ∧
  (∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1) ∧
  (∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * GeneralLinearGroup.scalar _ z ∧
    ∀ v : Pl F, (∀ w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧
      (conjPlace L w = w → ∃ b : 𝓞 L, w.valuation L (star (b : L) - b) = 1)) →
      SimpleTraceFormula.cp v d ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ ∀ w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → Valued.v (ev w z.val) = 1) ∧
  (∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : (L : Type)ˣ),
    g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a)) ∧
  ∀ d : Q.Dˣ, Q.u d ∈ NormDeterminantSubgroup F C → ∃ a : L, algebraMap F L (Q.reducedNorm₂ d) = a * star a
def UnitaryGroupLatticeProperties : Prop := ForAllCMExtensions fun _ L _ _ _ _ C Q => IsOpen (IntegralUnitaryLevel C : Set (U2 C)) ∧ IsCompact (IntegralUnitaryLevel C : Set (U2 C)) ∧
  (∀ g, g ∈ IntegralUnitaryLevel C ↔ ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ∧ (∀ g g', (∀ w, pw C w g = pw C w g') → g = g') ∧
  (∀ w g, pw C w g = 1 → pw C (conjPlace L w) g = 1) ∧
  (∀ w g, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) → pw C (conjPlace L w) g ∈ SymplecticTransfer.IntegralGLSubgroup _ (Fin 2)) ∧
  (∀ K : Subgroup (U2 C), IsOpen (K : Set (U2 C)) →
    ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ k ∈ K, x = δ * y * k) ∧
  (∀ A : Set (U2 C), IsCompact A → (A ∩ Q.ΔU C).Finite) ∧
  (∀ δ ∈ Q.ΔU C, (∀ w, pw C w δ = 1 → δ = 1) ∧ ∃ t n : L, δ.1.val.trace = algebraMap L _ t ∧ δ.1.val.det = algebraMap L _ n) ∧
  (∀ w g, ∃ a ∈ LocalUnitarySubgroup C w, pw C w a = pw C w g ∧ pw C (conjPlace L w) a = pw C (conjPlace L w) g) ∧
  ∀ w, conjPlace L w ≠ w → (∃ i, IsSplitPlaceEmbedding C w i) ∧ ∀ i, IsSplitPlaceEmbedding C w i → Continuous i ∧ (∀ g ∈ LocalUnitarySubgroup C w, g = i (pw C w g)) ∧
    (∀ g h, pw C w g = 1 → Commute g (i h)) ∧ ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), i h ∈ IntegralUnitaryLevel C
def RestrictionToUnitaryGroup : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => ∀ σ χ, Const Q.Γ σ → Pair σ χ →
  (∀ f ∈ σ, ∃! Φ, Ext F C χ f Φ) ∧ (∀ Φ, Φ ∈ Res C σ χ ↔ ∃ f ∈ σ, Ext F C χ f Φ) ∧
  (∀ f Φ (g : U2 C) d z, Ext F C χ f Φ → g.1 = bc F L d * GeneralLinearGroup.scalar _ z →
    Ext F C χ ((χ.χ (1, C.u z) : ℂ)⁻¹ • SymplecticTransfer.rt d f) (SymplecticTransfer.rt g Φ)) ∧
  (∀ f Φ, Ext F C χ f Φ → (Φ = 0 ↔ ∀ d ∈ NormDeterminantSubgroup F C, f d = 0)) ∧
  Res C σ χ ≤ FormsOfOpenLevel (Q.ΔU C) ℂ ∧ Res C σ χ ≠ ⊥ ∧ (∀ g, ∀ Φ ∈ Res C σ χ, SymplecticTransfer.rt g Φ ∈ Res C σ χ) ∧ IsOfFinOrder χ.χ ∧
  (∀ w, conjPlace L w ≠ w → (∃ τ, IsSplitPlaceComponent F σ χ w τ) ∧ ∀ τ i, IsSplitPlaceComponent F σ χ w τ → IsSplitPlaceEmbedding C w i →
    τ.Good ∧ Has i (Res C σ χ) τ ∧ IsIsotypic₂ i (Res C σ χ) τ) ∧
  ∀ w, conjPlace L w = w → UnitarySimilitudeShimura.Unr L → (∃ Φ ∈ Res C σ χ, Φ ≠ 0 ∧ ∀ k ∈ LocalUnitarySubgroup C w ⊓ IntegralUnitaryLevel C, SymplecticTransfer.rt k Φ = Φ) → InSph C σ χ w
def UnitaryCharacterExtension : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q =>
  (∀ ψ : AutomorphyLiftingStatement.U1 C →* ℂˣ, IsOpen (ψ.ker : Set (AutomorphyLiftingStatement.U1 C)) →
    (∀ (u : AutomorphyLiftingStatement.U1 C) (a : L), u.1.val = algebraMap L (FiniteAdeles₄ L) a → ψ u = 1) →
    ∃ χ : Hecke L, (∀ x, χ.χ (x, 1) = 1) ∧ ∀ u : AutomorphyLiftingStatement.U1 C, χ.χ (1, u.1) = ψ u) ∧
  ∀ σ, Const Q.Γ σ → ∃ χ : Hecke L, Pair σ χ
def UnitaryFormsSpannedByQuaternionic : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q =>
  FormsOfOpenLevel (Q.ΔU C) ℂ ≤ ⨆ p : {p : Submodule ℂ (FiniteAdelicGL2 F → ℂ) × Hecke L // Const Q.Γ p.1 ∧ Pair p.1 p.2}, Res C p.1.1 p.1.2 ∧
  ∀ (K : Subgroup (U2 C)) (η : U2 C → ℂ) (W : Submodule ℂ (U2 C → ℂ)), IsCompact (K : Set (U2 C)) →
    (∀ Φ, Φ ∈ W ↔ Φ ∈ FormsOfOpenLevel (Q.ΔU C) ℂ ∧ ∀ k ∈ K, ∀ x, Φ (x * k) = η k * Φ x) →
    W ≤ ⨆ p : {p : Submodule ℂ (FiniteAdelicGL2 F → ℂ) × Hecke L // Const Q.Γ p.1 ∧ Pair p.1 p.2}, Res C p.1.1 p.1.2 ⊓ W
def UnitaryVectorGlobalization : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => UnitarySimilitudeShimura.Unr L → ∀ σ χ, Const Q.Γ σ → Pair σ χ → RestrictionToNormDetInjective C σ →
  ∀ (S : Finset (Pl L)) (J : ∀ w : Pl L, Subgroup (GLv (Fin 2) w)) (η : ∀ w : Pl L, GLv (Fin 2) w → ℂ),
  (∀ w ∈ S, conjPlace L w ∉ S ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧
    ∃ τ y, IsSplitPlaceComponent F σ χ w τ ∧ y ≠ 0 ∧ ∀ k ∈ J w, τ.π k y = η w k • y) →
  (∀ w ∉ S, conjPlace L w ∉ S → (conjPlace L w = w → InSph C σ χ w) ∧ (conjPlace L w ≠ w → ∃ τ, IsSplitPlaceComponent F σ χ w τ ∧ τ.Sph)) →
  ∃ Φ ∈ Res C σ χ, Φ ≠ 0 ∧ ∀ k ∈ IntegralUnitaryLevel C, (∀ w ∈ S, pw C w k ∈ J w) → ∀ x, Φ (x * k) = (∏ w ∈ S, η w (pw C w k)) * Φ x
def UnitaryRestrictionSelfTwist : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => ∃ η : Hecke F, Pos η ∧ (∀ d, chD η d = if d ∈ Q.Γ ⊔ NormDeterminantSubgroup F C then 1 else -1) ∧
  (∀ v w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → (conjPlace L w ≠ w → η.loc v = 1) ∧ (conjPlace L w = w → UnitarySimilitudeShimura.Unr L →
    η.Unr v ∧ (η.loc v (SymplecticTransfer.unif v) : ℂ) = -1)) ∧
  ∀ σ, Const Q.Γ σ → (RestrictionToNormDetInjective C σ ↔ tw η σ ≠ σ) ∧ (¬ RestrictionToNormDetInjective C σ → UnitarySimilitudeShimura.Unr L → ∀ v w ρ α, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w →
    conjPlace L w = w → Loc σ v ρ → AutomorphicRepresentationsGL.HeckeM ρ α → α 0 + α 1 = 0)
abbrev uc {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (h : π.Unitary) : AutomorphicRepresentationsGL.UC k := ⟨⟨2, π⟩, two_pos, h⟩
def WeightTwoTotallyRealBaseChangeCuspidal : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K)
  (π : Cusp F (Fin 2)) (hπ : IsWeightTwo π), ∃ (π' : Cusp K (Fin 2)) (hπ' : IsWeightTwo π'),
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc π hπ.1)) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc π' hπ'.1)) ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π two_pos} {AutomorphicTensorProduct.cf π' two_pos} ∧
    (∀ w, (π.loc (AutomorphicTensorProduct.und h w)).Sph → (π'.loc w).Sph ∧
      AutomorphicTensorProduct.sat (π'.loc w) = (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w)) ∧
    ∀ v w e, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) v w e → AutomorphicTensorProduct.localComponentClass π' w = BaseChangeAndInduction.pull e.symm.toRingHom (AutomorphicTensorProduct.localComponentClass π v)
def QuaternionBaseChange : Prop := ∀ (F K : Fld) [NumberField F] [IsTotallyReal F] [NumberField K] [IsTotallyReal K] (h : F ≤ K)
  (Q : Quat F) (Q' : Quat K), 1 < Module.finrank ℚ F → ∀ σ, Const Q.Γ σ → ¬ FactorsThroughDet σ →
  ∃ σ' π π', Const Q'.Γ σ' ∧ ¬ FactorsThroughDet σ' ∧ ∃ (hπ : IsJacquetLanglandsTransfer σ π) (hπ' : IsJacquetLanglandsTransfer σ' π'),
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc π hπ.1.1)) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc π' hπ'.1.1))
def JacquetLanglandsUniqueTwist : Prop := ForAllDefiniteFinitelySplit fun _ _ Q => ∀ σ π, Const Q.Γ σ → IsJacquetLanglandsTransfer σ π → ¬ FactorsThroughDet σ ∧ (∀ π', IsJacquetLanglandsTransfer σ π' → π' = π) ∧
  (∀ σ', Const Q.Γ σ' → IsJacquetLanglandsTransfer σ' π → σ' = σ) ∧ ∀ μ, Pos μ → IsJacquetLanglandsTransfer (tw μ σ) (π.tw μ)
def UnitaryBaseChangeToGL2 : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => UnitarySimilitudeShimura.Unr L → 1 < Module.finrank ℚ F → ∀ (h : F ≤ L) σ χ π (hπ : IsJacquetLanglandsTransfer σ π),
  Const Q.Γ σ → Pair σ χ → RestrictionToNormDetInjective C σ → ∃ (P₀ : Cusp L (Fin 2)) (h₀ : P₀.Unitary),
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc π hπ.1.1)) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc P₀ h₀)) ∧ IsUnitaryBaseChange C σ χ (P₀.tw χ)
def Desc : Prop := ∀ (F L : Fld) [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] (h : F ≤ L),
  F.relfinrank L = 2 → ∀ (P : Cusp L (Fin 2)) (hP : P.Unitary), (∀ w, P.parC w = {(1, 0), (-1, 0)}) →
  P.cj (IsCMField.complexConj L).toRingEquiv = P → ∃ (π : Cusp F (Fin 2)) (hπ : IsWeightTwo π),
    TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc π hπ.1)) (TotallyRealAndCMFunctoriality.cuspidalLocalParameters (uc P hP)) ∧
    (∀ v w e, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) v w e → AutomorphicTensorProduct.localComponentClass P w = BaseChangeAndInduction.pull e.symm.toRingHom (AutomorphicTensorProduct.localComponentClass π v)) ∧
    (UnitarySimilitudeShimura.Unr L → ∀ w, (P.loc w).Sph → (π.loc (AutomorphicTensorProduct.und h w)).Sph)
def SplitStrongMultiplicityOneGL2 : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (P P' : Cusp L (Fin 2)), P.Unitary → P'.Unitary →
  (∀ᶠ w in cofinite, conjPlace L w ≠ w → AutomorphicTensorProduct.sat (P.loc w) = AutomorphicTensorProduct.sat (P'.loc w)) → P = P'
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical
open NumberField
open AutomorphyLiftingStatement (conjPlace)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
noncomputable section
namespace QuaternionJacquetLanglands
def QuadraticCharacterExists : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => ∃ η : Hecke F, Pos η ∧ (∀ d, chD η d = if d ∈ Q.Γ ⊔ NormDeterminantSubgroup F C then 1 else -1) ∧
  ∀ v w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → (conjPlace L w ≠ w → η.loc v = 1) ∧ (conjPlace L w = w → UnitarySimilitudeShimura.Unr L →
    η.Unr v ∧ (η.loc v (SymplecticTransfer.unif v) : ℂ) = -1)
def UNm : Prop := ForAllCMExtensions fun F L _ _ _ _ C _ => UnitarySimilitudeShimura.Unr L → ∀ t : (FiniteAdeles₄ F)ˣ, (∀ v, Valued.v (ev v t.val) = 1) →
  ∃ z : (FiniteAdeles₄ L)ˣ, (∀ w, Valued.v (ev w z.val) = 1) ∧ bcI F L t = z * C.u z
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
section gen
variable {A B : Type} [CommRing A] [CommRing B]
theorem sc_comm (z : Aˣ) (x : GL (Fin 2) A) :
    x * GeneralLinearGroup.scalar _ z = GeneralLinearGroup.scalar _ z * x :=
  Units.ext (Matrix.scalar_commute (z : A) (fun _ => Commute.all _ _) x.val).symm.eq
def nm : GL (Fin 2) A →* GL (Fin 2) A where
  toFun g := GeneralLinearGroup.scalar _ (GeneralLinearGroup.det g)⁻¹ * g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, mul_inv, map_mul, mul_assoc, mul_assoc, ← mul_assoc g, sc_comm, mul_assoc]
theorem detInvMul_apply (g : GL (Fin 2) A) : nm g = GeneralLinearGroup.scalar _ (GeneralLinearGroup.det g)⁻¹ * g := rfl
theorem det_sc (z : Aˣ) : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) z) = z ^ 2 := by
  ext; simp [GeneralLinearGroup.scalar]
theorem detInvMul_detInvMul (g : GL (Fin 2) A) : nm (nm g) = g := by
  simp only [detInvMul_apply, map_mul, map_inv, det_sc, map_pow]
  generalize (GeneralLinearGroup.scalar (Fin 2)) (GeneralLinearGroup.det g) = s
  have : (((s ^ 2)⁻¹ * s)⁻¹ * s⁻¹) = 1 := by group
  rw [← mul_assoc, this, one_mul]
theorem map_sc (f : A →+* B) (z : Aˣ) : GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 2) z) =
    GeneralLinearGroup.scalar _ (Units.map f.toMonoidHom z) := by
  ext i j; simp only [GeneralLinearGroup.scalar]; by_cases h : i = j <;> simp [h]
theorem det_map (f : A →+* B) (g : GL (Fin 2) A) : GeneralLinearGroup.det (GeneralLinearGroup.map f g) =
    Units.map f.toMonoidHom (GeneralLinearGroup.det g) := by
  ext; simp [RingHom.map_det]
theorem map_detInvMul (f : A →+* B) (g : GL (Fin 2) A) : GeneralLinearGroup.map f (nm g) = nm (GeneralLinearGroup.map f g) := by
  simp only [detInvMul_apply, map_mul, map_sc, det_map, map_inv]
theorem cont_map [TopologicalSpace A] [TopologicalSpace B] (f : A →+* B) (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n := Fin 2) f) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_map Units.continuous_val hf,
    Continuous.matrix_map (A := fun g : GL (Fin 2) A => (g⁻¹).val) Units.continuous_coe_inv hf⟩
theorem continuous_detInvMul [TopologicalSpace A] [IsTopologicalRing A] : Continuous (nm (A := A)) := by
  have h1 : Continuous (GeneralLinearGroup.det (n := Fin 2) (R := A)) :=
    Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val,
      Continuous.matrix_det (A := fun g : GL (Fin 2) A => (g⁻¹).val) Units.continuous_coe_inv⟩
  have h2 : Continuous (GeneralLinearGroup.scalar (Fin 2) (R := A)) :=
    Units.continuous_iff.2 ⟨Continuous.matrix_diagonal (A := fun (z : Aˣ) (_ : Fin 2) => z.val)
        (continuous_pi fun _ => Units.continuous_val),
      Continuous.matrix_diagonal (A := fun (z : Aˣ) (_ : Fin 2) => (z⁻¹).val)
        (continuous_pi fun _ => Units.continuous_coe_inv)⟩
  exact (h2.comp h1.inv).mul continuous_id
end gen
variable {E : Type} [Field E] [NumberField E]
theorem mem_prod_integralGL2_iff {g : FiniteAdelicGL2 E} : g ∈ productLevelSubgroup (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ↔ ∀ w, SimpleTraceFormula.cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  simp [productLevelSubgroup, Subgroup.mem_iInf]
theorem nle {w : Pl E} (x : Fv E w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem isOpen_prod_integralGL2 : IsOpen (productLevelSubgroup (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : Set (FiniteAdelicGL2 E)) := by
  have e : (productLevelSubgroup (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : Set (FiniteAdelicGL2 E)) =
      ⋂ i, ⋂ j, ((fun g : FiniteAdelicGL2 E => g.val i j) ⁻¹' {x : FiniteAdeles₄ E | ∀ w, Valued.v (x w) ≤ 1} ∩
        (fun g : FiniteAdelicGL2 E => (g⁻¹).val i j) ⁻¹' {x : FiniteAdeles₄ E | ∀ w, Valued.v (x w) ≤ 1}) := by
    ext g
    simp only [SetLike.mem_coe, mem_prod_integralGL2_iff, SymplecticTransfer.mem_integralGLSubgroup, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h i j
      exact ⟨fun w => (nle _).1 ((h w).1 i j), fun w => (nle _).1 (by
        have := (h w).2 i j
        rwa [← map_inv] at this)⟩
    · intro h w
      refine ⟨fun i j => (nle _).2 ((h i j).1 w), fun i j => (nle _).2 ?_⟩
      rw [← map_inv]
      exact (h i j).2 w
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (DefiniteUnitaryGroup.hat_open.preimage (Units.continuous_val.matrix_elem i j)).inter
      (DefiniteUnitaryGroup.hat_open.preimage (Units.continuous_coe_inv.matrix_elem i j))
theorem isCompact_prod_integralGL2 : IsCompact (productLevelSubgroup (fun w : Pl E => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : Set (FiniteAdelicGL2 E)) := by
  have := (SimpleTraceFormula.soft E 2).cptS ∅ (fun v => SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (fun v => SymplecticTransfer.integralGLSubgroup_compact) (fun v _ => le_rfl)
  convert this using 1
  ext g; exact mem_prod_integralGL2_iff
section conj
variable {L : Type} [Field L] [NumberField L] [IsCMField L] (C : AdConj L) {w u : Pl L}
theorem th_def (g : FiniteAdelicGL2 L) : θ C g = nm (GeneralLinearGroup.map C.c.toRingHom g) := rfl
theorem cc (g : FiniteAdelicGL2 L) : GeneralLinearGroup.map C.c.toRingHom (GeneralLinearGroup.map C.c.toRingHom g) = g := by
  exact Units.ext (Matrix.ext fun i j => C.invol _)
theorem th_th (g : FiniteAdelicGL2 L) : θ C (θ C g) = g := by
  rw [th_def, th_def, map_detInvMul, cc, detInvMul_detInvMul]
theorem mem_U2 {g : FiniteAdelicGL2 L} : g ∈ U2 C ↔ θ C g = g := Iff.rfl
theorem th_cont : Continuous (θ C) :=
  continuous_detInvMul.comp (cont_map C.c.toRingHom (DefiniteUnitaryGroup.cont_c C))
theorem U2_closed : IsClosed (U2 C : Set (FiniteAdelicGL2 L)) :=
  isClosed_eq (th_cont C) continuous_id
def tw (h : conjPlace L w = u) : GLv (Fin 2) w →* GLv (Fin 2) u := nm.comp (GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h))
theorem localComponent_map_conj (h : conjPlace L w = u) (g : FiniteAdelicGL2 L) : SimpleTraceFormula.cp u (GeneralLinearGroup.map C.c.toRingHom g) =
    GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) (SimpleTraceFormula.cp w g) := by
  exact Units.ext (Matrix.ext fun i j => DefiniteUnitaryGroup.c_apply C h _)
theorem localComponent_unitaryInvolution (h : conjPlace L w = u) (g : FiniteAdelicGL2 L) : SimpleTraceFormula.cp u (θ C g) = tw C h (SimpleTraceFormula.cp w g) := by
  rw [th_def, tw, MonoidHom.comp_apply, ← localComponent_map_conj]
  exact map_detInvMul _ _
theorem tw_tw (h : conjPlace L w = u) (h' : conjPlace L u = w) (x : GLv (Fin 2) w) : tw C h' (tw C h x) = x := by
  simp only [tw, MonoidHom.comp_apply, map_detInvMul, detInvMul_detInvMul]
  exact Units.ext (Matrix.ext fun i j => DefiniteUnitaryGroup.localConj_localConj₂ C h h' _)
theorem tw_one (h : conjPlace L w = u) : tw C h 1 = 1 := map_one _
theorem detInvMul_mem_integralGL2 {x : GLv (Fin 2) w} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : nm x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  have key : ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), SymplecticTransfer.IsIntegralMatrix₃ w (nm y).val := fun y hy i j => by
    obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 hy
    have e : (nm y).val i j = ((GeneralLinearGroup.det y)⁻¹ : (Fv L w)ˣ).val * y.val i j := by
      simp [detInvMul_apply, GeneralLinearGroup.scalar, Matrix.diagonal_mul]
    rw [e, norm_mul]
    have : ‖((GeneralLinearGroup.det y)⁻¹ : (Fv L w)ˣ).val‖ = 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      simp [h2]
    rw [this, one_mul]
    exact h1 i j
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨key x hx, by rw [← map_inv]; exact key _ (inv_mem hx)⟩
theorem map_K (h : conjPlace L w = u) {x : GLv (Fin 2) w} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) :
    GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
  have key : ∀ y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2), SymplecticTransfer.IsIntegralMatrix₃ u (GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) y).val := fun y hy i j =>
    (nle _).2 (by
      rw [show (GeneralLinearGroup.map (DefiniteUnitaryGroup.cw C h) y).val i j = DefiniteUnitaryGroup.cw C h (y.val i j) from rfl, DefiniteUnitaryGroup.valuation_localConj]
      exact (nle _).1 ((SymplecticTransfer.mem_integralGLSubgroup.1 hy).1 i j))
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨key x hx, by rw [← map_inv]; exact key _ (inv_mem hx)⟩
theorem tw_K (h : conjPlace L w = u) {x : GLv (Fin 2) w} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : tw C h x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) :=
  detInvMul_mem_integralGL2 (map_K C h hx)
theorem unitaryComponent_conjPlace (h : conjPlace L w = u) (g : U2 C) : pw C u g = tw C h (pw C w g) := by
  have := localComponent_unitaryInvolution C h g.1
  rwa [show θ C g.1 = g.1 from g.2] at this
theorem mem_KU_iff {g : U2 C} : g ∈ IntegralUnitaryLevel C ↔ ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  rw [IntegralUnitaryLevel, Subgroup.mem_subgroupOf]; exact mem_prod_integralGL2_iff
theorem isOpen_integralUnitaryLevel : IsOpen (IntegralUnitaryLevel C : Set (U2 C)) := isOpen_prod_integralGL2.preimage continuous_subtype_val
theorem isCompact_integralUnitaryLevel : IsCompact (IntegralUnitaryLevel C : Set (U2 C)) :=
  (U2_closed C).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_prod_integralGL2
theorem unitary_ext_of_components {g g' : U2 C} (h : ∀ w, pw C w g = pw C w g') : g = g' :=
  Subtype.ext (QuaternionStrongApproximation.finiteAdelicGL2_ext h)
end conj
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (conjPlace AdConj)
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace UnitaryQuadraticExtension
variable {L : Type} [Field L] [NumberField L] [IsCMField L] (C : AdConj L) {w : Pl L}
theorem conjPlace_conjPlace₉ (w : Pl L) : conjPlace L (conjPlace L w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem pw_cPl_eq_one {g : U2 C} (h : pw C w g = 1) : pw C (conjPlace L w) g = 1 := by
  rw [unitaryComponent_conjPlace C rfl, h, tw_one]
theorem pw_cPl_mem_integral {g : U2 C} (h : pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : pw C (conjPlace L w) g ∈ SymplecticTransfer.IntegralGLSubgroup _ (Fin 2) := by
  rw [unitaryComponent_conjPlace C rfl]; exact tw_K C rfl h
theorem ext_of_pw_eq {a b : U2 C} (h : pw C w a = pw C w b) (h' : ∀ u, u ≠ w → u ≠ conjPlace L w → pw C u a = pw C u b) : a = b :=
  unitary_ext_of_components C fun u => by
    by_cases e : u = w
    · subst e; exact h
    by_cases e' : u = conjPlace L w
    · subst e'; rw [unitaryComponent_conjPlace C rfl, unitaryComponent_conjPlace C rfl, h]
    exact h' u e e'
theorem mem_localUnitarySubgroup_iff {g : U2 C} : g ∈ LocalUnitarySubgroup C w ↔ ∀ u, u ≠ w → u ≠ conjPlace L w → pw C u g = 1 := by
  simp [LocalUnitarySubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem ex_a (w : Pl L) (g : U2 C) : ∃ a ∈ LocalUnitarySubgroup C w, pw C w a = pw C w g ∧ pw C (conjPlace L w) a = pw C (conjPlace L w) g := by
  let y : ∀ u : Pl L, GLv (Fin 2) u := fun u => if u = w ∨ u = conjPlace L w then pw C u g else 1
  have hy : ∀ᶠ u in cofinite, y u ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 2) := by
    have : ({w, conjPlace L w} : Set (Pl L)).Finite := by simp
    refine this.eventually_cofinite_notMem.mono fun u hu => ?_
    have : ¬ (u = w ∨ u = conjPlace L w) := by simpa using hu
    simp only [y, if_neg this]
    exact one_mem _
  obtain ⟨a, ha⟩ := (SimpleTraceFormula.soft L 2).glue y hy
  have hU : a ∈ U2 C := QuaternionStrongApproximation.finiteAdelicGL2_ext fun u => by
    rw [localComponent_unitaryInvolution C (conjPlace_conjPlace₉ u), ha, MonoidHom.id_apply, ha]
    by_cases e : u = w ∨ u = conjPlace L w
    · have e' : conjPlace L u = w ∨ conjPlace L u = conjPlace L w := by
        rcases e with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (conjPlace_conjPlace₉ _)
      simp only [y, if_pos e, if_pos e']
      exact (unitaryComponent_conjPlace C (conjPlace_conjPlace₉ u) g).symm
    · have e' : ¬ (conjPlace L u = w ∨ conjPlace L u = conjPlace L w) := fun h => e (by
        rcases h with h | h
        · exact Or.inr (by rw [← h, conjPlace_conjPlace₉])
        · exact Or.inl (DefiniteUnitaryGroup.cPl_inj h))
      simp only [y, if_neg e, if_neg e', tw_one]
  refine ⟨⟨a, hU⟩, mem_localUnitarySubgroup_iff C |>.2 fun u e e' => ?_, ?_, ?_⟩
  · show SimpleTraceFormula.cp u a = 1
    rw [ha]; simp [y, e, e']
  · show SimpleTraceFormula.cp w a = _
    rw [ha]; simp [y]
  · show SimpleTraceFormula.cp _ a = _
    rw [ha]; simp [y]
variable (hs : conjPlace L w ≠ w)
include hs
theorem cp_theta_jf_of_ne {u : Pl L} (e : conjPlace L u ≠ w) (h : GLv (Fin 2) w) : SimpleTraceFormula.cp u (θ C (localToFiniteAdelicGL2 w h)) = 1 := by
  rw [localComponent_unitaryInvolution C (conjPlace_conjPlace₉ u), QuaternionStrongApproximation.localComponent_localEmbedding_eq_one e, tw_one]
theorem commute_local_embedding_involution (a b : GLv (Fin 2) w) : Commute (localToFiniteAdelicGL2 w a) (θ C (localToFiniteAdelicGL2 w b)) := QuaternionStrongApproximation.finiteAdelicGL2_ext fun u => by
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e
    rw [cp_theta_jf_of_ne C hs hs]; simp
  · rw [QuaternionStrongApproximation.localComponent_localEmbedding_eq_one e]; simp
def splitPlaceUnitaryEmbedding : GLv (Fin 2) w →* U2 C where
  toFun h := ⟨localToFiniteAdelicGL2 w h * θ C (localToFiniteAdelicGL2 w h), by
    show θ C _ = _
    rw [map_mul, th_th]
    exact (commute_local_embedding_involution C hs h h).symm.eq⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    show localToFiniteAdelicGL2 w (a * b) * θ C (localToFiniteAdelicGL2 w (a * b)) = localToFiniteAdelicGL2 w a * θ C (localToFiniteAdelicGL2 w a) * (localToFiniteAdelicGL2 w b * θ C (localToFiniteAdelicGL2 w b))
    rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (localToFiniteAdelicGL2 w b), ← mul_assoc (θ C (localToFiniteAdelicGL2 w a)),
      (commute_local_embedding_involution C hs b a).symm.eq])
theorem val_splitEmbedding (h : GLv (Fin 2) w) : (splitPlaceUnitaryEmbedding C hs h).1 = localToFiniteAdelicGL2 w h * θ C (localToFiniteAdelicGL2 w h) := rfl
theorem isI_iw : IsSplitPlaceEmbedding C w (splitPlaceUnitaryEmbedding C hs) := fun h => ⟨by
    show SimpleTraceFormula.cp w (localToFiniteAdelicGL2 w h * θ C (localToFiniteAdelicGL2 w h)) = h
    rw [map_mul, QuaternionStrongApproximation.localComponent_localEmbedding_self₂, cp_theta_jf_of_ne C hs hs, mul_one], fun u e e' => by
    show SimpleTraceFormula.cp u (localToFiniteAdelicGL2 w h * θ C (localToFiniteAdelicGL2 w h)) = 1
    rw [map_mul, QuaternionStrongApproximation.localComponent_localEmbedding_eq_one e, cp_theta_jf_of_ne C hs (fun x => e' (by rw [← x, conjPlace_conjPlace₉])), mul_one]⟩
theorem continuous_splitEmbedding : Continuous (splitPlaceUnitaryEmbedding C (w := w) hs) :=
  Continuous.subtype_mk ((QuaternionStrongApproximation.continuous_localEmbedding w).mul ((th_cont C).comp (QuaternionStrongApproximation.continuous_localEmbedding w))) _
omit hs in
theorem I_K {i} (hi : IsSplitPlaceEmbedding C w i) {h : GLv (Fin 2) w} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : i h ∈ IntegralUnitaryLevel C :=
  (mem_KU_iff C).2 fun u => by
    by_cases e : u = w
    · subst e; rw [(hi h).1]; exact hh
    by_cases e' : u = conjPlace L w
    · subst e'; exact pw_cPl_mem_integral C (by rw [(hi h).1]; exact hh)
    rw [(hi h).2 u e e']; exact one_mem _
omit hs in
theorem eq_splitPlaceEmbedding_component {i} (hi : IsSplitPlaceEmbedding C w i) {g : U2 C} (hg : g ∈ LocalUnitarySubgroup C w) : g = i (pw C w g) :=
  ext_of_pw_eq C (hi _).1.symm fun u e e' => by rw [(hi _).2 u e e', (mem_localUnitarySubgroup_iff C).1 hg u e e']
omit hs in
theorem commute_of_isI_of_pw_eq_one {i} (hi : IsSplitPlaceEmbedding C w i) (g : U2 C) (h) (hg : pw C w g = 1) : Commute g (i h) :=
  ext_of_pw_eq C (by rw [map_mul, map_mul, hg]; simp) fun u e e' => by
    rw [map_mul, map_mul, (hi h).2 u e e']; simp
theorem I_eq {i} (hi : IsSplitPlaceEmbedding C w i) : i = splitPlaceUnitaryEmbedding C hs :=
  MonoidHom.ext fun h => ext_of_pw_eq C (by rw [(hi h).1, (isI_iw C hs h).1]) fun u e e' => by
    rw [(hi h).2 u e e', (isI_iw C hs h).2 u e e']
end UnitaryQuadraticExtension
end QuaternionJacquetLanglands
end
end
