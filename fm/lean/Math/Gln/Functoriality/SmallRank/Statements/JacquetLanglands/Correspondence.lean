import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.UnitarySemisimplicity
section
open NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace QuaternionJacquetLanglands
def ForAllDefiniteFinitelySplit (P : ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], Quat F → Prop) : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsTotallyReal F] (Q : Quat F), 1 < Module.finrank ℚ F → P F Q
def QuaternionToGL2Transfer : Prop := ForAllDefiniteFinitelySplit fun _ _ Q => ∀ σ, Const Q.Γ σ → ¬ FactorsThroughDet σ → ∃ π, IsJacquetLanglandsTransfer σ π
def GL2ToQuaternionTransfer : Prop := ForAllDefiniteFinitelySplit fun F _ Q => ∀ π : Cusp F (Fin 2), IsWeightTwo π → ∃ σ, Const Q.Γ σ ∧ ¬ FactorsThroughDet σ ∧ IsJacquetLanglandsTransfer σ π
def M1 : Prop := ForAllDefiniteFinitelySplit fun _ _ Q => ∀ σ σ', Const Q.Γ σ → Const Q.Γ σ' → ¬ FactorsThroughDet σ →
  (∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) → σ = σ'
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Quaternion Classical TensorProduct Topology
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ finitePlaceEmbeddingGL Cusp Hecke reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
section defs
variable {F : Type} [Field F] [NumberField F] (Q : Quat F)
def Quat.trd (d : Q.D) : F := LinearMap.trace F Q.D (LinearMap.mulLeft F d) / 2
def Quat.reducedNorm₂ (d : Q.D) : F := (Q.trd d ^ 2 - Q.trd (d * d)) / 2
variable (F) in
abbrev RealCenterTimesFiniteGL2 : Type := Multiplicative (RP F → ℝ) × FiniteAdelicGL2 F
scoped instance (priority := high) mHD : MeasurableSpace (RealCenterTimesFiniteGL2 F) := borel _
def Quat.rat : Q.Dˣ →* RealCenterTimesFiniteGL2 F := MonoidHom.prod
  { toFun := fun d => Multiplicative.ofAdd fun w => Real.log (Quaternion.normSq (Q.φ w d.val))
    map_one' := by simp; rfl
    map_mul' := fun a b => by
      rw [← ofAdd_add]; congr 1; ext w
      have h : ∀ x : Q.Dˣ, Quaternion.normSq (Q.φ w x.val) ≠ 0 := fun x => by simp
      simp [Real.log_mul (h a) (h b)] } Q.u
variable (F) in
def aD (c : ℝ) : RealCenterTimesFiniteGL2 F := (Multiplicative.ofAdd fun _ => 2 * c, 1)
def Quat.Gam (c : ℝ) : Subgroup (RealCenterTimesFiniteGL2 F) := Q.rat.range ⊔ Subgroup.zpowers (aD F c)
def IntegralLevelAwayFrom (S : Finset (Pl F)) : Subgroup (FiniteAdelicGL2 F) := productLevelSubgroup fun v => if v ∈ S then ⊥ else ⊤
def atV (τ : Rp (FiniteAdelicGL2 F)) (v : Pl F) : Rp (GLv (Fin 2) v) := ⟨τ.Y, τ.π.comp (localToFiniteAdelicGL2 v)⟩
def IsLocalComponentOfRep (τ : Rp (FiniteAdelicGL2 F)) (v : Pl F) (ρ : Rp (GLv (Fin 2) v)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] τ.Y, j ≠ 0 ∧ ∀ g y, j (ρ.π g y) = τ.π (localToFiniteAdelicGL2 v g) (j y)
def Model {Γ : Type} [Group Γ] (σ : Submodule ℂ (Γ → ℂ)) (τ : Rp Γ) (j : τ.Y →ₗ[ℂ] (Γ → ℂ)) : Prop :=
  Function.Injective j ∧ LinearMap.range j = σ ∧ ∀ g y, j (τ.π g y) = SymplecticTransfer.rt g (j y)
def Pos (μ : Hecke F) : Prop := ∀ x : (RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ), (∀ w, 0 < (x.1 w : ℝ)) → μ.χ (x, 1) = 1
def chD (μ : Hecke F) (g : FiniteAdelicGL2 F) : ℂ := μ.χ (1, GeneralLinearGroup.det g)
def tw (μ : Hecke F) (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) : Submodule ℂ (FiniteAdelicGL2 F → ℂ) := σ.map (AutomorphicRepresentationsGL.mulFn (chD μ))
end defs
def ForAllTotallyRealQuaternion (P : ∀ (F : Type) [Field F] [NumberField F], Quat F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F), P F Q
def Alg : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => FiniteDimensional F Q.D ∧
  (∀ d, (Q.ι d).trace = algebraMap F _ (Q.trd d) ∧ (Q.ι d).det = algebraMap F _ (Q.reducedNorm₂ d) ∧
    d * d - Q.trd d • d + algebraMap F _ (Q.reducedNorm₂ d) = 0 ∧ (Q.ι d).adjugate = Q.ι (algebraMap F _ (Q.trd d) - d) ∧
    (∀ w, reE w (Q.reducedNorm₂ d) = Quaternion.normSq (Q.φ w d) ∧ reE w (Q.trd d) = 2 * (Q.φ w d).re) ∧
    (d ∉ (algebraMap F Q.D).range → ∀ w, reE w (Q.trd d ^ 2 - 4 * Q.reducedNorm₂ d) < 0) ∧
    ∀ v, (Q.ι d).map (ev v) = 0 → d = 0) ∧
  (∀ a b, Q.reducedNorm₂ (a * b) = Q.reducedNorm₂ a * Q.reducedNorm₂ b ∧ Q.trd (a + b) = Q.trd a + Q.trd b) ∧
  (∀ a : F, Q.trd (algebraMap F _ a) = 2 * a ∧ Q.reducedNorm₂ (algebraMap F _ a) = a ^ 2) ∧
  (∀ b : Module.Basis (Fin 4) F Q.D, (∃ b' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)),
    ∀ i, b' i = Q.ι (b i)) ∧ ∀ w, ∃ b' : Module.Basis (Fin 4) ℝ ℍ[ℝ], ∀ i, b' i = Q.φ w (b i)) ∧
  ∀ d ∉ (algebraMap F Q.D).range, (∀ x, Commute x d ↔ ∃ a b : F, x = algebraMap F _ a + b • d) ∧
    ∀ d', Q.trd d' = Q.trd d → Q.reducedNorm₂ d' = Q.reducedNorm₂ d → ∃ x : Q.Dˣ, d' = x * d * x⁻¹.val
def QuaternionWeakApproximation₂ : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∀ S : Finset (Pl F),
  DenseRange fun d : Q.Dˣ => fun v : S => SimpleTraceFormula.cp v.1 (Q.u d)
def Cls : Prop := ForAllTotallyRealQuaternion fun F _ _ Q =>
  (∀ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) → ∃ X : Finset (FiniteAdelicGL2 F), ∀ x, ∃ γ ∈ Q.Γ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k) ∧
  (∀ (A : Set (FiniteAdelicGL2 F)) (C : ℝ), IsCompact A → {d : Q.Dˣ | Q.u d ∈ A ∧ ∀ w, reE w (Q.reducedNorm₂ d) ≤ C}.Finite) ∧
  ∀ K : Subgroup (FiniteAdelicGL2 F), IsCompact (K : Set (FiniteAdelicGL2 F)) → ∃ T : Finset Q.Dˣ, ∀ d, Q.u d ∈ K →
    ∃ t ∈ T, ∃ a : F, d.val = a • t.val
def QuaternionUnitsCocompactLattice : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => SimpleTraceFormula.LG (RealCenterTimesFiniteGL2 F) ∧ (∀ μ : Measure (RealCenterTimesFiniteGL2 F), μ.IsHaarMeasure → SimpleTraceFormula.IsTwoSidedHaarMeasure μ) ∧ ∀ c > 0,
  Countable (Q.Gam c) ∧ (∀ A, IsCompact A → (A ∩ Q.Gam c : Set (RealCenterTimesFiniteGL2 F)).Finite) ∧
  (∀ g, g ∈ Q.Gam c ↔ ∃! p : Q.Dˣ × ℤ, g = Q.rat p.1 * aD F c ^ p.2) ∧
  ∃ D : Set (RealCenterTimesFiniteGL2 F), MeasurableSet D ∧ (∃ A, IsCompact A ∧ D ⊆ A) ∧ ∀ μ, IsFundamentalDomain (Q.Gam c) D μ
def Mean : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∃ m : (FiniteAdelicGL2 F → ℂ) →ₗ[ℂ] ℂ, (∀ f ∈ FormsOfOpenLevel Q.Γ ℂ, ∀ g, m (SymplecticTransfer.rt g f) = m f) ∧
  ∀ f ∈ FormsOfOpenLevel Q.Γ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → f ≠ 0 → 0 < (m f).re ∧ (m f).im = 0
def FormsAdmissibleSemisimple : Prop := ForAllTotallyRealQuaternion fun F _ _ Q =>
  (∀ f, f ∈ FormsOfOpenLevel Q.Γ ℂ ↔ ∃ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ IsCompact (K : Set (FiniteAdelicGL2 F)) ∧ f ∈ FormsOfLevel₃ Q.Γ ℂ K) ∧
  (∀ K : Subgroup (FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) → FiniteDimensional ℂ (FormsOfLevel₃ Q.Γ ℂ K)) ∧
  (∀ W ≤ FormsOfOpenLevel Q.Γ ℂ, (∀ g, ∀ f ∈ W, SymplecticTransfer.rt g f ∈ W) → W ≤ sSup {σ | Const Q.Γ σ ∧ σ ≤ W} ∧
    ∃ W' ≤ FormsOfOpenLevel Q.Γ ℂ, (∀ g, ∀ f ∈ W', SymplecticTransfer.rt g f ∈ W') ∧ Disjoint W W' ∧ W ⊔ W' = FormsOfOpenLevel Q.Γ ℂ) ∧
  ∀ σ, Const Q.Γ σ → (∃ τ j, Model σ τ j ∧ τ.Good ∧ SymplecticTransfer.Admis τ.π ∧ LocalHarmonicAnalysis.IsUnitarizableSmooth τ.π ∧ ∀ v ρ, Loc σ v ρ ↔ IsLocalComponentOfRep τ v ρ) ∧
    ∃ ω : Hecke F, (∀ x, ω.χ (x, 1) = 1) ∧ IsOfFinOrder ω.χ ∧
      ∀ f ∈ σ, ∀ (t : (FiniteAdeles₄ F)ˣ) x, f (x * GeneralLinearGroup.scalar _ t) = ω.χ (1, t) * f x
def FlG : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : Rp (FiniteAdelicGL2 F)), τ.Good → SymplecticTransfer.Admis τ.π →
  (∃ ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v), (∀ v, IsLocalComponentOfRep τ v (ρ v)) ∧ ∀ᶠ v in cofinite, (ρ v).Sph) ∧
  (∀ v ρ, IsLocalComponentOfRep τ v ρ → SymplecticTransfer.Admis ρ.π ∧ (LocalHarmonicAnalysis.IsUnitarizableSmooth τ.π → LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π) ∧ (∀ ρ', IsLocalComponentOfRep τ v ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') ∧
    Submodule.span ℂ {x | ∃ j : ρ.Y →ₗ[ℂ] τ.Y, (∀ g y, j (ρ.π g y) = τ.π (localToFiniteAdelicGL2 v g) (j y)) ∧ ∃ y, x = j y} = ⊤) ∧
  ∀ ρ : ∀ v : Pl F, Rp (GLv (Fin 2) v), (∀ v, IsLocalComponentOfRep τ v (ρ v)) →
    (∀ S : Finset (Pl F), (∀ v ∉ S, (ρ v).Sph) → ∃ T : MultilinearMap ℂ (fun v : S => (ρ v.1).Y) τ.Y,
      Function.Injective (PiTensorProduct.lift T) ∧ (∀ y, (∀ v, y v ≠ 0) → T y ≠ 0) ∧
      (∀ x, x ∈ LinearMap.range (PiTensorProduct.lift T) ↔ ∀ k ∈ IntegralLevelAwayFrom S, τ.π k x = x) ∧
      ∀ y (v : S) g, T (Function.update y v ((ρ v.1).π g (y v))) = τ.π (localToFiniteAdelicGL2 v.1 g) (T y)) ∧
    ∀ τ' : Rp (FiniteAdelicGL2 F), τ'.Good → SymplecticTransfer.Admis τ'.π → (∀ v, IsLocalComponentOfRep τ' v (ρ v)) → AutomorphicRepresentationsGL.IsIsomorphicRep τ τ'
def AdditiveStrongApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (x : (RP F → ℝ) × FiniteAdeles₄ F), ∀ U ∈ 𝓝 x,
  (∀ w₀ : RP F, ∃ (a : F) (y : ℝ), (fun w => reE w a + if w = w₀ then y else 0, algebraMap F _ a) ∈ U) ∧
  ∀ v : Pl F, ∃ (a : F) (y : Fv F v), (fun w => reE w a, algebraMap F _ a + AutomorphicRepresentationsGL.upd v 0 y) ∈ U
def CMExtensionsEmbedInQuaternion : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∀ t n : F, (∀ w, reE w (t ^ 2 - 4 * n) < 0) → ∃ d, Q.trd d = t ∧ Q.reducedNorm₂ d = n
def NormOneStrongApproximation : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∀ (v : Pl F) (K : Subgroup (FiniteAdelicGL2 F)) (g : FiniteAdelicGL2 F), IsOpen (K : Set (FiniteAdelicGL2 F)) →
  g.val.det = 1 → ∃ (d : Q.Dˣ) (h : GLv (Fin 2) v), Q.reducedNorm₂ d = 1 ∧ h.val.det = 1 ∧ ∃ k ∈ K, g = Q.u d * localToFiniteAdelicGL2 v h * k
def One : Prop := ForAllTotallyRealQuaternion fun F _ _ Q =>
  (∀ μ : Hecke F, Pos μ → IsOfFinOrder μ.χ ∧ Const Q.Γ (Submodule.span ℂ {chD μ}) ∧ FactorsThroughDet (Submodule.span ℂ {chD μ})) ∧
  (∀ f ∈ FormsOfOpenLevel Q.Γ ℂ, ∀ v, (∀ h : GLv (Fin 2) v, h.val.det = 1 → SymplecticTransfer.rt (localToFiniteAdelicGL2 v h) f = f) →
    ∀ g : FiniteAdelicGL2 F, g.val.det = 1 → SymplecticTransfer.rt g f = f) ∧
  ∀ σ, Const Q.Γ σ → (FactorsThroughDet σ → ∃ μ, Pos μ ∧ σ = Submodule.span ℂ {chD μ}) ∧
    (¬ FactorsThroughDet σ → ∀ v, ∀ f ∈ σ, (∀ h : GLv (Fin 2) v, h.val.det = 1 → SymplecticTransfer.rt (localToFiniteAdelicGL2 v h) f = f) → f = 0) ∧
    ∀ μ, Pos μ → Const Q.Γ (tw μ σ) ∧ (FactorsThroughDet (tw μ σ) ↔ FactorsThroughDet σ) ∧
      ∀ v ρ, Loc σ v ρ → Loc (tw μ σ) v (AutomorphicRepresentationsGL.twC ρ ((μ.loc v).comp GeneralLinearGroup.det))
def ExQ : Prop := ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L]
  [Algebra F L], Module.finrank F L = 2 → UnitarySimilitudeShimura.Unr L → Nonempty (Quat F)
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Quaternion Classical TensorProduct Topology
open NumberField Matrix Filter MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP FiniteAdeles₄ finitePlaceEmbeddingGL Cusp Hecke reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.UAlg
variable {F : Type} [Field F] [NumberField F] (Q : Quat F)

theorem fd : FiniteDimensional F Q.D :=
  Module.finite_of_finrank_pos (by rw [Q.dim]; norm_num)

instance ntA : Nontrivial (FiniteAdeles₄ F) := by
  obtain ⟨v⟩ : Nonempty (Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (ev v).domain_nontrivial

theorem algInj : Function.Injective (algebraMap F (FiniteAdeles₄ F)) := (algebraMap F (FiniteAdeles₄ F)).injective

theorem ιInj : Function.Injective Q.ι := Q.ι.toRingHom.injective

theorem exBasis (b : Module.Basis (Fin 4) F Q.D) :
    ∃ b' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)), ∀ i, b' i = Q.ι (b i) := by
  have hs : (⊤ : Submodule (FiniteAdeles₄ F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F))) ≤
      Submodule.span (FiniteAdeles₄ F) (Set.range (Q.ι ∘ b)) := by
    rw [← Q.span, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    rw [← b.sum_repr d, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul (FiniteAdeles₄ F)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (Q.ι ∘ b) hs (by
    rw [Module.finrank_eq_card_basis (Matrix.stdBasis (FiniteAdeles₄ F) (Fin 2) (Fin 2))]; simp), fun i => ?_⟩
  simp

theorem trMulLeft {A : Type} [CommRing A] (m : Matrix (Fin 2) (Fin 2) A) :
    LinearMap.trace A (Matrix (Fin 2) (Fin 2) A) (LinearMap.mulLeft A m) = 2 * m.trace := by
  have hr : ∀ (x : Matrix (Fin 2) (Fin 2) A) (i j), (Matrix.stdBasis A (Fin 2) (Fin 2)).repr x (i, j) = x i j := by
    intro x i j
    conv_rhs => rw [← (Matrix.stdBasis A (Fin 2) (Fin 2)).sum_repr x]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.stdBasis_eq_single, Matrix.single, Fin.sum_univ_two]
  rw [LinearMap.trace_eq_matrix_trace A (Matrix.stdBasis A (Fin 2) (Fin 2))]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, LinearMap.toMatrix_apply, hr,
    LinearMap.mulLeft_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem toMat (b : Module.Basis (Fin 4) F Q.D)
    (b' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F))) (h : ∀ i, b' i = Q.ι (b i)) (d : Q.D) :
    LinearMap.toMatrix b' b' (LinearMap.mulLeft (FiniteAdeles₄ F) (Q.ι d)) =
      (LinearMap.toMatrix b b (LinearMap.mulLeft F d)).map (algebraMap F (FiniteAdeles₄ F)) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, h j, ← map_mul,
    LinearMap.mulLeft_apply]
  conv_lhs => rw [← b.sum_repr (d * b j), map_sum]
  have : ∀ k, Q.ι (b.repr (d * b j) k • b k) = algebraMap F (FiniteAdeles₄ F) (b.repr (d * b j) k) • b' k := fun k => by
    rw [map_smul, h k, algebraMap_smul]
  simp only [this]
  rw [b'.repr_sum_self]

theorem trι (d : Q.D) : (Q.ι d).trace = algebraMap F _ (Q.trd d) := by
  have := fd Q
  let b := Module.finBasisOfFinrankEq F Q.D Q.dim
  obtain ⟨b', h⟩ := exBasis Q b
  have h1 : 2 * (Q.ι d).trace = algebraMap F (FiniteAdeles₄ F) (LinearMap.trace F Q.D (LinearMap.mulLeft F d)) := by
    rw [← trMulLeft, LinearMap.trace_eq_matrix_trace (FiniteAdeles₄ F) b', toMat Q b b' h,
      LinearMap.trace_eq_matrix_trace F b]
    simp [Matrix.trace, map_sum]
  have h2 : LinearMap.trace F Q.D (LinearMap.mulLeft F d) = 2 * Q.trd d := by
    simp [Quat.trd]; field_simp
  rw [h2, map_mul, map_ofNat] at h1
  have h3 : IsUnit (2 : FiniteAdeles₄ F) := by
    have : IsUnit (algebraMap F (FiniteAdeles₄ F) 2) := (IsUnit.mk0 (2 : F) two_ne_zero).map _
    rwa [map_ofNat] at this
  exact h3.mul_left_cancel h1

theorem detFin {A : Type} [CommRing A] (m : Matrix (Fin 2) (Fin 2) A) :
    2 * m.det = m.trace ^ 2 - (m * m).trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem detι (d : Q.D) : (Q.ι d).det = algebraMap F _ (Q.reducedNorm₂ d) := by
  have h1 := detFin (Q.ι d)
  rw [← map_mul, trι, trι] at h1
  have h2 : Q.trd d ^ 2 - Q.trd (d * d) = 2 * Q.reducedNorm₂ d := by
    simp [Quat.reducedNorm₂]; field_simp
  rw [← map_pow, ← map_sub, h2, map_mul, map_ofNat] at h1
  have h3 : IsUnit (2 : FiniteAdeles₄ F) := by
    have : IsUnit (algebraMap F (FiniteAdeles₄ F) 2) := (IsUnit.mk0 (2 : F) two_ne_zero).map _
    rwa [map_ofNat] at this
  exact h3.mul_left_cancel h1

theorem cayley_hamilton_fin_two₂ {A : Type} [CommRing A] (m : Matrix (Fin 2) (Fin 2) A) :
    m * m - m.trace • m + m.det • (1 : Matrix (Fin 2) (Fin 2) A) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quad (d : Q.D) : d * d - Q.trd d • d + algebraMap F _ (Q.reducedNorm₂ d) = 0 := by
  apply ιInj Q
  have h := cayley_hamilton_fin_two₂ (Q.ι d)
  rw [trι, detι, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply] at h
  simpa using h

theorem adjι (d : Q.D) : (Q.ι d).adjugate = Q.ι (algebraMap F _ (Q.trd d) - d) := by
  rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply F (FiniteAdeles₄ F), ← trι,
    Algebra.algebraMap_eq_smul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

theorem evZero (v : Pl F) (d : Q.D) (h : (Q.ι d).map (ev v) = 0) : d = 0 := by
  by_contra hd
  have h1 : Q.ι d * Q.ι d⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hd, map_one]
  have h2 := congrArg (fun m => m.map (ev v)) h1
  simp only [Matrix.map_mul, h, zero_mul] at h2
  have h3 : (0 : Matrix (Fin 2) (Fin 2) (Fv F v)) = 1 := by
    rw [h2]; simp [Matrix.map_one]
  exact zero_ne_one h3

theorem reducedTrace_add (a b : Q.D) : Q.trd (a + b) = Q.trd a + Q.trd b := by
  have : LinearMap.mulLeft F (a + b) = LinearMap.mulLeft F a + LinearMap.mulLeft F b := by ext x; simp [add_mul]
  simp only [Quat.trd, this, map_add, add_div]

theorem reducedTrace_smul (c : F) (a : Q.D) : Q.trd (c • a) = c * Q.trd a := by
  have : LinearMap.mulLeft F (c • a) = c • LinearMap.mulLeft F a := by ext x; simp
  simp [Quat.trd, this, mul_div_assoc]

theorem reducedNorm_mul (a b : Q.D) : Q.reducedNorm₂ (a * b) = Q.reducedNorm₂ a * Q.reducedNorm₂ b := by
  apply algInj
  rw [map_mul, ← detι, ← detι, ← detι, map_mul, Matrix.det_mul]

theorem reducedTrace_algebraMap (a : F) : Q.trd (algebraMap F _ a) = 2 * a := by
  have := fd Q
  have : LinearMap.mulLeft F (algebraMap F Q.D a) = a • LinearMap.id := by
    ext x; simp [Algebra.smul_def]
  simp [Quat.trd, this, Q.dim]; ring

theorem reducedNorm_algebraMap (a : F) : Q.reducedNorm₂ (algebraMap F _ a) = a ^ 2 := by
  simp only [Quat.reducedNorm₂, ← map_mul, reducedTrace_algebraMap]; ring

theorem central (d : Q.D) (h : ∀ x, x * d = d * x) : d ∈ (algebraMap F Q.D).range := by
  have h1 : d ∈ Subalgebra.center F Q.D := Subalgebra.mem_center_iff.2 fun x => h x
  have h2 := Q.central.out h1
  simpa [Algebra.mem_bot] using h2

theorem reducedNorm_ne_zero (d : Q.D) (hd : d ≠ 0) : Q.reducedNorm₂ d ≠ 0 := by
  intro h
  have h1 : Q.reducedNorm₂ d * Q.reducedNorm₂ d⁻¹ = 1 := by
    rw [← reducedNorm_mul, mul_inv_cancel₀ hd]; simpa using reducedNorm_algebraMap Q 1
  simp [h] at h1

end QuaternionJacquetLanglands.UAlg
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Nat
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionWeakApproximation
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ ev reE ext_ev ev_cont IntegralFiniteAdeles₃ mem_integralFiniteAdeles isOpen_integralFiniteAdeles₄ isCompact_integralFiniteAdeles₄ ev_alg strongApproximation_finiteAdeles upd ev_update_self ev_update_ne)
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (norm_toCompletion_integer_le_one norm_toCompletion_lt_one_iff₂ norm_add_le_of_le_local)
variable {F : Type} [Field F] [NumberField F]
theorem cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : RP F → ℝ, ∃ s : 𝓞 F, ∀ w, |reE w (s : F) - z w| ≤ C := by
  classical
  let b := mixedEmbedding.latticeBasis F
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z => ?_⟩
  let m : mixedEmbedding.mixedSpace F := (z, 0)
  have h1 := ZSpan.norm_fract_le b m
  obtain ⟨s, hs⟩ := (mixedEmbedding.mem_span_latticeBasis F).1 (ZSpan.floor b m).2
  refine ⟨s, fun w => ?_⟩
  have e : ZSpan.fract b m = m - (ZSpan.floor b m : mixedEmbedding.mixedSpace F) := rfl
  have h3 : ‖(ZSpan.fract b m).1 w‖ ≤ ‖ZSpan.fract b m‖ := (norm_le_pi_norm _ w).trans (norm_fst_le _)
  have h4 : (ZSpan.fract b m).1 w = z w - reE w (s : F) := by
    rw [e, ← hs]
    simp [m, reE, mixedEmbedding]
  rw [h4, Real.norm_eq_abs, abs_sub_comm] at h3
  exact h3.trans h1
theorem core (P : Finset (RP F)) {α N : F} (hα : α ≠ 0) (hN : N ≠ 0) (h : ∀ w ∈ P, |reE w α| < 1)
    (z : RP F → ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (s : 𝓞 F), ∀ w ∈ P, |reE w (N * α ^ n * s) - z w| < ε := by
  obtain ⟨C, hC, hc⟩ := cover (F := F)
  have e : ∀ w ∈ P, ∀ᶠ n : ℕ in atTop, |reE w N| * |reE w α| ^ n * C < ε := fun w hw => by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (h w hw)).const_mul |reE w N|).mul_const C
    simp only [mul_zero, zero_mul] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := ((eventually_all_finset P).2 e).exists
  obtain ⟨s, hs⟩ := hc fun w => z w / reE w (N * α ^ n)
  refine ⟨n, s, fun w hw => ?_⟩
  have h0 : reE w (N * α ^ n) ≠ 0 := (map_ne_zero _).2 (mul_ne_zero hN (pow_ne_zero _ hα))
  have e2 : reE w (N * α ^ n * s) - z w = reE w (N * α ^ n) * (reE w (s : F) - z w / reE w (N * α ^ n)) := by
    rw [map_mul _ (N * α ^ n)]; field_simp
  rw [e2, abs_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hs w) (abs_nonneg _)) ?_
  simpa [abs_mul, abs_pow] using hn w hw
theorem norm_fact (u : Pl F) : Tendsto (fun k : ℕ => ‖toV u ((k ! : ℕ) : F)‖) atTop (𝓝 0) := by
  have hp : Ideal.absNorm u.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot
  set p := Ideal.absNorm u.asIdeal with hpd
  have hmem : (p : 𝓞 F) ∈ u.asIdeal := Ideal.absNorm_mem _
  have hρ : ‖toV u ((p : 𝓞 F) : F)‖ < 1 := (norm_toCompletion_lt_one_iff₂ _).2 hmem
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hρ
  refine ⟨p ^ j, fun k hk => ?_⟩
  obtain ⟨r, hr⟩ := (Nat.dvd_factorial (pow_pos (Nat.pos_of_ne_zero hp) j) hk)
  have e : ((k ! : ℕ) : F) = ((p : 𝓞 F) : F) ^ j * ((r : 𝓞 F) : F) := by rw [hr]; push_cast; rfl
  rw [dist_zero_right, norm_norm, e, map_mul, map_pow, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (norm_toCompletion_integer_le_one _)) hj
theorem nb0 {U : Set (FiniteAdeles₄ F)} (hU : U ∈ 𝓝 0) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ e : FiniteAdeles₄ F, (∀ u, ‖ev u e‖ ≤ ‖toV u (c : F)‖) → e ∈ U := by
  by_contra H
  push Not at H
  choose e h1 h2 using fun k : ℕ => H (k !) (Nat.factorial_ne_zero k)
  have one : ∀ (k : ℕ) (u : Pl F), ‖toV u ((k ! : ℕ) : F)‖ ≤ 1 := fun k u => by
    simpa using norm_toCompletion_integer_le_one (v := u) ((k ! : ℕ) : 𝓞 F)
  have t : Tendsto e atTop (𝓝 0) :=
    isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun k u => (h1 k u).trans (one k u))
      fun y _ hy => ext_ev fun v => by
        have a := hy.continuousAt_comp (ev_cont v).continuousAt
        have b : Tendsto (ev v ∘ e) atTop (𝓝 0) :=
          squeeze_zero_norm (fun k => h1 k v) (norm_fact v)
        rw [map_zero]
        exact eq_of_nhds_neBot (a.clusterPt.mono b)
  obtain ⟨k, hk⟩ := (t.eventually_mem hU).exists
  exact h2 k hk
theorem exists_global_near_with_radius {x : FiniteAdeles₄ F} {U : Set (FiniteAdeles₄ F)} (hU : U ∈ 𝓝 x) : ∃ (c : ℕ) (a : F), c ≠ 0 ∧
    (∀ u, ‖ev u x - toV u a‖ ≤ ‖toV u (c : F)‖) ∧
    ∀ e : FiniteAdeles₄ F, (∀ u, ‖ev u e - toV u a‖ ≤ ‖toV u (c : F)‖) → e ∈ U := by
  have h0 : (fun e => x + e) ⁻¹' U ∈ 𝓝 (0 : FiniteAdeles₄ F) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨c, c0, hc⟩ := nb0 h0
  have c0' : (c : F) ≠ 0 := by exact_mod_cast c0
  have hn : ∀ u : Pl F, 0 < ‖toV u (c : F)‖ := fun u => norm_pos_iff.2 ((map_ne_zero _).2 c0')
  let ci : FiniteAdeles₄ F := algebraMap F (FiniteAdeles₄ F) (c : F)⁻¹
  have ho : IsOpen {e : FiniteAdeles₄ F | ci * (e - x) ∈ IntegralFiniteAdeles₃ F} :=
    isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have hm : ∀ e : FiniteAdeles₄ F, ci * (e - x) ∈ IntegralFiniteAdeles₃ F ↔ ∀ u, ‖ev u e - ev u x‖ ≤ ‖toV u (c : F)‖ := fun e => by
    rw [mem_integralFiniteAdeles]
    refine forall_congr' fun u => ?_
    rw [map_mul, ev_alg, map_sub, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ (hn u), mul_one]
  obtain ⟨a, ha⟩ := strongApproximation_finiteAdeles.exists_mem_open ho ⟨x, by simp [IntegralFiniteAdeles₃, ci]⟩
  have ha' := (hm _).1 ha
  have ha2 : ∀ u, ‖ev u x - toV u a‖ ≤ ‖toV u (c : F)‖ := fun u => by
    have := ha' u
    rw [ev_alg, norm_sub_rev] at this
    exact this
  refine ⟨c, a, c0, ha2, fun e he => ?_⟩
  have : x + (e - x) ∈ U := hc (e - x) fun u => by
    have := norm_add_le_of_le_local (he u) ((norm_neg (ev u x - toV u a)).le.trans (ha2 u))
    rw [map_sub]
    convert this using 2
    ring
  simpa using this
end QuaternionJacquetLanglands.QuaternionWeakApproximation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Nat nonZeroDivisors ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionWeakApproximation
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ ev reE ev_alg upd ev_update_self ev_update_ne)
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (norm_toCompletion_integer_le_one norm_toCompletion_lt_one_iff₂ norm_add_le_of_le_local)
open NumberField.mixedEmbedding (minkowskiBound convexBodyLT)
variable {F : Type} [Field F] [NumberField F]
theorem abs_realEmbedding_eq_place₂ (w : RP F) (a : F) : |reE w a| = w.1 a := by
  rw [← Real.norm_eq_abs]; exact InfinitePlace.norm_embedding_of_isReal w.2 a
def InversePrimePowerIdeal (v : Pl F) (m : ℕ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  (Units.mk0 ((v.asIdeal ^ m : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
    (FractionalIdeal.coeIdeal_ne_zero.2 (pow_ne_zero _ v.ne_bot)))⁻¹
theorem absNorm_inversePrimePowerIdeal (v : Pl F) (m : ℕ) :
    ((FractionalIdeal.absNorm (InversePrimePowerIdeal v m).1 : ℚ) : ℝ) = ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ m := by
  simp [InversePrimePowerIdeal, map_inv₀, FractionalIdeal.coeIdeal_absNorm, map_pow]
theorem exists_small (v : Pl F) : ∃ (m : ℕ) (a : F), a ∈ ((InversePrimePowerIdeal v m).1) ∧ a ≠ 0 ∧ ∀ w : InfinitePlace F, w a < 1 := by
  classical
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
    have : 1 < Ideal.absNorm v.asIdeal := by omega
    exact_mod_cast this
  let f : InfinitePlace F → NNReal := fun _ => 1
  have hV : (0 : ℝ≥0∞) < (mixedEmbedding.convexBodyLTFactor F : NNReal) := by
    simpa [pos_iff_ne_zero] using mixedEmbedding.convexBodyLTFactor_ne_zero F
  have e : ∀ m, minkowskiBound F (InversePrimePowerIdeal v m) = ENNReal.ofReal (((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ m) *
      minkowskiBound F 1 := fun m => by
    simp only [minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis, absNorm_inversePrimePowerIdeal]
    simp [mul_assoc]
  have t : Tendsto (fun m : ℕ => ENNReal.ofReal (((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ m) * minkowskiBound F 1)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ m)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq))
      simpa using this
    have := ENNReal.Tendsto.mul_const h1 (Or.inr (mixedEmbedding.minkowskiBound_lt_top F 1).ne)
    simpa using this
  obtain ⟨m, hm⟩ := (t.eventually (gt_mem_nhds hV)).exists
  rw [← e] at hm
  obtain ⟨a, h1, h2, h3⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F (InversePrimePowerIdeal v m) (f := f) (by
    rw [mixedEmbedding.convexBodyLT_volume]; simpa [f] using hm)
  exact ⟨m, a, h1, h2, fun w => by simpa [f] using h3 w⟩
theorem exists_alpha (v : Pl F) : ∃ α : F, α ≠ 0 ∧ (∀ w : RP F, |reE w α| < 1) ∧ ∀ u, u ≠ v → ‖toV u α‖ ≤ 1 := by
  obtain ⟨m, a, h1, h2, h3⟩ := exists_small v
  refine ⟨a, h2, fun w => by rw [abs_realEmbedding_eq_place₂]; exact h3 w.1, fun u hu => ?_⟩
  have hle : ¬ v.asIdeal ^ m ≤ u.asIdeal := fun h => hu <| HeightOneSpectrum.ext
    ((v.isMaximal.eq_of_le u.isPrime.ne_top (u.isPrime.le_of_pow_le h)).symm)
  obtain ⟨c, hc, hcu⟩ := SetLike.not_le_iff_exists.1 hle
  have n1 : ‖toV u (c : F)‖ = 1 :=
    le_antisymm (norm_toCompletion_integer_le_one c) (not_lt.1 fun h => hcu ((norm_toCompletion_lt_one_iff₂ c).1 h))
  have h4 : a * (c : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hI : ((v.asIdeal ^ m : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.coeIdeal_ne_zero.2 (pow_ne_zero _ v.ne_bot)
    have : a ∈ ((v.asIdeal ^ m : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by simpa [InversePrimePowerIdeal] using h1
    exact (FractionalIdeal.mem_inv_iff hI).1 this _ (FractionalIdeal.mem_coeIdeal_of_mem _ hc)
  obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff _).1 h4
  have := norm_toCompletion_integer_le_one (v := u) d
  rw [show (d : F) = a * (c : F) from hd, map_mul, norm_mul, n1, mul_one] at this
  exact this
theorem key {x : RP F → ℝ} {y : FiniteAdeles₄ F} {U₁ : Set (RP F → ℝ)} {U₂ : Set (FiniteAdeles₄ F)} (h₁ : U₁ ∈ 𝓝 x) (h₂ : U₂ ∈ 𝓝 y)
    (P : Finset (RP F)) (B : Set (Pl F)) {α : F} (hα : α ≠ 0) (hP : ∀ w ∈ P, |reE w α| < 1)
    (hB : ∀ u, u ∉ B → ‖toV u α‖ ≤ 1) : ∃ a : F,
    (∀ t : RP F → ℝ, (∀ w ∈ P, t w = reE w a) → (∀ w, w ∉ P → t w = x w) → t ∈ U₁) ∧
    ∀ e : FiniteAdeles₄ F, (∀ u, u ∉ B → ev u e = toV u a) → (∀ u ∈ B, ev u e = ev u y) → e ∈ U₂ := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h₁
  obtain ⟨c, a₀, c0, hy, hU⟩ := exists_global_near_with_radius h₂
  have c0' : (c : F) ≠ 0 := by exact_mod_cast c0
  obtain ⟨n, s, hs⟩ := core P hα c0' hP (fun w => x w - reE w a₀) hε
  refine ⟨a₀ + c * α ^ n * s, fun t t1 t2 => hb ?_, fun e e1 e2 => hU e fun u => ?_⟩
  · refine Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun w => ?_)
    by_cases hw : w ∈ P
    · rw [t1 w hw, Real.dist_eq, map_add]
      have := hs w hw
      rwa [show reE w (c * α ^ n * s) - (x w - reE w a₀) = reE w a₀ + reE w (c * α ^ n * s) - x w by ring] at this
    · rw [t2 w hw, dist_self]; exact hε
  · by_cases hu : u ∈ B
    · rw [e2 u hu]; exact hy u
    · rw [e1 u hu, map_add, add_sub_cancel_left, map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow, mul_assoc]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hB u hu)) (norm_nonneg _) (norm_toCompletion_integer_le_one s))
end QuaternionJacquetLanglands.QuaternionWeakApproximation
namespace QuaternionJacquetLanglands
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ ev reE upd ev_update_self ev_update_ne)
open AdelicSymplecticBasics (Pl Fv toV)
theorem additiveStrongApproximation_holds₂ : AdditiveStrongApproximation := by
  intro F _ _ _ x U hU
  obtain ⟨U₁, h₁, U₂, h₂, hs⟩ := mem_nhds_prod_iff.1 (show U ∈ nhds (x.1, x.2) from hU)
  refine ⟨fun w₀ => ?_, fun v => ?_⟩
  · classical
    obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit (K := F) w₀.1
    have u0 : ((u : NumberField.RingOfIntegers F) : F) ≠ 0 := by simp
    obtain ⟨a, a1, a2⟩ := QuaternionWeakApproximation.key h₁ h₂ (Finset.univ.erase w₀) ∅ u0 (fun w hw => by
      rw [QuaternionWeakApproximation.abs_realEmbedding_eq_place₂]
      have h0 : 0 < w.1 ((u : NumberField.RingOfIntegers F) : F) := by
        rw [InfinitePlace.pos_iff]; exact u0
      exact (Real.log_neg_iff h0).1 (hu w.1 fun h => (Finset.ne_of_mem_erase hw) (Subtype.ext h)))
      (fun u' _ => SymplecticTransfer.norm_toCompletion_integer_le_one _)
    refine ⟨a, x.1 w₀ - reE w₀ a, hs ⟨a1 _ (fun w hw => ?_) (fun w hw => ?_), a2 _ (fun u' _ => rfl) (fun u' h => h.elim)⟩⟩
    · simp [Finset.ne_of_mem_erase hw]
    · have : w = w₀ := by simpa using hw
      subst this; simp
  · classical
    obtain ⟨α, α0, h3, h4⟩ := QuaternionWeakApproximation.exists_alpha v
    obtain ⟨a, a1, a2⟩ := QuaternionWeakApproximation.key h₁ h₂ Finset.univ {v} α0 (fun w _ => h3 w) (fun u hu => h4 u hu)
    refine ⟨a, ev v x.2 - toV v a, hs ⟨a1 _ (fun w _ => rfl) (fun w hw => (hw (Finset.mem_univ w)).elim),
      a2 _ (fun u hu => ?_) (fun u hu => ?_)⟩⟩
    · have : u ≠ v := hu
      rw [map_add, ev_update_ne this, AutomorphicRepresentationsGL.ev_alg]; simp
    · have : u = v := hu
      subst this
      rw [map_add, ev_update_self, AutomorphicRepresentationsGL.ev_alg]; simp
end QuaternionJacquetLanglands
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionWeakApproximation
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev ev_cont)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
variable {F : Type} [Field F] [NumberField F]
theorem gl_emb (v : Pl F) : IsEmbedding (Units.val : GLv (Fin 2) v → Matrix (Fin 2) (Fin 2) (Fv F v)) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det A).1 hA
    exact e ▸ NormedRing.inverse_continuousAt u)).continuousWithinAt) fun u => (coe_units_inv u).symm
theorem dense_iota (Q : Quat F) (b : Module.Basis (Fin 4) F Q.D)
    (b' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F))) (h : ∀ i, b' i = Q.ι (b i)) :
    DenseRange fun d : Q.D => Q.ι d := by
  have hs : Function.Surjective fun c : Fin 4 → FiniteAdeles₄ F => ∑ i, c i • b' i :=
    fun M => ⟨b'.equivFun M, b'.sum_equivFun M⟩
  have hc : Continuous fun c : Fin 4 → FiniteAdeles₄ F => ∑ i, c i • b' i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have := hs.denseRange.comp (DenseRange.piMap fun _ : Fin 4 => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := F)) hc
  refine this.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨∑ i, q i • b i, ?_⟩
  simp only [Function.comp, Pi.map_apply, map_sum, map_smul, h, algebraMap_smul]
open scoped Classical in
def glue (S : Finset (Pl F)) (g : ∀ v : S, GLv (Fin 2) v.1) : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F) :=
  of fun i j => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun u => if h : u ∈ S then (g ⟨u, h⟩).val i j else 0)
    (S.eventually_cofinite_notMem.mono fun u hu => by simp [hu])
theorem glue_map (S : Finset (Pl F)) (g : ∀ v : S, GLv (Fin 2) v.1) (v : S) :
    (glue S g).map (ev v.1) = (g v).val := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, glue, of_apply, AutomorphicRepresentationsGL.ev_mk', dif_pos v.2]
end QuaternionJacquetLanglands.QuaternionWeakApproximation
namespace QuaternionJacquetLanglands
open AutomorphicRepresentationsGL (ev ev_cont)
open AdelicSymplecticBasics (Pl)
theorem wa (hA : Alg) : QuaternionWeakApproximation₂ := by
  intro F _ _ _ Q S
  obtain ⟨hfd, -, -, -, hb, -⟩ := hA F Q
  rcases isEmpty_or_nonempty S with hS | ⟨⟨v₀⟩⟩
  · exact fun g => subset_closure ⟨1, Subsingleton.elim _ _⟩
  have := hfd
  obtain ⟨b', hb'⟩ := (hb (Module.finBasisOfFinrankEq F Q.D Q.dim)).1
  have dn := QuaternionWeakApproximation.dense_iota Q _ b' hb'
  refine dense_iff_inter_open.2 fun V hV ⟨g, hg⟩ => ?_
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hV g hg
  have hW : ∀ v : S, ∃ W : Set (Matrix (Fin 2) (Fin 2) (AdelicSymplecticBasics.Fv F v.1)), IsOpen W ∧ (g v).val ∈ W ∧
      ∀ h : AutomorphicComparison.GLv (Fin 2) v.1, h.val ∈ W → v ∈ I → h ∈ u v := fun v => by
    by_cases hv : v ∈ I
    · obtain ⟨W, h1, e⟩ := (QuaternionWeakApproximation.gl_emb v.1).isInducing.isOpen_iff.1 (hu v hv).1
      refine ⟨W, h1, ?_, fun h hh _ => ?_⟩
      · have : g v ∈ Units.val ⁻¹' W := e ▸ (hu v hv).2
        exact this
      · rw [← e]; exact hh
    · exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ h => (hv h).elim⟩
  choose W h1 h2 h3 using hW
  let O : Set (Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
    {N | N ≠ 0} ∩ ⋂ v : S, (fun N : Matrix (Fin 2) (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => N.map (ev v.1)) ⁻¹' W v
  have hO : IsOpen O := isOpen_ne.inter (isOpen_iInter_of_finite fun v =>
    (h1 v).preimage (continuous_id.matrix_map (ev_cont v.1)))
  have hM : QuaternionWeakApproximation.glue S g ∈ O := by
    refine ⟨fun h => ?_, Set.mem_iInter.2 fun v => ?_⟩
    · have e := QuaternionWeakApproximation.glue_map S g v₀
      rw [h] at e
      have : (g v₀).val = 0 := by rw [← e]; ext i j; simp
      exact (g v₀).ne_zero this
    · show (QuaternionWeakApproximation.glue S g).map (ev v.1) ∈ W v
      rw [QuaternionWeakApproximation.glue_map]; exact h2 v
  obtain ⟨d, hd⟩ := dn.exists_mem_open hO ⟨_, hM⟩
  have d0 : d ≠ 0 := fun h => hd.1 (by simp [h])
  refine ⟨_, hI fun v hv => h3 v _ ?_ hv, Units.mk0 d d0, rfl⟩
  exact Set.mem_iInter.1 hd.2 v
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionInnerProduct
open QuaternionJacquetLanglands.UnitarySmoothSemisimple
variable {Γ : Type} [Group Γ]
def rtL (g : Γ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) where
  toFun := SymplecticTransfer.rt g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rtR (A : Submodule ℂ (Γ → ℂ)) (hA : ∀ g, ∀ f ∈ A, SymplecticTransfer.rt g f ∈ A) : Representation ℂ Γ A where
  toFun g := (rtL g).restrict (hA g)
  map_one' := by
    ext f x
    show f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    show f.1 (x * (g * h)) = f.1 (x * g * h)
    rw [mul_assoc]
@[simp] theorem coe_rightTranslationRestrict {A : Submodule ℂ (Γ → ℂ)} {hA : ∀ g, ∀ f ∈ A, SymplecticTransfer.rt g f ∈ A} (g : Γ) (f : A) :
    (rtR A hA g f).1 = SymplecticTransfer.rt g f.1 := rfl
theorem formsOfLevel_antitone (Δ : Subgroup Γ) {K K' : Subgroup Γ} (h : K' ≤ K) : FormsOfLevel₃ Δ ℂ K ≤ FormsOfLevel₃ Δ ℂ K' :=
  fun _ hf => ⟨hf.1, fun k hk => hf.2 k (h hk)⟩
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] (Δ : Subgroup Γ)
theorem mem_formsOfOpenLevel_iff {f : Γ → ℂ} : f ∈ FormsOfOpenLevel Δ ℂ ↔ ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ f ∈ FormsOfLevel₃ Δ ℂ K := by
  constructor
  · intro hf
    let T : Submodule ℂ (Γ → ℂ) :=
      { carrier := {f | ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ f ∈ FormsOfLevel₃ Δ ℂ K}
        add_mem' := fun ⟨K, a, b⟩ ⟨K', a', b'⟩ => ⟨K ⊓ K', a.inter a',
          Submodule.add_mem _ (formsOfLevel_antitone Δ inf_le_left b) (formsOfLevel_antitone Δ inf_le_right b')⟩
        zero_mem' := ⟨⊤, isOpen_univ, Submodule.zero_mem _⟩
        smul_mem' := fun c f ⟨K, a, b⟩ => ⟨K, a, Submodule.smul_mem _ c b⟩ }
    have : FormsOfOpenLevel Δ ℂ ≤ T := iSup₂_le fun K hK f hf => ⟨K, hK, hf⟩
    exact this hf
  · rintro ⟨K, hK, hf⟩
    exact (le_iSup₂ (f := fun (K : Subgroup Γ) (_ : K ∈ {K : Subgroup Γ | IsOpen (K : Set Γ)}) => FormsOfLevel₃ Δ ℂ K) K hK) hf
theorem left_invariant_of_mem_formsOfOpenLevel {f : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) : ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x := by
  obtain ⟨K, _, h⟩ := (mem_formsOfOpenLevel_iff Δ).1 hf
  exact h.1
theorem comp2 {f g : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) (hg : g ∈ FormsOfOpenLevel Δ ℂ) (φ : ℂ → ℂ → ℂ) :
    (fun x => φ (f x) (g x)) ∈ FormsOfOpenLevel Δ ℂ := by
  obtain ⟨K, hK, h⟩ := (mem_formsOfOpenLevel_iff Δ).1 hf
  obtain ⟨K', hK', h'⟩ := (mem_formsOfOpenLevel_iff Δ).1 hg
  refine (mem_formsOfOpenLevel_iff Δ).2 ⟨K ⊓ K', hK.inter hK', fun γ hγ x => ?_, fun k hk x => ?_⟩
  · simp only [h.1 γ hγ, h'.1 γ hγ]
  · simp only [h.2 k hk.1, h'.2 k hk.2]
theorem rt_mem_SF_complex {f : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) (g : Γ) : SymplecticTransfer.rt g f ∈ FormsOfOpenLevel Δ ℂ := by
  obtain ⟨K, hK, h⟩ := (mem_formsOfOpenLevel_iff Δ).1 hf
  let c : Γ → Γ := fun x => g⁻¹ * x * g
  have cc : Continuous c := by fun_prop
  refine (mem_formsOfOpenLevel_iff Δ).2 ⟨K.comap (MulAut.conj g⁻¹).toMonoidHom, ?_, fun γ hγ x => ?_, fun k hk x => ?_⟩
  · have : ((K.comap (MulAut.conj g⁻¹).toMonoidHom : Subgroup Γ) : Set Γ) = c ⁻¹' K := by
      ext x; simp [c, MulAut.conj_apply]
    rw [this]; exact hK.preimage cc
  · simp only [SymplecticTransfer.rt, mul_assoc, h.1 γ hγ]
  · have hk' : g⁻¹ * k * g ∈ K := by simpa [MulAut.conj_apply] using hk
    have := h.2 _ hk' (x * g)
    simp only [SymplecticTransfer.rt]
    rw [← this]; congr 1; group
section mean
variable (m : (Γ → ℂ) →ₗ[ℂ] ℂ) (hmi : ∀ f ∈ FormsOfOpenLevel Δ ℂ, ∀ g, m (SymplecticTransfer.rt g f) = m f)
  (hmp : ∀ f ∈ FormsOfOpenLevel Δ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → f ≠ 0 → 0 < (m f).re ∧ (m f).im = 0)
include hmp
theorem m_nonneg_im {f : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) (h : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) : (m f).im = 0 := by
  by_cases h0 : f = 0
  · simp [h0]
  · exact (hmp f hf h h0).2
theorem m_real {f : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) (h : ∀ x, (f x).im = 0) : (m f).im = 0 := by
  have hp := comp2 Δ hf hf fun z _ => ((max z.re 0 : ℝ) : ℂ)
  have hn := comp2 Δ hf hf fun z _ => ((max (-z.re) 0 : ℝ) : ℂ)
  have e : f = (fun x => ((max (f x).re 0 : ℝ) : ℂ)) - fun x => ((max (-(f x).re) 0 : ℝ) : ℂ) := by
    ext x
    apply Complex.ext
    · simp only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re]
      rcases le_total 0 (f x).re with a | a
      · simp [a]
      · simp [a]
    · simp [h x]
  rw [e, map_sub, Complex.sub_im, m_nonneg_im Δ m hmp hp fun x => ⟨by simp, by simp⟩,
    m_nonneg_im Δ m hmp hn fun x => ⟨by simp, by simp⟩, sub_zero]
theorem m_conj {f : Γ → ℂ} (hf : f ∈ FormsOfOpenLevel Δ ℂ) : m (fun x => conj (f x)) = conj (m f) := by
  have ha := comp2 Δ hf hf fun z _ => (z.re : ℂ)
  have hb := comp2 Δ hf hf fun z _ => (z.im : ℂ)
  have e1 : f = (fun x => ((f x).re : ℂ)) + Complex.I • fun x => ((f x).im : ℂ) := by
    ext x; simp [mul_comm Complex.I, Complex.re_add_im]
  have e2 : (fun x => conj (f x)) = (fun x => ((f x).re : ℂ)) - Complex.I • fun x => ((f x).im : ℂ) := by
    ext x
    apply Complex.ext <;> simp
  have ra := m_real Δ m hmp ha fun x => by simp
  have rb := m_real Δ m hmp hb fun x => by simp
  rw [e2]
  conv_rhs => rw [e1]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, map_mul, Complex.conj_I]
  rw [Complex.conj_eq_iff_im.2 ra, Complex.conj_eq_iff_im.2 rb]
  ring
omit hmp
def ipA (A : Submodule ℂ (Γ → ℂ)) : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g => m fun x => conj (f.1 x) * g.1 x)
    (fun a b c => by
      rw [← map_add]; congr 1; ext x; simp [add_mul])
    (fun c a b => by
      rw [← map_smul]; congr 1; ext x; simp [mul_assoc])
    (fun a b c => by
      rw [← map_add]; congr 1; ext x; simp [mul_add])
    (fun c a b => by
      rw [RingHom.id_apply, ← map_smul]; congr 1; ext x; simp [mul_left_comm])
theorem formInnerProduct_apply (A : Submodule ℂ (Γ → ℂ)) (f g : A) : ipA m A f g = m fun x => conj (f.1 x) * g.1 x := rfl
variable {A : Submodule ℂ (Γ → ℂ)} (hA : A ≤ FormsOfOpenLevel Δ ℂ)
include hmp hA
theorem formInnerProduct_self_re_pos (x : A) (h : x ≠ 0) : 0 < (ipA m A x x).re := by
  have hs := comp2 Δ (hA x.2) (hA x.2) fun a b => conj a * b
  refine (hmp _ hs (fun y => ?_) fun e => h (Subtype.ext ?_)).1
  · have : conj (x.1 y) * x.1 y = (Complex.normSq (x.1 y) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    simp only [this, Complex.ofReal_re, Complex.ofReal_im, and_true]
    exact Complex.normSq_nonneg _
  · funext y
    have := congrFun e y
    simpa using this
theorem formInnerProduct_conj_symm (x y : A) : ipA m A y x = conj (ipA m A x y) := by
  have hs := comp2 Δ (hA x.2) (hA y.2) fun a b => conj a * b
  rw [formInnerProduct_apply, formInnerProduct_apply, ← m_conj Δ m hmp hs]
  congr 1; ext z; simp [mul_comm]
omit hmp
include hmi
theorem formInnerProduct_rightTranslation (hs : ∀ g, ∀ f ∈ A, SymplecticTransfer.rt g f ∈ A) (g : Γ) (x y : A) :
    ipA m A (rtR A hs g x) (rtR A hs g y) = ipA m A x y := by
  have h := comp2 Δ (hA x.2) (hA y.2) fun a b => conj a * b
  rw [formInnerProduct_apply, formInnerProduct_apply, ← hmi _ h g]
  rfl
end mean
end QuaternionJacquetLanglands.QuaternionInnerProduct
end
end
section
open scoped ComplexConjugate
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.FixedVectorFiniteness
open QuaternionJacquetLanglands.UnitarySmoothSemisimple QuaternionJacquetLanglands.QuaternionInnerProduct
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (Δ : Subgroup Γ)
theorem finiteDimensional_formsOfLevel_of_isOpen (hX : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k)
    (K : Subgroup Γ) (hK : IsOpen (K : Set Γ)) : FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K) := by
  obtain ⟨X, hX⟩ := hX K hK
  let L : FormsOfLevel₃ Δ ℂ K →ₗ[ℂ] (X → ℂ) := (LinearMap.funLeft ℂ ℂ (Subtype.val : X → Γ)).comp (FormsOfLevel₃ Δ ℂ K).subtype
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).2 fun f hf => Subtype.ext (funext fun x => ?_))
  obtain ⟨γ, hγ, y, hy, k, hk, rfl⟩ := hX x
  have := congrFun hf ⟨y, hy⟩
  have e : f.1 y = 0 := this
  rw [f.2.2 k hk, f.2.1 γ hγ, e]; rfl
theorem mem_formsOfLevel_of_mem_fixed {A : Submodule ℂ (Γ → ℂ)} (hA : A ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ g, ∀ f ∈ A, SymplecticTransfer.rt g f ∈ A) {K : Subgroup Γ}
    {x : A} (hx : x ∈ SubgroupFixedVectors₃ (rtR A hs) K) : x.1 ∈ FormsOfLevel₃ Δ ℂ K :=
  ⟨left_invariant_of_mem_formsOfOpenLevel Δ (hA x.2), fun k hk y => congrFun (congrArg Subtype.val (hx k hk)) y⟩
theorem finiteDimensional_fixed_of_formsOfLevel {A : Submodule ℂ (Γ → ℂ)} (hA : A ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ g, ∀ f ∈ A, SymplecticTransfer.rt g f ∈ A) {K : Subgroup Γ}
    (hfd : FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K)) : FiniteDimensional ℂ (SubgroupFixedVectors₃ (rtR A hs) K) := by
  let L : SubgroupFixedVectors₃ (rtR A hs) K →ₗ[ℂ] FormsOfLevel₃ Δ ℂ K :=
    LinearMap.codRestrict _ (A.subtype.comp (SubgroupFixedVectors₃ (rtR A hs) K).subtype) fun x => mem_formsOfLevel_of_mem_fixed Δ hA hs x.2
  exact FiniteDimensional.of_injective L fun a b h =>
    Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from congrArg (fun z : FormsOfLevel₃ Δ ℂ K => z.1) h))
theorem fi {K K' : Subgroup Γ} (hK : IsCompact (K : Set Γ)) (hK' : IsOpen (K' : Set Γ)) : (K'.subgroupOf K).FiniteIndex := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have ho : IsOpen ((K'.subgroupOf K : Subgroup K) : Set K) := hK'.preimage continuous_subtype_val
  haveI := Subgroup.quotient_finite_of_isOpen _ ho
  exact Subgroup.finiteIndex_of_finite_quotient
theorem eq_bot_of_map_subtype_eq_bot {X : Type} [AddCommGroup X] [Module ℂ X] {p : Submodule ℂ X} {S : Submodule ℂ p} (e : S.map p.subtype = ⊥) : S = ⊥ :=
  Submodule.map_injective_of_injective p.injective_subtype (e.trans (Submodule.map_bot _).symm)
section main
variable (hJ : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → ∃ J ≤ K, IsOpen (J : Set Γ) ∧ IsCompact (J : Set Γ))
  (hfd : ∀ K : Subgroup Γ, IsOpen (K : Set Γ) → FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K))
  (m : (Γ → ℂ) →ₗ[ℂ] ℂ) (hmi : ∀ f ∈ FormsOfOpenLevel Δ ℂ, ∀ g, m (SymplecticTransfer.rt g f) = m f)
  (hmp : ∀ f ∈ FormsOfOpenLevel Δ ℂ, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) → f ≠ 0 → 0 < (m f).re ∧ (m f).im = 0)
include hJ in
theorem mem_SF_iff_exists_open_compact {f : Γ → ℂ} : f ∈ FormsOfOpenLevel Δ ℂ ↔ ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ IsCompact (K : Set Γ) ∧ f ∈ FormsOfLevel₃ Δ ℂ K := by
  rw [mem_formsOfOpenLevel_iff]
  constructor
  · rintro ⟨K, hK, h⟩
    obtain ⟨J, hle, a, b⟩ := hJ K hK
    exact ⟨J, a, b, formsOfLevel_antitone Δ hle h⟩
  · rintro ⟨K, hK, _, h⟩
    exact ⟨K, hK, h⟩
abbrev pS : Representation ℂ Γ (FormsOfOpenLevel Δ ℂ) := rtR (FormsOfOpenLevel Δ ℂ) fun g _ hf => rt_mem_SF_complex Δ hf g
include hJ hfd hmi hmp in
theorem exists_stable_isCompl_formsOfOpenLevel (W : Submodule ℂ (FormsOfOpenLevel Δ ℂ)) (hW : IsStableSubmodule₁₁ (pS Δ) W) : ∃ W', IsStableSubmodule₁₁ (pS Δ) W' ∧ IsCompl W W' := by
  have hA : FormsOfOpenLevel Δ ℂ ≤ FormsOfOpenLevel Δ ℂ := le_rfl
  have hinv := formInnerProduct_rightTranslation Δ m hmi hA fun g _ hf => rt_mem_SF_complex Δ hf g
  have hpos := formInnerProduct_self_re_pos Δ m hmp hA
  have hsym := formInnerProduct_conj_symm Δ m hmp hA
  refine ⟨sesquilinearOrthogonalComplement (ipA m _) W, st_oc _ hinv hW, disjoint_oc _ hpos W, codisjoint_iff.2 ?_⟩
  refine sup_oc_eq_top (P := fun K => IsOpen (K : Set Γ) ∧ IsCompact (K : Set Γ)) (fun x => ?_) (fun K hK => ?_) (fun K K' hK hK' => ?_)
    _ hpos hsym hinv hW
  · obtain ⟨K, a, b, c⟩ := (mem_SF_iff_exists_open_compact Δ hJ).1 x.2
    exact ⟨K, ⟨a, b⟩, fun k hk => Subtype.ext (funext fun y => c.2 k hk y)⟩
  · exact finiteDimensional_fixed_of_formsOfLevel Δ hA _ (hfd K hK.1)
  · exact fi hK.2 hK'.1
theorem constituent_of_irreducible_subspace {S : Submodule ℂ (FormsOfOpenLevel Δ ℂ)} (h : IsStableIrreducible (pS Δ) S) : Const Δ (S.map (FormsOfOpenLevel Δ ℂ).subtype) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · intro e
    exact h.2.1 (eq_bot_of_map_subtype_eq_bot e)
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, h.1 g x hx, rfl⟩
  · intro σ' hle hs
    have hσ' : σ' ≤ FormsOfOpenLevel Δ ℂ := fun x hx => by
      obtain ⟨y, _, rfl⟩ := hle hx; exact y.2
    have e : (σ'.comap (FormsOfOpenLevel Δ ℂ).subtype).map (FormsOfOpenLevel Δ ℂ).subtype = σ' := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hσ'
    have h1 : σ'.comap (FormsOfOpenLevel Δ ℂ).subtype ≤ S := fun x hx => by
      obtain ⟨y, hy, e'⟩ := hle hx
      have : y = x := Subtype.ext e'
      exact this ▸ hy
    rcases h.2.2 _ h1 (fun g x hx => hs g _ hx) with h2 | h2
    · left; rw [← e, h2]; simp
    · right; rw [← e, h2]
include hJ hfd hmi hmp in
theorem semi (W : Submodule ℂ (Γ → ℂ)) (hW : W ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ g, ∀ f ∈ W, SymplecticTransfer.rt g f ∈ W) :
    W ≤ sSup {σ | Const Δ σ ∧ σ ≤ W} ∧ ∃ W' ≤ FormsOfOpenLevel Δ ℂ, (∀ g, ∀ f ∈ W', SymplecticTransfer.rt g f ∈ W') ∧ Disjoint W W' ∧ W ⊔ W' = FormsOfOpenLevel Δ ℂ := by
  let Wt := W.comap (FormsOfOpenLevel Δ ℂ).subtype
  have hWt : IsStableSubmodule₁₁ (pS Δ) Wt := fun g x hx => hs g _ hx
  have hc := exists_stable_isCompl_formsOfOpenLevel Δ hJ hfd m hmi hmp
  have e : Wt.map (FormsOfOpenLevel Δ ℂ).subtype = W := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hW
  constructor
  · have h1 := sum_irr hc hWt
    have h2 : sSup {S | IsStableIrreducible (pS Δ) S ∧ S ≤ Wt} ≤ (sSup {σ | Const Δ σ ∧ σ ≤ W}).comap (FormsOfOpenLevel Δ ℂ).subtype :=
      sSup_le fun S hS x hx => by
        have hm : S.map (FormsOfOpenLevel Δ ℂ).subtype ∈ {σ | Const Δ σ ∧ σ ≤ W} := ⟨constituent_of_irreducible_subspace Δ hS.1, by
          rintro _ ⟨y, hy, rfl⟩; exact hS.2 hy⟩
        exact (le_sSup hm : _ ≤ sSup {σ | Const Δ σ ∧ σ ≤ W}) ⟨x, hx, rfl⟩
    exact fun x hx => h2 (h1 (show (⟨x, hW hx⟩ : FormsOfOpenLevel Δ ℂ) ∈ Wt from hx))
  · obtain ⟨U, hU, hi⟩ := hc Wt hWt
    refine ⟨U.map (FormsOfOpenLevel Δ ℂ).subtype, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨_, hU g x hx, rfl⟩
    · rw [Submodule.disjoint_def]
      rintro _ hx ⟨y, hy, rfl⟩
      have : y ∈ Wt := hx
      have h0 := (Submodule.disjoint_def.1 hi.disjoint) y this hy
      simp [h0]
    · conv_lhs => rw [← e]
      rw [← Submodule.map_sup, hi.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
def stableSubspaceRep (σ : Submodule ℂ (Γ → ℂ)) (hs : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) : Rp Γ := ⟨σ, rtR σ hs⟩
variable {Δ}
theorem stableSubspaceRep_model {σ : Submodule ℂ (Γ → ℂ)} (hs : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) : Model σ (stableSubspaceRep σ hs) σ.subtype :=
  ⟨Subtype.val_injective, Submodule.range_subtype _, fun _ _ => rfl⟩
theorem stableSubspaceRep_smooth {σ : Submodule ℂ (Γ → ℂ)} (h : σ ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) : SymplecticTransfer.Smooth (stableSubspaceRep σ hs).π := by
  intro ξ
  obtain ⟨K, hK, hf⟩ := (mem_formsOfOpenLevel_iff Δ).1 (h ξ.2)
  let S : Subgroup Γ :=
    { carrier := {h | (stableSubspaceRep σ hs).π h ξ = ξ}
      mul_mem' := fun {a b} ha hb => by
        show (stableSubspaceRep σ hs).π (a * b) ξ = ξ
        rw [map_mul, Module.End.mul_apply, show (stableSubspaceRep σ hs).π b ξ = ξ from hb, show (stableSubspaceRep σ hs).π a ξ = ξ from ha]
      one_mem' := by show (stableSubspaceRep σ hs).π 1 ξ = ξ; simp
      inv_mem' := fun {a} ha => by
        show (stableSubspaceRep σ hs).π a⁻¹ ξ = ξ
        conv_lhs => rw [← show (stableSubspaceRep σ hs).π a ξ = ξ from ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  exact Subgroup.isOpen_mono (H₁ := K) (H₂ := S) (fun k hk => Subtype.ext (funext fun y => hf.2 k hk y)) hK
theorem stableSubspaceRep_irreducible {σ : Submodule ℂ (Γ → ℂ)} (h : Const Δ σ) : SymplecticTransfer.Irred (stableSubspaceRep σ h.2.2.1).π := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 h.2.1, fun W hW => ?_⟩
  rcases h.2.2.2 (W.map σ.subtype) (Submodule.map_subtype_le _ _) (by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩) with e | e
  · left; exact eq_bot_of_map_subtype_eq_bot e
  · right
    refine eq_top_iff.2 fun x _ => ?_
    have : x.1 ∈ W.map σ.subtype := by rw [e]; exact x.2
    obtain ⟨y, hy, e'⟩ := this
    exact (Subtype.ext e' : y = x) ▸ hy
theorem has_iff_exists_intertwiner_stableSubspaceRep {H : Type} [Group H] (i : H →* Γ) {σ : Submodule ℂ (Γ → ℂ)} (hs : ∀ g, ∀ f ∈ σ, SymplecticTransfer.rt g f ∈ σ) (ρ : Rp H) :
    Has i σ ρ ↔ ∃ j : ρ.Y →ₗ[ℂ] (stableSubspaceRep σ hs).Y, j ≠ 0 ∧ ∀ g y, j (ρ.π g y) = (stableSubspaceRep σ hs).π (i g) (j y) := by
  constructor
  · rintro ⟨j, h0, h1, h2⟩
    refine ⟨LinearMap.codRestrict σ j h1, fun e => h0 ?_, fun g y => Subtype.ext (h2 g y)⟩
    ext y : 1
    exact congrArg Subtype.val (LinearMap.congr_fun e y)
  · rintro ⟨j, h0, h2⟩
    refine ⟨σ.subtype.comp j, fun e => h0 ?_, fun y => (j y).2, fun g y => ?_⟩
    · ext y : 1
      exact Subtype.ext (LinearMap.congr_fun e y)
    · exact congrArg Subtype.val (h2 g y)
end main
end QuaternionJacquetLanglands.FixedVectorFiniteness
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
open QuaternionJacquetLanglands.QuaternionInnerProduct
variable {Γ : Type} [Group Γ] (Δ : Subgroup Γ)
def rel (K : Subgroup Γ) : Setoid Γ where
  r x y := ∃ δ ∈ Δ, ∃ k ∈ K, y = δ * x * k
  iseqv := ⟨fun _ => ⟨1, one_mem _, 1, one_mem _, by simp⟩,
    fun ⟨δ, hδ, k, hk, e⟩ => ⟨δ⁻¹, inv_mem hδ, k⁻¹, inv_mem hk, by rw [e]; group⟩,
    fun ⟨δ, hδ, k, hk, e⟩ ⟨δ', hδ', k', hk', e'⟩ => ⟨δ' * δ, mul_mem hδ' hδ, k * k', mul_mem hk hk', by rw [e', e]; group⟩⟩
theorem formsOfLevel_apply_eq_of_rel {K : Subgroup Γ} {f : Γ → ℂ} (hf : f ∈ FormsOfLevel₃ Δ ℂ K) {x y : Γ} (h : (rel Δ K) x y) : f y = f x := by
  obtain ⟨δ, hδ, k, hk, rfl⟩ := h
  rw [hf.2 k hk, hf.1 δ hδ]
variable {Δ}
theorem rel_mul {K : Subgroup Γ} {d : Γ} (hd : ∀ g, d * g = g * d) {x y : Γ} (h : (rel Δ K) x y) :
    (rel Δ K) (x * d) (y * d) := by
  obtain ⟨δ, hδ, k, hk, rfl⟩ := h
  exact ⟨δ, hδ, k, hk, by simp only [mul_assoc]; rw [← hd k]⟩
theorem fin_ord {K : Subgroup Γ} (X : Finset Γ) (hX : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ k ∈ K, x = δ * y * k)
    (c : Γ) (hc : ∀ g, c * g = g * c) : ∃ n : ℕ, 0 < n ∧ ∀ x, (rel Δ K) x (x * c ^ n) := by
  let Q := Quotient (rel Δ K)
  have : Finite Q := by
    refine Finite.of_surjective (fun y : X => (Quotient.mk _ y.1 : Q)) fun q => ?_
    induction q using Quotient.inductionOn with | h x => ?_
    obtain ⟨δ, hδ, y, hy, k, hk, e⟩ := hX x
    exact ⟨⟨y, hy⟩, Quotient.sound ⟨δ, hδ, k, hk, e⟩⟩
  have hc' : ∀ g, c⁻¹ * g = g * c⁻¹ := fun g => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_inv_cancel_right]
  let m : Q → Q := Quotient.map (· * c) fun _ _ h => rel_mul hc h
  let m' : Q → Q := Quotient.map (· * c⁻¹) fun _ _ h => rel_mul hc' h
  have hl : Function.LeftInverse m' m := fun q => by
    induction q using Quotient.inductionOn with | h x => ?_
    show Quotient.mk _ (x * c * c⁻¹) = _
    rw [mul_inv_cancel_right]
  let σ : Equiv.Perm Q := Equiv.ofBijective m (Finite.injective_iff_bijective.1 hl.injective)
  obtain ⟨n, n0, hn⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  have it : ∀ j x, (σ ^ j) (Quotient.mk _ x) = Quotient.mk _ (x * c ^ j) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      show Quotient.mk _ (x * c ^ j * c) = _
      rw [pow_succ, mul_assoc]
  refine ⟨n, n0, fun x => ?_⟩
  have := it n x
  rw [hn, Equiv.Perm.one_apply] at this
  exact Quotient.exact this
theorem finiteDimensional_formsOfLevel_of_finite_doubleCosets {K : Subgroup Γ} (X : Finset Γ) (hX : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ k ∈ K, x = δ * y * k) :
    FiniteDimensional ℂ (FormsOfLevel₃ Δ ℂ K) := by
  let e : FormsOfLevel₃ Δ ℂ K →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f y => f.1 y.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective e fun f g h => Subtype.ext (funext fun x => ?_)
  obtain ⟨δ, hδ, y, hy, k, hk, rfl⟩ := hX x
  have := congrFun h ⟨y, hy⟩
  rw [f.2.2 k hk, f.2.1 δ hδ, g.2.2 k hk, g.2.1 δ hδ]
  exact this
theorem eig {K : Subgroup Γ} (X : Finset Γ) (hX : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ k ∈ K, x = δ * y * k)
    {Z : Type} [CommGroup Z] (ζ : Z →* Γ) (hc : ∀ z g, ζ z * g = g * ζ z) (T : Submodule ℂ (Γ → ℂ))
    (hT : ∀ Φ ∈ FormsOfLevel₃ Δ ℂ K, ∀ c : Z → ℂ, (∀ z, SymplecticTransfer.rt (ζ z) Φ = c z • Φ) → Φ ∈ T) : FormsOfLevel₃ Δ ℂ K ≤ T := by
  have := finiteDimensional_formsOfLevel_of_finite_doubleCosets X hX
  have st : ∀ z, ∀ f ∈ FormsOfLevel₃ Δ ℂ K, SymplecticTransfer.rt (ζ z) f ∈ FormsOfLevel₃ Δ ℂ K := fun z f hf =>
    ⟨fun γ hγ x => by
      show f (γ * x * ζ z) = f (x * ζ z)
      rw [mul_assoc]; exact hf.1 γ hγ _, fun k hk x => by
      show f (x * k * ζ z) = f (x * ζ z)
      rw [mul_assoc, ← hc z k, ← mul_assoc, hf.2 k hk]⟩
  let Tz : Z → Module.End ℂ (FormsOfLevel₃ Δ ℂ K) := fun z => (rtL (ζ z)).restrict (st z)
  have Tv : ∀ z f x, (Tz z f).1 x = f.1 (x * ζ z) := fun _ _ _ => rfl
  have comm : Pairwise fun i j => Commute (Tz i) (Tz j) := fun i j _ => LinearMap.ext fun f => Subtype.ext (funext fun x => by
    show f.1 (x * ζ i * ζ j) = f.1 (x * ζ j * ζ i)
    rw [mul_assoc, mul_assoc, hc])
  have pw : ∀ z (j : ℕ) f x, ((Tz z ^ j) f).1 x = f.1 (x * ζ z ^ j) := by
    intro z j
    induction j with
    | zero => intro f x; simp
    | succ j ih =>
      intro f x
      rw [pow_succ', Module.End.mul_apply, Tv, ih, mul_assoc, ← pow_succ']
  have ss : ∀ z, (Tz z).IsFinitelySemisimple := fun z => by
    obtain ⟨n, n0, hn⟩ := fin_ord X hX (ζ z) (hc z)
    refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ n - Polynomial.C 1) ?_ ?_).isFinitelySemisimple
    · exact (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast n0.ne') one_ne_zero).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero]
      refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
      rw [pw]
      exact formsOfLevel_apply_eq_of_rel Δ f.2 (hn x)
  have top := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute Tz comm
    fun z => Module.End.iSup_maxGenEigenspace_eq_top _
  intro Φ hΦ
  have hm : (⟨Φ, hΦ⟩ : FormsOfLevel₃ Δ ℂ K) ∈ ⨆ χ : Z → ℂ, ⨅ z, (Tz z).maxGenEigenspace (χ z) := by rw [top]; trivial
  refine Submodule.iSup_induction (motive := fun f : FormsOfLevel₃ Δ ℂ K => f.1 ∈ T) _ hm (fun χ f hf => ?_) T.zero_mem
    fun f g hf hg => T.add_mem hf hg
  refine hT f.1 f.2 χ fun z => funext fun x => ?_
  have h1 := (Submodule.mem_iInf _).1 hf z
  rw [(ss z).maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff] at h1
  exact congrFun (congrArg Subtype.val h1) x
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
open QuaternionJacquetLanglands.QuaternionInnerProduct
variable {Γ : Type} [Group Γ]
def av (K K0 : Subgroup Γ) [Fintype (K ⧸ K0.subgroupOf K)] (η : Γ → ℂ) : (Γ → ℂ) →ₗ[ℂ] (Γ → ℂ) :=
  (Fintype.card (K ⧸ K0.subgroupOf K) : ℂ)⁻¹ • ∑ q : K ⧸ K0.subgroupOf K, (η (q.out : K))⁻¹ • rtL ((q.out : K) : Γ)
section
variable (K K0 : Subgroup Γ) [Fintype (K ⧸ K0.subgroupOf K)] (η : Γ → ℂ)
theorem characterAverage_apply (h : Γ → ℂ) (x : Γ) : av K K0 η h x = (Fintype.card (K ⧸ K0.subgroupOf K) : ℂ)⁻¹ *
    ∑ q : K ⧸ K0.subgroupOf K, (η (q.out : K))⁻¹ * h (x * (q.out : K)) := by
  simp [av, LinearMap.sum_apply, Finset.sum_apply, rtL]
  rfl
theorem characterAverage_mem_of_stable {T : Submodule ℂ (Γ → ℂ)} (hs : ∀ g, ∀ f ∈ T, SymplecticTransfer.rt g f ∈ T) {h : Γ → ℂ} (hh : h ∈ T) : av K K0 η h ∈ T := by
  simp only [av, LinearMap.smul_apply, LinearMap.sum_apply]
  exact T.smul_mem _ (T.sum_mem fun q _ => T.smul_mem _ (hs _ _ hh))
variable {K K0 η}
theorem characterAverage_eq_self_of_equivariant (hnz : ∀ k ∈ K, η k ≠ 0) {Φ : Γ → ℂ} (h : ∀ k ∈ K, ∀ x, Φ (x * k) = η k * Φ x) : av K K0 η Φ = Φ := by
  funext x
  rw [characterAverage_apply]
  have : ∀ q : K ⧸ K0.subgroupOf K, (η (q.out : K))⁻¹ * Φ (x * (q.out : K)) = Φ x := fun q => by
    rw [h _ q.out.2, inv_mul_cancel_left₀ (hnz _ q.out.2)]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (K ⧸ K0.subgroupOf K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [inv_mul_cancel_left₀ this]
theorem characterAverage_mul_right (hnz : ∀ k ∈ K, η k ≠ 0) (hmul : ∀ k ∈ K, ∀ k' ∈ K, η (k * k') = η k * η k')
    (htr : ∀ m ∈ K, m ∈ K0 → η m = 1) {h : Γ → ℂ} (hh : ∀ k ∈ K0, ∀ x, h (x * k) = h x) {k : Γ} (hk : k ∈ K) (x : Γ) :
    av K K0 η h (x * k) = η k * av K K0 η h x := by
  rw [characterAverage_apply, characterAverage_apply, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  let k' : K := ⟨k, hk⟩
  let G : K ⧸ K0.subgroupOf K → ℂ := fun q => η k * ((η (q.out : K))⁻¹ * h (x * (q.out : K)))
  have hsum := Equiv.sum_comp (MulAction.toPerm k' : Equiv.Perm (K ⧸ K0.subgroupOf K)) G
  change _ = ∑ q, G q
  rw [← hsum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ = η k * ((η ((k' • q).out : K))⁻¹ * h (x * ((k' • q).out : K)))
  set r : K := (k' • q).out with hr
  set p : K := q.out with hp
  have e1 : (QuotientGroup.mk r : K ⧸ K0.subgroupOf K) = QuotientGroup.mk (k' * p) := by
    rw [hr, QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have e2 : r⁻¹ * (k' * p) ∈ K0.subgroupOf K := QuotientGroup.eq.1 e1
  set m : K := r⁻¹ * (k' * p) with hm
  have e3 : k' * p = r * m := by rw [hm, mul_inv_cancel_left]
  have e4 : k * (p : Γ) = (r : Γ) * (m : Γ) := congrArg Subtype.val e3
  have mK0 : (m : Γ) ∈ K0 := e2
  have e5 : η k * η p = η r := by
    rw [← hmul k hk p p.2, e4, hmul r r.2 m m.2, htr m m.2 mK0, mul_one]
  rw [mul_assoc x k, e4, ← mul_assoc x, hh m mK0, ← e5, mul_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (hnz k hk), one_mul]
end
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] (Δ : Subgroup Γ)
theorem lev_sum {ι : Type} (T : ι → Submodule ℂ (Γ → ℂ)) (hT : ∀ i, T i ≤ FormsOfOpenLevel Δ ℂ) {Φ : Γ → ℂ} (h : Φ ∈ ⨆ i, T i) :
    ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ Φ ∈ ⨆ i, T i ⊓ FormsOfLevel₃ Δ ℂ K := by
  have mono : ∀ {K K' : Subgroup Γ}, K' ≤ K → (⨆ i, T i ⊓ FormsOfLevel₃ Δ ℂ K) ≤ ⨆ i, T i ⊓ FormsOfLevel₃ Δ ℂ K' := fun h =>
    iSup_mono fun i => inf_le_inf_left _ (formsOfLevel_antitone Δ h)
  refine Submodule.iSup_induction (motive := fun Φ => ∃ K : Subgroup Γ, IsOpen (K : Set Γ) ∧ Φ ∈ ⨆ i, T i ⊓ FormsOfLevel₃ Δ ℂ K) T h
    (fun i f hf => ?_) ⟨⊤, by simp, zero_mem _⟩ ?_
  · obtain ⟨K, hK, h'⟩ := (mem_formsOfOpenLevel_iff Δ).1 (hT i hf)
    exact ⟨K, hK, Submodule.mem_iSup_of_mem i ⟨hf, h'⟩⟩
  · rintro f g ⟨K, hK, hf⟩ ⟨K', hK', hg⟩
    exact ⟨K ⊓ K', hK.inter hK', add_mem (mono inf_le_left hf) (mono inf_le_right hg)⟩
theorem avg {ι : Type} (K : Subgroup Γ) (hK : IsCompact (K : Set Γ)) (η : Γ → ℂ) (W : Submodule ℂ (Γ → ℂ))
    (hW : ∀ Φ, Φ ∈ W ↔ Φ ∈ FormsOfOpenLevel Δ ℂ ∧ ∀ k ∈ K, ∀ x, Φ (x * k) = η k * Φ x) (T : ι → Submodule ℂ (Γ → ℂ))
    (hT : ∀ i, T i ≤ FormsOfOpenLevel Δ ℂ) (hs : ∀ i g, ∀ f ∈ T i, SymplecticTransfer.rt g f ∈ T i) (hle : W ≤ ⨆ i, T i) :
    W ≤ ⨆ i, T i ⊓ W := by
  intro Φ hΦ
  by_cases h0 : Φ = 0
  · subst h0; exact zero_mem _
  obtain ⟨x0, hx0⟩ : ∃ x, Φ x ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  obtain ⟨hΦS, hΦk⟩ := (hW Φ).1 hΦ
  obtain ⟨K1, oK1, hK1⟩ := (mem_formsOfOpenLevel_iff Δ).1 hΦS
  obtain ⟨K2, oK2, hK2⟩ := lev_sum Δ T hT (hle hΦ)
  have hmul : ∀ k ∈ K, ∀ k' ∈ K, η (k * k') = η k * η k' := fun k hk k' hk' => by
    have e1 := hΦk (k * k') (mul_mem hk hk') x0
    rw [← mul_assoc, hΦk k' hk' (x0 * k), hΦk k hk x0] at e1
    exact (mul_right_cancel₀ hx0 (by rw [← e1]; ring))
  have hone : η 1 = 1 := by
    have e1 := hΦk 1 (one_mem _) x0
    rw [mul_one] at e1
    exact mul_right_cancel₀ hx0 (by rw [← e1, one_mul])
  have hnz : ∀ k ∈ K, η k ≠ 0 := fun k hk e => by
    have := hmul k hk k⁻¹ (inv_mem hk)
    rw [mul_inv_cancel, hone, e, zero_mul] at this
    exact one_ne_zero this
  have htr : ∀ m ∈ K, m ∈ K1 ⊓ K2 → η m = 1 := fun m hm h1 => by
    have e1 := hΦk m hm x0
    rw [hK1.2 m h1.1 x0] at e1
    exact mul_right_cancel₀ hx0 (by rw [one_mul]; exact e1.symm)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have ho : IsOpen (((K1 ⊓ K2).subgroupOf K : Subgroup K) : Set K) := (oK1.inter oK2).preimage continuous_subtype_val
  have : Finite (K ⧸ (K1 ⊓ K2).subgroupOf K) := Subgroup.quotient_finite_of_isOpen _ ho
  have := Fintype.ofFinite (K ⧸ (K1 ⊓ K2).subgroupOf K)
  have key : (⨆ i, T i ⊓ FormsOfLevel₃ Δ ℂ (K1 ⊓ K2)).map (av K (K1 ⊓ K2) η) ≤ ⨆ i, T i ⊓ W := by
    rw [Submodule.map_iSup]
    refine iSup_mono fun i => ?_
    rintro _ ⟨h, ⟨h1, h2⟩, rfl⟩
    have hm := characterAverage_mem_of_stable K (K1 ⊓ K2) η (hs i) h1
    exact ⟨hm, (hW _).2 ⟨hT i hm, fun k hk x => characterAverage_mul_right hnz hmul htr h2.2 hk x⟩⟩
  rw [← characterAverage_eq_self_of_equivariant (K0 := K1 ⊓ K2) hnz hΦk]
  exact key ⟨Φ, (iSup_mono fun i => inf_le_inf_left _ (formsOfLevel_antitone Δ inf_le_right)) hK2, rfl⟩
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
end
end
