import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.MultiplicitySpace
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.LocalMatching
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.ArchimedeanData
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.NormCharacters
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction JacquetLanglandsIdentity
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} (sf : Soft E n) (fr : Fr A S)
  {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1} (he : IsSplA S e)
theorem spl_inj {w : Pl E} (ψ : Spl B n w) : Function.Injective (spl ψ) := fun _ _ h =>
  Units.ext (ψ.injective (congrArg Units.val h))
include fr in
theorem iI_map_one : iI A 1 = 1 := (fr.inf 1).symm.trans (by rw [map_one]; rfl)
include sf in
theorem fr_fin {x : FiniteAdelicUnits₂ E B} {y : DivisionAlgebraAdelicUnits A} (h1 : (fr.e y).1.1 = 1) (h : ∀ u, prB u x = prB u y.2) : ((1, x) : DivisionAlgebraAdelicUnits A) = y :=
  fr.e.injective (Prod.ext (Prod.ext ((fr.inf _).trans ((iI_map_one fr).trans h1.symm)) (Subtype.ext (sf.ext _ _ fun u => by
    by_cases z : u ∈ S
    · rw [Glob.component_awayFrom_eq_one _ z, Glob.component_awayFrom_eq_one _ z]
    · rw [fr.fin _ u z, fr.fin _ u z, ← h]))) (funext fun u => by rw [fr.ram, fr.ram, ← h]))
variable (e) in
def splitPlaceInclusion (w : Pl E) : GLv (Fin n) w →* DivisionAlgebraAdelicUnits A := (j1 fr.e).comp ((MonoidHom.fst _ _).comp (e.toMulEquiv.toMonoidHom.comp (finitePlaceEmbeddingGL w)))
def iS (w : S) : (LocalAlgebraAt B w.1)ˣ →* DivisionAlgebraAdelicUnits A := (j2 fr.e).comp (MonoidHom.mulSingle (fun w : S => (LocalAlgebraAt B w.1)ˣ) w)
theorem splitting_placeEmbedding (w g) : fr.e (splitPlaceInclusion fr e w g) = ((e (finitePlaceEmbeddingGL w g)).1, 1) := fr.e.apply_symm_apply _
theorem e_iS (w g) : fr.e (iS fr w g) = (1, Pi.mulSingle w g) := fr.e.apply_symm_apply _
theorem component_ramifiedEmbedding_self (w : S) (g) : prB w.1 (iS fr w g).2 = g := by rw [← fr.ram, e_iS]; simp
theorem component_ramifiedEmbedding_of_ne (w : S) (g) (u) (h : u ≠ w.1) : prB u (iS fr w g).2 = 1 := by
  by_cases z : u ∈ S
  · rw [← fr.ram _ ⟨u, z⟩, e_iS]; exact Pi.mulSingle_eq_of_ne (fun k => h (congrArg Subtype.val k)) _
  · refine spl_inj (fr.ψ u z) ?_
    rw [← fr.fin, e_iS, map_one]; exact map_one _
include sf in
theorem isLocalComponentDivision_iff₂ {σ} {w : S} {d} {r : (LocalAlgebraAt B w.1)ˣ →* Mat d ℂ} : IsLocalComponentDivision σ w.1 r ↔ IsIrreducibleSmoothDivisionRep r ∧
    ∃ j : (Fin d → ℂ) →ₗ[ℂ] (DivisionAlgebraAdelicUnits A → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (r g *ᵥ y) = rt (iS fr w g) (j y) := by
  have k : ∀ x : FiniteAdelicUnits₂ E B, (∀ u, u ≠ w.1 → prB u x = 1) → ((1, x) : DivisionAlgebraAdelicUnits A) = iS fr w (prB w.1 x) := fun x hx =>
    fr_fin sf fr (by rw [e_iS]; rfl) fun u => by
      by_cases z : u = w.1
      · subst z; rw [component_ramifiedEmbedding_self]
      · rw [component_ramifiedEmbedding_of_ne fr w _ u z, hx u z]
  refine ⟨fun ⟨a, b, j, c, d, f⟩ => ⟨⟨a, b⟩, j, c, d, fun g y => ?_⟩, fun ⟨a, j, c, d, f⟩ => ⟨a.1, a.2, j, c, d,
    fun x hx y => by rw [f, k x hx]⟩⟩
  have := f _ (component_ramifiedEmbedding_of_ne fr w g) y
  rwa [k _ (component_ramifiedEmbedding_of_ne fr w g), component_ramifiedEmbedding_self] at this
include he
theorem component_placeEmbedding_self {w} (hw : w ∉ S) (g) : spl (fr.ψ w hw) (prB w (splitPlaceInclusion fr e w g).2) = g := by
  rw [← fr.fin, splitting_placeEmbedding, (splitting_localEmbedding_of_notMem he hw g).2.2, Glob.cp_jF_self₂]
theorem component_placeEmbedding_of_ne {w} (hw : w ∉ S) (g) (u) (h : u ≠ w) : prB u (splitPlaceInclusion fr e w g).2 = 1 := by
  by_cases z : u ∈ S
  · rw [← fr.ram _ ⟨u, z⟩, splitting_placeEmbedding]; rfl
  · refine spl_inj (fr.ψ u z) ?_
    rw [← fr.fin, splitting_placeEmbedding, (splitting_localEmbedding_of_notMem he hw g).2.2, Glob.cp_jF_of_ne h, map_one]
include sf
theorem localComponent_divisionAlgebra_iff (sn : ∀ (w : Pl E) (ψ ψ' : Spl B n w), ∃ g : GLv (Fin n) w, ∀ x, spl ψ' x = g * spl ψ x * g⁻¹)
    {σ} {w} (hw : w ∉ S) {ψ : Spl B n w} {ρ : Rp (GLv (Fin n) w)} : IsLocalComponentSplit σ ψ ρ ↔ ρ.Good ∧
    ∃ j : ρ.Y →ₗ[ℂ] (DivisionAlgebraAdelicUnits A → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ σ) ∧ ∀ g y, j (ρ.π g y) = rt (splitPlaceInclusion fr e w g) (j y) := by
  have k : ∀ x : FiniteAdelicUnits₂ E B, (∀ u, u ≠ w → prB u x = 1) → ((1, x) : DivisionAlgebraAdelicUnits A) = splitPlaceInclusion fr e w (spl (fr.ψ w hw) (prB w x)) :=
    fun x hx => fr_fin sf fr (by rw [splitting_placeEmbedding]; exact (splitting_localEmbedding_of_notMem he hw _).1) fun u => by
      by_cases z : u = w
      · subst z; exact spl_inj _ (component_placeEmbedding_self fr he hw _).symm
      · rw [component_placeEmbedding_of_ne fr he hw _ u z, hx u z]
  have n0 : ∀ (j : ρ.Y →ₗ[ℂ] (DivisionAlgebraAdelicUnits A → ℂ)) g, j ≠ 0 → j ∘ₗ ρ.π g ≠ 0 := fun j g a z => a (LinearMap.ext fun y => by
    simpa [← Module.End.mul_apply, ← map_mul] using DFunLike.congr_fun z (ρ.π g⁻¹ y))
  obtain ⟨t, ht⟩ := sn w (fr.ψ w hw) ψ
  refine ⟨fun ⟨a, j, c, d, f⟩ => ⟨a, j ∘ₗ ρ.π t, n0 _ _ c, fun _ => d _, fun g y => ?_⟩,
    fun ⟨a, j, c, d, f⟩ => ⟨a, j ∘ₗ ρ.π t⁻¹, n0 _ _ c, fun _ => d _, fun x hx y => ?_⟩⟩
  · have := f _ (component_placeEmbedding_of_ne fr he hw g) (ρ.π t y)
    rw [k _ (component_placeEmbedding_of_ne fr he hw g), ht, component_placeEmbedding_self fr he hw] at this
    simpa [← Module.End.mul_apply, ← map_mul] using this
  · rw [k x hx, ht, LinearMap.comp_apply, LinearMap.comp_apply, ← f]
    simp [← Module.End.mul_apply, ← map_mul, mul_assoc]
theorem totallyDisconnectedFactor_divisionAlgebra {w} (hw : w ∉ S) : TotallyDisconnectedFactor (DivisionAlgebraAdelicUnits A) _ (splitPlaceInclusion fr e w) := ⟨fr.e.symm.continuous.comp
    ((e.continuous.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)).fst.prodMk continuous_const), lGrp_GLv,
  (cp w).comp ((FiniteAdelicGLAwayFrom₂ n S).subtype.comp ((MonoidHom.snd _ _).comp ((MonoidHom.fst _ _).comp fr.e.toMulEquiv.toMonoidHom))),
  (sf.continuousLocalComponent w).comp (continuous_subtype_val.comp fr.e.continuous.fst.snd), fun g => by
    show cp w (fr.e _).1.2.1 = g
    rw [splitting_placeEmbedding, (splitting_localEmbedding_of_notMem he hw g).2.2, Glob.cp_jF_self₂], fun x g h => fr.e.injective (by
    have h : cp w (fr.e x).1.2.1 = 1 := h
    rw [map_mul, map_mul, splitting_placeEmbedding]
    refine Prod.ext (Prod.ext (by simp [(splitting_localEmbedding_of_notMem he hw g).1]) (Subtype.ext (sf.ext _ _ fun u => ?_))) (by simp)
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, (splitting_localEmbedding_of_notMem he hw g).2.2]
    by_cases z : u = w
    · subst z; simp [h]
    · simp [Glob.cp_jF_of_ne z])⟩
omit he in
theorem totallyDisconnectedFactor_generalLinear (w : Pl E) : TotallyDisconnectedFactor (GA E (Fin n)) _ (finitePlaceEmbeddingGL w) := ⟨LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w, lGrp_GLv, (cp w).comp (MonoidHom.snd _ _),
  (sf.continuousLocalComponent w).comp continuous_snd, Glob.cp_jF_self₂ w, fun x g h => Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) (sf.ext _ _ fun u => by
    have h : cp w x.2 = 1 := h
    simp only [Prod.snd_mul, map_mul]
    by_cases z : u = w
    · subst z; simp [h]
    · simp [Glob.cp_jF_of_ne z])⟩
omit sf he
def asc {H G₀ G₁ G₂ : Type} [Group H] [TopologicalSpace H] [Group G₀] [TopologicalSpace G₀] [Group G₁] [TopologicalSpace G₁]
    [Group G₂] [TopologicalSpace G₂] (e : H ≃ₜ* (G₀ × G₁) × G₂) : H ≃ₜ* G₀ × (G₁ × G₂) :=
  { toFun := fun x => ((e x).1.1, (e x).1.2, (e x).2), invFun := fun y => e.symm ((y.1, y.2.1), y.2.2)
    left_inv := fun x => by simp, right_inv := fun y => by simp, map_mul' := fun x y => by simp
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
theorem occurs_comp₂ {G G' H : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Group H] {X : URep G}
    {i : G → H} {V nrm} (h : UnitaryTraceComparison.OccursIn X i V nrm) (s : G' →* G) (c hs) {i' : G' → H} (k : ∀ g, i' g = i (s g)) :
    UnitaryTraceComparison.OccursIn (unitaryPullback X s c hs) i' V nrm :=
  let ⟨a, j, b, h⟩ := h; ⟨a, j, b, fun y hy => ⟨(h y hy).1, (h y hy).2.1, fun g => k g ▸ (h y hy).2.2 (s g)⟩⟩
include sf in
theorem j1_B (g) : ((g, 1) : DivisionAlgebraAdelicUnits A) = j1 (asc fr.e) (iI A g) := fr.e.injective (by
  refine .trans ?_ (fr.e.apply_symm_apply _).symm
  refine Prod.ext (Prod.ext (fr.inf _) (Subtype.ext (sf.ext _ _ fun u => ?_))) (funext fun u => (fr.ram _ u).trans (map_one _))
  by_cases z : u ∈ S
  · rw [Glob.component_awayFrom_eq_one _ z, Glob.component_awayFrom_eq_one _ z]
  · rw [fr.fin _ u z, map_one, map_one]; exact (map_one _).symm)
include sf he in
theorem j1_G (g) : ((g, 1) : GA E (Fin n)) = j1 (asc e) g := e.injective (by
  refine .trans ?_ (e.apply_symm_apply _).symm
  refine Prod.ext (Prod.ext (he _).1 (Subtype.ext (sf.ext _ _ fun u => ?_))) (funext fun u => ((he _).2.2 u).trans (map_one _))
  by_cases z : u ∈ S
  · rw [Glob.component_awayFrom_eq_one _ z, Glob.component_awayFrom_eq_one _ z]
  · exact (he _).2.1 u z)
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp abI adelicDet rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction JacquetLanglandsIdentity LocalJacquetLanglandsExistence
section win
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {A : Type} [Ring A] [Algebra (Fv F v) A]
theorem norm_eq_one_iff_mem_uniformizerFundamentalDomain (h : Module.finrank (Fv F v) A ≠ 0) (x : Aˣ) :
    ‖Algebra.norm (Fv F v) x.val‖ = 1 ↔ x ∈ UniformizerFundamentalDomain v A ∧ x⁻¹ ∈ UniformizerFundamentalDomain v A := by
  have k : ‖Algebra.norm (Fv F v) x.val‖ * ‖Algebra.norm (Fv F v) x⁻¹.val‖ = 1 := by
    rw [← norm_mul, ← map_mul, x.mul_inv, map_one, norm_one]
  have q := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v) h)
  refine ⟨fun a => ?_, fun ⟨a, b⟩ => le_antisymm a.2 (k.ge.trans (mul_le_of_le_one_right (norm_nonneg _) b.2))⟩
  rw [a, one_mul] at k
  exact ⟨⟨a ▸ q, a.le⟩, k ▸ q, k.le⟩
theorem nrm_conj (x g : Aˣ) : Algebra.norm (Fv F v) (g * x * g⁻¹).val = Algebra.norm (Fv F v) x.val := by
  simp only [Units.val_mul, map_mul]
  rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
variable (v A) in
def NormAbsOneUnits : Set Aˣ := {x | ‖Algebra.norm (Fv F v) x.val‖ = 1}
theorem conj_mem_normAbsOneUnits {x : Aˣ} (h : x ∈ NormAbsOneUnits v A) (g : Aˣ) : g * x * g⁻¹ ∈ NormAbsOneUnits v A := (congrArg _ (nrm_conj x g)).trans h
theorem one_mem_normAbsOneUnits : (1 : Aˣ) ∈ NormAbsOneUnits v A := by simp [NormAbsOneUnits]
theorem open_U [TopologicalSpace A] [IsTopologicalGroup Aˣ] (h : Module.finrank (Fv F v) A ≠ 0) (o : IsOpen (UniformizerFundamentalDomain v A)) :
    IsOpen (NormAbsOneUnits v A) := by
  rw [show NormAbsOneUnits v A = UniformizerFundamentalDomain v A ∩ (fun x => x⁻¹) ⁻¹' UniformizerFundamentalDomain v A from Set.ext (norm_eq_one_iff_mem_uniformizerFundamentalDomain h)]
  exact o.inter (o.preimage continuous_inv)
theorem cen_fst {H G G' : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] (e : H ≃ₜ* G × G') {γ : H} (h : ∀ x, γ * x = x * γ) (g) : (e γ).1 * g = g * (e γ).1 := by
  simpa using congrArg (fun x => (e x).1) (h (e.symm (g, 1)))
theorem not_unit {K : Type} [Field K] {n : ℕ} (a b : Fin n) (h : a ≠ b) : ¬ IsUnit (single a a (1 : K)) := fun u => by
  have : single b b (1 : K) = 0 := u.mul_right_eq_zero.1 (single_mul_single_of_ne (1 : K) a a b h 1)
  simpa using congrArg (fun x => x b b) this
end win
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
def PP (S : Finset (Pl E)) : Set (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) := {g | abI (adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1}
theorem auxSubgroup_conj_mem : ∀ a ∈ PP (n := n) S, ∀ g, g⁻¹ * a⁻¹ * g ∈ PP S := fun a h g => by
  show abI (adelicDet (((g.1, g.2.1) : GA E (Fin n))⁻¹ * ((a.1, a.2.1) : GA E (Fin n))⁻¹ * (g.1, g.2.1))) = 1
  rw [AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_inv, AutomorphicRepresentationsGL.adelicDet_inv, AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_mul₃, AutomorphicRepresentationsGL.ideleNorm_inv, AutomorphicRepresentationsGL.ideleNorm_inv,
    show abI _ = 1 from h, inv_one, mul_one, inv_mul_cancel₀ (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']
def ActsNontrivially (X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) : Prop := ∃ g ∈ PP S, X.ρ g ≠ 1
variable [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {D' : Set (DivisionAlgebraAdelicUnits A)}
  (hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ') (fr : Fr A S)
  (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1)
  [LG (GA E (Fin n))] [Countable (Gam E n (Real.log 2))] {μ : Measure (GA E (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA E (Fin n))}
  (hD : IsFundamentalDomain (Gam E n (Real.log 2)) D μ) [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl E, LG (GLv (Fin n) w)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] [∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w)]
abbrev OccursInDivisionAlgebraForms (X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) (σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)) : Prop :=
  Has X (LC ∅ hD') (j1 fr.e) (fwd (cuspidalL2Space_closed_invariant hD') σ)
abbrev OccursInCuspidalRep (X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) (P : Cusp E (Fin n)) : Prop :=
  Has X (LC (AdelicUnipotentRadicals E n) hD) (j1 e) (fwd (cuspidalL2Space_closed_invariant hD) P.1)
structure Cx : Prop where
  hn : 1 < n
  sf : Soft E n
  he : IsSplA S e
  da : ∀ w : S, DivisionAlgebraHypotheses w.1 n (LocalAlgebraAt B w.1)
  dB : ∀ Q, IsCompact Q → (Q ∩ RationalUnitsLattice A : Set (DivisionAlgebraAdelicUnits A)).Finite
  caB : CompactApproximateIdentity (LC ∅ hD') μ'
  caG : CompactApproximateIdentity (LC (AdelicUnipotentRadicals E n) hD) μ
  cuspidalModelComparison₂ : CuspidalModelComparison
  wa : DenseRange fun b : Bˣ => fun w : S => prB w.1 (rationalUnits A b).2
  sn : ∀ (w : Pl E) (ψ ψ' : Spl B n w), ∃ g : GLv (Fin n) w, ∀ x, spl ψ' x = g * spl ψ x * g⁻¹
  auxiliaryProperty₅ : ∀ b : Bˣ, (∀ w : S, ‖Algebra.norm (Fv E w.1) ((fr.e (rationalUnits A b)).2 w).val‖ = 1) → (fr.e (rationalUnits A b)).1 ∈ PP S
  pfg : ProductFormulaGL
  normCharacter₂ : UnramifiedFactorsThroughNorm
  jl : LocalJacquetLanglandsTransfer
  cen : ∀ w : S, ∃ (l : Filter Eˣ) (γ : Eˣ → DivisionAlgebraAdelicUnits A) (γ' : Eˣ → GA E (Fin n)), l.NeBot ∧
    (∀ a, γ a ∈ RationalUnitsLattice A ∧ γ' a ∈ Gam E n (Real.log 2) ∧ (∀ x, γ a * x = x * γ a) ∧ (∀ x, γ' a * x = x * γ' a) ∧
      (fr.e (γ a)).1 = (e (γ' a)).1) ∧
    Tendsto (fun a => (fr.e (γ a)).2) l (𝓝 (Pi.mulSingle w (LocalJacquetLanglandsExistence.zD w.1 (LocalAlgebraAt B w.1)))) ∧
    Tendsto (fun a => (e (γ' a)).2) l (𝓝 (Pi.mulSingle w (LocalJacquetLanglandsExistence.uniformizerScalar₂ w.1 n)))
variable {hD' fr e hD} (c : Cx hD' fr e hD) {X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} {σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)} {P : Cusp E (Fin n)}
include c
theorem Cx.n0 : 0 < n := one_pos.trans c.hn
theorem Cx.dG : ∀ Q, IsCompact Q → (Q ∩ Gam E n (Real.log 2) : Set (GA E (Fin n))).Finite :=
  c.sf.disc c.n0 _ (Real.log_pos one_lt_two)
theorem Cx.cr (t : Triv (Real.log 2) P) : CuspRep (Gam E n (Real.log 2)) (AdelicUnipotentRadicals E n) μ D P.1 :=
  ((c.cuspidalModelComparison₂ E n _ μ D hD c.n0 (Real.log_pos one_lt_two)).1 _).2 ⟨P, rfl, t⟩
theorem Cx.loc (t : Triv (Real.log 2) P) (v) : P.IsLoc v (P.loc v) ∧ ∃ φ : (P.loc v).Y →ₗ[ℂ] (LC (AdelicUnipotentRadicals E n) hD).E, φ ≠ 0 ∧
    (∀ y, φ y ∈ fwd (cuspidalL2Space_closed_invariant hD) P.1) ∧ ∀ g y, φ ((P.loc v).π g y) = (LC (AdelicUnipotentRadicals E n) hD).ρ (finitePlaceEmbeddingGL v g) (φ y) :=
  (c.cuspidalModelComparison₂ E n _ μ D hD c.n0 (Real.log_pos one_lt_two)).2.2.2.2.2.2.1 P t v
theorem Cx.lgB : HasCompactOpenSubgroupBasis (∀ w : S, (LocalAlgebraAt B w.1)ˣ) := lGrp_pi_of_lGrp fun w => (c.da w).lg
theorem Cx.nu (w : Pl E) : ∃ ν : Measure (GLv (Fin n) w), IsTwoSidedHaarMeasure ν := ⟨Measure.haar, c.sf.localHaarTwoSided w _ inferInstance⟩
theorem Cx.iso (t : Triv (Real.log 2) P) {v ρ} (h : P.IsLoc v ρ) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (P.loc v) := by
  obtain ⟨ν, _⟩ := c.nu v
  obtain ⟨a, φ, p1, p2, p3⟩ := c.loc t v
  obtain ⟨g, j, j0, jm, je⟩ := h
  exact loc_iso hD (c.cr t) c.dG ν (totallyDisconnectedFactor_generalLinear c.sf v) g (SimpleTraceFormula.adm_gl g) a.1 j0 jm je p1 p2 p3
theorem Cx.off (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (t : Triv (Real.log 2) P) (a : OccursInDivisionAlgebraForms hD' fr X σ) (b : OccursInCuspidalRep e hD X P) :
    Off μ' D' σ P := by
  have hZ := CuspidalSpectrum.fwd_irr hD (c.cr t) c.dG
  refine ⟨fun w ψ => ?_, ?_⟩
  · by_cases hw : w ∈ S
    · have u := ((c.da ⟨w, hw⟩).hu (ψ.symm (single ⟨0, c.n0⟩ ⟨0, c.n0⟩ 1)) fun z => by
        simpa using congrArg (fun x => ψ x ⟨0, c.n0⟩ ⟨0, c.n0⟩) z).map ψ
      rw [ψ.apply_symm_apply] at u
      exact (not_unit _ ⟨1, c.hn⟩ (by simp) u).elim
    obtain ⟨il, φ, φ0, iφ, it⟩ := c.loc t w
    obtain ⟨χ, χ0, hχ⟩ := to_X e X c.caG.disc hZ b φ φ0 iφ
    obtain ⟨T, hT, T0, TZ⟩ := a
    obtain ⟨ν, _⟩ := c.nu w
    refine ⟨_, (localComponent_divisionAlgebra_iff c.sf fr c.he c.sn hw).2 ⟨il.1, loc_tr hD' h c.dB c.caB ν (totallyDisconnectedFactor_divisionAlgebra c.sf fr c.he hw) il.1
      (φ := T.toLinearMap ∘ₗ χ) (fun z => χ0 (LinearMap.ext fun y => ?_)) (fun y => TZ _) fun g y => ?_⟩, il⟩
    · by_contra m
      exact T0 (hom_zero hT m (congrArg (· y) z))
    · show T (χ _) = _
      rw [hχ (e (finitePlaceEmbeddingGL w g)).1 y _ ((it g y).trans
        (congrArg (fun g => (LC (AdelicUnipotentRadicals E n) hD).ρ g (φ y)) (splitting_symm_fst_localEmbedding c.sf c.he hw g).symm)), hT]; rfl
  · have : NeZero n := ⟨c.n0.ne'⟩
    have l1 := lGrp_prod_of_lGrp (c.sf.tdS S) c.lgB
    have l2 : HasCompactOpenSubgroupBasis (FiniteAdelicGLAwayFrom₂ n S × ∀ w : S, GLv (Fin n) w.1) := lGrp_prod_of_lGrp (c.sf.tdS S) (lGrp_pi_of_lGrp fun _ => lGrp_GLv)
    obtain ⟨Y, y⟩ := exists_unitaryRep_occurs hD' h c.dB c.caB (e := asc fr.e) l1
    have y' : Has Y _ (j1 (asc e)) _ := has_tr c.caB.disc (CuspidalSpectrum.fwd_irr hD' h c.dB) a (i := MonoidHom.inl _ _)
      (fun _ => rfl) y b fun _ => rfl
    obtain ⟨-, μ₁, D₁, _, h1, -⟩ := P.2
    obtain ⟨s, s1, s2⟩ := id t
    obtain ⟨k, -, k1, hk⟩ := CuspidalSpectrum.nrm' c.sf (Real.log_pos one_lt_two) hD h1 s2
    refine ⟨unitaryPullback Y (DivisionAlgebraAdeles.archimedeanGLEquiv A).toMulEquiv.toMonoidHom (DivisionAlgebraAdeles.archimedeanGLEquiv A).continuous (DivisionAlgebraAdeles.archimedeanGLEquiv A).surjective,
      occurs_comp₂ (occ_eLpNorm_of_has hD' h c.dB (fl l1) c.caB y) _ _ _ (j1_B c.sf fr), μ₁, D₁, inferInstance, h1,
      occurs_comp₂ (occurs_of_norm_eq_mul (occ_eLpNorm_of_has hD (c.cr t) c.dG (fl l2) c.caG y') k1 (fun f hf => hk s f s2 (s1 f hf)
        ((c.cr t).1.1 hf).1 ((c.cr t).1.1 hf).2.1) fun a f => ?_) _ _ _ fun g => j1_G c.sf c.he _⟩
    rw [map_smul, eLpNorm_const_smul]
theorem Cx.ntB (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (a : OccursInDivisionAlgebraForms hD' fr X σ) {w : S} {π} (l : IsJacquetLanglandsComponent σ w.1 π) : ActsNontrivially X := by
  by_contra! k
  simp only [ActsNontrivially, not_exists, not_and, not_not] at k
  obtain ⟨s, d, r, l, j⟩ := l
  obtain ⟨i, φ, φ0, φm, φe⟩ := (isLocalComponentDivision_iff₂ c.sf fr).1 l
  have da := c.da w
  obtain ⟨d₀, r₀, -, -, nc, -, u⟩ := c.jl E w.1 n _ da.hn da.hu da.hc da.hf π s
  refine nc c.hn (funext (u d r i j) ▸ c.normCharacter₂ E w.1 n _ da.hn da.hu da.hc da.hf d r i fun x hx => ?_)
  have o : IsOpen (Set.pi Set.univ fun w : S => NormAbsOneUnits w.1 (LocalAlgebraAt B w.1)) := isOpen_set_pi Set.finite_univ fun w _ =>
    open_U (by rw [(c.da w).hf]; exact (pow_pos c.n0 2).ne') (c.da w).oW
  have inj := LocalHarmonicAnalysis.inj_of (π := mR r) i.2.2 φ0 (ρ := fun g => LinearMap.funLeft ℂ ℂ (· * iS fr w g)) φe
  refine Matrix.ext_iff_mulVec.2 fun y => inj ?_
  rw [one_mulVec, φe]
  refine ntriv hD' h c.dB c.caB a auxSubgroup_conj_mem (O := Set.pi Set.univ fun w : S => NormAbsOneUnits w.1 (LocalAlgebraAt B w.1))
    (fun s hs g w _ => conj_mem_normAbsOneUnits (hs w trivial) (g w))
    ((c.wa.open_subset_closure_inter o).trans (closure_mono ?_)) k (φm y) _ fun u _ => ?_
  · rintro _ ⟨hb, b, rfl⟩
    exact ⟨rationalUnits A b, Subgroup.mem_sup_left ⟨b, rfl⟩, c.auxiliaryProperty₅ b fun w => by rw [fr.ram]; exact hb w trivial, funext (fr.ram _)⟩
  · by_cases z : u = w
    · subst z; rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; exact hx
    · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne z]; exact one_mem_normAbsOneUnits
theorem Cx.ntG (t : Triv (Real.log 2) P) (a : OccursInCuspidalRep e hD X P) {w : S} (s : AutomorphicRepresentationsGL.SC (P.loc w.1)) : ActsNontrivially X := by
  by_contra! k
  simp only [ActsNontrivially, not_exists, not_and, not_not] at k
  obtain ⟨-, φ, φ0, φm, φe⟩ := (c.loc t w.1).1
  have o : IsOpen (Set.pi Set.univ fun w : S => NormAbsOneUnits w.1 (Matrix (Fin n) (Fin n) (Fv E w.1))) :=
    isOpen_set_pi Set.finite_univ fun w _ =>
      open_U (by simpa [Module.finrank_matrix] using c.n0.ne') (conjugationProperFinitePlace_holds E w.1 n c.n0).2.2.2.2.1.2
  refine φ0 (sc_zero s c.hn φ fun x hx y => ?_)
  rw [φe, ← splitting_symm_mulSingle c.sf c.he w x]
  refine ntriv hD (c.cr t) c.dG c.caG a auxSubgroup_conj_mem
    (O := Set.pi Set.univ fun w : S => NormAbsOneUnits w.1 (Matrix (Fin n) (Fin n) (Fv E w.1)))
    (fun s hs g w _ => conj_mem_normAbsOneUnits (hs w trivial) (g w))
    (((c.sf.wa S).open_subset_closure_inter o).trans (closure_mono ?_)) k (φm y) _ fun u _ => ?_
  · rintro _ ⟨hb, b, rfl⟩
    refine ⟨rationalToAdelicGL₄ E _ b, Subgroup.mem_sup_left ⟨b, rfl⟩, c.pfg E n S e c.he b fun w => ?_, funext (c.he _).2.2⟩
    have : ‖Algebra.norm (Fv E w.1) (cp w.1 (rationalToAdelicGL₄ E _ b).2).val‖ = 1 := hb w trivial
    rw [SupercuspidalOrbitalVanishing.norm_mat, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) c.n0.ne'] at this
    rw [(c.he _).2.2]; exact this
  · by_cases z : u = w
    · subst z; simp [NormAbsOneUnits, SupercuspidalOrbitalVanishing.norm_mat, hx]
    · rw [Pi.mulSingle_eq_of_ne z]; exact one_mem_normAbsOneUnits
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp abI adelicDet rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction JacquetLanglandsIdentity LocalJacquetLanglandsExistence
theorem exists_common_central_scalar {H H' G G₁ G₂ : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group H'] [TopologicalSpace H']
    [MeasurableSpace H'] [LG H'] [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Group G₁] [TopologicalSpace G₁]
    [MeasurableSpace G₁] [LG G₁] [Group G₂] [TopologicalSpace G₂] [MeasurableSpace G₂] [LG G₂] (e : H ≃ₜ* G × G₁)
    (e' : H' ≃ₜ* G × G₂) (π : UnitaryContinuousRep H) (π' : UnitaryContinuousRep H') (X : URep G) {α : Type} {l : Filter α} (hl : l.NeBot) {γ : α → H}
    {γ' : α → H'} (h : ∀ a x, γ a * x = x * γ a) (p : ∀ a v, π.ρ (γ a) v = v) (p' : ∀ a v, π'.ρ (γ' a) v = v)
    (q : ∀ a, (e (γ a)).1 = (e' (γ' a)).1) {z₁ z₂} (t1 : Tendsto (fun a => (e (γ a)).2) l (𝓝 z₁))
    (t2 : Tendsto (fun a => (e' (γ' a)).2) l (𝓝 z₂)) : ∃ z : ℂ, RR e X π z₁ = z • 1 ∧
      ∀ T ∈ BoundedIntertwiners X π' (j1 e'), ∀ u, π'.ρ (j2 e' z₂) (T u) = z • T u := by
  obtain ⟨z, U, s, le, hs, k⟩ := exists_ultrafilter_central_scalar_tendsto X l (fun a => (e (γ a)).1) fun a => cen_fst e (h a)
  exact ⟨z, LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => central_limit_acts_by_scalar hs k p (t1.mono_left le) T.2 u),
    fun T m u => central_limit_acts_by_scalar hs (fun i => q i ▸ k i) p' (t2.mono_left le) m u⟩
theorem p_one {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y] {p : Module.End ℂ V}
    (i : ∀ x, p (p x) = p x) {W : Submodule ℂ (Y →ₗ[ℂ] V)} (h : ∃ c : ℂ, ∀ φ ∈ W, p ∘ₗ φ = c • φ) {ψ} (m : ψ ∈ W)
    (n : p ∘ₗ ψ ≠ 0) : ∀ φ ∈ W, ∀ y, p (φ y) = φ y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨y, y0⟩ := DFunLike.ne_iff.1 n
  have k : p (ψ y) = c • ψ y := DFunLike.congr_fun (h ψ m) y
  have := i (ψ y)
  conv_lhs at this => rw [k, map_smul]
  have c1 : c = 1 := smul_left_injective ℂ y0 (this.trans (one_smul _ _).symm)
  exact fun φ m y => (DFunLike.congr_fun (h φ m) y).trans (by rw [c1]; simp)
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
variable [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {D' : Set (DivisionAlgebraAdelicUnits A)}
  {hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ'} {fr : Fr A S}
  {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1}
  [LG (GA E (Fin n))] [Countable (Gam E n (Real.log 2))] {μ : Measure (GA E (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA E (Fin n))}
  {hD : IsFundamentalDomain (Gam E n (Real.log 2)) D μ} [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl E, LG (GLv (Fin n) w)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] [∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w)]
variable (c : Cx hD' fr e hD) {X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} {σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)} {P : Cusp E (Fin n)}
variable (hD') in
def πB : UnitaryContinuousRep (DivisionAlgebraAdelicUnits A) := LC ∅ hD'
include c
theorem Cx.dc : (πB hD').Disc := c.caB.disc
theorem Cx.irr (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) : (πB hD').IrrSub (fwd (cuspidalL2Space_closed_invariant hD') σ) := CuspidalSpectrum.fwd_irr hD' h c.dB
theorem Cx.cenX (X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)) (w : S) : ∃ z : ℂ,
    RR fr.e X (πB hD') (Pi.mulSingle w (zD w.1 (LocalAlgebraAt B w.1))) = z • 1 ∧
    ∀ P, Triv (Real.log 2) P → OccursInCuspidalRep e hD X P → UniformizerActsBy (P.loc w.1) z := by
  obtain ⟨l, γ, γ', hl, h, t1, t2⟩ := c.cen w
  obtain ⟨z, a, b⟩ := exists_common_central_scalar fr.e e (πB hD') (LC (AdelicUnipotentRadicals E n) hD) X hl (fun a => (h a).2.2.1)
    (fun a => gam_triv (𝒩 := ∅) hD' (h a).1 (h a).2.2.1) (fun a => gam_triv hD (h a).2.1 (h a).2.2.2.1) (fun a => (h a).2.2.2.2) t1 t2
  refine ⟨z, a, fun P t a => ?_⟩
  obtain ⟨il, φ, φ0, φm, φe⟩ := c.loc t w.1
  have := on_iso' c.caG.disc (CuspidalSpectrum.fwd_irr hD (c.cr t) c.dG) a _ z b
  refine LinearMap.ext fun y => LocalHarmonicAnalysis.inj_of il.1.2.2 φ0
    (ρ := fun g => ((LC (AdelicUnipotentRadicals E n) hD).L (finitePlaceEmbeddingGL w.1 g)).toLinearMap) φe ?_
  rw [φe, ← splitting_symm_mulSingle c.sf c.he w]
  exact (this _ (φm y)).trans (φ.map_smul z y).symm
section
variable [FiniteDimensional ℂ (BoundedIntertwiners X (πB hD') (j1 fr.e))] (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) {w : S} {d : ℕ}
  {r : (LocalAlgebraAt B w.1)ˣ →* Mat d ℂ}
include h
theorem Cx.toW (a : OccursInDivisionAlgebraForms hD' fr X σ) (l : IsLocalComponentDivision σ w.1 r) : ∃ ψ ∈ W (RR fr.e X (πB hD')) w r,
    pZ X _ (c.irr h).1 ∘ₗ ψ ≠ 0 := by
  obtain ⟨-, j, j0, jm, je⟩ := (isLocalComponentDivision_iff₂ c.sf fr).1 l
  obtain ⟨φ, p1, p2, p3⟩ := toH hD' h c.dB j0 jm
  obtain ⟨ψ, q1, q2⟩ := toM (e := fr.e) (X := X) c.dc (c.irr h) a φ p1 p2
  exact ⟨ψ, mem_W.2 fun g y => q2 _ _ _ (p3 _ _ _ (je g y)), q1⟩
theorem Cx.ofW (i : IsIrreducibleSmoothDivisionRep r) {ψ} (m : ψ ∈ W (RR fr.e X (πB hD')) w r) (ψ0 : ψ ≠ 0)
    (z : ∀ y, pZ X _ (c.irr h).1 (ψ y) = ψ y) : IsLocalComponentDivision σ w.1 r :=
  (isLocalComponentDivision_iff₂ c.sf fr).2 ⟨i, ofM hD' h c.dB (fl c.lgB) (τ := mR r) i.2.2 (iS fr w) ψ ψ0
    (fun y u => z y ▸ pZ_apply_mem X (c.irr h).1 (ψ y) u) (fun y => (eventually_RR_eq_one fr.e X (πB hD') c.lgB).mono fun k hk u => by
      exact congrArg (fun T => T.1 u) (DFunLike.congr_fun hk (ψ y))) fun g y u => congrArg (fun T => T.1 u) (mem_W.1 m g y)⟩
end
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped Topology
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G' : ι → Type} [∀ k, Group (G' k)] {d : ι → ℕ}
def IsotypicComponentCondition {V : Type} [AddCommGroup V] [Module ℂ V] (R : Representation ℂ (∀ k, G' k) V) (r : ∀ k, G' k →* Mat (d k) ℂ)
    (k : ι) : Prop :=
  W R k (r k) ≠ ⊥ ∧ (∀ p : Module.End ℂ V, (∀ b, p * R b = R b * p) → ∃ c : ℂ, ∀ φ ∈ W R k (r k), p ∘ₗ φ = c • φ) ∧
    ∀ u, u ≠ k → ∃ ψ ∈ W R u (r u), ψ ≠ 0 ∧ ∀ y, ∃ φ ∈ W R k (r k), ∃ y', ψ y = φ y'
variable {H G : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [LG G] [∀ k, TopologicalSpace (G' k)] [∀ k, MeasurableSpace (G' k)] [∀ k, LG (G' k)]
  {e : H ≃ₜ* G × ∀ k, G' k} {X : URep G} {π : UnitaryContinuousRep H} {r : ∀ k, G' k →* Mat (d k) ℂ}
theorem dn (dc : π.Disc) {k} (K : IsotypicComponentCondition (RR e X π) r k) : ∃ Z, ∃ h : π.IrrSub Z, Has X π (j1 e) Z ∧
    ∀ w, ∃ ψ ∈ W (RR e X π) w (r w), ψ ≠ 0 ∧ ∀ y, pZ X _ h.1 (ψ y) = ψ y := by
  obtain ⟨k1, k2, k3⟩ := K
  obtain ⟨φ, p, φ0⟩ := (Submodule.ne_bot_iff _).1 k1
  obtain ⟨u, u0⟩ := DFunLike.ne_iff.1 φ0
  obtain ⟨Z, hZ, z⟩ := exZ X dc u0
  have o := p_one (pZ_idempotent X hZ.1) (k2 _ (pZ_mul_RR_comm e X hZ.1)) p fun x => z (DFunLike.congr_fun x u)
  refine ⟨Z, hZ, occurs_of_projection_ne_zero X hZ.1 z, fun w => ?_⟩
  by_cases x : w = k
  · subst x; exact ⟨φ, p, φ0, o φ p⟩
  · obtain ⟨ψ, p, ψ0, q⟩ := k3 _ x
    refine ⟨ψ, p, ψ0, fun v => ?_⟩
    obtain ⟨φ, p, v', q⟩ := q v
    rw [q, o φ p]
theorem uq {Z Z'} (hZ : π.IrrSub Z) (hZ' : π.IrrSub Z') {u w} (hu : u ≠ w) (K : ∀ k, IsotypicComponentCondition (RR e X π) r k)
    (f1 : ∃ ψ ∈ W (RR e X π) w (r w), pZ X _ hZ'.1 ∘ₗ ψ ≠ 0) (f2 : ∃ ψ ∈ W (RR e X π) u (r u), pZ X _ hZ.1 ∘ₗ ψ ≠ 0) :
    Z = Z' := by
  obtain ⟨ψ₁, p₁, q₁⟩ := f1
  obtain ⟨ψ₂, p₂, q₂⟩ := f2
  have o' := p_one (pZ_idempotent X hZ'.1) ((K _).2.1 _ (pZ_mul_RR_comm e X hZ'.1)) p₁ q₁
  have o := p_one (pZ_idempotent X hZ.1) ((K _).2.1 _ (pZ_mul_RR_comm e X hZ.1)) p₂ q₂
  obtain ⟨ψ, p, ψ0, q⟩ := (K u).2.2 _ hu.symm
  obtain ⟨v, v0⟩ := DFunLike.ne_iff.1 ψ0
  obtain ⟨x, x0⟩ := DFunLike.ne_iff.1 fun z : (ψ v).1 = 0 => v0 (Subtype.ext z)
  have m' : (ψ v).1 x ∈ Z' := o' ψ p v ▸ pZ_apply_mem X hZ'.1 _ x
  have m : (ψ v).1 x ∈ Z := by
    obtain ⟨φ, p, v', q⟩ := q v
    rw [q]; exact o φ p v' ▸ pZ_apply_mem X hZ.1 _ x
  have n0 : Z ⊓ Z' ≠ ⊥ := fun z => x0 (z.le ⟨m, m'⟩)
  exact ((hZ.2.2 _ inf_le_left (hZ.1.inf hZ'.1)).resolve_left n0).symm.trans
    ((hZ'.2.2 _ inf_le_right (hZ.1.inf hZ'.1)).resolve_left n0)
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp abI adelicDet rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction JacquetLanglandsIdentity LocalJacquetLanglandsExistence
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
variable [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {D' : Set (DivisionAlgebraAdelicUnits A)}
  {hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ'} {fr : Fr A S}
  {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1}
  [LG (GA E (Fin n))] [Countable (Gam E n (Real.log 2))] {μ : Measure (GA E (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA E (Fin n))}
  {hD : IsFundamentalDomain (Gam E n (Real.log 2)) D μ} [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl E, LG (GLv (Fin n) w)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] [∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w)]
variable (c : Cx hD' fr e hD) {X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} {σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)} {P : Cusp E (Fin n)}
variable (hD' fr e hD) in
structure Cy (m : ∀ w : S, Measure (GLv (Fin n) w.1)) (m' : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ) : Prop where
  clozel_harris_taylor : MatchingFunctionsIntegralEq
  nt : Nontrivial S
  fb : ∀ X, ActsNontrivially X → FiniteDimensional ℂ (BoundedIntertwiners X (πB hD') (j1 fr.e))
  id : ∀ X, ActsNontrivially X → ∀ f f', Hyp (v := fun w : S => w.1) m m' f f' →
    (∀ P, Triv (Real.log 2) P → OccursInCuspidalRep e hD X P → ProductCharacterIntegral m' (RR fr.e X (πB hD')) f' = ∏ w, trR (m w) (P.loc w.1) (f w)) ∧
    ((∀ P, Triv (Real.log 2) P → ¬ OccursInCuspidalRep e hD X P) → ProductCharacterIntegral m' (RR fr.e X (πB hD')) f' = 0)
variable {m : ∀ w : S, Measure (GLv (Fin n) w.1)} [∀ w, IsTwoSidedHaarMeasure (m w)] {m' : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} [∀ w, IsTwoSidedHaarMeasure (m' w)]
  (y : Cy hD' fr e hD m m')
include c y
theorem up1 (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (a : OccursInDivisionAlgebraForms hD' fr X σ) (nt : ActsNontrivially X) {w : S} {π d} {r : (LocalAlgebraAt B w.1)ˣ →* Mat d ℂ}
    (s : AutomorphicRepresentationsGL.SC π) (l : IsLocalComponentDivision σ w.1 r) (j : JLs (fun g => (r g).trace) π) :
    IsLocalJacquetLanglandsPair (v := fun w : S => w.1) (RR fr.e X (πB hD')) w r π ∧ (∃ P, Triv (Real.log 2) P ∧ OccursInCuspidalRep e hD X P) ∧
      ∀ P, Triv (Real.log 2) P → OccursInCuspidalRep e hD X P → AutomorphicRepresentationsGL.IsIsomorphicRep π (P.loc w.1) := by
  have := y.fb X nt
  have := y.nt
  obtain ⟨ψ, p, q⟩ := c.toW h a l
  have n0 : W (RR fr.e X (πB hD')) w r ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨ψ, p, fun z => q (by simp [z])⟩
  obtain ⟨z, z1, z2⟩ := c.cenX X w
  obtain ⟨ld, u⟩ := isLocalJacquetLanglandsPair_and_central_eq (v := fun w : S => w.1) m c.da s ⟨l.1, l.2.1⟩ j z1 n0
  obtain ⟨f, f', p1, p2, p3⟩ := up_loc m m' c.da (eventually_RR_eq_one fr.e X _ c.lgB) y.clozel_harris_taylor ld n0
  refine ⟨ld, ?_, fun P t b => p3 _ (c.loc t w.1).1.1 ?_ fun z' k => u z' k ▸ z2 P t b⟩
  · by_contra! k
    exact p2 ((y.id X nt f f' p1).2 k)
  · rw [(y.id X nt f f' p1).1 P t b] at p2
    exact Finset.prod_ne_zero_iff.1 p2 w (Finset.mem_univ w)
omit y in
theorem isLoc (t : Triv (Real.log 2) P) {w π} (g : π.Good) (i : AutomorphicRepresentationsGL.IsIsomorphicRep π (P.loc w)) : P.IsLoc w π := by
  obtain ⟨q, hq⟩ := i
  obtain ⟨-, j, j0, jm, je⟩ := (c.loc t w).1
  exact ⟨g, j ∘ₗ q.toLinearMap, fun z => j0 (LinearMap.ext fun y => by simpa using DFunLike.congr_fun z (q.symm y)),
    fun _ => jm _, fun g y => (congrArg j (hq g y)).trans (je g _)⟩
theorem upX (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (l : ∃ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ w π) :
    ∃ X P, ActsNontrivially X ∧ OccursInDivisionAlgebraForms hD' fr X σ ∧ Triv (Real.log 2) P ∧ OccursInCuspidalRep e hD X P := by
  obtain ⟨w, hw, π, l⟩ := l
  obtain ⟨X, a⟩ := exists_unitaryRep_occurs hD' h c.dB c.caB (e := fr.e) c.lgB
  have nt := c.ntB h a (w := ⟨w, hw⟩) l
  obtain ⟨s, d, r, l, j⟩ := l
  obtain ⟨P, t, b⟩ := (up1 c y h a nt (w := ⟨w, hw⟩) s l j).2.1
  exact ⟨X, P, nt, a, t, b⟩
theorem up (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (l : ∃ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ w π) : ∃ P : Cusp E (Fin n), Triv (Real.log 2) P ∧
    Off μ' D' σ P ∧ ∀ w ∈ S, ∀ π, IsJacquetLanglandsComponent σ w π → P.IsLoc w π := by
  obtain ⟨X, P, nt, a, t, b⟩ := upX c y h l
  exact ⟨P, t, c.off h t a b, fun w hw π ⟨s, d, r, l, j⟩ =>
    isLoc c t s.2.1 ((up1 c y h a nt (w := ⟨w, hw⟩) s l j).2.2 P t b)⟩
theorem kk (nt : ActsNontrivially X) {d : S → ℕ} {r : ∀ w : S, (LocalAlgebraAt B w.1)ˣ →* Mat (d w) ℂ} {π : ∀ w : S, Rp (GLv (Fin n) w.1)}
    (t : Triv (Real.log 2) P) (b : OccursInCuspidalRep e hD X P) (ld : ∀ w, IsLocalJacquetLanglandsPair (v := fun w : S => w.1) (RR fr.e X (πB hD')) w (r w) (π w))
    (iso : ∀ w, AutomorphicRepresentationsGL.IsIsomorphicRep (π w) (P.loc w.1)) (k : S) : IsotypicComponentCondition (RR fr.e X (πB hD')) r k :=
  have := y.nt
  have := y.fb X nt
  key (v := fun w : S => w.1) m m' c.da (eventually_RR_eq_one fr.e X _ c.lgB) y.clozel_harris_taylor ld (fun f f' p =>
    ((y.id X nt f f' p).1 P t b).trans (Finset.prod_congr rfl fun w _ =>
      (SmoothConvolutionOperator.tr_iso (ld w).1.2.1.1 (iso w) (p.1 w).1).symm)) k
omit y in
theorem isoB {w} {ψ : Spl B n w} {ρ} (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (t : Triv (Real.log 2) P) (o : Off μ' D' σ P)
    (hw : w ∉ S) (l : IsLocalComponentSplit σ ψ ρ) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (P.loc w) := by
  obtain ⟨ρ₁, l₁, i₁⟩ := o.1 w ψ
  obtain ⟨g, j, j0, jm, je⟩ := (localComponent_divisionAlgebra_iff c.sf fr c.he c.sn hw).1 l
  obtain ⟨g₁, j₁, j0₁, jm₁, je₁⟩ := (localComponent_divisionAlgebra_iff c.sf fr c.he c.sn hw).1 l₁
  obtain ⟨φ, p1, p2, p3⟩ := toH hD' h c.dB j0₁ jm₁
  obtain ⟨ν, _⟩ := c.nu w
  exact AutomorphicRepresentationsGL.Loc.RIso.trans (loc_iso hD' h c.dB ν (totallyDisconnectedFactor_divisionAlgebra c.sf fr c.he hw) g (SimpleTraceFormula.adm_gl g) g₁ j0 jm je p1 p2
    fun g y => p3 _ _ _ (je₁ g y)) (c.iso t i₁)
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp abI adelicDet rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalHarmonicAnalysis SymplecticTransfer TensorTestFunction JacquetLanglandsIdentity LocalJacquetLanglandsExistence
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  [FiniteDimensional E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
variable [LG (DivisionAlgebraAdelicUnits A)] [Countable (RationalUnitsLattice A)] {μ' : Measure (DivisionAlgebraAdelicUnits A)} [IsTwoSidedHaarMeasure μ'] {D' : Set (DivisionAlgebraAdelicUnits A)}
  {hD' : IsFundamentalDomain (RationalUnitsLattice A) D' μ'} {fr : Fr A S}
  {e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1}
  [LG (GA E (Fin n))] [Countable (Gam E n (Real.log 2))] {μ : Measure (GA E (Fin n))} [IsTwoSidedHaarMeasure μ] {D : Set (GA E (Fin n))}
  {hD : IsFundamentalDomain (Gam E n (Real.log 2)) D μ} [LG (ArchimedeanGL₄ E n)] [LG (FiniteAdelicGLAwayFrom₂ n S)] [∀ w : Pl E, LG (GLv (Fin n) w)]
  [∀ w : Pl E, LG (LocalAlgebraAt B w)ˣ] [∀ w : Pl E, IsModuleTopology (Fv E w) (LocalAlgebraAt B w)]
variable (c : Cx hD' fr e hD) {X : URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} {σ : Submodule ℂ (DivisionAlgebraAdelicUnits A → ℂ)} {P : Cusp E (Fin n)}
variable {m : ∀ w : S, Measure (GLv (Fin n) w.1)} [∀ w, IsTwoSidedHaarMeasure (m w)] {m' : ∀ w : S, Measure (LocalAlgebraAt B w.1)ˣ} [∀ w, IsTwoSidedHaarMeasure (m' w)]
  (y : Cy hD' fr e hD m m')
include c y
theorem down (t : Triv (Real.log 2) P) (s : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (P.loc w)) : ∃ σ, CuspRep (RationalUnitsLattice A) ∅ μ' D' σ ∧
    Off μ' D' σ P ∧ ∀ w ∈ S, IsJacquetLanglandsComponent σ w (P.loc w) := by
  have := y.nt
  obtain ⟨k⟩ : Nonempty S := inferInstance
  obtain ⟨X, b⟩ := exists_unitaryRep_occurs hD (c.cr t) c.dG c.caG (e := e) (lGrp_pi_of_lGrp fun _ => lGrp_GLv)
  have nt := c.ntG t b (s k.1 k.2)
  have := y.fb X nt
  choose d r i j _ using fun w : S => c.jl E w.1 n _ (c.da w).hn (c.da w).hu (c.da w).hc (c.da w).hf _ (s w.1 w.2)
  obtain ⟨Z, hZ, a, F⟩ := dn c.dc (kk c y nt t b (π := fun w => P.loc w.1)
    (fun w => let ⟨z, z1, z2⟩ := c.cenX X w; ⟨s w.1 w.2, i w, j w, z, z2 P t b, z1⟩) (fun _ => ⟨.refl _ _, fun _ _ => rfl⟩) k)
  obtain ⟨σ, h, q⟩ : ∃ σ, CuspRep (RationalUnitsLattice A) ∅ μ' D' σ ∧ fwd (cuspidalL2Space_closed_invariant hD') σ = Z :=
    ⟨_, back_cusp (cuspidalL2Space_closed_invariant hD') hD' c.dB hZ, fwd_back (cuspidalL2Space_closed_invariant hD') hD' c.dB hZ.1⟩
  subst q
  refine ⟨σ, h, c.off h t a b, fun w hw => ⟨s w hw, d ⟨w, hw⟩, r ⟨w, hw⟩, ?_, j ⟨w, hw⟩⟩⟩
  obtain ⟨ψ, p, ψ0, q⟩ := F ⟨w, hw⟩
  exact c.ofW h (w := ⟨w, hw⟩) (i _) p ψ0 q
theorem uniq (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) {σ'} (h : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ) (h' : CuspRep (RationalUnitsLattice A) ∅ μ' D' σ')
    (l : ∀ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ w π) (l' : ∃ w ∈ S, ∃ π, IsJacquetLanglandsComponent σ' w π)
    (ae : ∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B n w) (ρ : Rp (GLv (Fin n) w)), IsLocalComponentSplit σ ψ ρ ∧ IsLocalComponentSplit σ' ψ ρ) : σ = σ' := by
  have := y.nt
  obtain ⟨X', P', -, a', t', b'⟩ := upX c y h' l'
  obtain ⟨w', hw', π', s', d', r', l', j'⟩ := l'
  obtain ⟨X, P, nt, a, t, b⟩ := upX c y h ⟨w', hw', l w' hw'⟩
  obtain rfl : P = P' := smo E n P P' ((ae.and S.finite_toSet.eventually_cofinite_notMem).mono
    fun w ⟨⟨ψ, ρ, p, p'⟩, hw⟩ => AutomorphicRepresentationsGL.Loc.RIso.trans (AutomorphicRepresentationsGL.Loc.RIso.symm (isoB c h t (c.off h t a b) hw p))
      (isoB c h' t' (c.off h' t' a' b') hw p'))
  replace a' : OccursInDivisionAlgebraForms hD' fr X σ' := has_tr c.caG.disc (CuspidalSpectrum.fwd_irr hD (c.cr t) c.dG) b' (i := MonoidHom.id _)
    (fun _ => rfl) b a' fun _ => rfl
  have := y.fb X nt
  have hZ := c.irr h
  have hZ' := c.irr h'
  have F : ∀ w : S, ∃ (d : ℕ) (r : (LocalAlgebraAt B w.1)ˣ →* Mat d ℂ) (π : Rp (GLv (Fin n) w.1)),
      IsLocalJacquetLanglandsPair (v := fun w : S => w.1) (RR fr.e X (πB hD')) w r π ∧ AutomorphicRepresentationsGL.IsIsomorphicRep π (P.loc w.1) ∧
      (w.1 = w' → ∃ ψ ∈ W (RR fr.e X (πB hD')) w r, pZ X _ hZ'.1 ∘ₗ ψ ≠ 0) ∧
      (w.1 ≠ w' → ∃ ψ ∈ W (RR fr.e X (πB hD')) w r, pZ X _ hZ.1 ∘ₗ ψ ≠ 0) := fun w => by
    by_cases x : w.1 = w'
    · subst x
      have u := up1 c y h' a' nt s' l' j'
      exact ⟨_, _, _, u.1, u.2.2 P t b, fun _ => c.toW h' a' l', fun x => (x rfl).elim⟩
    · obtain ⟨π, s, d, r, l, j⟩ := l w.1 w.2
      have u := up1 c y h a nt s l j
      exact ⟨_, _, _, u.1, u.2.2 P t b, fun z => (x z).elim, fun _ => c.toW h a l⟩
  choose d r π ld iso f1 f2 using F
  obtain ⟨u, hu⟩ := exists_ne (⟨w', hw'⟩ : S)
  have := uq hZ hZ' hu (kk c y nt t b ld iso) (f1 ⟨w', hw'⟩ rfl) (f2 u fun z => hu (Subtype.ext z))
  rw [← back_fwd (cuspidalL2Space_closed_invariant hD') (fun _ a => h.1.1 a) h.1, this, back_fwd _ (fun _ a => h'.1.1 a) h'.1]
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
