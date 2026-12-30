import Mathlib
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.FixedVectorProjection
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.FixedFieldOfComplex
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.SpaceOfForms
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.MatrixFrames
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Steinberg.JacquetFiltration
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.InertExponentBound
import Gln.Functoriality.SmallRank.PadicGroups.Characters.SupercuspidalCoefficients
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.NonSplitPlaces
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.LocalConsequences
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.ConjugateSelfDualWeight
section
open scoped Matrix Classical
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UClSd
section pc
variable {G Γ D : Type} [Group G] [Group Γ] [Fintype D] [DecidableEq D] (r : Γ →* G) (R : Γ →* Matrix D D ℂ)
def pc (F : G → D → ℂ) (g : G) : D → ℂ := ∑ᶠ γ : Γ, R γ⁻¹ *ᵥ F (r γ * g)
def PointwiseFiniteTranslates (F : G → D → ℂ) : Prop := ∀ g, {γ : Γ | F (r γ * g) ≠ 0}.Finite
variable {r R} {F F' : G → D → ℂ}
theorem PointwiseFiniteTranslates.sup (h : PointwiseFiniteTranslates r F) (g) : (Function.support fun γ : Γ => R γ⁻¹ *ᵥ F (r γ * g)).Finite :=
  (h g).subset fun γ hγ e => hγ (by simp only [e, Matrix.mulVec_zero])
theorem poincare_series_left_mul (h : PointwiseFiniteTranslates r F) (δ : Γ) (g : G) : pc r R F (r δ * g) = R δ *ᵥ pc r R F g := by
  have e : pc r R F (r δ * g) = ∑ᶠ γ : Γ, R δ *ᵥ (R γ⁻¹ *ᵥ F (r γ * g)) := by
    rw [pc, ← finsum_comp_equiv (Equiv.mulRight δ⁻¹)]
    refine finsum_congr fun γ => ?_
    show R (γ * δ⁻¹)⁻¹ *ᵥ F (r (γ * δ⁻¹) * (r δ * g)) = R δ *ᵥ (R γ⁻¹ *ᵥ F (r γ * g))
    have a : r (γ * δ⁻¹) * (r δ * g) = r γ * g := by rw [map_mul, map_inv]; group
    have b : (γ * δ⁻¹)⁻¹ = δ * γ⁻¹ := by group
    rw [a, b, map_mul, Matrix.mulVec_mulVec]
  rw [e, pc]
  exact (map_finsum (Matrix.mulVecLin (R δ)) (PointwiseFiniteTranslates.sup (R := R) h g)).symm
theorem poincareSeries_add (h : PointwiseFiniteTranslates r F) (h' : PointwiseFiniteTranslates r F') : pc r R (F + F') = pc r R F + pc r R F' := funext fun g => by
  simp only [pc, Pi.add_apply, Matrix.mulVec_add]
  exact finsum_add_distrib (h.sup g) (h'.sup g)
theorem poincareSeries_smul (c : ℂ) (h : PointwiseFiniteTranslates r F) : pc r R (c • F) = c • pc r R F := funext fun g => by
  simp only [pc, Pi.smul_apply, Matrix.mulVec_smul]
  exact (smul_finsum' c (h.sup g)).symm
theorem poincare_series_right_translate (u : G) (g : G) : pc r R (fun x => F (x * u)) g = pc r R F (g * u) := by
  simp only [pc, mul_assoc]
theorem poincareSeries_apply_one (h : ∀ γ : Γ, γ ≠ 1 → F (r γ) = 0) : pc r R F 1 = F 1 := by
  rw [pc, finsum_eq_single _ 1 fun γ hγ => by simp [h γ hγ]]
  simp
end pc
section cvs
open SymplecticTransfer.LB
variable {G L Y : Type} [Group G] [Group L] (M : Rp G) (s : L →* G) [AddCommGroup Y] [Module ℂ Y]
theorem translate_mem_coinvariantKer_of_jacquet_zero {σ : Representation ℂ L Y} (X : G →* L) (pj : ∀ a, X (s a) = a)
    (comm : ∀ a b, X b = 1 → s a * b = b * s a) (d : L →* Multiplicative ℤ) (t : L) (ht : d t = .ofAdd 1)
    {U : Subgroup L} (hU : ∀ a ∈ U, d a = 1) (nU : ∀ (k : ℤ), ∀ a ∈ U, t ^ k * a * (t ^ k)⁻¹ ∈ U) (p : Y →ₗ[ℂ] M.Y)
    (hp : ∀ b, d b = 1 → ∀ y, M.π (s b) (p y) = p (σ b y)) (hc : ∀ y, y ∈ cv σ U) (g : G) (y : Y) :
    M.π g (p y) ∈ cv (M.π.comp s) U := by
  have h1 : ∀ y, p y ∈ cv (M.π.comp s) U := fun y => by
    refine coinvariantsKer_le₂ (S := (cv (M.π.comp s) U).comap p) (fun a ha ξ => ?_) (hc y)
    show p (σ a ξ - ξ) ∈ cv (M.π.comp s) U
    rw [map_sub, ← hp a (hU a ha)]
    exact action_sub_mem_coinvariantsKer ha _
  set x := X g
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d x = d (t ^ k) := ⟨(d x).toAdd, by
    rw [map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl⟩
  set b := (t ^ k)⁻¹ * x
  have hb : d b = 1 := by simp [b, hk]
  set g' := g * (s x)⁻¹
  have hg' : X g' = 1 := by simp [g', pj, x]
  have e : g = g' * s (t ^ k) * s b := by
    simp only [g', b, mul_assoc, ← map_mul, mul_inv_cancel_left, map_inv, inv_mul_cancel, mul_one]
  have c2 : ∀ a z, M.π g' (M.π (s a) z) = M.π (s a) (M.π g' z) := fun a z => by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, comm a g' hg']
  rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp b hb]
  have h2 : M.π (s (t ^ k)) (p (σ b y)) ∈ cv (M.π.comp s) U := action_mem_coinvariantsKer_of_conj (π := M.π.comp s) (nU k) (h1 _)
  refine coinvariantsKer_le₂ (S := (cv (M.π.comp s) U).comap (M.π g')) (fun a ha ξ => ?_) h2
  show M.π g' (M.π (s a) ξ - ξ) ∈ cv (M.π.comp s) U
  rw [map_sub, c2]
  exact action_sub_mem_coinvariantsKer (π := M.π.comp s) ha _
end cvs
end UnitaryBaseChange.UClSd
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UClSd
open LocB (jG pG)
open MatrixAlgebraFrames (hU)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
instance isModuleTopology_localAlgebra (w : Pl E) : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
variable {w : Pl E} (hc : cP w ≠ w) (hw : w ∉ Z.SB)
def gH : (LocalisedAlgebra 𝔅 w)ˣ ≃ₜ* GLv (Fin (2 * n + 1)) w := hU (Z.ψ w hw)
theorem gH_eq (x : (LocalisedAlgebra 𝔅 w)ˣ) : gH Z hw x = Z.gl hw x := rfl
def sX : GLv (Fin (2 * n + 1)) w →* FiniteAdelicUnitaryGroup₃ E 𝔅 := (jG Z w hc).comp (gH Z hw).symm.toMulEquiv.toMonoidHom
def xG : FiniteAdelicUnitaryGroup₃ E 𝔅 →* GLv (Fin (2 * n + 1)) w := (Z.gl hw).comp (pG w)
theorem sX_eq_jG_symm (a) : sX Z hc hw a = jG Z w hc ((gH Z hw).symm a) := rfl
theorem xG_eq_gH_prW (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : xG Z hw g = gH Z hw (prW w g.1) := rfl
theorem component_splitSection (a) : prW w (sX Z hc hw a).1 = (gH Z hw).symm a := LocB.localProj_splitEmbedding Z hc _
theorem component_splitSection_of_ne (a) {u} (h1 : u ≠ w) (h2 : u ≠ cP w) : prW u (sX Z hc hw a).1 = 1 := LocB.localProj_splitEmbedding_of_ne Z hc _ u h1 h2
theorem xG_sX_eq_self (a) : xG Z hw (sX Z hc hw a) = a := by
  rw [xG_eq_gH_prW, component_splitSection]; exact (gH Z hw).apply_symm_apply a
theorem component_eq_symm_splitProjection (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : prW w g.1 = (gH Z hw).symm (xG Z hw g) := ((gH Z hw).symm_apply_apply _).symm
theorem sX_mul_comm_of_xG_eq_one (a) (b : FiniteAdelicUnitaryGroup₃ E 𝔅) (h : xG Z hw b = 1) : sX Z hc hw a * b = b * sX Z hc hw a :=
  (LocB.localSplitting_unitary_split Z hc).comm _ b (by
    have : pG w b = prW w b.1 := rfl
    rw [this, component_eq_symm_splitProjection Z hw, h, map_one])
theorem continuous_splitSection : Continuous (sX Z hc hw) := (LocB.localSplitting_unitary_split Z hc).c1.comp (gH Z hw).symm.continuous
include hc in
theorem continuous_splitProjection : Continuous (xG Z hw) := (gH Z hw).continuous.comp (LocB.localSplitting_unitary_split Z hc).cp
structure IsLevelMaximalAtPair (J : ∀ u : Pl E, Subgroup (LocalisedAlgebra 𝔅 u)ˣ) : Prop where
  op : ∀ u, IsOpen (J u : Set (LocalisedAlgebra 𝔅 u)ˣ) ∧ J u ≤ Z.K u
  ae : ∀ᶠ u in Filter.cofinite, J u = Z.K u
  w1 : J w = Z.K w
  w2 : J (cP w) = Z.K (cP w)
def U0 (J : ∀ u : Pl E, Subgroup (LocalisedAlgebra 𝔅 u)ˣ) : Subgroup (FiniteAdelicUnits₃ E 𝔅) := ⨅ u, (J u).comap (prW u)
theorem mem_U0 {J : ∀ u : Pl E, Subgroup (LocalisedAlgebra 𝔅 u)ˣ} {x : FiniteAdelicUnits₃ E 𝔅} : x ∈ U0 J ↔ ∀ u, prW u x ∈ J u := by
  simp [U0, Subgroup.mem_iInf]
variable {Z}
theorem IsLevelMaximalAtPair.open {J} (h : IsLevelMaximalAtPair Z (w := w) J) : IsOpen (U0 J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
  have := (Z.lev J h.op h.ae).1
  convert this using 1
  exact Set.ext fun x => mem_U0
theorem IsLevelMaximalAtPair.cpt {J} (h : IsLevelMaximalAtPair Z (w := w) J) : IsCompact (U0 J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
  have := (Z.lev J h.op h.ae).2
  convert this using 1
  exact Set.ext fun x => mem_U0
variable (w) in
def LevelAwayFromPair (J : ∀ u : Pl E, Subgroup (LocalisedAlgebra 𝔅 u)ˣ) : Set (FiniteAdelicUnitaryGroup₃ E 𝔅) := {g | ∀ u, u ≠ w → u ≠ cP w → prW u g.1 ∈ J u}
variable (Z)
include hc in
theorem cpt_supp {J} (hJ : IsLevelMaximalAtPair Z (w := w) J) {Ω : Set (GLv (Fin (2 * n + 1)) w)} (hΩ : IsCompact Ω) :
    ∃ Q : Set (FiniteAdelicUnits₃ E 𝔅), IsCompact Q ∧ ∀ h : FiniteAdelicUnitaryGroup₃ E 𝔅, h ∈ LevelAwayFromPair w J → xG Z hw h ∈ Ω → h.1 ∈ Q := by
  let K' : Subgroup (GLv (Fin (2 * n + 1)) w) := (Z.K w).comap (gH Z hw).symm.toMulEquiv.toMonoidHom
  have oK : IsOpen (K' : Set (GLv (Fin (2 * n + 1)) w)) := (Z.K_open w).preimage (gH Z hw).symm.continuous
  obtain ⟨t, -, ht⟩ := hΩ.elim_nhds_subcover (fun a => (fun x => a * x) '' (K' : Set (GLv (Fin (2 * n + 1)) w)))
    fun a _ => (isOpenMap_mul_left a _ oK).mem_nhds ⟨1, one_mem _, mul_one a⟩
  refine ⟨⋃ a ∈ t, (fun x => (sX Z hc hw a).1 * x) '' (U0 J : Set (FiniteAdelicUnits₃ E 𝔅)),
    t.isCompact_biUnion fun a _ => hJ.cpt.image (continuous_const.mul continuous_id), fun h hS hx => ?_⟩
  obtain ⟨a, ha, x, hxK, e⟩ := Set.mem_iUnion₂.1 (ht hx)
  let c : FiniteAdelicUnitaryGroup₃ E 𝔅 := (sX Z hc hw a)⁻¹ * h
  have hcx : xG Z hw c = x := by
    simp only [c, map_mul, map_inv, xG_sX_eq_self, ← e, inv_mul_cancel_left]
  have m1 : prW w c.1 ∈ Z.K w := by rw [component_eq_symm_splitProjection Z hw, hcx]; exact hxK
  have ec : star c.1 = c.1⁻¹ := eq_inv_of_mul_eq_one_left c.2
  refine Set.mem_iUnion₂.2 ⟨a, ha, c.1, mem_U0.2 fun u => ?_, ?_⟩
  · by_cases e1 : u = w
    · subst e1; rw [hJ.w1]; exact m1
    by_cases e2 : u = cP w
    · subst e2; rw [hJ.w2]
      have := Z.K_star w c.1 m1
      rwa [ec, map_inv, inv_mem_iff] at this
    · have : c.1 = (sX Z hc hw a).1⁻¹ * h.1 := rfl
      rw [this, map_mul, map_inv, component_splitSection_of_ne Z hc hw a e1 e2, inv_one, one_mul]
      exact hS u e1 e2
  · show (sX Z hc hw a).1 * ((sX Z hc hw a).1⁻¹ * h.1) = h.1
    rw [mul_inv_cancel_left]
end UnitaryBaseChange.UClSd
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (fW)
open SimpleTraceFormula.SupercuspidalOrbitalVanishing (vd vdMonoidHom)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UClSd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
def BoundedRationalElements (A : Arc (E := E) 𝔅 (2 * n + 1)) : Prop := ∀ (Q : Set (FiniteAdelicAlgebra E 𝔅)) (c : ℝ), IsCompact Q →
    {b : 𝔅 | (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b ∈ Q ∧ ∀ i a a', ‖A.ψ i b a a'‖ ≤ c}.Finite
theorem fin_rat {A : Arc (E := E) 𝔅 (2 * n + 1)} (hs : ∀ i p, A.sg i p = 1) (hN : BoundedRationalElements A) {Q : Set (FiniteAdelicUnits₃ E 𝔅)}
    (hQ : IsCompact Q) : {γ : UnitarySubgroupOfUnits 𝔅 | (rationalUnitaryInclusion (E := E) γ).1 ∈ Q}.Finite := by
  have h := hN (Units.val '' Q) 1 (hQ.image Units.continuous_val)
  refine Set.Finite.of_finite_image (f := fun γ : UnitarySubgroupOfUnits 𝔅 => γ.1.val) (h.subset ?_) ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨⟨_, hγ, rfl⟩, fun i a a' => ?_⟩
    have e : A.ψ i γ.1.val ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := Matrix.mem_unitaryGroup_iff'.2 (by
      have : star γ.1.val * γ.1.val = 1 := congrArg Units.val γ.2
      have ps : A.ψ i (star γ.1.val) = (A.ψ i γ.1.val)ᴴ := by
        have d : Matrix.diagonal (fun a => ((A.sg i a : ℤ) : ℂ)) = 1 := by simp [hs]
        rw [A.adj, d, one_mul, mul_one]
      rw [Matrix.star_eq_conjTranspose, ← ps, ← map_mul, this, map_one])
    exact entry_norm_bound_of_unitary e a a'
  · exact fun a _ b _ e => Subtype.ext (Units.ext e)
theorem component_rational_ne (u : Pl E) {γ : UnitarySubgroupOfUnits 𝔅} (h : prW u (rationalUnitaryInclusion (E := E) γ).1 = 1) : γ = 1 := by
  have e : (prW u (rationalUnitaryInclusion (E := E) γ).1).val = (1 : Fv E u) ⊗ₜ[E] γ.1.val := by
    show Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev u) (AlgHom.id E 𝔅) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] γ.1.val) = _
    simp
  rw [h] at e
  refine Subtype.ext (Units.ext ?_)
  exact Algebra.TensorProduct.includeRight_injective (R := E) (A := Fv E u) (B := 𝔅)
    (algebraMap E (Fv E u)).injective (e.symm.trans rfl)
theorem vdMonoidHom_eq_one_iff {w : Pl E} {m : ℕ} {x : GLv (Fin m) w} : vdMonoidHom x = 1 ↔ vd x = 0 := Iff.rfl
variable (Z : Fr E n 𝔅) {w : Pl E} (hc : cP w ≠ w) (hw : w ∉ Z.SB)
section ff
variable (σ : Rp (GLv (Fin (2 * n + 1)) w)) (l : σ.Y →ₗ[ℂ] ℂ) (J : ∀ u : Pl E, Subgroup (LocalisedAlgebra 𝔅 u)ˣ) {D : Type} (v : D → ℂ)
def TruncatedMatrixCoefficient (y : σ.Y) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : D → ℂ :=
  if vdMonoidHom (xG Z hw g) = 1 ∧ g ∈ LevelAwayFromPair w J then l (σ.π (xG Z hw g) y) • v else 0
theorem truncatedMatrixCoefficient_add (y y' : σ.Y) : TruncatedMatrixCoefficient Z hw σ l J v (y + y') = TruncatedMatrixCoefficient Z hw σ l J v y + TruncatedMatrixCoefficient Z hw σ l J v y' := funext fun g => by
  simp only [TruncatedMatrixCoefficient, Pi.add_apply]
  split_ifs <;> simp [add_smul]
theorem FF_map_smul (c : ℂ) (y : σ.Y) : TruncatedMatrixCoefficient Z hw σ l J v (c • y) = c • TruncatedMatrixCoefficient Z hw σ l J v y := funext fun g => by
  simp only [TruncatedMatrixCoefficient, Pi.smul_apply]
  split_ifs <;> simp [mul_smul]
theorem truncatedMatrixCoefficient_translate (y : σ.Y) (b) (hb : vdMonoidHom b = 1) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) :
    TruncatedMatrixCoefficient Z hw σ l J v y (g * sX Z hc hw b) = TruncatedMatrixCoefficient Z hw σ l J v (σ.π b y) g := by
  have e : xG Z hw (g * sX Z hc hw b) = xG Z hw g * b := by rw [map_mul, xG_sX_eq_self]
  have s : g * sX Z hc hw b ∈ LevelAwayFromPair w J ↔ g ∈ LevelAwayFromPair w J := forall_congr' fun u => forall_congr' fun h1 => forall_congr' fun h2 => by
    have : (g * sX Z hc hw b).1 = g.1 * (sX Z hc hw b).1 := rfl
    rw [this, map_mul, component_splitSection_of_ne Z hc hw b h1 h2, mul_one]
  simp only [TruncatedMatrixCoefficient, e, s, map_mul, hb, mul_one, Module.End.mul_apply]
include hc in
theorem truncatedMatrixCoefficient_right_invariant (hJ : IsLevelMaximalAtPair Z (w := w) J) (hσ : SymplecticTransfer.Smooth σ.π) (y : σ.Y) : ∃ U : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅), IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧
    ∀ u ∈ U, ∀ g, TruncatedMatrixCoefficient Z hw σ l J v y (g * u) = TruncatedMatrixCoefficient Z hw σ l J v y g := by
  let O : Subgroup (GLv (Fin (2 * n + 1)) w) :=
    { carrier := {x | σ.π x y = y ∧ vdMonoidHom x = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, Module.End.mul_apply, hb.1, ha.1], by rw [map_mul, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨by
        conv_lhs => rw [← ha.1]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl, by rw [map_inv, ha.2, inv_one]⟩ }
  have oO : IsOpen (O : Set (GLv (Fin (2 * n + 1)) w)) := by
    have h2 : IsOpen {x : GLv (Fin (2 * n + 1)) w | vdMonoidHom x = 1} := by
      have := SimpleTraceFormula.SupercuspidalOrbitalVanishing.isLocallyConstant_detValuation (v := w) (n := 2 * n + 1) |>.isOpen_fiber 0
      exact this
    exact (hσ y).inter h2
  refine ⟨O.comap (xG Z hw) ⊓ (U0 J).comap (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅)).subtype,
    (oO.preimage (continuous_splitProjection Z hc hw)).inter (hJ.open.preimage continuous_subtype_val), fun u hu g => ?_⟩
  obtain ⟨⟨a, b⟩, h2⟩ := hu
  have h2 : u.1 ∈ U0 J := h2
  have e : xG Z hw (g * u) = xG Z hw g * xG Z hw u := map_mul _ _ _
  have s : g * u ∈ LevelAwayFromPair w J ↔ g ∈ LevelAwayFromPair w J := forall_congr' fun x => forall_congr' fun h1 => forall_congr' fun h2' => by
    have : (g * u).1 = g.1 * u.1 := rfl
    rw [this, map_mul]
    exact Subgroup.mul_mem_cancel_right _ (mem_U0.1 h2 x)
  simp only [TruncatedMatrixCoefficient, e, s, map_mul, b, mul_one, Module.End.mul_apply, a]
variable {σ l J}
theorem exists_isCompact_support_FF {y : σ.Y} (hy : HasCompactSupport (fW σ l y)) : ∃ Ω : Set (GLv (Fin (2 * n + 1)) w), IsCompact Ω ∧
    ∀ g, TruncatedMatrixCoefficient Z hw σ l J v y g ≠ 0 → g ∈ LevelAwayFromPair w J ∧ xG Z hw g ∈ Ω := by
  refine ⟨Inv.inv '' tsupport (fW σ l y), IsCompact.image hy continuous_inv, fun g hg => ?_⟩
  simp only [TruncatedMatrixCoefficient] at hg
  split_ifs at hg with c
  · refine ⟨c.2, (xG Z hw g)⁻¹, subset_tsupport _ ?_, inv_inv _⟩
    have h0 : vd (xG Z hw g) = 0 := vdMonoidHom_eq_one_iff.1 c.1
    have m : (xG Z hw g)⁻¹ ∈ SimpleTraceFormula.GLUniformizerDomain w (2 * n + 1) := (SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff (by omega)).2 (by
      rw [SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_inv, h0]; simp)
    show fW σ l y _ ≠ 0
    rw [fW, if_pos m, inv_inv]
    intro e
    simp [e] at hg
  · exact absurd rfl hg
variable {A : Arc (E := E) 𝔅 (2 * n + 1)}
include hc in
theorem FF_fs_of_sign_eq_one (hs : ∀ i p, A.sg i p = 1) (hN : BoundedRationalElements A) (hJ : IsLevelMaximalAtPair Z (w := w) J) {y : σ.Y} (hy : HasCompactSupport (fW σ l y)) :
    PointwiseFiniteTranslates (rationalUnitaryInclusion (E := E) (𝔅 := 𝔅)) (TruncatedMatrixCoefficient Z hw σ l J v y) := fun g => by
  obtain ⟨Ω, cΩ, hΩ⟩ := exists_isCompact_support_FF Z hw (J := J) v hy
  obtain ⟨Q, cQ, hQ⟩ := cpt_supp Z hc hw hJ cΩ
  refine (fin_rat hs hN (cQ.image (continuous_id.mul (continuous_const (y := g.1⁻¹))))).subset fun γ hγ => ?_
  obtain ⟨a, b⟩ := hΩ _ hγ
  exact ⟨_, hQ _ a b, by simp⟩
end ff
end UnitaryBaseChange.UClSd
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (fW)
open SimpleTraceFormula.SupercuspidalOrbitalVanishing (vd vdMonoidHom)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UClSd
theorem lift_lin {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    (i : A →ₗ[ℂ] B) (hi : Function.Injective i) (P : C →ₗ[ℂ] B) (h : ∀ c, P c ∈ LinearMap.range i) :
    ∃ p : C →ₗ[ℂ] A, ∀ c, i (p c) = P c := by
  refine ⟨(LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ P.codRestrict _ h, fun c => ?_⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply ⟨P c, h c⟩)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (Z : Fr E n 𝔅) {w : Pl E} (hc : cP w ≠ w) (hw : w ∉ Z.SB) {A : Arc (E := E) 𝔅 (2 * n + 1)}
  {σ : Rp (GLv (Fin (2 * n + 1)) w)} {lf : σ.Y →ₗ[ℂ] ℂ}
include hc in
theorem exP (hs : ∀ i p, A.sg i p = 1) (hN : BoundedRationalElements A) {J} (hJ : IsLevelMaximalAtPair Z (w := w) J) (l : AlgebraicWeight A) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅))
    (ι : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)) (hA : IsAlgebraicAutomorphicSpace l M ι) (hσ : SymplecticTransfer.Smooth σ.π)
    (hy : ∀ y, HasCompactSupport (fW σ lf y)) (v : (∀ i, Fin (l.d i)) → ℂ) :
    ∃ p : σ.Y →ₗ[ℂ] M.Y, (∀ y, ι (p y) = pc (rationalUnitaryInclusion (E := E)) l.ρ (TruncatedMatrixCoefficient Z hw σ lf J v y)) ∧
      ∀ b, vdMonoidHom b = 1 → ∀ y, M.π (sX Z hc hw b) (p y) = p (σ.π b y) := by
  have fs := fun y => FF_fs_of_sign_eq_one Z hc hw (J := J) v hs hN hJ (hy y)
  let P : σ.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ) :=
    { toFun := fun y => pc (rationalUnitaryInclusion (E := E)) l.ρ (TruncatedMatrixCoefficient Z hw σ lf J v y)
      map_add' := fun y y' => by rw [truncatedMatrixCoefficient_add, poincareSeries_add (fs y) (fs y')]
      map_smul' := fun c y => by rw [FF_map_smul, poincareSeries_smul c (fs y)]; rfl }
  obtain ⟨p, hp⟩ := lift_lin ι hA.1 P fun y => (hA.2.1 _).2 ⟨fun γ g => poincare_series_left_mul (fs y) γ g, by
    obtain ⟨U, oU, hU⟩ := truncatedMatrixCoefficient_right_invariant Z hc hw σ lf J v hJ hσ y
    refine ⟨U, oU, fun u hu g => ?_⟩
    show pc _ _ _ (g * u) = pc _ _ _ g
    rw [← poincare_series_right_translate]
    congr 1
    exact funext fun x => hU u hu x⟩
  refine ⟨p, hp, fun b hb y => hA.1 (funext fun g => ?_)⟩
  rw [hA.2.2, hp, hp]
  show pc _ _ _ (g * sX Z hc hw b) = pc _ _ _ g
  rw [← poincare_series_right_translate]
  congr 1
  exact funext fun x => truncatedMatrixCoefficient_translate Z hc hw σ lf J v y b hb x
include hc in
theorem exJ (hs : ∀ i p, A.sg i p = 1) (hN : BoundedRationalElements A) {y0 : σ.Y} (hy0 : HasCompactSupport (fW σ lf y0)) {D : Type} (v : D → ℂ) :
    ∃ J, IsLevelMaximalAtPair Z (w := w) J ∧ ∀ γ : UnitarySubgroupOfUnits 𝔅, γ ≠ 1 → TruncatedMatrixCoefficient Z hw σ lf J v y0 (rationalUnitaryInclusion (E := E) γ) = 0 := by
  have hK : IsLevelMaximalAtPair Z (w := w) Z.K := ⟨fun u => ⟨Z.K_open u, le_rfl⟩, .of_forall fun _ => rfl, rfl, rfl⟩
  have fs := FF_fs_of_sign_eq_one Z hc hw (J := Z.K) v hs hN hK hy0 1
  simp only [mul_one] at fs
  obtain ⟨u0, hu0⟩ := Infinite.exists_notMem_finset ({w, cP w} ∪ Z.SB)
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu0
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu0
  let T : Set (GLv (Fin (2 * n + 1)) u0) := (fun γ : UnitarySubgroupOfUnits 𝔅 => gH Z h3 (prW u0 (rationalUnitaryInclusion (E := E) γ).1)) ''
    ({γ : UnitarySubgroupOfUnits 𝔅 | TruncatedMatrixCoefficient Z hw σ lf Z.K v y0 (rationalUnitaryInclusion (E := E) γ) ≠ 0} \ {1})
  have t2 : T1Space (GLv (Fin (2 * n + 1)) u0) := @T2Space.t1Space _ _ (@SimpleTraceFormula.LG.toT2Space _ _ _ (borel _) SimpleTraceFormula.gl_borel)
  have fT : T.Finite := (fs.subset Set.sdiff_subset).image _
  have n1 : (1 : GLv (Fin (2 * n + 1)) u0) ∉ T := by
    rintro ⟨γ, ⟨-, hγ⟩, e⟩
    exact hγ (component_rational_ne u0 ((map_eq_one_iff (gH Z h3) (gH Z h3).injective).1 e))
  obtain ⟨J', oJ, -, sJ⟩ := SimpleTraceFormula.lGrp_GLv (n := 2 * n + 1) (v := u0) Tᶜ (fT.isClosed.isOpen_compl.mem_nhds n1)
  let J1 : Subgroup (LocalisedAlgebra 𝔅 u0)ˣ := J'.comap (gH Z h3).toMulEquiv.toMonoidHom ⊓ Z.K u0
  have oJ1 : IsOpen (J1 : Set (LocalisedAlgebra 𝔅 u0)ˣ) := (oJ.preimage (gH Z h3).continuous).inter (Z.K_open u0)
  have le : ∀ u, Function.update Z.K u0 J1 u ≤ Z.K u := fun u => by
    by_cases e : u = u0
    · subst e; rw [Function.update_self]; exact inf_le_right
    · rw [Function.update_of_ne e]
  refine ⟨Function.update Z.K u0 J1, ⟨fun u => ⟨?_, le u⟩, ?_, Function.update_of_ne (Ne.symm h1) _ _, Function.update_of_ne (Ne.symm h2) _ _⟩,
    fun γ hγ => ?_⟩
  · by_cases e : u = u0
    · subst e; rw [Function.update_self]; exact oJ1
    · rw [Function.update_of_ne e]; exact Z.K_open u
  · filter_upwards [(Set.finite_singleton u0).compl_mem_cofinite] with u hu
    exact Function.update_of_ne hu _ _
  · by_contra h
    simp only [TruncatedMatrixCoefficient] at h
    split_ifs at h with c
    · have cK : rationalUnitaryInclusion (E := E) γ ∈ LevelAwayFromPair w Z.K := fun u a b => le u (c.2 u a b)
      have m : TruncatedMatrixCoefficient Z hw σ lf Z.K v y0 (rationalUnitaryInclusion (E := E) γ) ≠ 0 := by
        simp only [TruncatedMatrixCoefficient, if_pos (And.intro c.1 cK)]; exact h
      have m2 := c.2 u0 h1 h2
      rw [Function.update_self] at m2
      exact sJ m2.1 ⟨γ, ⟨m, hγ⟩, rfl⟩
    · exact h rfl
end UnitaryBaseChange.UClSd
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (fW)
open SimpleTraceFormula.SupercuspidalOrbitalVanishing (vd vdMonoidHom)
open SymplecticTransfer.LB (cv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UClSd
section tor
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}
def dgH : (Fin m → (Fv F w)ˣ) →* GLv (Fin m) w where
  toFun := SymplecticTransfer.dg
  map_one' := Units.ext (by simp [SymplecticTransfer.dg])
  map_mul' a b := Units.ext (by simp [SymplecticTransfer.dg, Matrix.diagonal_mul_diagonal])
theorem diagonal_conj_mem_radical (wt : Fin m → ℤ) (τ : Fin m → (Fv F w)ˣ) (a) (ha : a ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv F w)) :
    dgH τ * a * (dgH τ)⁻¹ ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv F w) := by
  have e : (dgH τ)⁻¹ = dgH τ⁻¹ := (map_inv _ _).symm
  rw [e]
  refine SymplecticTransfer.mem_unipotentRadicalGL.2 fun i j h => ?_
  have r := SymplecticTransfer.mem_unipotentRadicalGL.1 ha i j h
  have : (dgH τ * a * dgH τ⁻¹).val i j = (τ i).val * a.val i j * ((τ j)⁻¹).val := by
    simp [dgH, SymplecticTransfer.dg, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [this, r]
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.one_apply_ne e]
def tt (w : Pl F) (a : Fin m) : GLv (Fin m) w := dgH fun i => if i = a then SymplecticTransfer.unif w else 1
theorem vdMonoidHom_uniformizerDiagonal (a : Fin m) : vdMonoidHom (tt w a) = .ofAdd 1 := by
  refine congrArg Multiplicative.ofAdd (SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_eq_iff.2 ?_)
  have : (tt w a).val.det = (SymplecticTransfer.unif w).val := by
    simp [tt, dgH, SymplecticTransfer.dg, Matrix.det_diagonal, apply_ite Units.val, Finset.prod_ite_eq']
  rw [this, SymplecticTransfer.norm_unif, zpow_neg_one]
theorem tt_norm (wt : Fin m → ℤ) (a : Fin m) (k : ℤ) (u) (hu : u ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv F w)) :
    tt w a ^ k * u * (tt w a ^ k)⁻¹ ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv F w) := by
  rw [tt, ← map_zpow]
  exact diagonal_conj_mem_radical wt _ u hu
theorem vdMonoidHom_eq_one_of_mem_radical (wt : Fin m → ℤ) (u) (hu : u ∈ SymplecticTransfer.unipotentRadicalGL wt (Fv F w)) : vdMonoidHom u = 1 :=
  show vd u = 0 from SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_eq_iff.2 (by rw [(SymplecticTransfer.mem_unipotentRadicalGL.1 hu).det]; simp)
end tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (Z : Fr E n 𝔅) {w : Pl E} (hc : cP w ≠ w) (hw : w ∉ Z.SB)
def toL (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) : Rp (GLv (Fin (2 * n + 1)) w) := ⟨ρ.Y, ρ.π.comp (gH Z hw).symm.toMulEquiv.toMonoidHom⟩
theorem pull_toL (ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ) : Z.pull hw (toL Z hw ρ) = ρ := by
  cases ρ with
  | mk Y π =>
    have e : (MonoidHom.comp π (gH Z hw).symm.toMulEquiv.toMonoidHom).comp (Z.gl hw) = π := MonoidHom.ext fun x => by
      show π ((gH Z hw).symm (gH Z hw x)) = π x
      rw [ContinuousMulEquiv.symm_apply_apply]
    exact congrArg (fun f => (⟨Y, f⟩ : Rp (LocalisedAlgebra 𝔅 w)ˣ)) e
include hc in
theorem sc_of {M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {N : Submodule ℂ M.Y} {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} (hM : SymplecticTransfer.Smooth M.π) (hρ : IsSplitLocalComponent₂ M N w ρ)
    (h : ∀ (c : Fin (2 * n + 1)), (∃ b, c < b) → N ≤ cv (M.π.comp (sX Z hc hw))
      (SymplecticTransfer.unipotentRadicalGL (fun a => if a ≤ c then 1 else 0) (Fv E w))) : AutomorphicRepresentationsGL.SC (toL Z hw ρ) := by
  obtain ⟨sm, ir, j, j0, jN, jh⟩ := (LocB.localComponent_unitary_iff_occurs Z M N hc ρ).1 hρ
  have sm' : SymplecticTransfer.Smooth (toL Z hw ρ).π := fun ξ => (sm ξ).preimage (gH Z hw).symm.continuous
  have sτ : SymplecticTransfer.Smooth (M.π.comp (sX Z hc hw)) := fun ξ => (hM ξ).preimage (continuous_splitSection Z hc hw)
  have ji : Function.Injective j := by
    rcases ir.2 (LinearMap.ker j) (fun h ξ hξ => by
      have : j ξ = 0 := hξ
      show j _ = 0
      rw [jh, this, map_zero]) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (LinearMap.ker_eq_top.1 e) j0
  refine ⟨by omega, ⟨sm', ir.1, fun W hW => ir.2 W fun h ξ hξ => ?_⟩, fun c hb y => ?_⟩
  · have := hW (gH Z hw h) ξ hξ
    rwa [show (toL Z hw ρ).π (gH Z hw h) = ρ.π h from congrArg ρ.π ((gH Z hw).symm_apply_apply h)] at this
  · exact LocalHarmonicAnalysis.SquareIntegrableExponents.mem_coinvariantKernel_of_injective (LocalCoefficients.SteinbergJacquetFiltration.exh _) sm' sτ (T := j) (fun g x _ => jh _ x) ji (h c hb (jN y))
theorem seed0 (hS : Soft) (hL : LocalComponentProperty) : ClozelConjugateForm.ExistsSupercuspidalForm := by
  intro E _ _ n 𝔅 _ _ _ _ _ A Z q l M ι w σ hU h1 hs hA hM hc hσ
  have hw : w ∉ Z.SB := by rw [q.SB]; simp
  obtain ⟨-, -, -, -, -, -, -, -, -, hN⟩ := hS E 𝔅 (2 * n + 1) A (by omega)
  have lg : @SimpleTraceFormula.LG (GLv (Fin (2 * n + 1)) w) _ _ (borel _) := SimpleTraceFormula.gl_borel
  obtain ⟨lf, y0, sl, e1⟩ := @SimpleTraceFormula.SupercuspidalOrbitalVanishing.exists_smL_apply_eq_one _ _ _ (borel _) lg σ SimpleTraceFormula.lGrp_GLv hσ.2.1
  have cs : ∀ y, HasCompactSupport (fW σ lf y) := fun y =>
    (@SimpleTraceFormula.SupercuspidalOrbitalVanishing.IsCentralZpowersDomain.lcc_fw _ _ _ (borel _) lg _ _ σ lf (SimpleTraceFormula.SupercuspidalOrbitalVanishing.wd (by omega)) hσ.2.1.1 (SimpleTraceFormula.SupercuspidalOrbitalVanishing.cc hσ) sl y).2
  have nD : ∀ i, Nonempty (Fin (l.d i)) := fun i => by
    obtain ⟨x, hx, -⟩ := (l.hw i).2.2
    obtain ⟨a, -⟩ := Function.ne_iff.1 hx
    exact ⟨a⟩
  let d0 : ∀ i, Fin (l.d i) := fun i => (nD i).some
  let v : (∀ i, Fin (l.d i)) → ℂ := fun _ => 1
  obtain ⟨J, hJ, hγ⟩ := exJ Z hc hw hs hN (cs y0) v
  obtain ⟨p, hp, hb⟩ := exP Z hc hw hs hN hJ l M ι hA hσ.2.1.1 cs v
  have p0 : p y0 ≠ 0 := fun e => by
    have h1 : ι (p y0) 1 = lf y0 • v := by
      rw [hp, poincareSeries_apply_one hγ, TruncatedMatrixCoefficient, if_pos ⟨by simp, fun u _ _ => by simp⟩]
      simp
    rw [e, map_zero, e1, one_smul] at h1
    have := congrFun h1 d0
    simp [v] at this
  let P : Submodule ℂ M.Y := Submodule.span ℂ (Set.range fun x : FiniteAdelicUnitaryGroup₃ E 𝔅 × σ.Y => M.π x.1 (p x.2))
  have iP : UnitaryDescentAscent.IsInvariantSubmodule M P := fun g y hy => by
    refine (Submodule.span_le (p := P.comap (M.π g))).2 ?_ hy
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact Submodule.subset_span ⟨(g * x, y), by simp [Module.End.mul_apply]⟩
  have nP : P ≠ ⊥ := fun e => p0 ((Submodule.eq_bot_iff _).1 e _ (Submodule.subset_span ⟨(1, y0), by simp⟩))
  obtain ⟨N, hNP, hNi⟩ := (UnitaryDescentAscent.ss Sf.locallyProfinite_finAdelicUnitary hM).2 P iP nP
  obtain ⟨⟨ρ, hρ, -⟩, -⟩ := ((hL hS E n 𝔅 A Z hU h1).1 M N hM hNi).1 w hc
  refine ⟨N, hNi, fun w' hw' => ?_⟩
  obtain rfl : w = w' := (Finset.mem_singleton.1 hw').symm
  refine ⟨hw, toL Z hw ρ, sc_of Z hc hw hM.1 hρ fun c hb' => hNP.trans ((Submodule.span_le).2 ?_), by rwa [pull_toL]⟩
  rintro _ ⟨⟨g, y⟩, rfl⟩
  exact translate_mem_coinvariantKer_of_jacquet_zero M (sX Z hc hw) (xG Z hw) (xG_sX_eq_self Z hc hw) (sX_mul_comm_of_xG_eq_one Z hc hw) vdMonoidHom (tt w c) (vdMonoidHom_uniformizerDiagonal c) (vdMonoidHom_eq_one_of_mem_radical _)
    (fun k => tt_norm _ c k) p hb (fun y => hσ.2.2 c hb' y) g y
end UnitaryBaseChange.UClSd
namespace UnitaryBaseChange.ClozelConjugateForm
theorem seed : Soft → LocalComponentProperty → SimpleTraceFormula.SupercuspidalCoefficients → ExistsSupercuspidalForm := fun hS hL _ => UClSd.seed0 hS hL
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical WithZeroTopology
open NumberField Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP cL cO Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.DefiniteFrameBoxes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem exists_local_trace_one_norm_neg_one (unr : UnitaryLift.Unr E) {w : Pl E} (hw : cP w = w) :
    ∃ b x : Fv E w, b + cL hw b = 1 ∧ x * cL hw x = -1 ∧ ‖b‖ ≤ 1 ∧ ‖x‖ ≤ 1 := by
  let C := UnitaryLift.cA E
  let _ := DefiniteUnitaryGroup.placeCompletionStarRing C hw
  have hv : ∀ x : DefiniteUnitaryGroup.Ew E w, Valued.v (star x) = Valued.v x := DefiniteUnitaryGroup.valuation_localConj C hw
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨b₀, hb₀⟩ := unr w hw
  set b := algebraMap E (DefiniteUnitaryGroup.Ew E w) (b₀ : E)
  have hb : Valued.v b ≤ 1 := by rw [DefiniteUnitaryGroup.v_alg]; exact w.valuation_le_one b₀
  have hb' : Valued.v (star b - b) = 1 := by
    change Valued.v (DefiniteUnitaryGroup.cw C hw _ - _) = 1
    rw [DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star, ← map_sub, DefiniteUnitaryGroup.v_alg, hb₀]
  obtain ⟨β, hβ, hβ'⟩ := DefiniteUnitaryGroup.exists_beta hb hb'
  obtain ⟨t, ht⟩ := DefiniteUnitaryGroup.norm_onto hv hf (DefiniteUnitaryGroup.int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (DefiniteUnitaryGroup.continuous_localConj C hw) hb hb'
    (-1) (by rw [star_neg, star_one]) (by simp)
  have ht' : t * cL hw t = -1 := by rw [mul_comm]; exact ht
  have hn : ‖t‖ * ‖t‖ = 1 := by
    have := congrArg norm ht'
    rwa [norm_mul, UnitaryLift.norm_cL, norm_neg, norm_one] at this
  exact ⟨β, t, hβ, ht', Valued.toNormedField.norm_le_one_iff.2 hβ', by nlinarith [norm_nonneg t]⟩

theorem exists_family_trace_one_norm_neg_one (unr : UnitaryLift.Unr E) : ∃ b x : ∀ w : Pl E, Fv E w, ∀ w,
    b w + cL (AutomorphyLiftingStatement.cPl_cPl w) (b (cP w)) = 1 ∧ x w * cL (AutomorphyLiftingStatement.cPl_cPl w) (x (cP w)) = -1 ∧ ‖b w‖ ≤ 1 ∧ ‖x w‖ ≤ 1 := by
  have key := fun (w : Pl E) (hw : cP w = w) => exists_local_trace_one_norm_neg_one unr hw
  choose β t h1 h2 h3 h4 using key
  let r : Pl E → Pl E → Prop := WellOrderingRel
  let b : ∀ w : Pl E, Fv E w := fun w => if hw : cP w = w then β w hw else if r w (cP w) then 1 else 0
  let x : ∀ w : Pl E, Fv E w := fun w => if hw : cP w = w then t w hw else if r w (cP w) then 1 else -1
  refine ⟨b, x, fun w => ?_⟩
  by_cases hw : cP w = w
  · have e1 : ∀ (u : Pl E) (_ : u = w) (h : cP u = w), cL h (b u) = cL hw (b w) := by
      rintro u rfl h; rfl
    have e2 : ∀ (u : Pl E) (_ : u = w) (h : cP u = w), cL h (x u) = cL hw (x w) := by
      rintro u rfl h; rfl
    rw [e1 _ hw, e2 _ hw]
    have eb : b w = β w hw := dif_pos hw
    have ex : x w = t w hw := dif_pos hw
    rw [eb, ex]
    exact ⟨h1 w hw, h2 w hw, h3 w hw, h4 w hw⟩
  · have cc : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
    have hc : cP (cP w) ≠ cP w := by rw [cc]; exact fun h => hw h.symm
    have eb : b w = if r w (cP w) then 1 else 0 := dif_neg hw
    have ex : x w = if r w (cP w) then 1 else -1 := dif_neg hw
    have eb' : b (cP w) = if r (cP w) w then 1 else 0 := by
      show (if hw : cP (cP w) = cP w then _ else _) = _
      rw [dif_neg hc, cc]
    have ex' : x (cP w) = if r (cP w) w then 1 else -1 := by
      show (if hw : cP (cP w) = cP w then _ else _) = _
      rw [dif_neg hc, cc]
    rw [eb, ex, eb', ex']
    rcases trichotomous_of r w (cP w) with h | h | h
    · have h' : ¬ r (cP w) w := fun h' => asymm_of r h h'
      simp [h, h']
    · exact absurd h.symm hw
    · have h' : ¬ r w (cP w) := fun h' => asymm_of r h h'
      simp [h, h']

end UnitaryBaseChange.DefiniteFrameBoxes
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP cL cO Split)
open UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.DefiniteFrameBoxes

section gen
variable {A : Type} [CommRing A] {n : ℕ}

variable (n) in
def BlockChangeOfBasis₂ (b c x : A) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 (x • 1) (b • 1) ((-(c * x)) • 1)) 0 0 1

theorem Gm_map {B : Type} [CommRing B] (f : A →+* B) (b c x : A) :
    (BlockChangeOfBasis₂ n b c x).map f = BlockChangeOfBasis₂ n (f b) (f c) (f x) := by
  ext (( i | i) | i) ((j | j) | j) <;> simp [BlockChangeOfBasis₂, Matrix.one_apply] <;> split_ifs <;> simp

theorem Gm_form [StarRing A] {b x : A} (h1 : b + star b = 1) (h2 : x * star x = -1) :
    (BlockChangeOfBasis₂ n b (star b) x)ᴴ * OddFormMatrix n A * BlockChangeOfBasis₂ n b (star b) x = 1 := by
  have e2 : star x * x = -1 := by rw [mul_comm]; exact h2
  simp only [BlockChangeOfBasis₂, OddFormMatrix, UnitaryLift.EvenFormMatrix, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    add_zero, zero_add, Matrix.mul_smul, smul_smul, ← add_smul, star_neg, star_mul',
    star_star]
  rw [← Matrix.fromBlocks_one, ← Matrix.fromBlocks_one]
  congr 1
  · congr 1
    · rw [add_comm, h1, one_smul]
    · refine (congrArg (· • (1 : Matrix (Fin n) (Fin n) A)) (?_ : _ = (0 : A))).trans (zero_smul _ _)
      ring
    · refine (congrArg (· • (1 : Matrix (Fin n) (Fin n) A)) (?_ : _ = (0 : A))).trans (zero_smul _ _)
      ring
    · refine (congrArg (· • (1 : Matrix (Fin n) (Fin n) A)) (?_ : _ = (1 : A))).trans (one_smul _ _)
      linear_combination h1 - (b + star b) * h2

end gen

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable (n E) in
@[reducible] def dS : StarRing (MatrixAlgebraWithInvolution₂ n E) where
  star x := x.mᴴ
  star_involutive x := Matrix.conjTranspose_conjTranspose x
  star_mul x y := Matrix.conjTranspose_mul x y
  star_add x y := Matrix.conjTranspose_add x y

attribute [local instance] dS

variable (n E) in
theorem starModule_matrixAlgebra : StarModule E (MatrixAlgebraWithInvolution₂ n E) := ⟨fun r x => Matrix.conjTranspose_smul r x⟩

attribute [local instance] starModule_matrixAlgebra

theorem star_m (x : MatrixAlgebraWithInvolution₂ n E) : star x = x.mᴴ := rfl

theorem adelicMatrix_star (x : FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) : TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) = (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)ᴴ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add]
  | tmul a m =>
    rw [TensorProduct.star_tmul, tensorMatrixAlgEquiv_tmul₂, tensorMatrixAlgEquiv_tmul₂]
    show star a • (m.mᴴ).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = (a • m.m.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))ᴴ
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_map _ alg_star]

theorem localMatrix_star {w u : Pl E} (h : cP w = u) (x : FiniteAdelicAlgebra E (MatrixAlgebraWithInvolution₂ n E)) :
    Mw u (star x) = ((Mw w x).map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ := by
  rw [Mw, adelicMatrix_star]
  refine Matrix.ext fun i j => ?_
  show (UnitaryLift.cA E).c ((TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) j i) u = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h (((TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) j i) w)
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _

theorem integralMatrix_conj_transpose {w u : Pl E} (h : cP w = u) {M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)} (hM : IsIntegralUnitDet₂ w M) :
    IsIntegralUnitDet₂ u ((M.map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h))ᵀ) := by
  have hn : ∀ a, ‖DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h a‖ = ‖a‖ := fun a => UnitaryLift.norm_cL h a
  refine ⟨fun i j => ?_, ?_⟩
  · rw [Matrix.transpose_apply, Matrix.map_apply, hn]; exact hM.1 j i
  · have hd : (M.map (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h)).det = DefiniteUnitaryGroup.cw (UnitaryLift.cA E) h M.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [Matrix.det_transpose, hd, hn, hM.2]

theorem K_star (w : Pl E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) (h : prW w x ∈ Kw n w) : prW (cP w) (star x) ∈ Kw n (cP w) := by
  rw [prW_mem_Kw_iff] at *
  rw [show (star x).val = star x.val from rfl, localMatrix_star rfl]
  exact integralMatrix_conj_transpose rfl h

theorem star_loc (w : Pl E) (x y : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) (h : prW w x = prW w y) :
    prW (cP w) (star x) = prW (cP w) (star y) := by
  have e : Mw w x.val = Mw w y.val := (Matrix.reindex (ixE n) (ixE n)).injective (by rw [← localUnitsEquivGL_prW_val, ← localUnitsEquivGL_prW_val, h])
  refine (localUnitsEquivGL n _).injective (Units.ext ?_)
  rw [localUnitsEquivGL_prW_val, localUnitsEquivGL_prW_val, show (star x).val = star x.val from rfl, show (star y).val = star y.val from rfl,
    localMatrix_star rfl, localMatrix_star rfl, e]

theorem localProjection_star (v : V E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : (prv n v (star x)).val.m = ((prv n v x).val.m)ᴴ := by
  show (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x.val)).map (UnitaryLift.prf v) = ((TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val).map (UnitaryLift.prf v))ᴴ
  rw [adelicMatrix_star, Matrix.conjTranspose_map _ (UnitaryLift.finiteAdeleProjection_star v)]

end UnitaryBaseChange.DefiniteFrameBoxes
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP cL cO Split)
open UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.DefiniteFrameBoxes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (unr : UnitaryLift.Unr E)

def bb (w : Pl E) : Fv E w := (exists_family_trace_one_norm_neg_one unr).choose w
def xx (w : Pl E) : Fv E w := (exists_family_trace_one_norm_neg_one unr).choose_spec.choose w
theorem trace_one_norm_neg_one_spec (w : Pl E) : bb unr w + cL (AutomorphyLiftingStatement.cPl_cPl w) (bb unr (cP w)) = 1 ∧
    xx unr w * cL (AutomorphyLiftingStatement.cPl_cPl w) (xx unr (cP w)) = -1 ∧ ‖bb unr w‖ ≤ 1 ∧ ‖xx unr w‖ ≤ 1 :=
  (exists_family_trace_one_norm_neg_one unr).choose_spec.choose_spec w

def bA (v : V E) : SemilocalCompletion v := fun u => bb unr u.1
def xA (v : V E) : SemilocalCompletion v := fun u => xx unr u.1
theorem bA_add_star_eq_one (v : V E) : bA unr v + star (bA unr v) = 1 := funext fun u => (trace_one_norm_neg_one_spec unr u.1).1
theorem xA_star (v : V E) : xA unr v * star (xA unr v) = -1 := funext fun u => (trace_one_norm_neg_one_spec unr u.1).2.1

variable (n) in
def LocalChangeOfBasisMatrix (v : V E) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v) := BlockChangeOfBasis₂ n (bA unr v) (star (bA unr v)) (xA unr v)

theorem conjTranspose_GA_mul_SG_mul_GA (v : V E) : (LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v) * LocalChangeOfBasisMatrix n unr v = 1 := Gm_form (bA_add_star_eq_one unr v) (xA_star unr v)

theorem GA_mul_conjTranspose_GA_mul_SG (v : V E) : LocalChangeOfBasisMatrix n unr v * ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)) = 1 := mul_eq_one_comm.1 (conjTranspose_GA_mul_SG_mul_GA unr v)

variable (n) in
def LocalChangeOfBasis (v : V E) : LocalInvolutionMatrixUnits n v :=
  ⟨LocalChangeOfBasisMatrix n unr v, (LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v), GA_mul_conjTranspose_GA_mul_SG unr v, conjTranspose_GA_mul_SG_mul_GA unr v⟩

theorem Gv_inv_eq_conjTranspose_mul_SG (v : V E) : ((LocalChangeOfBasis n unr v)⁻¹).val.m = (LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v) := rfl

theorem conj_star (v : V E) (X : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) :
    OddFormMatrix n (SemilocalCompletion v) * (LocalChangeOfBasisMatrix n unr v * X * ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)))ᴴ * OddFormMatrix n (SemilocalCompletion v) =
      LocalChangeOfBasisMatrix n unr v * Xᴴ * ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)) := by
  have hS : OddFormMatrix n (SemilocalCompletion v) * OddFormMatrix n (SemilocalCompletion v) = 1 := UnitaryLift.oddFormMatrix_mul_self
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, UnitaryLift.oddFormMatrix_conjTranspose, Matrix.mul_assoc, hS,
    Matrix.mul_one]
  rw [← Matrix.mul_assoc (OddFormMatrix n (SemilocalCompletion v)) (OddFormMatrix n (SemilocalCompletion v)), hS, Matrix.one_mul]

def ρ {v : V E} (w : Ov v) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v) →+* Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w.1) :=
  (Matrix.reindexAlgEquiv (Fv E w.1) (Fv E w.1) (ixE n)).toRingEquiv.toRingHom.comp (RingHom.mapMatrix (evO w))

theorem ρ_apply {v : V E} (w : Ov v) (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) :
    ρ w M = Matrix.reindex (ixE n) (ixE n) (M.map (evO w)) := rfl

def gU {v : V E} (w : Ov v) : GL (Fin (2 * n + 1)) (Fv E w.1) :=
  Units.map (ρ w).toMonoidHom (LocalChangeOfBasis n unr v : (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v))ˣ)

theorem mem_orb (w : Pl E) : w ∈ (orb w).1 := by simp [orb]

variable (n) in
def gw (w : Pl E) : GL (Fin (2 * n + 1)) (Fv E w) := gU (n := n) unr (v := orb w) ⟨w, mem_orb w⟩

theorem orb_of {v : V E} (w : Ov v) : orb w.1 = v := by
  obtain ⟨u, hu⟩ := v.2
  have h := w.2
  have cc : cP (cP u) = u := AutomorphyLiftingStatement.cPl_cPl u
  simp only [hu, Finset.mem_insert, Finset.mem_singleton] at h
  refine Subtype.ext (Eq.trans ?_ hu.symm)
  unfold orb
  rcases h with h | h
  · rw [h]
  · show {w.1, cP w.1} = _
    rw [h]; show {cP u, cP (cP u)} = _; rw [cc, Finset.pair_comm]

theorem unitaryGroupSideStatement_eq {v : V E} (w : Ov v) : gU (n := n) unr w = gw n unr w.1 := by
  rcases w with ⟨w, hw⟩
  have e : orb w = v := orb_of (v := v) ⟨w, hw⟩
  subst e
  rfl

def IsIntegralAbove {v : V E} (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) : Prop := ∀ w : Ov v, SymplecticTransfer.IsIntegralMatrix₃ w.1 (M.map (evO w))

theorem IsIntegralAbove.mul {v : V E} {M N : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)} (hM : IsIntegralAbove M) (hN : IsIntegralAbove N) : IsIntegralAbove (M * N) := fun w => by
  rw [Matrix.map_mul]; exact SymplecticTransfer.IsIntegralMatrix₃.mul (hM w) (hN w)

theorem IsIntegralAbove.star {v : V E} {M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)} (hM : IsIntegralAbove M) : IsIntegralAbove Mᴴ := fun w i j => by
  exact (UnitaryLift.norm_cL (AutomorphyLiftingStatement.cPl_cPl w.1) (evO (cO w) (M j i))).le.trans (hM (cO w) j i)

theorem IA_SG (v : V E) : IsIntegralAbove (OddFormMatrix n (SemilocalCompletion v)) := fun w => by
  rw [SG_eq_Sv, Sv, Matrix.map_map]
  have e : (evO w) ∘ (Int.castRingHom (SemilocalCompletion v)) = Int.castRingHom (Fv E w.1) := funext fun z => by simp
  rw [e]; exact intM_Sv w.1

theorem Gm_int {w : Pl E} {b c x : Fv E w} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    SymplecticTransfer.IsIntegralMatrix₃ w (BlockChangeOfBasis₂ n b c x) := fun i j => by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp only [BlockChangeOfBasis₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] <;> (try split_ifs) <;>
    first | exact hb | exact hx | (rw [norm_neg, norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) hx) | simp

theorem IA_GA (v : V E) : IsIntegralAbove (LocalChangeOfBasisMatrix n unr v) := fun w => by
  rw [LocalChangeOfBasisMatrix, Gm_map]
  refine Gm_int (trace_one_norm_neg_one_spec unr w.1).2.2.1 ?_ (trace_one_norm_neg_one_spec unr w.1).2.2.2
  exact (UnitaryLift.norm_cL (AutomorphyLiftingStatement.cPl_cPl w.1) (bb unr (cP w.1))).le.trans (trace_one_norm_neg_one_spec unr _).2.2.1

theorem unitaryGroupSideStatement_mem {v : V E} (w : Ov v) : gU (n := n) unr w ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (Fin (2 * n + 1)) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨?_, ?_⟩
  · show SymplecticTransfer.IsIntegralMatrix₃ _ (ρ w (LocalChangeOfBasisMatrix n unr v))
    rw [ρ_apply, AdelicMatching.intM_reindex_iff]; exact IA_GA unr v w
  · show SymplecticTransfer.IsIntegralMatrix₃ _ (ρ w ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)))
    rw [ρ_apply, AdelicMatching.intM_reindex_iff]; exact ((IA_GA unr v).star.mul (IA_SG v)) w

theorem gw_mem_integralGL (w : Pl E) : gw n unr w ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) :=
  unitaryGroupSideStatement_mem (n := n) unr (v := orb w) ⟨w, mem_orb w⟩

end UnitaryBaseChange.DefiniteFrameBoxes
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP cL cO Split)
open UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.DefiniteFrameBoxes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] dS starModule_matrixAlgebra

def cjA {R A : Type} [CommRing R] [Ring A] [Algebra R A] (u : Aˣ) : A ≃ₐ[R] A where
  toFun y := u.val * y * (u⁻¹).val
  invFun y := (u⁻¹).val * y * u.val
  left_inv y := by simp [mul_assoc]
  right_inv y := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by simp [Algebra.commutes, mul_assoc]

variable (unr : UnitaryLift.Unr E)

variable (n) in
def ψD (w : Pl E) : LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w ≃ₐ[Fv E w] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w) :=
  (ψw n w).trans (cjA (gw n unr w))

theorem gl_eq (w : Pl E) (y : (LocalisedAlgebra (MatrixAlgebraWithInvolution₂ n E) w)ˣ) :
    Units.map (ψD n unr w).toRingEquiv.toRingHom.toMonoidHom y = gw n unr w * localUnitsEquivGL n w y * (gw n unr w)⁻¹ :=
  Units.ext rfl

variable (n) in
def prD (v : V E) : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E) →* LocalInvolutionMatrixUnits n v := (MulAut.conj (LocalChangeOfBasis n unr v)).toMonoidHom.comp (prv n v)

theorem changeOfBasisProjection_val (v : V E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    (prD n unr v x).val.m = LocalChangeOfBasisMatrix n unr v * (prv n v x).val.m * ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)) := rfl

theorem changeOfBasisProjection_star (v : V E) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) : prD n unr v (star x) = star (prD n unr v x) := Units.ext (by
  show LocalChangeOfBasisMatrix n unr v * (prv n v (star x)).val.m * ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)) =
    OddFormMatrix n (SemilocalCompletion v) * (LocalChangeOfBasisMatrix n unr v * (prv n v x).val.m * ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v)))ᴴ * OddFormMatrix n (SemilocalCompletion v)
  rw [conj_star, localProjection_star])

theorem reindex_changeOfBasisProjection_map (v : V E) (w : Ov v) (x : FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E)) :
    Matrix.reindex (ixE n) (ixE n) ((prD n unr v x).val.m.map (evO w)) = ψD n unr w.1 (prW w.1 x).val := by
  have h1 : (ρ w (LocalChangeOfBasisMatrix n unr v)) = (gw n unr w.1).val := by rw [← unitaryGroupSideStatement_eq]; rfl
  have h2 : (ρ w ((LocalChangeOfBasisMatrix n unr v)ᴴ * OddFormMatrix n (SemilocalCompletion v))) = ((gw n unr w.1)⁻¹).val := by rw [← unitaryGroupSideStatement_eq]; rfl
  rw [← ρ_apply, changeOfBasisProjection_val, map_mul, map_mul, h1, h2, ρ_apply, reindex_prv_map_evO]
  rfl

variable (so : SimpleTraceFormula.Soft E (2 * n + 1))

variable (n) in
def conjTransposeFrame : Fr E n (MatrixAlgebraWithInvolution₂ n E) where
  SB := ∅
  Conj_ne_and_conj_mem := by simp
  div := by simp
  ψ w _ := ψD n unr w
  K := Kw n
  K_spl w _ x := by
    rw [gl_eq, mem_Kw_iff_mem_integralGL]
    have hg := gw_mem_integralGL (n := n) unr w
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem hg), Subgroup.mul_mem_cancel_left _ hg]
  K_div := by simp
  K_open w := (localUnitsEquivGL n w).toHomeomorph.isOpen_preimage.2 (SymplecticTransfer.integralGLSubgroup_open (v := w) (ι := Fin (2 * n + 1)))
  K_cpt w := (localUnitsEquivGL n w).toHomeomorph.isCompact_preimage.2 (SymplecticTransfer.integralGLSubgroup_compact (v := w) (ι := Fin (2 * n + 1)))
  pr v _ := prD n unr v
  projectionStar v _ x := changeOfBasisProjection_star unr v x
  pr_eq v _ w x := reindex_changeOfBasisProjection_map unr v w x
  K_star w x h := K_star w x h
  star_loc := star_loc
  cont := cont' so
  ext := ext' so
  ae := ae' so
  glue := glue' so
  inc := localUnitsInclusionMatrix so
  inc_cont := continuous_localUnitsInclusionMatrix so
  inc_self := prW_localUnitsInclusionMatrix_self so
  inc_ne := prW_localUnitsInclusionMatrix_of_ne so
  lev := lev' so
  nhd := nhd' so

end UnitaryBaseChange.DefiniteFrameBoxes
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP cL cO Split)
open UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.DefiniteFrameBoxes
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] dS starModule_matrixAlgebra

variable (n E) in
def αD : MatrixAlgebraWithInvolution₂ n E ≃ₐ[E] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) E := Matrix.reindexAlgEquiv E E (ixE n)

theorem αD_star (x : MatrixAlgebraWithInvolution₂ n E) : αD E n (star x) = (αD E n x)ᴴ := rfl

variable (n E) in
def definiteArchimedeanDatum : Arc (E := E) (MatrixAlgebraWithInvolution₂ n E) (2 * n + 1) where
  I := InfinitePlace E
  φ i := i.embedding
  bij := by
    have e : (fun i : InfinitePlace E => InfinitePlace.mk i.embedding) = id :=
      funext fun i => InfinitePlace.mk_embedding i
    rw [e]; exact Function.bijective_id
  ψ i := (RingHom.mapMatrix i.embedding).comp (αD E n).toRingEquiv.toRingHom
  scal i a := by
    show ((αD E n) (algebraMap E _ a)).map i.embedding = _
    rw [AlgEquiv.commutes]
    ext p q
    simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  sg _ _ := 1
  adj i b := by
    have hD : Matrix.diagonal (fun _ : Fin (2 * n + 1) => ((((1 : ℤˣ) : ℤ)) : ℂ)) = 1 := by simp
    rw [hD, Matrix.one_mul, Matrix.mul_one]
    show ((αD E n) (star b)).map i.embedding = (((αD E n) b).map i.embedding)ᴴ
    rw [αD_star, Matrix.conjTranspose_map _ fun a => IsCMField.complexEmbedding_complexConj E _ a]
  central := inferInstanceAs (Algebra.IsCentral E (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E))
  simple := inferInstanceAs (IsSimpleRing (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E))
  dim := by
    show Module.finrank E (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) E) = _
    rw [Module.finrank_matrix]
    simp [Fintype.card_sum]
    ring

variable (unr : UnitaryLift.Unr E) (so : SimpleTraceFormula.Soft E (2 * n + 1))

def conjTransposeMatrixFrame : MatFr (definiteArchimedeanDatum E n) (conjTransposeFrame n unr so) where
  SB := rfl
  e := eH n
  α := αD E n
  rat_e b := by
    show Matrix.reindex (ixE n) (ixE n) (TensorMatrixAlgEquiv₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ b.val)) = _
    rw [tensorMatrixAlgEquiv_tmul₂, one_smul]
    rfl
  g := gw n unr
  g_mem := gw_mem_integralGL unr
  loc w hw x := by
    have := gl_eq (n := n) unr w (prW w x)
    rw [cpe] at this
    exact this
  gi _ := 1
  gi_unit _ := by simp
  arc i b := by
    simp
    rfl

end UnitaryBaseChange.DefiniteFrameBoxes

namespace UnitaryBaseChange.ClozelConjugateForm
theorem definiteFrameExists₂ : DefiniteFrameExists := fun E _ _ n unr _ =>
  ⟨MatrixAlgebraWithInvolution₂ n E, inferInstance, inferInstance, DefiniteFrameBoxes.dS E n, DefiniteFrameBoxes.starModule_matrixAlgebra E n, inferInstance, DefiniteFrameBoxes.definiteArchimedeanDatum E n,
    DefiniteFrameBoxes.conjTransposeFrame n unr (SimpleTraceFormula.soft E _), DefiniteFrameBoxes.conjTransposeMatrixFrame unr _, fun _ _ => rfl⟩
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open DefiniteUnitaryGroup (IsConjugateRep cjR isConjugateRep_conjugate)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
structure Hy : Prop where
  up : AbstractAscent
  dn : AbstractDescentMultiplicity
  inp : LocalGlobalInputs₂
  hp : UnitsCuspidalMultiplicityBound
  gd : DefiniteGroupTraceIdentity
  ida : TwistedTraceIdentity
  cnt : Count
  lm : LandherrMatrixAlgebra
  loc : LocalComponentProperty
  definiteFrameExists₂ : DefiniteFrameExists
  rcj : ConjugateAlgebraicRep
  seed : ExistsSupercuspidalForm
  fincl : FiniteIrreducibleClasses
  fld : FiniteConjugatesNumberField
  wcj : ConjSelfDualWeight
  sqc : SubquotientConjugation
  hec : HeckeSatakeConjugationOddGL
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def IsDominantConjugateSelfDualWeight (a : EmbeddingWeights E n) : Prop := (∀ τ, Antitone (a τ)) ∧ ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev
theorem conj_comm (s : ℂ ≃+* ℂ) (τ : E →+* ℂ) :
    s.toRingHom.comp (ComplexEmbedding.conjugate τ) = ComplexEmbedding.conjugate (s.toRingHom.comp τ) := by
  ext x
  have e1 : ComplexEmbedding.conjugate τ x = τ (IsCMField.complexConj E x) :=
    (IsCMField.complexEmbedding_complexConj E τ x).symm
  have e2 := IsCMField.complexEmbedding_complexConj E (s.toRingHom.comp τ) x
  show s (ComplexEmbedding.conjugate τ x) = (starRingEnd ℂ) (s (τ x))
  rw [e1]; exact e2
theorem dominantConjugateSelfDualWeight_conj {a : EmbeddingWeights E n} (h : IsDominantConjugateSelfDualWeight a) (s : ℂ ≃+* ℂ) : IsDominantConjugateSelfDualWeight fun τ => a (s.symm.toRingHom.comp τ) :=
  ⟨fun τ => h.1 _, fun τ i => by
    show a (s.symm.toRingHom.comp (ComplexEmbedding.conjugate τ)) i = _
    rw [conj_comm, h.2]⟩
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅)
theorem exists_algebraicWeight_of_goodW {a : EmbeddingWeights E n} (h : IsDominantConjugateSelfDualWeight a) : ∃ l : AlgebraicWeight A, l.a = a := by
  choose d ξ hξ using fun i => DefiniteUnitaryGroup.tHW (2 * n + 1) (a (A.φ i)) (h.1 _)
  exact ⟨⟨a, h.1, h.2, d, ξ, hξ⟩, rfl⟩
variable {A Z}
theorem dat (h : Hy) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (q : MatFr A Z) (hs : ∀ i p, A.sg i p = 1) {w₀ : Pl E} (hw : cP w₀ ≠ w₀) (l : AlgebraicWeight A) :
    ∃ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ MH.Y) (m : ℕ)
      (s : Matrix (Fin m) (Fin m) ℂ) (a₀ : ℂ), IsAlgebraicAutomorphicSpace l M i ∧ IsSmoothAdmissibleUnitarisable M ∧ UnitsSideCuspidalDecomposition Z l.a MH I m s ∧ IdAll Z {w₀} M MH I a₀ := by
  obtain ⟨M, i, hA, tG⟩ := h.gd E n 𝔅 A Z l hE hn hs
  obtain ⟨MH, I, m, s, pk, -, tH⟩ := h.hp E n 𝔅 A Z l hE hn
  have cs : Case Z A {w₀} := .inl ⟨⟨q⟩, by simp⟩
  have idn := h.ida h.cnt h.inp.2.1 h.inp.2.2.1 h.inp.1 E n 𝔅 A Z l hE hn (h.lm E 𝔅 _ A (Nat.succ_pos _) hE ⟨q.α⟩) {w₀} M MH I 1 (by simp)
    (fun u hu => by
      obtain rfl := Finset.mem_singleton.1 hu
      exact ⟨hw, by simpa using hw, by simp [q.SB]⟩) (tG _ cs) (tH _ cs)
  exact ⟨M, i, MH, I, m, s, _, hA, (tG _ cs).1, pk, idn⟩
end
end UnitaryBaseChange.ClozelConjugateForm
namespace UnitaryBaseChange
open ClozelConjugateForm
theorem clozelH (h : Hy) : ClozelU := by
  intro E _ _ N Pi a hE hN hN1 hU hC hW ⟨w₀, hw₀, hSC⟩ hsp
  obtain ⟨n, rfl⟩ := hN
  have hn : 1 ≤ n := by omega
  obtain ⟨𝔅, _, _, _, _, _, A, Z, q, hs⟩ := h.definiteFrameExists₂ E n hE hn
  have nS : ∀ w, w ∉ Z.SB := fun w => by simp [q.SB]
  have gw : IsDominantConjugateSelfDualWeight (n := n) a := ⟨fun τ => (hW τ).1, h.wcj E _ Pi a hC hW⟩
  let ps : (ℂ ≃+* ℂ) → (E →+* ℂ) → (E →+* ℂ) := fun s τ => s.symm.toRingHom.comp τ
  have D : ∀ p : (E →+* ℂ) → (E →+* ℂ), ∃ M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅), IsDominantConjugateSelfDualWeight (n := n) (fun τ => a (p τ)) →
      ∃ (l : AlgebraicWeight A) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅)) (I : Module.End ℂ MH.Y) (m : ℕ)
      (s : Matrix (Fin m) (Fin m) ℂ) (a₀ : ℂ), l.a = (fun τ => a (p τ)) ∧ IsAlgebraicAutomorphicSpace l M i ∧ IsSmoothAdmissibleUnitarisable M ∧ UnitsSideCuspidalDecomposition Z l.a MH I m s ∧
        IdAll Z {w₀} M MH I a₀ := fun p => by
    by_cases g : IsDominantConjugateSelfDualWeight (n := n) (fun τ => a (p τ))
    · obtain ⟨l, hl⟩ := exists_algebraicWeight_of_goodW A g
      obtain ⟨M, i, MH, I, m, s, a₀, x⟩ := dat (Z := Z) h hE hn q hs hw₀ l
      exact ⟨M, fun _ => ⟨l, i, MH, I, m, s, a₀, hl, x⟩⟩
    · exact ⟨⟨ℂ, 1⟩, fun c => absurd c g⟩
  choose M hD using D
  obtain ⟨l0, i0, MH0, I0, m0, s0, a0, hl0, hA0, hM0, pk0, id0⟩ := hD id gw
  obtain ⟨N₀, i₀, sc₀⟩ := h.seed E n 𝔅 A Z q l0 (M id) i0 w₀ (Pi.loc w₀) hE hn hs hA0 hM0 hw₀ hSC
  obtain ⟨c1, c2, -⟩ := h.dn h.inp h.up E n 𝔅 A Z {w₀} l0.a (M id) MH0 I0 a0 m0 s0 hE hn id0 pk0
  have lne := c1 ⟨N₀, i₀, sc₀, fun w hw => absurd hw (nS w)⟩
  have coh : Coh l0.a Pi := ⟨hU, hC, by rw [hl0]; exact hW⟩
  obtain ⟨N, iN, R, sp, -⟩ := c2 lne Pi coh (fun w hw => by
    rcases Finset.mem_union.1 hw with h1 | h1
    · exact absurd h1 (nS w)
    · obtain rfl := Finset.mem_singleton.1 h1; exact hSC) hsp
  obtain ⟨y₀, hy₀, y₀n⟩ := (Submodule.ne_bot_iff _).1 iN.1
  let U : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅) :=
    { carrier := {g | (M id).π g y₀ = y₀}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        show (M id).π (x * y) y₀ = y₀
        rw [map_mul, Module.End.mul_apply, show (M id).π y y₀ = y₀ from hy]; exact hx
      inv_mem' := fun {x} hx => by
        show (M id).π x⁻¹ y₀ = y₀
        conv_lhs => rw [← show (M id).π x y₀ = y₀ from hx]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  have oU : IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := hM0.1 y₀
  have step : ∀ s : ℂ ≃+* ℂ, ∃ (N' : Submodule ℂ (M (ps s)).Y) (Pi' : Cusp E (Fin (2 * n + 1))), IsIrreducibleSubrepresentation (M (ps s)) N' ∧
      IsBaseChangeOfConstituent Z (fun τ => a (ps s τ)) (M (ps s)) N' Pi' ∧ IsSphericalAtNonsplitPlaces Z (M (ps s)) N' ∧ (∀ w, cP w ≠ w → IsConjugateRep s (Pi.loc w) (Pi'.loc w)) ∧
      (∀ v (_ : ¬ Split v) α, AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α → AutomorphicRepresentationsGL.HeckeM (Pi'.loc (chosenPlaceAbove₂ v).1) fun i => s (α i)) ∧
      ∃ y ∈ N', y ≠ 0 ∧ y ∈ fx (M (ps s)) U := fun s => by
    obtain ⟨l, i, MH, I, m, s', a₁, hl, hA, hM', pk, idn⟩ := hD (ps s) (dominantConjugateSelfDualWeight_conj gw s)
    obtain ⟨T, T', t1, t2, tT⟩ := h.rcj E n 𝔅 A Z q l0 l s hs (fun τ => by rw [hl, hl0]; rfl)
    obtain ⟨b, b1, b2⟩ := isConjugateRep_of_intertwiner hA0 hA s t1 t2 tT
    have iN' := irreducible_conjSubmodule b b1 b2 iN
    have sc' : ScOn Z {w₀} (M (ps s)) (cjS b b1 N) := fun w hw => by
      obtain rfl := Finset.mem_singleton.1 hw
      exact ⟨nS w, cjR s (Pi.loc w), sc_aut (isConjugateRep_conjugate s _) hSC, locG_conjSubmodule b b1 b2 (isConjugateRep_pull Z (nS w) _) (R.split w (nS w) hw₀)⟩
    obtain ⟨Pi', R'⟩ := h.up h.inp E n 𝔅 A Z {w₀} l.a _ MH I a₁ m s' hE hn idn pk _ iN' sc' (.inl q.SB)
    obtain ⟨r1, r2, r3⟩ := conjugate_local_components Z b b1 b2 A h.inp h.loc h.sqc hE hn nS hM0 hM' iN R sp R'
    rw [hl] at R'
    exact ⟨_, Pi', iN', R', r1, r2, r3, b y₀, b_mem b b1 hy₀, by simpa using y₀n,
      (Representation.mem_invariants _ _).2 fun u => by
        show (M (ps s)).π u.1 (b y₀) = b y₀
        rw [← b2]; exact congrArg b u.2⟩
  choose Ns Pis iNs Rs sps cs hs' ys using step
  have Xe : ∀ p, ∃ X : Finset (Submodule ℂ (M p).Y), IsDominantConjugateSelfDualWeight (n := n) (fun τ => a (p τ)) → IsSmoothAdmissibleUnitarisable (M p) ∧ ∀ N', IsIrreducibleSubrepresentation (M p) N' →
      (∃ y ∈ N', y ≠ 0 ∧ y ∈ fx (M p) U) → ∃ x ∈ X, ClozelConjugateForm.IsIsomorphicSubrep (M p) N' x := fun p => by
    by_cases g : IsDominantConjugateSelfDualWeight (n := n) (fun τ => a (p τ))
    · obtain ⟨l, i, MH, I, m, s, a₁, hl, hA, hM', -⟩ := hD p g
      obtain ⟨W, wf, wh⟩ := hM'.2.1.2 U oU
      have fd : FiniteDimensional ℂ (fx (M p) U) :=
        Submodule.finiteDimensional_of_le (show fx (M p) U ≤ W from fun y hy =>
          wh y fun j hj => (Representation.mem_invariants _ _).1 hy ⟨j, hj⟩)
      obtain ⟨X, hX⟩ := h.fincl _ (M p) U fd
      exact ⟨X, fun _ => ⟨hM', hX⟩⟩
    · exact ⟨∅, fun c => absurd c g⟩
  choose X hX using Xe
  have spec : ∀ s, ∃ x ∈ X (ps s), ClozelConjugateForm.IsIsomorphicSubrep (M (ps s)) (Ns s) x := fun s => (hX _ (dominantConjugateSelfDualWeight_conj gw s)).2 _ (iNs s) (ys s)
  choose xs xm xi using spec
  let c : (ℂ ≃+* ℂ) → Σ p, {x // x ∈ X p} := fun s => ⟨ps s, xs s, xm s⟩
  let Q : ∀ p, (ℂ ≃+* ℂ) → Submodule ℂ (M p).Y → Prop := fun p s x => ∃ (N' : Submodule ℂ (M p).Y) (Pi' : Cusp E (Fin (2 * n + 1))),
    IsSmoothAdmissibleUnitarisable (M p) ∧ IsIrreducibleSubrepresentation (M p) N' ∧ ClozelConjugateForm.IsIsomorphicSubrep (M p) N' x ∧ IsBaseChangeOfConstituent Z (fun τ => a (p τ)) (M p) N' Pi' ∧ IsSphericalAtNonsplitPlaces Z (M p) N' ∧
    (∀ w, cP w ≠ w → IsConjugateRep s (Pi.loc w) (Pi'.loc w)) ∧
    ∀ v (_ : ¬ Split v) α, AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v).1) α → AutomorphicRepresentationsGL.HeckeM (Pi'.loc (chosenPlaceAbove₂ v).1) fun i => s (α i)
  have Qs : ∀ s, Q (c s).1 s (c s).2.1 := fun s =>
    ⟨Ns s, Pis s, (hX _ (dominantConjugateSelfDualWeight_conj gw s)).1, iNs s, xi s, Rs s, sps s, cs s, hs' s⟩
  have cm : ∀ p s t x, Q p s x → Q p t x → ∀ w α j, AutomorphicRepresentationsGL.HeckeM (Pi.loc w) α →
      s ((AutomorphicRepresentationsGL.ms α).esymm j) = t ((AutomorphicRepresentationsGL.ms α).esymm j) := fun p s t x ⟨N₁, P₁, hM, i₁, e₁, R₁, sp₁, c₁, h₁⟩ ⟨N₂, P₂, _, i₂, e₂, R₂, _, c₂, h₂⟩ w α j hα =>
    cmp Z A h.inp h.loc h.hec hE hn nS hM i₁ i₂ e₁ e₂ R₁ R₂ sp₁ c₁ c₂ h₁ h₂ w α j hα
  obtain ⟨F, fF, hF⟩ := h.fld {x | ∃ w α j, AutomorphicRepresentationsGL.HeckeM (Pi.loc w) α ∧ x = (AutomorphicRepresentationsGL.ms α).esymm j} _ c (fun s t e x ⟨w, α, j, hα, ex⟩ => by
    have q2 : Q (c s).1 t (c s).2.1 := e ▸ Qs t
    rw [ex]; exact cm _ _ _ _ (Qs s) q2 w α j hα)
  refine ⟨fun s => ⟨Pis s, (Rs s).coh.1, (Rs s).coh.2.1, (Rs s).coh.2.2, cs s, fun w hw α hα => ?_⟩, F, fF,
    fun w α hα j => hF ⟨w, α, j, hα, rfl⟩⟩
  obtain ⟨hv, e⟩ := inert_orb hw
  have := hs' s _ hv α (e.symm ▸ hα)
  exact e ▸ this
theorem clozelU (up : AbstractAscent) (dn : AbstractDescentMultiplicity) (inp : LocalGlobalInputs₂) (hp : UnitsCuspidalMultiplicityBound) (gd : DefiniteGroupTraceIdentity) (ida : TwistedTraceIdentity) (cnt : Count) (lm : LandherrMatrixAlgebra) (loc : LocalComponentProperty) :
    ClozelU :=
  clozelH ⟨up, dn, inp, hp, gd, ida, cnt, lm, loc, ClozelConjugateForm.definiteFrameExists₂, ClozelConjugateForm.rcj, UClSd.seed0 inp.1 loc, ClozelConjugateForm.fincl, ClozelConjugateForm.fld, ClozelConjugateForm.wcj, ClozelConjugateForm.sqc, ClozelConjugateForm.hec⟩
end UnitaryBaseChange
end
end
