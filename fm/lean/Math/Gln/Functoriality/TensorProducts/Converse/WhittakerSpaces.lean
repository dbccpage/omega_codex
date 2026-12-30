import Gln.Functoriality.TensorProducts.Converse.StandardModuleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.ParahoricFixedVectors
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalGauges
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.CyclicSection
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.ScalarSubquotient
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.D
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass dm_class_eq_card Cu)
open LocalHarmonicAnalysis.ClassTwistDual (cl_rx')
open LocalHarmonicAnalysis.WhittakerTypeLFactors (HasWhittakerTypeFunctional HasIrreducibleGenericBlocks WhittakerTypeFunctional)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Wf)
open SymplecticTransfer (IntegralGLSubgroup rt qv)
section gen
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle}
  {Λ : ρ.Y →ₗ[ℂ] ℂ}
def WfL (ρ : Rp (GLv (Fin n) v)) (Λ : ρ.Y →ₗ[ℂ] ℂ) : ρ.Y →ₗ[ℂ] (GLv (Fin n) v → ℂ) where
  toFun := Wf ρ.π Λ
  map_add' a b := funext fun g => by simp [Wf]
  map_smul' c a := funext fun g => by simp [Wf]
theorem whittaker_eq_range (S : WhittakerTypeFunctional ρ.π ψ Λ) : Wh ρ ψ = LinearMap.range (WfL ρ Λ) := Set.ext fun W =>
  S.wh.trans ⟨fun ⟨y, e⟩ => ⟨y, e.symm⟩, fun ⟨y, e⟩ => ⟨y, e.symm⟩⟩
theorem span_whittaker (S : WhittakerTypeFunctional ρ.π ψ Λ) : (Submodule.span ℂ (Wh ρ ψ) : Set _) = Wh ρ ψ := by
  rw [whittaker_eq_range S, Submodule.span_eq]
theorem wf_of_mem (S : WhittakerTypeFunctional ρ.π ψ Λ) {W} (h : W ∈ Submodule.span ℂ (Wh ρ ψ)) : ∃ y, W = Wf ρ.π Λ y :=
  S.wh.1 (span_whittaker S ▸ h)
theorem wf_mem (S : WhittakerTypeFunctional ρ.π ψ Λ) (y) : Wf ρ.π Λ y ∈ Submodule.span ℂ (Wh ρ ψ) := Submodule.subset_span (S.wh.2 ⟨y, rfl⟩)
theorem span_whittaker_rightInvariant (ρ : Rp (GLv (Fin n) v)) (ψ) : SymplecticTransfer.IsRightInvariantSpace (Submodule.span ℂ (Wh ρ ψ)) := fun h W hW => by
  induction hW using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_rightTranslate_mem hx h)
  | zero => exact (show rt h (0 : GLv (Fin n) v → ℂ) = 0 from rfl) ▸ zero_mem _
  | add x y _ _ a b => exact (show rt h (x + y) = rt h x + rt h y from rfl) ▸ add_mem a b
  | smul c x _ a => exact (show rt h (c • x) = c • rt h x from rfl) ▸ Submodule.smul_mem _ c a
theorem whittakerFunction_smooth (hs : SymplecticTransfer.Smooth ρ.π) (y) : SymplecticTransfer.FSmooth (Wf ρ.π Λ y) :=
  SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 hs y).mono fun j e => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply, e])
theorem fix_vec (hs : SymplecticTransfer.Smooth ρ.π) {y} (h : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (Wf ρ.π Λ y) = Wf ρ.π Λ y) :
    ∃ y', (∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y' = y') ∧ Wf ρ.π Λ y' = Wf ρ.π Λ y := by
  have sm : SymplecticTransfer.FSmooth fun g => ρ.π g y := SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 hs y).mono fun j e => funext fun g => by
    simp [SymplecticTransfer.rightTranslate_apply₂, e])
  obtain ⟨ι, _, _, t, ht, hk⟩ := InducedModule.InductionCyclicSection.exists_sum_translates_fixed_by_integral sm
  have c0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card ι : ℂ)⁻¹ • ∑ i, ρ.π (t i) y, fun k hk' => ?_, ?_⟩
  · have := congrFun (hk k hk') 1
    simp only [SymplecticTransfer.rightTranslate_apply₂, Finset.sum_apply, one_mul, map_mul, Module.End.mul_apply] at this
    rw [map_smul, map_sum, this]
  · show WfL ρ Λ _ = _
    rw [map_smul, map_sum, Finset.sum_congr rfl fun i _ => show WfL ρ Λ (ρ.π (t i) y) = Wf ρ.π Λ y from
      (LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply y (t i)).symm.trans (h _ (ht i)), Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ c0, one_smul]
theorem fix_cs (S : WhittakerTypeFunctional ρ.π ψ Λ) {α} (h : HeckeM ρ α) (hψ : SymplecticTransfer.Unram v ψ) {Wc} (c : SymplecticTransfer.IsCasselmanShalika ψ α Wc) {W} (hW : W ∈ Wh ρ ψ)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) : W = W 1 • Wc := by
  obtain ⟨y, rfl⟩ := S.wh.1 hW
  obtain ⟨y', a, e⟩ := fix_vec S.s hK
  rw [← e]
  exact funext fun g => by simpa [Wf] using RankinSelbergTheory.hecke_cs S.s h hψ S.w a c g
theorem sph_cs (S : WhittakerTypeFunctional ρ.π ψ Λ) {α} (h : HeckeM ρ α) (hψ : SymplecticTransfer.Unram v ψ) {W} (hW : W ∈ Wh ρ ψ) (s : SymplecticTransfer.IsNormalizedSphericalGL W) : SymplecticTransfer.IsCasselmanShalika ψ α W := by
  obtain ⟨Wc, c⟩ := LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika (n := n) hψ α
  have := fix_cs S h hψ c hW s.2
  rw [s.1, one_smul] at this
  exact this ▸ c
def IsGeneratedBySphericalVectors (ρ : Rp (GLv (Fin n) v)) : Prop := ∀ A : Submodule ℂ ρ.Y, (∀ g, ∀ y ∈ A, ρ.π g y ∈ A) →
  (∀ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) → y ∈ A) → A = ⊤
theorem exists_spherical_whittaker_apply_one (S : WhittakerTypeFunctional ρ.π ψ Λ) {α} (h : HeckeM ρ α) (hψ : SymplecticTransfer.Unram v ψ) (G : IsGeneratedBySphericalVectors ρ) :
    ∃ W, UnitaryConverseTheorem.IsSphericalGenerator (Submodule.span ℂ (Wh ρ ψ)) W ∧ W 1 = 1 := by
  obtain ⟨Wc, c⟩ := LocalHarmonicAnalysis.Sph.exists_isCasselmanShalika (n := n) hψ α
  have one := RankinSelbergTheory.cs_one c
  let B : Submodule ℂ (GLv (Fin n) v → ℂ) := Submodule.span ℂ (Set.range fun g => rt g Wc)
  have rB : SymplecticTransfer.IsRightInvariantSpace B := fun g W hW => by
    induction hW using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact Submodule.subset_span ⟨g * a, funext fun z => by simp [SymplecticTransfer.rightTranslate_apply₂, mul_assoc]⟩
    | zero => exact (show rt g (0 : GLv (Fin n) v → ℂ) = 0 from rfl) ▸ zero_mem _
    | add x y _ _ a b => exact (show rt g (x + y) = rt g x + rt g y from rfl) ▸ add_mem a b
    | smul c x _ a => exact (show rt g (c • x) = c • rt g x from rfl) ▸ Submodule.smul_mem _ c a
  have val : ∀ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) → Wf ρ.π Λ y = Λ y • Wc := fun y a =>
    funext fun g => by simpa [Wf] using RankinSelbergTheory.hecke_cs S.s h hψ S.w a c g
  have inv : ∀ {C : Submodule ℂ (GLv (Fin n) v → ℂ)}, SymplecticTransfer.IsRightInvariantSpace C → ∀ g, ∀ y ∈ C.comap (WfL ρ Λ), ρ.π g y ∈ C.comap (WfL ρ Λ) :=
    fun {C} r g y hy => by
      show Wf ρ.π Λ (ρ.π g y) ∈ C
      rw [← LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply]; exact r g _ hy
  obtain ⟨y, a, y0⟩ : ∃ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k y = y) ∧ Λ y ≠ 0 := by
    by_contra z
    push Not at z
    have := G ((⊥ : Submodule ℂ _).comap (WfL ρ Λ)) (inv fun g f hf => by rw [(Submodule.mem_bot ℂ).1 hf]; exact zero_mem _)
      fun y a => by show Wf ρ.π Λ y ∈ (⊥ : Submodule ℂ _); rw [val y a, z y a, zero_smul]; exact zero_mem _
    obtain ⟨y, e⟩ := S.one
    have m : y ∈ (⊥ : Submodule ℂ (GLv (Fin n) v → ℂ)).comap (WfL ρ Λ) := this ▸ Submodule.mem_top
    have := congrFun ((Submodule.mem_bot ℂ).1 m) 1
    simp [WfL, Wf, e] at this
  have mem : Wc ∈ Submodule.span ℂ (Wh ρ ψ) := by
    have := Submodule.smul_mem _ (Λ y)⁻¹ (wf_mem S y)
    rwa [val y a, smul_smul, inv_mul_cancel₀ y0, one_smul] at this
  refine ⟨Wc, ⟨mem, fun e => by simp [e] at one, fun k hk => RankinSelbergTheory.isCasselmanShalika_rightTranslate c hk,
    fun W hW hK => ⟨W 1, fix_cs S h hψ c (span_whittaker S ▸ hW) hK⟩, le_antisymm (Submodule.span_le.2 ?_) fun W hW => ?_⟩, one⟩
  · rintro _ ⟨g, rfl⟩; exact span_whittaker_rightInvariant ρ ψ g _ mem
  · obtain ⟨y', rfl⟩ := wf_of_mem S hW
    have := G (B.comap (WfL ρ Λ)) (inv rB) fun y a => by
      show Wf ρ.π Λ y ∈ B
      rw [val y a]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, SymplecticTransfer.rightTranslate_one₃ _⟩)
    exact (this ▸ Submodule.mem_top : y' ∈ B.comap (WfL ρ Λ))
theorem isGeneratedBySphericalVectors_of_genBy {β : SymplecticTransfer.Blocks n} {Δ : ∀ i, Rp (GLv (β.B i) v)}
    (h : InducedModule.GenBy (ParabolicInducedSpace β Δ 0) {F | F ∈ ParabolicInducedSpace β Δ 0 ∧ ∀ k ∈ IntegralGLSubgroup v _, rt k F = F}) : IsGeneratedBySphericalVectors (parabolicProduct β Δ) := fun A r a => by
  have := h.2 (Submodule.map (ParabolicInducedSpace β Δ 0).subtype A) (Submodule.map_subtype_le _ _)
    (by rintro g _ ⟨y, hy, rfl⟩; exact ⟨_, r g y hy, rfl⟩)
    (by rintro F ⟨m, hF⟩; exact ⟨⟨F, m⟩, a _ fun k hk => Subtype.ext (hF k hk), rfl⟩)
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, hz, e⟩ : y.1 ∈ Submodule.map (ParabolicInducedSpace β Δ 0).subtype A := this.symm ▸ y.2
  exact (Subtype.ext e : z = y) ▸ hz
theorem quo_self {β : SymplecticTransfer.Blocks n} {Δ : ∀ i, Rp (GLv (β.B i) v)} : AutomorphicComparison.Quo (ParabolicInducedSpace β Δ 0) (parabolicProduct β Δ) :=
  AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β Δ 0) LinearMap.id Function.surjective_id fun _ _ => rfl
end gen
variable {x : Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {β : SymplecticTransfer.Blocks n} {Δ : ∀ i, Rp (GLv (β.B i) x.v)}
theorem cc_std (h : ∀ i, (Δ i).Good) : IsLocalCentralCharacter (parabolicProduct β Δ) (ccM ((Finset.univ.val.map fun i => cl (Δ i)).bind supp)) := by
  have := ZelevinskyClassification.cc_quo (quo_self (β := β) (Δ := Δ)) fun i => cc_spec (h i)
  convert this using 1
  have k : ∀ (s : Multiset (Fin β.r)), ccM ((s.map fun i => cl (Δ i)).bind supp) = (s.map fun i => cc (cl (Δ i))).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons i s ih =>
      rw [Multiset.map_cons, Multiset.cons_bind, multisetCentralChar_add, ih, multisetCentralChar_support (by rw [dm_class_eq_card (h i)]; exact LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)]; simp
  exact k _
theorem lt_re (h : IsLanglandsType β Δ) {w : Fin β.r → ℂ} (e : ∀ i, cl (Δ i) = ch (nu x (w i))) : Antitone fun i => (w i).re := by
  obtain ⟨t, a, h⟩ := h
  have : (fun i => (w i).re) = t := funext fun i => by
    obtain ⟨m, σ, k, s, ex⟩ := h i
    have sg : LocalHarmonicAnalysis.GeometricLemma.IsSegmentClassOf (cl (Δ i)) (cl σ) k := ⟨_, _, _, _, s, cl_rx' _ _, rfl⟩
    have e1 := hasCentralExponent_of_discrete ⟨_, _, sg⟩
    rw [sg.nx, Ex.nx sg.cu.pos ((ex_cl s.1.2.1).2 ex), e i] at e1
    exact AutomorphicTensorProduct.TensorLocalData.re_eq_of_hasCentralExponent_character e1
  exact this ▸ a
theorem sph_nu {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {z} (e : cl ρ = ch (nu x z)) : ρ.Sph := by
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  exact ⟨y, y0, fun k hk => by rw [ParahoricSubgroups.nu_pi e, SymplecticTransfer.norm_det_integralGLSubgroup hk]; simp⟩
theorem isGeneratedBySphericalVectors_standard (S : SupercuspidalCorrespondenceExists) (h : IsLanglandsType β Δ) {w : Fin β.r → ℂ} (e : ∀ i, cl (Δ i) = ch (nu x (w i))) : IsGeneratedBySphericalVectors (parabolicProduct β Δ) := by
  have P := LocalCoefficients.Det.locP S
  have W := LocalCoefficients.wlf
  have g := lt_good h
  have c : ∀ i, Fintype.card (β.B i) = 1 := fun i => by rw [← dm_class_eq_card (g i), e i, dim_charClass (nu_cont _)]
  have r : ∀ i, rec' x _ (Δ i) = {Lc.un x (w i)} := fun i => by
    have g' : ((triv (GLv (β.B i) x.v)).tw (w i)).Good := Lc.good_tw Lc.good_triv _
    have iso := LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (g i) g' ((e i).trans (CuspFormLocalComponents₂.cl_triv_tw (c i) _).symm)
    rw [← Lc.rec_nu W P (c i)]
    exact (Lc.isRec P.ht x).iso _ _ (Equiv.refl _) _ _ (g i) (iso.imp fun e he g y => he g y)
  refine isGeneratedBySphericalVectors_of_genBy ((InducedModule.fgFin _ x.v n β Δ g).2 fun τ gτ q => (P.cas x _ τ gτ).2 ?_)
  rw [(Lc.isRec P.ht x).lang n β Δ _ τ (fun i => ⟨g i, r i⟩) (fun i j l p => ?_) gτ q]
  · exact AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ Lc.unramified_unramifiedPoint _
  · have := Lc.prec_lt p
    have k := lt_re h e l.le
    simp only [Lc.un, Lc.tw1, zero_add] at this k
    linarith
theorem hecke_std (g : ∀ i, (Δ i).Good) {w : Fin β.r → ℂ} (e : ∀ i, cl (Δ i) = ch (nu x (w i))) :
    ∃ hr : n = β.r, HeckeM (parabolicProduct β Δ) fun a => (qv x.v : ℂ) ^ (-w (a.cast hr)) := by
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat β Δ (List.ofFn fun i => ch (nu x (w i))) := ⟨g, congrArg List.ofFn (funext e)⟩
  have hr : n = β.r := by
    refine d.sum.symm.trans ?_
    rw [List.map_ofFn, List.sum_ofFn]; simp [dim_charClass (nu_cont _)]
  refine ⟨hr, sph_iff.2 (ParahoricSubgroups.sec (κ := fun _ => 0) fun j => sph_iff.1 (sph_nu (g j) (e j))), fun a => w (a.cast hr), ?_, fun _ => rfl⟩
  have d' : LocalHarmonicAnalysis.LinkedSegments.Dat (borel n) (fun a => (triv (GLv ((borel n).B a) x.v)).tw (w (a.cast hr)))
      (List.ofFn fun i => ch (nu x (w i))) := ⟨fun a => Lc.good_tw Lc.good_triv _, by
    rw [List.ofFn_congr hr.symm]
    exact congrArg List.ofFn (funext fun a => CuspFormLocalComponents₂.cl_triv_tw (CuspFormLocalComponents₂.card_borel a) _)⟩
  have := (d.le d').subquotient_mono (Lc.subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace β Δ 0) quo_self)
  rwa [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := x) (β := borel n) (fun _ => AutomorphicRepresentationsGL.triv _)] at this
theorem factors_unramified_character_spherical (G : GoodPsi x ψ) (hm : 0 < m) {τ : Rp (GLv (Fin m) x.v)} (g : τ.Good) (w : Generic τ ψ) {γ} (hγ : HeckeM τ γ) {z P Pd ε}
    (d : IsClassRankinSelbergData ψ (cl τ) (ch (nu x z)) P Pd ε) : P = RankinSelbergTheory.rankinSelbergEulerPolynomial γ (fun _ : Fin 1 => (qv x.v : ℂ) ^ (-z)) ∧
      Pd = RankinSelbergTheory.rankinSelbergEulerPolynomial γ⁻¹ (fun _ : Fin 1 => (qv x.v : ℂ) ^ (-z))⁻¹ ∧ (SymplecticTransfer.Unram x.v ψ → ε = 1) := by
  have g' := good_chr (nu_cont (x := x) z)
  have o := LocalCoefficients.BaseChangeRankOne.one_chr (ι := Fin 1) (nu x z)
  have hh : HeckeM (LocalCoefficients.chr x (nu x z)) fun _ : Fin 1 => (qv x.v : ℂ) ^ (-z) :=
    (o.hecke (nu_cont z) _).2 ⟨o.sph.1 (sph_nu g' rfl), (AutomorphicTensorProduct.TensorLocalData.nu_unif z).symm⟩
  exact RankinSelbergTheory.le_unr hm one_pos g g' hγ hh G.1 G.2 w ((generic_class_iff_generic g').1 d.pos.2.2) (d.any g g')
theorem eul_prod {α : Fin n → ℂ} {γ : Fin m → ℂ} : ∏ a, RankinSelbergTheory.rankinSelbergEulerPolynomial γ (fun _ : Fin 1 => α a) = RankinSelbergTheory.rankinSelbergEulerPolynomial α γ := by
  simp [RankinSelbergTheory.rankinSelbergEulerPolynomial, mul_comm]
end FontaineMazurTheory.D
