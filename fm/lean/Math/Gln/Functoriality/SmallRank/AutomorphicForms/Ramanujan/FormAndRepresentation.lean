import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace FormCuspidalModel
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm pull)
open AutomorphicRepresentationsGL.Lc (RIso.symm)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open CompletionIsometryTransport
theorem jacquetExponentsSatisfy_local_of_form {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ} {π : Cusp K (Fin n)} {P : ℝ → Prop} {v : Pl K}
    (hu : SatakeLocalComponentProperties) (hl : Link φ π) (hs : JacquetExponentsSatisfy₂ P v φ) : JacquetExponentsSatisfy P (π.loc v) := by
  obtain ⟨y, y0, hy⟩ := hl.1 v hs.1
  obtain ⟨ϖ, hϖ, hb⟩ := hs.2
  obtain ⟨hg, -, -, -⟩ := hu K n π v
  refine ⟨ϖ, hϖ, fun i hi hi' z c hz hc => ?_⟩
  let ρ := π.loc v
  let T := ρ.π (blockScalarDiagonal i ϖ)
  have hW : ∀ w ∈ JacquetModuleKernel ρ i, T w ∈ JacquetModuleKernel ρ i := JacquetExponentRoots.jacquetModuleKernel_stable_blockScalarDiagonal ϖ
  let S : Submodule ℂ ρ.Y := Submodule.span ℂ (Set.range fun h : AutomorphicComparison.GLv (Fin n) v => ρ.π h y)
  have inv : ∀ h, ∀ ξ ∈ S, ρ.π h ξ ∈ S := fun h ξ hξ => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hξ
    · rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨h * g, by simp [map_mul, Module.End.mul_apply]⟩
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact S.add_mem ha hb
    · intro t a _ ha; rw [map_smul]; exact S.smul_mem _ ha
  have top : S = ⊤ := (hg.2.2 S inv).resolve_left fun e => y0 (by
    have : y ∈ S := Submodule.subset_span ⟨1, by simp⟩
    rw [e] at this; simpa using this)
  have le : S ≤ JacquetExponentRoots.PolynomialKilledModulo (JacquetModuleKernel ρ i) T (fun c => P (‖c‖ * √(q v) ^ (i * (n - i)))) hW := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    obtain ⟨p, s, p0, ne, pr, h0⟩ := hb i hi hi' h
    exact ⟨p, p0, pr, JacquetExponentRoots.avg hy p s ne h h0⟩
  obtain ⟨p, p0, pr, pz⟩ := le (top ▸ Submodule.mem_top : z ∈ S)
  exact pr c (JacquetExponentRoots.root_of hW p0 hz hc pz)
theorem jacquetExponentsSatisfy_of_iso {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {P : ℝ → Prop} {ρ ρ' : Rp (GLv (Fin n) v)}
    (e : IsIsomorphicRep ρ ρ') (s : JacquetExponentsSatisfy P ρ) : JacquetExponentsSatisfy P ρ' := by
  obtain ⟨e, he⟩ := e
  have he' : ∀ g y, e.symm (ρ'.π g y) = ρ.π g (e.symm y) := fun g y => e.injective (by simp [he])
  obtain ⟨ϖ, hϖ, s⟩ := s
  exact ⟨ϖ, hϖ, fun i i0 i1 y a hy ha => s i i0 i1 (e.symm y) a (fun z => hy (by simpa using map_mem_jacquetModuleKernel_of_intertwining e he z))
    (by simpa [he'] using map_mem_jacquetModuleKernel_of_intertwining e.symm he' ha)⟩
theorem jacquetExponentsSatisfy_pullback {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {n : ℕ} {P : ℝ → Prop}
    {c : Fv K v ≃+* Fv L w} (h : IsNormPreservingLocalIso c) {ρ : Rp (GLv (Fin n) w)} (s : JacquetExponentsSatisfy P ρ) : JacquetExponentsSatisfy P (pull c ρ) := by
  obtain ⟨ϖ, hϖ, s⟩ := s
  have e : Units.map c.toRingHom.toMonoidHom (Units.map c.symm.toRingHom.toMonoidHom ϖ) = ϖ :=
    Units.ext (c.apply_symm_apply _)
  refine ⟨Units.map c.symm.toRingHom.toMonoidHom ϖ, unif_map h.symm hϖ, fun i i0 i1 y a hy ha => ?_⟩
  have t := s i i0 i1 y a (by rwa [jacquetModuleKernel_pullback] at hy) (by
    rw [jacquetModuleKernel_pullback] at ha
    have ha' : ρ.π (gm c (blockScalarDiagonal i (Units.map c.symm.toRingHom.toMonoidHom ϖ))) y - a • y ∈ JacquetModuleKernel ρ i := ha
    rwa [gm_dia_eq_dia_map, e] at ha')
  have q : RamanujanSelberg.q v = RamanujanSelberg.q w := h.q
  rwa [q]
theorem rel {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) (y : UC K) :
    ∃ x : UC k, ClauseTransportFieldIso.Rel σ (plE σ) x y ∧ ∀ P v, JacquetExponentsSatisfy P (y.1.2.loc v) → JacquetExponentsSatisfy P (x.1.2.loc (plE σ v)) := by
  obtain ⟨⟨n, π⟩, hn, hu⟩ := y
  let π' : Cusp k (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  have key : ∀ v, (sph (⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩ : UC k) (plE σ v) ↔ sph (⟨⟨n, π⟩, hn, hu⟩ : UC K) v) ∧
      (sph (⟨⟨n, π⟩, hn, hu⟩ : UC K) v → sat (⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩ : UC k) (plE σ v) = sat (⟨⟨n, π⟩, hn, hu⟩ : UC K) v) ∧
      (AutomorphicRepresentationsGL.SCusp (π'.loc (plE σ v)) ↔ AutomorphicRepresentationsGL.SCusp (π.loc v)) ∧ (CasselmanExponentBound₂ (π'.loc (plE σ v)) ↔ CasselmanExponentBound₂ (π.loc v)) ∧
      (∀ P, JacquetExponentsSatisfy P (π.loc v) → JacquetExponentsSatisfy P (π'.loc (plE σ v))) := fun v => by
    obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ n π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
    have tp : IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm⟩
    have I : IsIsomorphicRep (pull c (π.loc v)) (π'.loc (plE σ v)) := (LocalHarmonicAnalysis.locAll.1 k n π' (plE σ v)).2.2.1 _ c3
    refine ⟨both (fun _ _ => sph_iso) (fun _ _ => sph_iso) (fun _ => sph_pull tp) (fun _ => sph_pull tp.symm) I,
      fun _ => ?_, both (fun _ _ => sc_iso) (fun _ _ => sc_iso) (fun _ => sc_pull tp) (fun _ => sc_pull tp.symm) I,
      both (fun _ _ => casselmanExponentBound_of_iso) (fun _ _ => casselmanExponentBound_of_iso) (fun _ => casselmanExponentBound_pullback tp) (fun _ => casselmanExponentBound_pullback tp.symm) I,
      fun P h => jacquetExponentsSatisfy_of_iso I (jacquetExponentsSatisfy_pullback tp h)⟩
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext t
    exact propext (exists_congr fun α => and_congr_left' (both (fun _ _ => heckeEigenvalues_of_iso) (fun _ _ => heckeEigenvalues_of_iso)
      (fun _ => heckeEigenvalues_pullback tp) (fun _ => heckeEigenvalues_pullback tp.symm) I))
  exact ⟨⟨⟨n, π'⟩, hn, unit_tr σ hu e⟩, ⟨rfl, fun τ => inf_tr σ e τ, fun v => (key v).1, fun v => (key v).2.1,
    fun v => (key v).2.2.1, fun v => (key v).2.2.2.1⟩, fun P v => (key v).2.2.2.2 P⟩
theorem dnG {K : Type} [Field K] [NumberField K] (f : Form K) : ∃ π : UC K, π.1.1 = f.n ∧
    (∀ v a, Sat v f.φ a → sph π v ∧ sat π v = a) ∧ (∀ τ l, HasInfinitesimalCharacter τ f.φ l → inf π τ = l) ∧
    (∀ P v, JacquetExponentsSatisfy₂ P v f.φ → JacquetExponentsSatisfy P (π.1.2.loc v)) ∧ (TpR π → f.Tempered) := by
  have hL := hkL
  have sU := satakeLocalComponentProperties_holds
  have lD := linkedFormLocalComparison_holds
  have jE := jacquetContractingOperatorEigenvalueBound_holds
  have iA := exists_adelicModelComparison
  have iB := isoB
  have sD := sanDom
  have iD := isoD
  have bd := bdd
  have s2 := spec2
  have uH := upH
  have cM := quotientMeasurePeterssonProduct_holds
  have tA := temperedAtOfKFiniteVector_holds
  have l2f := l2F
  have l2g := l2G
  have l2i := l2I
  have eZ := halfIntegralExponentsVanish_holds
  obtain ⟨π, hU, hl⟩ := down K f
  have hd := fun v => lD hL sU K f.n f.φ π v hl
  have hI := hl.2
  have hs : ∀ v a, Sat v f.φ a → (π.loc v).Sph ∧ satR π v = a := fun v a h => (hd v).1 a h
  obtain ⟨e, he⟩ := iA K f.n
  obtain ⟨-, hjF, hjR, hjC, -⟩ := iB K f.n e he
  refine ⟨⟨⟨f.n, π⟩, f.pos, hU⟩, rfl, hs, hI, fun P v h => jacquetExponentsSatisfy_local_of_form sU hl h, fun hT => ?_⟩
  have hz := eZ K ⟨⟨f.n, π⟩, f.pos, hU⟩ hT.2.2
  obtain ⟨h1, h2, h3⟩ := hT
  have hB : f.Bounds := by
    unfold Form.Bounds
    refine ⟨fun v a h z hz => ?_, fun v i c hi hi' h => ?_, fun τ l h z hz => ?_⟩
    · obtain ⟨hs', ha⟩ := (hd v).1 a h
      exact (h1 v hs').2 z (by show z ∈ satR π v; rw [ha]; exact hz)
    · exact jE K f.n v _ (sU K f.n π v).1.1 (h2 v) i c hi hi' ((hd v).2.2 i c h)
    · exact h3 τ z (by show z ∈ π.inf τ; rw [hI τ l h]; exact hz)
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_, hB⟩
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs _ (finitePlaceEmbedding v) fun φ' B hS => ?_
    simp only [hjF]
    exact l2g l2f sU K f.n φ' π B v hS (h2 v)
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs ℝ
      (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) fun φ' B hS => ?_
    have e1 : ∀ h, e (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw) h) = jR ⟨w, hw⟩ h := hjR ⟨w, hw⟩
    simp only [e1]
    exact (l2i K f.n φ' π B hS).1 ⟨w, hw⟩ (hz.1 ⟨w, hw⟩)
  · refine tA iA iB sD iD bd s2 hL sU uH cM K f.n f.φ π e f.pos hU he hs ℂ
      (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) fun φ' B hS => ?_
    have e1 : ∀ h, e (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw) h) = jC ⟨w, hw⟩ h := hjC ⟨w, hw⟩
    simp only [e1]
    exact (l2i K f.n φ' π B hS).2 ⟨w, hw⟩ (hz.2 ⟨w, hw⟩)
end FormCuspidalModel
end CyclicBaseChange
