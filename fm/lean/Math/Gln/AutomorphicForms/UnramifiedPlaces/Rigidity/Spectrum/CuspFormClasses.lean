import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.CuspFormClasses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ExistenceOfLevel

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (act InCuspidalClass)
open GeneralLinearForms.Arcs (Bump zInf InClass)
open Grand.Cusp (IsForm IsCusp)
variable {n : ℕ}

namespace Classes

def lis (n : ℕ) (a : Sys ℚ) (v : Pl ℚ) (i : Fin n) : ℂ := (a v).toList.getD i 0

lemma map_lis_eq_of_card_eq {a : Sys ℚ} {v : Pl ℚ} (h : (a v).card = n) : Finset.univ.val.map (lis n a v) = a v := by
  have hl : (a v).toList.length = n := by simpa using h
  rw [Fin.univ_val_map]
  refine Eq.trans (congrArg _ ?_) (Multiset.coe_toList (a v))
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp [lis, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

lemma decompositionProperty_top (γ : GL (Fin n) ℚ) : IsUnipotentFromRow n γ := fun a _ h => absurd a.2 (not_lt.2 h)

lemma isCusp {φ : Fn n} (h : Au φ) (c : IsCuspidalFunction₂ φ) : IsCusp φ := by
  by_cases h0 : φ = 0
  · exact h0 ▸ Grand.Cusp.IsCusp.zero
  have inv : ∀ (γ : GL (Fin n) ℚ) g, φ (GeneralLinearGroup.map (algebraMap ℚ (Ad ℚ)) γ * g) = φ g := fun γ g => h.inv γ g (decompositionProperty_top γ)
  refine (Grand.Cusp.isCuspForm_iff.1 ⟨h0, h.cont, h.bdd, inv, ?_⟩).2
  intro _ _ μ _ i hi hin g
  simp only [Main.SatakeParameterComparison.unipotent_eq]
  refine (LanglandsGroupStatements.integral_const_term h.cont h.bdd inv μ i g).trans ?_
  rw [c.2 i hi hin g, smul_zero]

lemma hasSat {a : Sys ℚ} {v : Pl ℚ} {φ : Fn n} (h : Sat v φ (a v)) : RamanujanBound.Statement.HasSatake v φ (lis n a v) :=
  Main.SatakeParameterComparison.hasSatake (by rwa [map_lis_eq_of_card_eq h.1])

lemma inClass {a : Sys ℚ} {φ : Fn n} (h : Au φ) (c : IsCuspidalFunction₂ φ) (l : Lvl φ) (s : ∀ᶠ v in cofinite, Sat v φ (a v)) : InClass (lis n a) φ := by
  rw [eventually_cofinite] at s
  refine ⟨⟨s.toFinset, isCusp h c, fun v hv => hasSat (by simpa using hv)⟩, ?_⟩
  obtain ⟨M, -, hM⟩ := l
  obtain ⟨m, hm, hs⟩ := RamanujanBound.Cusp.Spectrum.exists_principal_subset ((adelicAnalysis_aux_three_holds ℚ n).opn 1 M one_pos)
  refine ⟨m, hm, fun κ hκ g => hM κ g ⟨?_, (hs hκ).2⟩⟩
  have e : glInfiniteComponent κ = 1 := (RamanujanBound.Cusp.Spectrum.mem_principal.1 hκ).1
  simp [e]

lemma inClass_of {a : Sys ℚ} {φ : Fn n} (h : Mem a φ) : InClass (lis n a) φ := inClass h.toAu h.cu h.lvl h.sat

lemma centre_eq (z : (Ad ℚ)ˣ) : (RamanujanBound.Cusp.Spectrum.centre z : G ℚ n) = blockScalarDiagonal n z := by
  refine Units.ext ?_
  show Matrix.scalar _ _ = diagonal _
  rw [Matrix.scalar_apply]
  congr 1
  funext a
  simp

lemma exch {α : Pl ℚ → Fin n → ℂ} {φ ψ : Fn n} (h : InClass α φ) (h' : InClass α ψ) (h0 : ψ ≠ 0) {z : (Ad ℚ)ˣ} {c : ℂ}
    (hc : ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) (g : G ℚ n) : φ (blockScalarDiagonal n z * g) = c * φ g := by
  obtain ⟨⟨S, hS⟩, -⟩ := h
  obtain ⟨⟨T, hT⟩, -⟩ := h'
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have e := (hS.mono (Finset.subset_union_left (s₂ := T))).exchange (hT.mono Finset.subset_union_right) z g x
  rw [centre_eq, hc] at e
  exact mul_right_cancel₀ hx (by rw [e]; ring)

lemma isFlatAutomorphic_zero : Fa (0 : Fn n) := ⟨⟨⟨continuous_const, 0, by simp⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

lemma mem_of (hn : 0 < n) {a : Sys ℚ} {φ ψ : Fn n} (hψ : Mem a ψ) (h0 : ψ ≠ 0) (h : InClass (lis n a) φ) : Mem a φ := by
  have s : ∀ᶠ v in cofinite, Sat v φ (a v) := ((Arcs.LocalZetaIntegralTheory.sat_ae h).and hψ.sat).mono fun v hv => by
    have := hv.1; rwa [map_lis_eq_of_card_eq hv.2.1] at this
  by_cases z : φ = 0
  · subst z
    obtain ⟨M, hM, -⟩ := hψ.lvl
    exact ⟨isFlatAutomorphic_zero, ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp [avg]⟩, ⟨M, hM, fun _ _ _ => rfl⟩, s⟩
  have c := Arcs.LocalZetaIntegralTheory.cusp_of h z
  obtain ⟨-, -, l⟩ := Arcs.LocalZetaIntegralTheory.cl_of hn h c h z
  have cu := (adelicAnalysis_cusp_holds ℚ n φ).1 c
  exact ⟨⟨⟨⟨c.cont, c.bdd⟩, cu.1⟩, fun x g => (exch h (inClass_of hψ) h0 (c := 1) (fun g => by rw [hψ.flat, one_mul]) g).trans (one_mul _)⟩, cu, l, s⟩

lemma mem_congr {a b : Sys ℚ} (e : a =ᶠ[cofinite] b) {φ : Fn n} (h : Mem a φ) : Mem b φ :=
  ⟨h.toFa, h.cu, h.lvl, (h.sat.and e).mono fun _ hv => hv.2 ▸ hv.1⟩

lemma cusp {a : Sys ℚ} {φ : Fn n} (h : Mem a φ) (h0 : φ ≠ 0) : IsCuspForm φ := Arcs.LocalZetaIntegralTheory.cusp_of (inClass_of h) h0

lemma satake_unique₂ {v : Pl ℚ} {φ : Fn n} {a b : Multiset ℂ} (h0 : φ ≠ 0) (h : Sat v φ a) (h' : Sat v φ b) : a = b :=
  satake_parameters_unique ℚ v n φ a b h0 h h'

lemma cl_iff (hn : 0 < n) {a : Sys ℚ} {φ : Fn n} (h : Mem a φ) (h0 : φ ≠ 0) (φ' : Fn n) : InCuspidalClass ⟨n, hn, φ, cusp h h0⟩ φ' ↔ φ' ≠ 0 ∧ Mem a φ' := by
  refine ⟨fun ⟨c, s, l⟩ => ⟨c.ne, mem_of hn h h0 ?_⟩, fun c => Arcs.LocalZetaIntegralTheory.cl_of hn (inClass_of h) _ (inClass_of c.2) c.1⟩
  have cu := (adelicAnalysis_cusp_holds ℚ n φ').1 c
  refine inClass ⟨⟨c.cont, c.bdd⟩, cu.1⟩ cu l ((Eventually.and s h.sat).mono ?_)
  rintro v ⟨⟨b, h1, h2⟩, h3⟩
  exact satake_unique₂ h0 h1 h3 ▸ h2

lemma has_iff (hn : 0 < n) (σ : Class n) (φ : Fn n) : σ.Has φ ↔ InClass σ.al φ :=
  let ⟨_, h0, h⟩ := σ.ex
  ⟨inClass_of, mem_of hn h h0⟩

lemma sub (hn : 0 < n) (σ : Class n) : ∃ V : Submodule ℂ (Fn n), ∀ φ, φ ∈ V ↔ σ.Has φ := by
  have z : InClass σ.al 0 := (Arcs.s_class.zero n σ.al ∅).1
  refine ⟨⟨⟨⟨{φ | InClass σ.al φ}, fun {f f'} h h' => ?_⟩, z⟩, fun c f h => ?_⟩, fun φ => (has_iff hn σ φ).symm⟩
  · have := Arcs.CuspClassStability.lin 1 h h'
    rwa [one_smul] at this
  · have := Arcs.CuspClassStability.lin c h z
    rwa [add_zero] at this

lemma ext (σ σ' : Class n) (e : σ.sat =ᶠ[cofinite] σ'.sat) : σ = σ' := by
  have k (σ σ' : Class n) (e : σ.sat =ᶠ[cofinite] σ'.sat) (v) (h : σ.sat v ≠ 0) : σ.sat v = σ'.sat v := by
    obtain ⟨φ, h0, h1, h2⟩ := σ.ram v h
    exact satake_unique₂ h0 (σ.sph v φ h0 h1 h2) (σ'.sph v φ h0 (mem_congr e h1) h2)
  have : σ.sat = σ'.sat := funext fun v => by
    by_cases h : σ.sat v = 0
    · by_cases h' : σ'.sat v = 0
      · rw [h, h']
      · exact (k σ' σ e.symm v h').symm
    · exact k σ σ' e v h
  cases σ; cases σ'; cases this; rfl

lemma unit (U : Main.Unramified ℚ) (hn : 0 < n) (σ : Class n) (v) : (∀ z ∈ σ.sat v, ‖z‖ = 1) ∧ (σ.sat v ≠ 0 → (σ.sat v).card = n) := by
  by_cases h : σ.sat v = 0
  · simp [h]
  obtain ⟨φ, h0, h1, h2⟩ := σ.ram v h
  have s := σ.sph v φ h0 h1 h2
  exact ⟨U ⟨n, hn, φ, cusp h1 h0⟩ v _ s, fun _ => s.1⟩

lemma adj (hn : 0 < n) {φ φ' : Fn n} (h : Fa φ) (h' : Fa φ') (ne : ip φ φ' ≠ 0) {v a b} (s : Sat v φ a) (s' : Sat v φ' b) (u : ∀ z ∈ b, ‖z‖ = 1) : a = b := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  let F : AdelicBoundedContinuous ℚ n := .ofNormedAddCommGroup φ h.cont C hC
  let F' : AdelicBoundedContinuous ℚ n := .ofNormedAddCommGroup (fun g => conj (φ' g)) (continuous_conj.comp h'.cont) C' fun g => by simpa using hC' g
  have e := s_RankinSelbergIntegrals_St_perP ℚ n F F' 1 0 v a (b.map fun z => conj z) 1 hn h.inv (fun γ g q => congrArg conj (h'.inv γ g q))
    ⟨continuous_const, by simp, by simp⟩ (fun t j _ => by simp) s ((s_IwahoriForms_St_barS ℚ v n φ').1 b s')
    (fun y g g' => by
      show φ _ * conj (φ' _) * _ = _ * (φ g * conj (φ' g'))
      rw [h.flat, h'.flat]; simp)
    (by
      refine fun c => ne (Eq.trans ?_ c)
      simp [per, ip, slabMeasure, F, F'])
  rw [e, Multiset.map_map]
  refine (Multiset.map_congr rfl fun z hz => ?_).trans (Multiset.map_id b)
  have := Complex.inv_eq_conj (u z hz)
  simp [qs, ← this]

lemma act_eq (μ : G ℚ n →₀ ℂ) (φ : Fn n) : act μ φ = ∑ y ∈ μ.support, μ y • fun g => φ (g * y) := by
  funext g
  simp [act, Finsupp.sum, Finset.sum_apply]

lemma api (U : Main.Unramified ℚ) (hn : 0 < n) (σ : Class n) : CuspidalClassProperties σ where
  sub := sub hn σ
  keep φ h := by
    have h' := (has_iff hn σ φ).1 h
    have r (y) : σ.Has fun g => φ (g * y) := (has_iff hn σ _).2 (Arcs.EigenvectorTotality.inClass_right h' y)
    refine ⟨r, fun μ => ?_, fun β s hβ => (has_iff hn σ _).2 (Arcs.CuspClassStability.inf_class hβ s h'),
      fun v κ hκ => (has_iff hn σ _).2 (Arcs.s_class.loc n σ.al v κ φ ⟨hκ.1, hκ.2⟩ h').1⟩
    obtain ⟨V, hV⟩ := sub hn σ
    rw [act_eq, ← hV]
    exact V.sum_mem fun y _ => V.smul_mem _ ((hV _).2 (r y))
  ext := ext σ
  orth σ' φ φ' ne h h' := by
    by_contra c
    exact ne (ext σ σ' ((Eventually.and h.sat h'.sat).mono fun v hv => adj hn h.toFa h'.toFa c hv.1 hv.2 (unit U hn σ' v).1))
  cen := by
    obtain ⟨ψ, h0, h⟩ := σ.ex
    obtain ⟨η, c, e, -⟩ := (adelic_analysis_character_statement ℚ).1 ⟨n, hn, ψ, cusp h h0⟩
    exact ⟨η, fun φ hφ => ⟨c, fun z => exch (inClass_of hφ) (inClass_of h) h0 (e z)⟩⟩
  unit := unit U hn σ
  form φ h0 h := ⟨hn, cusp h h0, cl_iff hn h h0⟩
  arcs φ := ⟨has_iff hn σ φ, fun T h hT => by
    by_cases h0 : φ = 0
    · exact h0 ▸ Grand.Cusp.IsForm.zero
    · exact ⟨isCusp h.toAu h.cu, fun v hv => hasSat (σ.sph v φ h0 h (hT v hv))⟩⟩

lemma exists_class (hn : 0 < n) (a : Sys ℚ) (φ : Fn n) (h0 : φ ≠ 0) (h : Mem a φ) : ∃ σ : Class n, σ.Has φ ∧ σ.sat =ᶠ[cofinite] a := by
  choose β _ hβ using fun v => archimedean_converse_aux_one ℚ v ⟨n, hn, φ, cusp h h0⟩
  let b : Sys ℚ := fun v => if ∃ ψ : Fn n, ψ ≠ 0 ∧ Mem a ψ ∧ Sph v ψ then β v else 0
  have k (v) (ψ : Fn n) (z : ψ ≠ 0) (m : Mem a ψ) (s : Sph v ψ) : Sat v ψ (b v) := by
    have : b v = β v := if_pos ⟨ψ, z, m, s⟩
    rw [this]
    exact hβ v ψ ((cl_iff hn h h0 ψ).2 ⟨z, m⟩) s
  have e : b =ᶠ[cofinite] a := h.sat.mono fun v hv => satake_unique₂ h0 (k v φ h0 h hv.2.1) hv
  refine ⟨⟨b, ⟨φ, h0, mem_congr e.symm h⟩, fun v ψ z m s => k v ψ z (mem_congr e m) s, fun v hv => ?_⟩, mem_congr e.symm h, e⟩
  by_cases c : ∃ ψ : Fn n, ψ ≠ 0 ∧ Mem a ψ ∧ Sph v ψ
  · obtain ⟨ψ, z, m, s⟩ := c
    exact ⟨ψ, z, mem_congr e.symm m, s⟩
  · exact absurd (if_neg c) hv

lemma bessel {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Finset ι) (x : ι → E) (y : E)
    (o : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) (p : ∀ i, inner ℂ (x i) (x i) = inner ℂ (x i) y) : ∑ i ∈ F, ‖x i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set s := ∑ i ∈ F, x i
  have e1 : inner ℂ s y = ∑ i ∈ F, inner ℂ (x i) (x i) := by simp only [s, sum_inner, p]
  have e2 : inner ℂ s s = ∑ i ∈ F, inner ℂ (x i) (x i) := by
    conv_lhs => enter [2]; unfold s
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j _ h => o i j h.symm]
  have e3 : ‖s‖ ^ 2 = ∑ i ∈ F, ‖x i‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), e2, map_sum]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq _
  have e4 : ‖s‖ ^ 2 ≤ ‖s‖ * ‖y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), e2, ← e1]
    exact re_inner_le_norm _ _
  rw [← e3]
  nlinarith [norm_nonneg s, norm_nonneg y, sq_nonneg (‖s‖ - ‖y‖)]

lemma isFlatAutomorphic_add {f f' : Fn n} (h : Fa f) (h' : Fa f') : Fa (f + f') := by
  obtain ⟨C, hC⟩ := h.bdd
  obtain ⟨C', hC'⟩ := h'.bdd
  exact ⟨⟨⟨h.cont.add h'.cont, C + C', fun g => norm_add_le_of_le (hC g) (hC' g)⟩, fun γ g q => by simp [h.inv γ g q, h'.inv γ g q]⟩,
    fun x g => by simp [h.flat x g, h'.flat x g]⟩

lemma isFlatAutomorphic_sum {ι : Type} (F : Finset ι) {f : ι → Fn n} (h : ∀ i, Fa (f i)) : Fa (∑ i ∈ F, f i) :=
  Finset.sum_induction _ _ (fun _ _ => isFlatAutomorphic_add) isFlatAutomorphic_zero fun i _ => h i

lemma isFlatAutomorphic_of_decomposition {Φ : Fn n} {φ} (D : Dec Φ φ) : Fa Φ := by
  have s (F : Finset (Class n)) : Fa (∑ σ ∈ F, φ σ) := isFlatAutomorphic_sum F fun σ => (D.1 σ).toFa
  have k (g g') (e : ∀ f, Fa f → f g = f g') : Φ g = Φ g' :=
    tendsto_nhds_unique (D.2.tendsto_at g) ((D.2.tendsto_at g').congr fun F => (e _ (s F)).symm)
  refine ⟨⟨⟨D.2.continuous (Frequently.of_forall fun F => (s F).cont), ?_⟩, fun γ g q => k _ _ fun f h => h.inv γ g q⟩, fun x g => k _ _ fun f h => h.flat x g⟩
  obtain ⟨F, hF⟩ := (Metric.tendstoUniformly_iff.1 D.2 1 one_pos).exists
  obtain ⟨C, hC⟩ := (s F).bdd
  refine ⟨C + 1, fun g => ?_⟩
  have := hF g
  rw [dist_eq_norm] at this
  linarith [norm_le_insert' (Φ g) ((∑ σ ∈ F, φ σ) g), hC g]

lemma nrm_le (H : HilbertSpaceProperties n) {f : Fn n} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ g, ‖f g‖ ≤ ε) : nrm f ≤ √((slabMeasure n).real Set.univ) * ε := by
  have := H.fin
  rw [← Real.sqrt_sq hε, ← Real.sqrt_mul measureReal_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono_of_nonneg (.of_forall fun g => sq_nonneg _) (integrable_const _)
    (.of_forall fun g => pow_le_pow_left₀ (norm_nonneg _) (h g) 2)

lemma inner_component_eq_of_decomposition (H : HilbertSpaceProperties n) (C : ∀ σ : Class n, CuspidalClassProperties σ) {Φ : Fn n} {φ} (D : Dec Φ φ) (σ : Class n) (ψ) (hψ : σ.Has ψ) : ip (φ σ) ψ = ip Φ ψ := by
  obtain ⟨e, he⟩ := H.emb
  have s (F : Finset (Class n)) : Fa (∑ σ ∈ F, φ σ) := isFlatAutomorphic_sum F fun σ => (D.1 σ).toFa
  have add (f f') (h : Fa f) (h' : Fa f') : ip (f + f') ψ = ip f ψ + ip f' ψ := by
    have := (he 1 f f' h h').2.1
    rw [one_smul, one_smul] at this
    rw [(he 1 _ ψ (isFlatAutomorphic_add h h') hψ.toFa).2.2.1, (he 1 _ ψ h hψ.toFa).2.2.1, (he 1 _ ψ h' hψ.toFa).2.2.1, this, inner_add_right]
  have sum (F : Finset (Class n)) : ip (∑ σ ∈ F, φ σ) ψ = ∑ σ ∈ F, ip (φ σ) ψ := by
    induction F using Finset.induction_on with
    | empty => simp [ip]
    | insert a F h ih => rw [Finset.sum_insert h, Finset.sum_insert h, add _ _ (D.1 a).toFa (s F), ih]
  have t : Tendsto (fun F : Finset (Class n) => e (∑ σ ∈ F, φ σ)) atTop (𝓝 (e Φ)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set K := √((slabMeasure n).real Set.univ)
    have K0 : 0 ≤ K := Real.sqrt_nonneg _
    have p : 0 < ε / (K + 1) := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 D.2 _ p] with F hF
    obtain ⟨h1, h2, -⟩ := he (-1) Φ _ (isFlatAutomorphic_of_decomposition D) (s F)
    have h3 := (he 1 _ _ h1 h1).2.2.2
    rw [h2, neg_one_smul ℂ (e Φ), neg_add_eq_sub] at h3
    rw [dist_eq_norm, ← h3]
    refine (nrm_le H p.le fun g => ?_).trans_lt ?_
    · have := (hF g).le
      rw [dist_comm, dist_eq_norm] at this
      rwa [neg_one_smul, neg_add_eq_sub]
    · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  have t' := (tendsto_const_nhds (x := e ψ)).inner (𝕜 := ℂ) t
  rw [← (he 1 _ ψ (isFlatAutomorphic_of_decomposition D) hψ.toFa).2.2.1] at t'
  refine tendsto_nhds_unique tendsto_const_nhds (t'.congr' ?_)
  filter_upwards [eventually_ge_atTop {σ}] with F hF
  rw [← (he 1 _ ψ (s F) hψ.toFa).2.2.1, sum, Finset.sum_eq_single_of_mem σ (hF (Finset.mem_singleton_self σ))
    fun τ _ h => (C τ).orth σ _ _ h (D.1 τ) hψ]

lemma dec_uniq (H : HilbertSpaceProperties n) (C : ∀ σ : Class n, CuspidalClassProperties σ) {Φ : Fn n} {φ φ'} (D : Dec Φ φ) (D' : Dec Φ φ') : φ' = φ := by
  obtain ⟨e, he⟩ := H.emb
  funext σ
  obtain ⟨V, hV⟩ := (C σ).sub
  have m : σ.Has ((-1 : ℂ) • φ σ + φ' σ) := (hV _).1 (V.add_mem (V.smul_mem _ ((hV _).2 (D.1 σ))) ((hV _).2 (D'.1 σ)))
  have k := (inner_component_eq_of_decomposition H C D σ _ m).trans (inner_component_eq_of_decomposition H C D' σ _ m).symm
  rw [(he 1 _ _ (D.1 σ).toFa m.toFa).2.2.1, (he 1 _ _ (D'.1 σ).toFa m.toFa).2.2.1] at k
  have l := (he (-1) _ _ (D.1 σ).toFa (D'.1 σ).toFa).2.1
  have z : e ((-1 : ℂ) • φ σ + φ' σ) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    conv_lhs => enter [3]; rw [l]
    rw [inner_add_right, inner_smul_right, k]; ring
  have := H.zero _ m.toFa (by rw [(he 1 _ _ m.toFa m.toFa).2.2.2, z, norm_zero])
  rw [neg_one_smul, neg_add_eq_sub, sub_eq_zero] at this
  exact this

lemma dec_op {Ω L T} (O : OperatorProperties Ω L T) {Φ : Fn n} {φ} (D : Dec Φ φ) (h : ∀ σ : Class n, σ.Has (T (φ σ))) : Dec (T Φ) fun σ => T (φ σ) := by
  refine ⟨h, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  have p : 0 < ε / (|L| + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 D.2 _ p] with F hF g
  have s : Fa (∑ σ ∈ F, φ σ) := isFlatAutomorphic_sum F fun σ => (D.1 σ).toFa
  have e1 := O.sum _ F (fun _ => 1) φ fun σ _ => (D.1 σ).toBc
  simp only [one_smul] at e1
  have e2 := O.lin (-1) _ Φ s.toBc (isFlatAutomorphic_of_decomposition D).toBc
  rw [e1, neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at e2
  have e3 := O.le (Φ - ∑ σ ∈ F, φ σ) g _ p.le fun x _ => by
    have := (hF (g * x)).le
    rwa [dist_eq_norm] at this
  rw [e2] at e3
  rw [dist_eq_norm]
  refine e3.trans_lt ((mul_le_mul_of_nonneg_right (le_abs_self L) p.le).trans_lt ?_)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith

end Classes
open Classes

theorem s_class (U : Main.Unramified ℚ) : St_class := fun _ hn => ⟨api U hn, exists_class hn⟩

theorem s_dec (Hh : HilbertPeterssonConvolutionStatement) (Hc : St_class) : St_dec := by
  intro n hn Φ φ D
  have H := Hh n hn
  have C := (Hc n hn).1
  refine ⟨isFlatAutomorphic_of_decomposition D, inner_component_eq_of_decomposition H C D, fun F => ?_, fun _ => dec_uniq H C D, fun v U hU σ x hx g => ?_, fun β hβ => ?_,
    fun μ => dec_op (H.op _ _ _ (H.opAct μ)) D fun σ => ((C σ).keep _ (D.1 σ)).2.1 μ⟩
  · obtain ⟨e, he⟩ := H.emb
    have f σ := (D.1 σ).toFa
    have N (ψ) (h : Fa ψ) : nrm ψ = ‖e ψ‖ := (he 1 _ _ h h).2.2.2
    simp only [N _ (f _), N _ (isFlatAutomorphic_of_decomposition D)]
    refine bessel F (fun σ => e (φ σ)) _ (fun σ τ h => ?_) fun σ => ?_
    · rw [← (he 1 _ _ (f τ) (f σ)).2.2.1]
      exact (C τ).orth σ _ _ h.symm (D.1 τ) (D.1 σ)
    · rw [← (he 1 _ _ (f σ) (f σ)).2.2.1, ← (he 1 _ _ (isFlatAutomorphic_of_decomposition D) (f σ)).2.2.1]
      exact inner_component_eq_of_decomposition H C D σ _ (D.1 σ)
  · have D' : Dec Φ fun σ g => φ σ (g * finitePlaceEmbedding v x) := by
      refine ⟨fun σ => ((C σ).keep _ (D.1 σ)).1 _, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
      filter_upwards [Metric.tendstoUniformly_iff.1 D.2 ε hε] with F hF g
      have := hF (g * finitePlaceEmbedding v x)
      rw [hU x hx] at this
      simpa only [Finset.sum_apply] using this
    exact congrFun (congrFun (dec_uniq H C D D') σ) g
  · obtain ⟨L, hL⟩ := H.opInf β hβ |((1 - n : ℂ) / 2).re|
    exact dec_op (H.op _ _ _ (hL β _ hβ (fun _ => le_rfl) le_rfl)) D fun σ => ((C σ).keep _ (D.1 σ)).2.2.1 β _ hβ

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
