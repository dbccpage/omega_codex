import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Twists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Statement
open NumberField Filter RamanujanSelberg Matrix MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant)
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (SL LF)
open GeneralLinearForms.Main.Top GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

def IsAlmostSquareIntegrable₂ (c : GL (Fin n) K → ℂ) : Prop := ∀ ν : Measure (SL n K), ν.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp (fun h => c h.1) (ENNReal.ofReal p) ν

theorem lq_conj {c : GL (Fin n) K → ℂ} (h : IsAlmostSquareIntegrable₂ c) (y : GL (Fin n) K) : IsAlmostSquareIntegrable₂ fun x => c (y⁻¹ * x * y) := by
  intro μ hμ p hp
  let e : SL n K ≃* SL n K := MulAut.conjNormal y⁻¹
  have ev : ∀ x, (e x).1 = y⁻¹ * x.1 * y := fun x => by simp [e]
  have ec : Continuous e := continuous_induced_rng.2 (by
    simp only [Function.comp_def, ev]; fun_prop)
  have ec' : Continuous e.symm := continuous_induced_rng.2 (by
    have : ∀ x, (e.symm x).1 = y * x.1 * y⁻¹ := fun x => by
      have := ev (e.symm x)
      rw [MulEquiv.apply_symm_apply] at this
      rw [this]; group
    simp only [Function.comp_def, this]; fun_prop)
  have := (h _ (e.isHaarMeasure_map μ ec ec') p hp).comp_of_map ec.aemeasurable
  simpa only [Function.comp_def, ev] using this

theorem l2_iff (hn : 0 < n) (h1 : St_inv k n) (j : GL (Fin n) K →* G k n) (w : AdelicBoundedContinuous k n) (h : IsCuspForm ⇑w) :
    HasAlmostSquareIntegrableCoefficient j ⇑w ↔ IsAlmostSquareIntegrable₂ fun x => ip (RightTranslationOperator₂ (j x) w) w := by
  obtain ⟨μ, c, u, c0, f⟩ := h1
  obtain ⟨η, cη, e, -⟩ := (adelic_analysis_character_statement k).1 ⟨n, hn, _, h⟩
  have q := ((adelicAnalysis_cusp_holds k n _).1 h).1
  have F : ∀ y : G k n, ∫ x, w (x.out⁻¹ * y) * star (w x.out⁻¹) ∂μ = c * ip (RightTranslationOperator₂ y w) w := fun y =>
    f η (RightTranslationOperator₂ y w) w cη (fun γ g m => by show w (_ * y) = w (g * y); rw [mul_assoc]; exact q γ _ m) q
      fun z g => ⟨by show w (_ * y) = _ * w (g * y); rw [mul_assoc]; exact e z _, e z g⟩
  have c1 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  constructor
  · rintro ⟨μ', a, b, l⟩ ν hν p hp
    obtain rfl := (u μ').1 ⟨a, b⟩
    simpa only [F, inv_mul_cancel_left₀ c1] using (l ν hν p hp).const_mul (c : ℂ)⁻¹
  · intro l
    refine ⟨μ, ((u μ).2 rfl).1, ((u μ).2 rfl).2, fun ν hν p hp => ?_⟩
    simpa only [F] using (l ν hν p hp).const_mul (c : ℂ)

theorem l2_tw {j : GL (Fin n) K →* G k n} (hj : Continuous j) (u : ℝ) {φ : G k n → ℂ} (h : HasAlmostSquareIntegrableCoefficient j φ) : HasAlmostSquareIntegrableCoefficient j (tw u φ) := by
  obtain ⟨μ, a, b, l⟩ := h
  refine ⟨μ, a, b, fun ν hν p hp => ?_⟩
  have : ∀ x y : G k n, tw u φ (x * y) * star (tw u φ x) = chi u y * (φ (x * y) * star (φ x)) := fun x y => by
    have : chi u x * star (chi u x) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]; simp
    simp only [tw_apply, chi_mul, star_mul']
    linear_combination (chi u y * (φ (x * y) * star (φ x))) * this
  simp only [this, integral_const_mul]
  exact (l ν hν p hp).congr_norm ((((chi_cont u).comp (hj.comp continuous_subtype_val)).aestronglyMeasurable).mul (l ν hν p hp).aestronglyMeasurable)
    (.of_forall fun x => by rw [norm_mul, chi_norm, one_mul])

theorem perp_anti {A B : Set (AdelicBoundedContinuous k n)} (h : A ⊆ B) : perp B ⊆ perp A := fun _ m => ⟨m.1, fun a ha => m.2 a (h ha)⟩

theorem squareIntegrableAt_of_eigenforms (ha : St_allA) (hk : KunzeSteinSpecialLinear K n) (h1 : St_inv k (n + 1)) (h2 : St_perp k (n + 1)) (h3 : BipolarKernelExistence k (n + 1)) (h4 : St_vecs k (n + 1)) (h5 : HilbertSpaceRealization₂ k (n + 1))
    (j : GL (Fin (n + 1)) K →* G k (n + 1)) (hj : Continuous j) (hc : ∀ y, ∃ x, ∀ s, j s * y = y * j (x⁻¹ * s * x))
    (w : AdelicBoundedContinuous k (n + 1)) (h : IsCuspForm ⇑w) (hz : IsPositiveScalarInvariant w) (H : ∀ e ∈ generatedCuspForms ⇑w, IsEigenform e → ∃ ψ ∈ generatedCuspForms e, HasAlmostSquareIntegrableCoefficient j ψ) : HasAlmostSquareIntegrableCoefficient j ⇑w := by
  have hn := n.succ_pos
  have hw : w ∈ perp (perp {w}) := (h2 _ (Set.singleton_subset_iff.2 (mem_centralInvariantCuspForms h hz))).2.1 rfl
  set A : Set (AdelicBoundedContinuous k (n + 1)) := {a ∈ perp (perp {w}) | IsCuspForm ⇑a ∧ HasAlmostSquareIntegrableCoefficient j ⇑a}
  have hA : A ⊆ CentralInvariantCuspForms := fun a m => m.1.1
  have hS : perp {w} ∪ A ⊆ CentralInvariantCuspForms := Set.union_subset (perp_sub _) hA
  have z : perp (perp {w}) ∩ perp A ⊆ {0} := fun x m => by
    by_contra x0
    obtain ⟨e, me, he, -⟩ := (h2 _ (perp_sub _)).2.2.2 (h2 _ hS).1 x ⟨m.1.1, fun a ha => ha.elim (m.1.2 a) (m.2.2 a)⟩ x0
    obtain ⟨ψ, mψ, l⟩ := H e ((h4 w h hz).1 ▸ ⟨e, ⟨perp_anti Set.subset_union_left me, ne_zero_of_isCuspForm he.1⟩, rfl⟩) he
    have c := mψ.1
    rw [(h4 e he.1 me.1.2).1] at mψ
    obtain ⟨p, ⟨mp, p0⟩, rfl⟩ := mψ
    have := perp_anti ((h2 _ hS).2.1.trans (perp_anti (Set.singleton_subset_iff.2 me))) mp
    exact p0 ((h2 _ hA).2.2.1 ⟨⟨perp_anti Set.subset_union_left this, c, l⟩, perp_anti Set.subset_union_right this⟩)
  have gV := (h2 _ (perp_sub ({w} : Set (AdelicBoundedContinuous k (n + 1))))).1
  have kill := (h3 _ (perp_sub _) gV).2 A (fun a m => m.1) z
  obtain ⟨V, g, eV⟩ := gV
  have AV : ∀ a ∈ A, a ∈ V := fun a m => by have := m.1; rwa [eV] at this
  rw [eV] at kill hw
  obtain ⟨X, _, _, _, U, J, dn, cU, f, rg⟩ := h5 V (eV ▸ perp_sub _) g
  have co : ∀ (a : V) y, ⟪J a, U y (J a)⟫_ℂ = ip (RightTranslationOperator₂ y a.1) a.1 := fun a y => by
    rw [(f a ⟨_, g.2.1 _ a.2 y⟩).2 y rfl]; exact (f ⟨_, g.2.1 _ a.2 y⟩ a).1
  refine (l2_iff hn h1 j w h).2 fun ν hν p hp => ?_
  obtain ⟨_, ks⟩ := hk ν hν
  have := ha _ ν ks X (U.comp (j.comp (SL (n + 1) K).subtype)) (fun ξ => (cU ξ).comp (hj.comp continuous_subtype_val)) ?_ (J ⟨w, hw⟩) (J ⟨w, hw⟩) p hp
  · exact (funext fun s : SL (n + 1) K => co ⟨w, hw⟩ (j s.1)) ▸ this
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro D hD
  obtain ⟨Λ, r, e⟩ := rg D
  refine dn.eq_zero_of_inner_left (𝕜 := ℂ) fun x => ?_
  rw [← e]
  refine (kill x.1 x.2).1 Λ r fun a m => funext fun y => ?_
  refine (e ⟨_, g.2.1 _ (AV a m) y⟩).trans (Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span fun q hq => ?_) hD)
  obtain ⟨x, hx⟩ := hc y
  convert lq_conj ((l2_iff hn h1 j a m.2.1).1 m.2.2) x ν hν q hq using 2 with s
  beta_reduce
  rw [← (f ⟨a, AV a m⟩ ⟨_, g.2.1 _ (AV a m) y⟩).2 y rfl, ← co ⟨a, AV a m⟩, ← (U y).inner_map_map (J _) (U (j _) _)]
  congr 1
  show (U (j s.1) * U y) _ = (U y * U (j _)) _
  rw [← map_mul, ← map_mul, hx]

theorem itself (ha : St_allA) (hk : KunzeSteinSpecialLinear K n) (h1 : St_inv k (n + 1)) (h2 : St_perp k (n + 1)) (h3 : BipolarKernelExistence k (n + 1)) (h4 : St_vecs k (n + 1)) (h5 : HilbertSpaceRealization₂ k (n + 1))
    (h6 : Strong k (n + 1)) (P : AdaptedFunctions.AdelicFactorPlace k K) : Itself (P.j : GL (Fin (n + 1)) K →* _) := by
  have hn := n.succ_pos
  have a := poincare_parseval_aux_one k K P (n + 1)
  have core : ∀ φ : G k (n + 1) → ℂ, IsCuspForm φ → (∀ e ∈ generatedCuspForms φ, IsEigenform e → ∃ ψ ∈ generatedCuspForms e, HasAlmostSquareIntegrableCoefficient P.j ψ) → HasAlmostSquareIntegrableCoefficient P.j φ := fun φ h H => by
    obtain ⟨u, w, e, c, z⟩ := exists_tw hn h
    rw [← tw_tw u φ, ← e]
    refine l2_tw a.cont.1 _ (squareIntegrableAt_of_eigenforms ha hk h1 h2 h3 h4 h5 _ a.cont.1 (fun y => ⟨P.π y, fun s => ?_⟩) w c z fun f m hf => ?_)
    · have e1 := a.off.2.2.2.2 y
      have e2 := a.commuteOfProjEqOne _ s (a.off.2.1 y)
      generalize P.off y = o at e1 e2
      generalize P.π y = x at e1
      subst e1
      rw [← mul_assoc, ← e2, map_mul, map_mul, map_inv]; group
    · obtain ⟨ψ, mψ, l⟩ := H _ (by simpa only [e, tw_tw] using vecs_tw (-u) m) (eig_tw _ hf)
      exact ⟨_, by simpa only [tw_tw'] using vecs_tw u mψ, l2_tw a.cont.1 u l⟩
  have tmp : ∀ e : G k (n + 1) → ℂ, IsEigenform e → IsTemperedAtPlace P.j e → ∃ ψ ∈ generatedCuspForms e, HasAlmostSquareIntegrableCoefficient P.j ψ := by
    rintro e he ⟨ψ, c, s, l⟩
    have ag : Agree e ψ := by filter_upwards [he.2, s] with v ⟨b, hb⟩ hs using ⟨b, hb, hs b hb⟩
    exact ⟨ψ, (((h6 e he.1).2.2.2 he).2 ψ ⟨c, ag.mono fun v ⟨b, hb⟩ => ⟨b, hb.2⟩⟩).1 ag ▸ self_mem c, l⟩
  refine ⟨fun φ c s => ⟨fun t => core φ c fun e m _ => ?_, fun l => ⟨φ, c, .of_forall fun _ _ h => h, l⟩⟩, fun H φ c => core φ c fun e _ he => tmp e he (H e he.1 he.2)⟩
  rw [((h6 φ c).2.2.2 ⟨c, s⟩).1.2 e m]
  exact tmp φ ⟨c, s⟩ t

def Local : Prop := ∀ (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (τ : Measure K) d Kp, LF τ d Kp → ∀ n, KunzeSteinSpecialLinear K n
def Global : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ), 0 < n → St_inv k n ∧ St_perp k n ∧ BipolarKernelExistence k n ∧ St_vecs k n ∧ HilbertSpaceRealization₂ k n ∧ Strong k n

open GeneralLinearForms.Proofs₂.HarishChandraFunction_xiR GeneralLinearForms.ArchimedeanWhittaker in
theorem lfR (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] : ∃ (τ : Measure 𝕜) (d : ℕ) (Kp : ∀ n, Subgroup (GL (Fin n) 𝕜)), LF τ d Kp := by
  have h1 := archimedean_rankin_selberg_iwasawa
  let Kp : ∀ n, Subgroup (GL (Fin n) 𝕜) := fun n =>
    { carrier := {o | IsUnitaryGL o}
      one_mem' := (h1 𝕜 n).2.1
      mul_mem' := fun a b => ((h1 𝕜 n).2.2.1 _ a).2.2.2 _ b
      inv_mem' := fun a => ((h1 𝕜 n).2.2.1 _ a).2.2.1 }
  refine ⟨Measure.addHaar, _, Kp, inferInstance, Module.finrank_pos, measure_singleton 0, s_ArchimedeanWhittakerIntegrals_St_sc 𝕜 _ inferInstance, ⟨2, by simp⟩, fun n => ?_,
    fun n => ⟨(h1 𝕜 n).1, fun κ hκ => ⟨((h1 𝕜 n).2.2.1 κ hκ).1, ((h1 𝕜 n).2.2.1 κ hκ).2.1⟩⟩, fun n => (h1 𝕜 n).2.2.2.1, fun n g => ?_, fun n σ g hg => ?_,
    fun n κ hκ => unitary_blockEmbedding_succ κ hκ⟩
  · obtain ⟨a, -, b, c⟩ := s_ArchimedeanRankinSelberg_St_lin 𝕜 Measure.addHaar inferInstance n n
    exact ⟨a, b, c⟩
  · obtain ⟨x, x', a, b, c⟩ := car g
    exact ⟨x, a, x', b, c⟩
  · show g.val * g.valᴴ = 1
    rw [hg, conjTranspose_permMatrix, ← permMatrix_mul]
    simp

theorem end_of (ha : St_allA) (hl : Local) (hg : Global) : End := by
  intro k _ _ n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg k _ hn
  refine ⟨fun v => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨P, -, p, -⟩ := s_PoincareParseval_St_pcF k v
    obtain ⟨_, ⟨μ, hμ⟩, -⟩ := s_GodementJacquet_St_lcF k v
    have L := s_GodementJacquet_St_lcF2 k v μ hμ
    have L2 := s_GodementJacquet_St_lc2.2 k v
    refine (p _).1 ▸ itself ha (hl _ μ 1 (KO v) ⟨hμ, one_pos, L.null, by simpa using L.scal, L2.nt, fun n => ?_,
      fun n => ⟨(L.cpt n).1, fun κ hκ => ⟨((L.cpt n).2 κ hκ).1, ((L.cpt n).2 κ hκ).2.1⟩⟩, L.iw, local_cartan_decomposition k v, L2.perm, L2.up⟩ n) h1 h2 h3 h4 h5 h6 P
    obtain ⟨a, -, b, c⟩ := (s_GodementJacquet_St_lin _ μ _ _ L).2 n n
    exact ⟨a, by simpa using b, by simpa using c⟩
  · obtain ⟨P, -, -, p⟩ := (s_PoincareParseval_St_pcI k x x.embedding x.mk_embedding).1 (InfinitePlace.Completion.ringEquivRealOfIsReal hx)
    obtain ⟨τ, d, Kp, L⟩ := lfR ℝ
    exact p _ ▸ itself ha (hl _ τ d Kp L n) h1 h2 h3 h4 h5 h6 P
  · obtain ⟨P, -, -, p⟩ := (s_PoincareParseval_St_pcI k x x.embedding x.mk_embedding).2 (InfinitePlace.Completion.ringEquivComplexOfIsComplex hx)
      (InfinitePlace.Completion.isometry_extensionEmbedding x).continuous fun y => InfinitePlace.Completion.extensionEmbedding_coe x _
    obtain ⟨τ, d, Kp, L⟩ := lfR ℂ
    exact p _ ▸ itself ha (hl _ τ d Kp L n) h1 h2 h3 h4 h5 h6 P

theorem plain_of (h : End) (k : Type) [Field k] [NumberField k] (t : ∀ f : Form k, f.Tempered) : Plain k := fun f =>
  have e := h k f.n f.pos
  ⟨fun v => (e.1 v).2 (fun φ c _ => (t ⟨_, f.pos, φ, c⟩).1 v) _ f.cusp, fun w hw => (e.2.1 w hw).2 (fun φ c _ => (t ⟨_, f.pos, φ, c⟩).2.1 w hw) _ f.cusp,
    fun w hw => (e.2.2 w hw).2 (fun φ c _ => (t ⟨_, f.pos, φ, c⟩).2.2.1 w hw) _ f.cusp⟩
end GeneralLinearForms.KunzeStein
