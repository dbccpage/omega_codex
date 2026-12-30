import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Steps
open NumberField Filter RamanujanSelberg Matrix MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar lnd)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def chi (u : ℝ) (g : G k n) : ℂ := exp (u * lnd g * I)
theorem tw_apply (u : ℝ) (F : G k n → ℂ) (g : G k n) : tw u F g = F g * chi u g := rfl
theorem chi_mul (u : ℝ) (g h : G k n) : chi u (g * h) = chi u g * chi u h := by
  simp only [chi, lnd, map_mul, (adelic_analysis_logarithm_statement k).mul, ← Complex.exp_add]; congr 1; push_cast; ring
theorem chi_ne (u : ℝ) (g : G k n) : chi u g ≠ 0 := Complex.exp_ne_zero _
theorem chi_norm (u : ℝ) (g : G k n) : ‖chi u g‖ = 1 := by
  rw [chi, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
theorem chi_cont (u : ℝ) : Continuous (chi u : G k n → ℂ) := by
  have := (s_ClassicalMaassForms_St_Etw k n u fun _ => 1).1 continuous_const
  exact this.congr fun g => by simp [tw_apply]
theorem tw_tw (u : ℝ) (F : G k n → ℂ) : tw (-u) (tw u F) = F := (s_ClassicalMaassForms_St_Etw k n u F).2.2.1
theorem tw_tw' (u : ℝ) (F : G k n → ℂ) : tw u (tw (-u) F) = F := by simpa using tw_tw (-u) F
theorem cusp_tw (u : ℝ) {F : G k n → ℂ} (h : IsCuspForm F) : IsCuspForm (tw u F) := (s_ClassicalMaassForms_St_Etw k n u F).2.2.2.1 h
theorem agree_tw (u : ℝ) {F F' : G k n → ℂ} (h : Agree F F') : Agree (tw u F) (tw u F') :=
  h.mono fun v ⟨a, h1, h2⟩ => ⟨_, (s_ClassicalMaassForms_St_Etw k n u F).2.2.2.2.2.2 v a h1, (s_ClassicalMaassForms_St_Etw k n u F').2.2.2.2.2.2 v a h2⟩
theorem eig_tw (u : ℝ) {F : G k n → ℂ} (h : IsEigenform F) : IsEigenform (tw u F) :=
  ⟨cusp_tw u h.1, h.2.mono fun v ⟨a, h1⟩ => ⟨_, (s_ClassicalMaassForms_St_Etw k n u F).2.2.2.2.2.2 v a h1⟩⟩
theorem norm_tw (u : ℝ) (w ψ : G k n → ℂ) (g : G k n) : ‖tw u w g - tw u ψ g‖ = ‖w g - ψ g‖ := by
  rw [tw_apply, tw_apply, ← sub_mul, norm_mul, chi_norm, mul_one]
theorem gen_tw (u : ℝ) {φ w : G k n → ℂ} (h : w ∈ gen {φ}) : tw u w ∈ gen {tw u φ} := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, rfl, y, rfl⟩ := hw
    have : ∀ φ : G k n → ℂ, tw u (fun g => φ (g * y)) = (chi u y)⁻¹ • fun g => tw u φ (g * y) := fun φ => funext fun g => by
      have := chi_ne u y
      simp only [tw_apply, chi_mul, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, y, rfl⟩)
  | zero => convert (gen {tw u φ}).zero_mem using 1; funext g; simp [tw_apply]
  | add a b _ _ ha hb => convert (gen {tw u φ}).add_mem ha hb using 1; funext g; simp [tw_apply, add_mul]
  | smul c a _ ha => convert (gen {tw u φ}).smul_mem c ha using 1; funext g; simp [tw_apply, mul_assoc]
theorem vecs_tw (u : ℝ) {φ ψ : G k n → ℂ} (h : ψ ∈ generatedCuspForms φ) : tw u ψ ∈ generatedCuspForms (tw u φ) := by
  refine ⟨cusp_tw u h.1, fun z c hc g => ?_, fun μ hμ ε hε => ?_⟩
  · have h1 := chi_ne u (blockScalarDiagonal n z : G k n)
    have := h.2.1 z (c / chi u (blockScalarDiagonal n z : G k n)) (fun g => by
      have h2 := hc g
      have h3 := chi_ne u g
      simp only [tw_apply, chi_mul] at h2
      field_simp
      exact mul_right_cancel₀ h3 (by linear_combination h2)) g
    simp only [tw_apply, chi_mul, this]; field_simp
  · obtain ⟨w, hw, hl⟩ := h.2.2 μ hμ ε hε
    exact ⟨_, gen_tw u hw, by simpa only [norm_tw] using hl⟩
theorem vecs_image (u : ℝ) (φ : G k n → ℂ) : generatedCuspForms (tw u φ) = tw u '' generatedCuspForms φ := by
  refine Set.Subset.antisymm (fun ψ h => ⟨_, by simpa only [tw_tw] using vecs_tw (-u) h, tw_tw' u ψ⟩) ?_
  rintro _ ⟨ψ, h, rfl⟩
  exact vecs_tw u h
theorem vecs_of_tw (u : ℝ) {φ ψ : G k n → ℂ} (h : generatedCuspForms (tw u φ) = generatedCuspForms (tw u ψ)) : generatedCuspForms φ = generatedCuspForms ψ := by
  rw [← tw_tw u φ, ← tw_tw u ψ, vecs_image (-u), vecs_image (-u), h]
theorem self_mem {φ : G k n → ℂ} (h : IsCuspForm φ) : φ ∈ generatedCuspForms φ :=
  ⟨h, fun _ _ h => h, fun _ _ ε hε => ⟨φ, Submodule.subset_span ⟨φ, rfl, 1, by simp⟩, by simpa using hε⟩⟩
theorem exists_boundedContinuous_coe_eq {φ : G k n → ℂ} (h : IsCuspForm φ) : ∃ w : AdelicBoundedContinuous k n, ⇑w = φ :=
  let ⟨C, hC⟩ := h.bdd; ⟨BoundedContinuousFunction.ofNormedAddCommGroup φ h.cont C hC, rfl⟩
theorem ne_zero_of_isCuspForm {w : AdelicBoundedContinuous k n} (h : IsCuspForm ⇑w) : w ≠ 0 := fun e => h.ne (by rw [e]; rfl)
theorem mem_centralInvariantCuspForms {w : AdelicBoundedContinuous k n} (h : IsCuspForm ⇑w) (hz : IsPositiveScalarInvariant w) : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n)) := ⟨(adelicAnalysis_cusp_holds k n _).1 h, hz⟩
theorem exists_tw (hn : 0 < n) {φ : G k n → ℂ} (h : IsCuspForm φ) : ∃ (u : ℝ) (w : AdelicBoundedContinuous k n), ⇑w = tw u φ ∧ IsCuspForm ⇑w ∧ IsPositiveScalarInvariant w := by
  obtain ⟨u, hu⟩ := s_ClassicalMaassForms_twistFixedByPositiveScalars k ⟨n, hn, φ, h⟩
  obtain ⟨w, hw⟩ := exists_boundedContinuous_coe_eq (cusp_tw u h)
  exact ⟨u, w, hw, hw ▸ cusp_tw u h, hw ▸ hu⟩
theorem centralInvariant_of_agree (hn : 0 < n) {φ ψ : G k n → ℂ} (h : IsCuspForm φ) (h' : IsCuspForm ψ) (ha : Agree φ ψ) (hz : IsPositiveScalarInvariant φ) : IsPositiveScalarInvariant ψ := by
  obtain ⟨η, c, e, s⟩ := (adelic_analysis_character_statement k).1 ⟨n, hn, φ, h⟩
  obtain ⟨η', c', e', s'⟩ := (adelic_analysis_character_statement k).1 ⟨n, hn, ψ, h'⟩
  obtain rfl : η = η' := GeneralLinearForms.Proofs₂.InnerProductTranslation.char_eq adelic_analysis_weak_approximation c c' (ha.mono fun v ⟨a, h1, h2⟩ => ⟨_, (s v a h1).2, (s v a h1).1, (s' v a h2).1⟩)
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h.ne
  intro x y
  have h1 : η (RankinSelbergDefinitions.zr k x) = 1 := mul_right_cancel₀ hg (by rw [one_mul]; exact (e _ g).symm.trans (hz x g))
  exact (e' _ y).trans (by rw [h1, one_mul])
theorem perp_sub (A : Set (AdelicBoundedContinuous k n)) : perp A ⊆ CentralInvariantCuspForms := fun _ h => h.1

theorem strongZ (hn : 0 < n) (h1 : St_perp k n) (h2 : St_vecs k n) (h3 : St_cls k n) (φ : AdelicBoundedContinuous k n) (h : IsCuspForm ⇑φ) (hz : IsPositiveScalarInvariant φ) :
    (∃ e ∈ generatedCuspForms ⇑φ, IsEigenform e) ∧ (IsEigenform ⇑φ → (∀ ψ ∈ generatedCuspForms ⇑φ, generatedCuspForms ψ = generatedCuspForms ⇑φ ∧ (IsEigenform ψ → Agree ⇑φ ψ)) ∧
      ∀ ψ, IsCuspForm ψ → Agree ⇑φ ψ → ψ ∈ generatedCuspForms ⇑φ) := by
  have hφ : ({φ} : Set (AdelicBoundedContinuous k n)) ⊆ CentralInvariantCuspForms := Set.singleton_subset_iff.2 (mem_centralInvariantCuspForms h hz)
  refine ⟨?_, fun he => ?_⟩
  · obtain ⟨e, m, he, -⟩ := (h1 _ (perp_sub (perp {φ}))).2.2.2 (h1 _ (perp_sub {φ})).1 φ ((h1 _ hφ).2.1 rfl) (ne_zero_of_isCuspForm h)
    exact ⟨e, (h2 φ h hz).1 ▸ ⟨e, ⟨m, ne_zero_of_isCuspForm he.1⟩, rfl⟩, he⟩
  have hC := (h1 {ψ : AdelicBoundedContinuous k n | IsCuspForm ⇑ψ ∧ IsPositiveScalarInvariant ψ ∧ Agree ⇑φ ⇑ψ} fun ψ m => mem_centralInvariantCuspForms m.1 m.2.1).2.1
  have hV := h3 φ he hz
  have e0 := (hV φ (hC ⟨h, hz, he.2.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩⟩) (ne_zero_of_isCuspForm h)).1
  refine ⟨fun ψ m => ?_, fun ψ c a => ?_⟩
  · have c := m.1
    rw [(h2 φ h hz).1, e0] at m
    obtain ⟨w, ⟨m, m0⟩, rfl⟩ := m
    exact ⟨by rw [(h2 φ h hz).1, (h2 w c m.1.2).1, e0, (hV w m m0).1], (hV w m m0).2⟩
  · obtain ⟨w, rfl⟩ := exists_boundedContinuous_coe_eq c
    rw [(h2 φ h hz).1, e0]
    exact ⟨w, ⟨hC ⟨c, centralInvariant_of_agree hn h c a hz, a⟩, ne_zero_of_isCuspForm c⟩, rfl⟩

theorem main (hn : 0 < n) (h1 : St_perp k n) (h2 : St_vecs k n) (h3 : St_cls k n) : St_main k n := by
  refine ⟨fun φ u _ => vecs_image u φ, fun φ h => ?_⟩
  obtain ⟨u, w, e, c, z⟩ := exists_tw hn h
  obtain ⟨⟨f, m, hf⟩, s⟩ := strongZ hn h1 h2 h3 w c z
  have o := (h2 w c z).2
  rw [e] at m s o
  refine ⟨self_mem h, ⟨_, by simpa only [tw_tw] using vecs_tw (-u) m, eig_tw _ hf⟩, fun ψ m C hC ε hε => ?_, fun he => ?_⟩
  · obtain ⟨x, hx, l⟩ := o _ (vecs_tw u m) C hC ε hε
    refine ⟨_, by simpa only [tw_tw] using gen_tw (-u) hx, fun g hg => ?_⟩
    rw [← norm_tw u, tw_tw']; exact l g hg
  obtain ⟨s1, s2⟩ := s (eig_tw u he)
  refine ⟨⟨h, fun ψ m => vecs_of_tw u (s1 _ (vecs_tw u m)).1⟩, fun ψ hψ => ⟨fun a => ?_, fun e => ?_⟩⟩
  · exact (vecs_of_tw u (s1 _ (s2 _ (cusp_tw u hψ.1) (agree_tw u a))).1).symm
  · simpa only [tw_tw] using agree_tw (-u) ((s1 _ (vecs_tw u (e ▸ self_mem hψ.1))).2 (eig_tw u hψ))

theorem sys (hn : 0 < n) (h : Strong k n) : St_sys k n := by
  have cu : ∀ (π : CuspRep k n), ∀ φ ∈ π.1, IsCuspForm φ ∧ generatedCuspForms φ = π.1 := by
    rintro ⟨_, ψ, i, rfl⟩ φ m
    exact ⟨m.1, i.2 φ m⟩
  refine fun π => ⟨?_, ?_⟩
  · obtain ⟨_, ψ, i, rfl⟩ := π
    obtain ⟨e, m, he⟩ := (h ψ i.1).2.1
    classical
    exact ⟨fun v => if h : ∃ a, Sat v e a then h.choose else 0, e, m, he.2.mono fun v hv => by simp only [dif_pos hv]; exact hv.choose_spec⟩
  rintro π' α α' ⟨φ, m, s⟩ ⟨φ', m', s'⟩
  have e : IsEigenform φ := ⟨(cu π φ m).1, s.mono fun v h => ⟨_, h⟩⟩
  have e' : IsEigenform φ' := ⟨(cu π' φ' m').1, s'.mono fun v h => ⟨_, h⟩⟩
  have := ((h φ e.1).2.2.2 e).2 φ' e'
  rw [(cu π φ m).2, (cu π' φ' m').2] at this
  refine ⟨fun x => ?_, fun x => Subtype.ext (this.1 ?_)⟩
  · filter_upwards [this.2 (congrArg Subtype.val x), s, s'] with v ⟨a, h1, h2⟩ h3 h4
    exact (satake_uniqueness k ⟨n, hn, φ, e.1⟩ v _ _ h3 h1).trans (satake_uniqueness k ⟨n, hn, φ', e'.1⟩ v _ _ h2 h4)
  · filter_upwards [x, s, s'] with v h1 h3 h4
    exact ⟨_, h3, h1 ▸ h4⟩
end GeneralLinearForms.MultOne
