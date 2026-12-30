import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.Defs
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
noncomputable section
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ opR trR)
open scoped SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace ArtinSoluble.X.CyclicBaseChange₂
namespace TwistedCharacterUniqueness
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ] {ρ : Rp G} {θ : G →* G} {K : Subgroup G}

def IsSmoothFunctional₃ (l : Module.Dual ℂ ρ.Y) : Prop := ∀ᶠ k in 𝓝 1, ∀ y, l (ρ.π k y) = l y

theorem smooth_dual_comp_operator (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (hs : SymplecticTransfer.Smooth ρ.π) {f} (h : IsLocallyConstantCompactSupport₂ f) (l : Module.Dual ℂ ρ.Y) : IsSmoothFunctional₃ (l ∘ₗ opR μ ρ f) := by
  obtain ⟨K, o, -, b⟩ := ex_bi lg h
  exact mem_of_superset (o.mem_nhds K.one_mem) fun k m y => congrArg l (op_fix hs h b m y).2

variable (μ) in
theorem exists_sum (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (ha : SymplecticTransfer.Admis ρ.π) {f} (h : IsLocallyConstantCompactSupport₂ f) :
    ∃ (n : ℕ) (l : Fin n → Module.Dual ℂ ρ.Y) (v : Fin n → ρ.Y), (∀ i, IsSmoothFunctional₃ (l i)) ∧ opR μ ρ f = ∑ i, (l i).smulRight (v i) := by
  have := op_fd (μ := μ) lg ha h
  have b := Module.finBasis ℂ (LinearMap.range (opR μ ρ f))
  choose l e using fun i => (b.coord i).exists_extend
  refine ⟨_, _, fun i => b i, fun i => smooth_dual_comp_operator (μ := μ) lg ha.1 h (l i), LinearMap.ext fun y => (congrArg Subtype.val (b.sum_repr ⟨_, y, rfl⟩)).symm.trans ?_⟩
  simp only [← b.coord_apply, ← e]; simp

theorem exists_form {Λ : (G → ℂ) → ℂ} (hs : SymplecticTransfer.Smooth ρ.π) (lin : ∀ (c : ℂ) f g, IsLocallyConstantCompactSupport₂ f → IsLocallyConstantCompactSupport₂ g → Λ (c • f + g) = c * Λ f + Λ g)
    (zero : ∀ f, IsLocallyConstantCompactSupport₂ f → opR μ ρ f = 0 → Λ f = 0) : ∃ M : Module.Dual ℂ (Module.End ℂ ρ.Y), ∀ f, IsLocallyConstantCompactSupport₂ f → Λ f = M (opR μ ρ f) := by
  have z := zero 0 isLocallyConstantCompactSupport_zero (SmoothConvolutionOperator.op_zero hs)
  let N : Submodule ℂ (Module.End ℂ ρ.Y × ℂ) :=
    { carrier := {x | ∃ f, IsLocallyConstantCompactSupport₂ f ∧ (opR μ ρ f, Λ f) = x}
      zero_mem' := ⟨0, isLocallyConstantCompactSupport_zero, Prod.ext (SmoothConvolutionOperator.op_zero hs) z⟩
      add_mem' := by rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin a b 1, by rw [op_lin hs a b, lin _ _ _ a b]; simp⟩
      smul_mem' := by rintro c _ ⟨f, a, rfl⟩; exact ⟨_, SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin a isLocallyConstantCompactSupport_zero c, by rw [op_lin hs a isLocallyConstantCompactSupport_zero, lin _ _ _ a isLocallyConstantCompactSupport_zero, z, SmoothConvolutionOperator.op_zero hs]; simp⟩ }
  obtain ⟨M, e, one⟩ := LinearMap.exists_extend_of_notMem (0 : N →ₗ[ℂ] ℂ) (v := (0, 1))
    (fun ⟨f, a, e⟩ => zero_ne_one ((zero f a (congrArg Prod.fst e)).symm.trans (congrArg Prod.snd e))) (-1)
  refine ⟨M ∘ₗ .inl _ _ _, fun f a => ?_⟩
  have : M (opR μ ρ f, Λ f) = 0 := LinearMap.congr_fun e ⟨_, f, a, rfl⟩
  rw [LinearMap.comp_apply, show LinearMap.inl ℂ _ ℂ (opR μ ρ f) = (opR μ ρ f, Λ f) - Λ f • (0, 1) by simp, map_sub, map_smul, this, one]; simp

theorem mean (hs : SymplecticTransfer.Smooth ρ.π) (o : IsOpen (K : Set G)) (c : IsCompact (K : Set G)) {l : Module.Dual ℂ ρ.Y} (sm : IsSmoothFunctional₃ l)
    (b : Module.Dual ℂ (Module.Dual ℂ ρ.Y)) (h : ∀ k ∈ K, b (l ∘ₗ ρ.π k) = b l) : b (l ∘ₗ opR μ ρ (doubleCosetIndicator₄ K 1)) = μ.real K * b l := by
  have lc : IsLocallyConstant fun k => l ∘ₗ ρ.π k := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (((continuous_mul_const g⁻¹).tendsto' g 1 (mul_inv_cancel g)).eventually sm).mono fun k e => LinearMap.ext fun y => by simpa using e (ρ.π g y)
  have : CompactSpace K := isCompact_iff_compactSpace.1 c
  obtain ⟨s, e⟩ : ∃ s : Finset _, ∀ m, m ∈ s ↔ ∃ k : K, l ∘ₗ ρ.π k = m := (lc.comp_continuous (X := K) continuous_subtype_val).range_finite.exists_finset
  have st {k} (mk : k ∈ K) (m) (h : m ∈ s) : m ∘ₗ ρ.π k ∈ s := by obtain ⟨g, rfl⟩ := (e m).1 h; exact (e _).2 ⟨g * ⟨k, mk⟩, by ext; simp⟩
  have const (f : _ → ℂ) (h : ∀ k ∈ K, f (l ∘ₗ ρ.π k) = f l) : ∑ m ∈ s, f m = s.card • f l :=
    Finset.sum_eq_card_nsmul fun m k => ((e m).1 k).elim fun g e => e ▸ h g g.2
  have key : s.card • l ∘ₗ opR μ ρ (doubleCosetIndicator₄ K 1) = (μ.real K : ℂ) • ∑ m ∈ s, m := LinearMap.ext fun y => by
    refine .trans ?_ (dual_opR_dcf_eq_measureReal_mul (μ := μ) hs o c (∑ m ∈ s, m) (y := y) fun k m => ?_) <;> simp only [LinearMap.sum_apply]
    · exact (const (· (opR μ ρ (doubleCosetIndicator₄ K 1) y)) fun k m => congrArg l (op_fix hs (doubleCoset_locConstCompact o c) subgroupIndicator_biInvariant m y).1).symm
    · exact Finset.sum_nbij' (· ∘ₗ ρ.π k) (· ∘ₗ ρ.π k⁻¹) (st m) (st (inv_mem m)) (fun _ _ => by ext; simp) (fun _ _ => by ext; simp) fun _ _ => rfl
  replace key := congrArg b key
  rw [map_nsmul, map_smul, map_sum, const b h, smul_comm] at key
  exact nsmul_right_injective (Finset.card_ne_zero_of_mem ((e _).2 ⟨1, rfl⟩)) key

theorem exists_op (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (good : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π) (co : Continuous θ) (M : Module.Dual ℂ (Module.End ℂ ρ.Y))
    (inv : ∀ f g, IsLocallyConstantCompactSupport₂ f → M (ρ.π (θ g) * opR μ ρ f) = M (opR μ ρ f * ρ.π g)) :
    ∃ T : Module.End ℂ ρ.Y, (∀ g v, T (ρ.π (θ g) v) = ρ.π g (T v)) ∧ ∀ v l, IsSmoothFunctional₃ l → l (T v) = M (l.smulRight v) := by
  have hs := ha.1
  have fix (v) : ∀ᶠ k in 𝓝 1, ρ.π k v = v := (hs v).mem_nhds (by simp)
  have tw (g v) {l} (sm : IsSmoothFunctional₃ l) : M (l.smulRight (ρ.π (θ g) v)) = M ((l ∘ₗ ρ.π g).smulRight v) := by
    obtain ⟨K, o, c, h⟩ := lg _ ((fix v).and sm)
    obtain ⟨f, a, -, e⟩ := burnside (μ := μ) lg good ha o c ((μ.real K : ℂ)⁻¹ ^ 2 • l.smulRight v)
    have ne := vol_ne (μ := μ) o c
    replace e (y) : opR μ ρ f y = l y • v := by
      simp only [e, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_smul, dual_opR_dcf_eq_measureReal_mul hs o c l fun k m => (h m).2 y,
        opR_dcf_eq_smul_of_fixed hs o c fun k m => (h m).1, smul_smul]
      congr 1; field_simp
    convert inv f g a using 2 <;> ext <;> simp [e]
  have sep {v w : ρ.Y} (h : ∀ l, IsSmoothFunctional₃ l → l v = l w) : v = w := Module.eval_apply_injective ℂ (LinearMap.ext fun l => by
    obtain ⟨K, o, c, k⟩ := lg _ ((fix v).and (fix w))
    exact mul_left_cancel₀ (vol_ne (μ := μ) o c) ((dual_opR_dcf_eq_measureReal_mul hs o c l fun _ m => congrArg l (k m).1).symm.trans
      ((h _ (smooth_dual_comp_operator (μ := μ) lg hs (doubleCoset_locConstCompact o c) l)).trans (dual_opR_dcf_eq_measureReal_mul hs o c l fun _ m => congrArg l (k m).2))))
  choose T hT using show ∀ v, ∃ t, ∀ l, IsSmoothFunctional₃ l → l t = M (l.smulRight v) from fun v => by
    obtain ⟨K, o, c, k⟩ := lg _ ((co.tendsto' 1 1 θ.map_one).eventually (fix v))
    obtain ⟨n, m, w, -, e⟩ := exists_sum μ lg ha (doubleCoset_locConstCompact o c)
    obtain ⟨b, hb⟩ : ∃ b : Module.Dual ℂ (Module.Dual ℂ ρ.Y), ∀ l, b l = M (l.smulRight v) := ⟨M ∘ₗ LinearMap.smulRightₗ.flip v, fun _ => rfl⟩
    refine ⟨(μ.real K : ℂ)⁻¹ • ∑ i, b (m i) • w i, fun l sm => ?_⟩
    rw [map_smul, inv_smul_eq_iff₀ (vol_ne o c), ← hb, smul_eq_mul, ← mean hs o c sm b fun g m => by rw [hb, hb, ← tw g v sm, (k m).out],
      show l ∘ₗ opR μ ρ (doubleCosetIndicator₄ K 1) = ∑ i, l (w i) • m i by ext; simp [e, mul_comm]]
    simp [mul_comm]
  refine ⟨⟨⟨T, fun v w => sep fun l s => ?_⟩, fun c v => sep fun l s => ?_⟩, fun g v => sep fun l s => (hT _ l s).trans ((tw g v s).trans (hT v _ ?_).symm), hT⟩
  · simp only [map_add, hT _ l s]; exact (M ∘ₗ LinearMap.smulRightₗ l).map_add v w
  · simp only [map_smul, hT _ l s]; exact (M ∘ₗ LinearMap.smulRightₗ l).map_smul c v
  · exact (((by fun_prop : Continuous (g * · * g⁻¹)).tendsto' 1 1 (by simp)).eventually s).mono fun k e y => by simpa using e (ρ.π g y)

theorem unique (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (good : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π) (co : Continuous θ) (onto : Function.Surjective θ) {M N : Module.Dual ℂ (Module.End ℂ ρ.Y)}
    (hM : ∀ f g, IsLocallyConstantCompactSupport₂ f → M (ρ.π (θ g) * opR μ ρ f) = M (opR μ ρ f * ρ.π g)) (hN : ∀ f g, IsLocallyConstantCompactSupport₂ f → N (ρ.π (θ g) * opR μ ρ f) = N (opR μ ρ f * ρ.π g))
    {f g} (a : IsLocallyConstantCompactSupport₂ f) (b : IsLocallyConstantCompactSupport₂ g) : M (opR μ ρ f) * N (opR μ ρ g) = M (opR μ ρ g) * N (opR μ ρ f) := by
  obtain ⟨T, T1, T2⟩ := exists_op lg good ha co M hM
  obtain ⟨S, S1, S2⟩ := exists_op lg good ha co N hN
  have ext (M N : Module.Dual ℂ (Module.End ℂ ρ.Y)) (h : ∀ v l, IsSmoothFunctional₃ l → M (l.smulRight v) = N (l.smulRight v)) (f) (a : IsLocallyConstantCompactSupport₂ f) : M (opR μ ρ f) = N (opR μ ρ f) := by
    obtain ⟨n, l, v, s, e⟩ := exists_sum μ lg ha a
    simp only [e, map_sum, h _ _ (s _)]
  obtain rfl | ne := eq_or_ne T 0
  · simp [ext M 0 fun v l s => by simp [← T2 v l s], a, b]
  obtain ⟨E, rfl⟩ : ∃ E : ρ.Y ≃ₗ[ℂ] ρ.Y, E.toLinearMap = T := ⟨.ofBijective T
    ⟨LinearMap.ker_eq_bot.1 ((good.2.2 _ (onto.forall.2 (by simp +contextual [T1]))).resolve_right (mt LinearMap.ker_eq_top.1 ne)),
      LinearMap.range_eq_top.1 ((good.2.2 _ (by rintro g _ ⟨v, rfl⟩; exact ⟨_, T1 g v⟩)).resolve_left (mt LinearMap.range_eq_bot.1 ne))⟩, rfl⟩
  obtain ⟨c, h⟩ := LocalHarmonicAnalysis.GelfandKazhdan.schur (π := ρ.π) ha good.2 (E.symm.toLinearMap ∘ₗ S) (onto.forall.2 fun g v => E.injective (.trans (by simp [S1]) (T1 g _).symm))
  have := ext N (c • M) fun v l s => by simp [← T2 v l s, ← S2 v l s, E.symm_apply_eq.1 (h v)]
  simp only [this _ a, this _ b, LinearMap.smul_apply, smul_eq_mul]; ring

end TwistedCharacterUniqueness
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] {u : Pl F} {w : Pl L} {d n : ℕ} (e : SimpleTraceFormula.LocalCyclicExtension u w d)

theorem IsTw.unique (hn : 0 < n) {P : Rp (GLv (Fin n) w)} (good : P.Good) {Λ Λ'} (h : IsTw e P Λ) (h' : IsTw e P Λ') {φ ψ} (a : IsLocallyConstantCompactSupport₂ φ) (b : IsLocallyConstantCompactSupport₂ ψ) :
    Λ φ * Λ' ψ = Λ ψ * Λ' φ := by
  have key {Λ} (h : IsTw e P Λ) : ∃ M : Module.Dual ℂ (Module.End ℂ P.Y), (∀ f, IsLocallyConstantCompactSupport₂ f → Λ f = M (opR (SimpleTraceFormula.SpectralComparison.mv n w) P f)) ∧
      ∀ f g, IsLocallyConstantCompactSupport₂ f → M (P.π (e.θ n g) * opR (SimpleTraceFormula.SpectralComparison.mv n w) P f) = M (opR (SimpleTraceFormula.SpectralComparison.mv n w) P f * P.π g) := by
    refine (TwistedCharacterUniqueness.exists_form good.1 (fun c f g a b => ?_) h.zero).imp fun M k => ⟨k, fun f g a => ?_⟩
    · rw [h.add _ _ (by simpa using SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.lin a SimpleTraceFormula.SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero c) b, h.smul c f a]
    rw [← SimpleTraceFormula.SmoothConvolutionOperator.op_left good.1 a, ← SimpleTraceFormula.SmoothConvolutionOperator.op_right good.1 a, ← k _ (SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left a _), ← k _ (SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.right a _), ← h.inv _ g (SimpleTraceFormula.SmoothConvolutionOperator.IsLocallyConstantCompactSupport.right a _)]
    simp only [mul_inv_cancel_right]
  obtain ⟨M, m, hM⟩ := key h
  obtain ⟨N, k, hN⟩ := key h'
  rw [m _ a, m _ b, k _ a, k _ b]
  exact TwistedCharacterUniqueness.unique (θ := e.θ n) LocalHarmonicAnalysis.GelfandKazhdan.small_GL good (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w P.π good.1 good.2) (Continuous.units_map _ (continuous_id.matrix_map (AddMonoidHomClass.isometry_of_norm e.s e.ns).continuous))
    (fun g => ⟨GeneralLinearGroup.map e.s.symm.toRingHom g, Units.ext (Matrix.ext fun _ _ => e.s.apply_symm_apply _)⟩) hM hN a b

end ArtinSoluble.X.CyclicBaseChange₂
