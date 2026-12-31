import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace GeneralLinearForms.OneLevel.Span
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.GodementJacquet (ex0 Mx)
open GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.CuspidalLevelSubspace hiding core main
open GeneralLinearForms.Proofs₂.ClosurePreservation (comm)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_mono)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {ι : Type} [Fintype ι] {μ : Measure ℂ}

theorem isotypic_archConvolution (hcm : ArchimedeanModels.FiniteAndInfiniteElementsCommute) (A : UniformInfinitePlaces k ℂ ι) (X : Subgroup (G k m)) (c : G k m → ℂ) (hX : ∀ x ∈ X, glInfiniteComponent x = 1)
    (i : ι) (F : GL (Fin m) ℂ → ℂ) (w : G k m → ℂ) (hw : Ety X c w) : Ety X c (ArchimedeanModels.cJ μ A i F w) := by
  intro x hx g
  have e : ∀ y, w (g * x * jA A i y) = c x * w (g * jA A i y) := fun y => by
    have := hcm k m x (A.infinitePlaceEmbedding₃ i y) (hX x hx)
    rw [mul_assoc, show (jA A i y : G k m) = jE (A.infinitePlaceEmbedding₃ i y) from rfl, this, ← mul_assoc, hw x hx]
  unfold ArchimedeanModels.cJ
  simp only [e]
  have e2 : (fun y => F y * (c x * w (g * jA A i y))) = fun y => c x * (F y * w (g * jA A i y)) := by
    funext y; ring
  rw [e2]
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  congr 1; funext y
  unfold ex0
  split_ifs <;> simp [mul_div_assoc]

theorem isotypic_archKernelOperatorProd (hcm : ArchimedeanModels.FiniteAndInfiniteElementsCommute) (A : UniformInfinitePlaces k ℂ ι) (X : Subgroup (G k m)) (c : G k m → ℂ) (hX : ∀ x ∈ X, glInfiniteComponent x = 1)
    (β : ι → Mx m ℂ → ℝ) (w : G k m → ℂ) (hw : Ety X c w) : Ety X c (ArchimedeanModels.archKernelOperatorProd μ A β w) := by
  unfold ArchimedeanModels.archKernelOperatorProd
  induction (Finset.univ : Finset ι).toList with
  | nil => exact hw
  | cons i l ih => exact isotypic_archConvolution hcm A X c hX i _ _ ih

theorem norm_rightTranslate_le (y : G k m) (w : AdelicBoundedContinuous k m) : ‖RightTranslationOperator₂ y w‖ ≤ ‖w‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g => w.norm_coe_le_norm (g * y)

variable [AdeleTopologyProperties k]

theorem core (f : Form k) (M : (Ad k)ˣ) : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k f.n => (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v := by
  have hB := s_converseTheoremPreliminaries_St_base
  have hwa := adelic_analysis_weak_approximation
  have hsp := archimedean_converse_aux_one
  have Bs := hB.bas k
  have C := hB.cmp k f.n
  by_cases hex : ∃ φ₀ : G k f.n → ℂ, InCuspidalClass f φ₀ ∧ Lev Set.univ M φ₀
  swap
  · exact IsClosedSubmodulePred.bot.congr fun v => ⟨fun h => by subst h; exact ⟨Or.inl rfl, (cs_lev _ _).zero⟩,
      fun ⟨h1, h2⟩ => h1.resolve_right fun hc => hex ⟨v, hc, h2⟩⟩
  obtain ⟨φ₀, hc₀, hl₀⟩ := hex
  have hf : {v : Pl k | ¬ ‖pv v M.val‖ = 1}.Finite := GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae Bs M
  have hT : ∀ u, u ∉ hf.toFinset → ‖pv u M.val‖ = 1 := fun u hu => by
    by_contra h; exact hu (hf.mem_toFinset.2 h)
  have hcof : ∀ᶠ u : Pl k in cofinite, u ∉ hf.toFinset := by
    refine Filter.eventually_cofinite.2 (hf.subset fun u hu => ?_)
    have : u ∈ hf.toFinset := not_not.1 hu
    exact hf.mem_toFinset.1 this
  choose β _ hβ using fun u : Pl k => hsp k u f
  have hsat : ∀ φ : G k f.n → ℂ, InCuspidalClass f φ → Lev Set.univ M φ → ∀ u, u ∉ hf.toFinset → Sat u φ (β u) :=
    fun φ hc hl u hu => hβ u φ hc (invariant_maximalCompact_of_level Bs C (hT u hu) hl)
  obtain ⟨h₀, hS₀, -⟩ := id hc₀
  obtain ⟨η, hη, descentField1, hch⟩ := (hB.chr k).1 ⟨f.n, f.pos, φ₀, h₀⟩
  have R := ((isClosedSubmodulePred_cuspidal (k := k) (n := f.n) hB.avg).and (cs_cen (fun z => η z))).and
    ((IsClosedSubmodulePred.all fun u => IsClosedSubmodulePred.all fun hu : u ∉ hf.toFinset =>
      cs_sat (n := f.n) hB.cos u (β u) (hsat φ₀ hc₀ hl₀ u hu).1).and (cs_lev Set.univ M))
  refine R.congr fun v => ⟨fun ⟨⟨r1, r2⟩, r3, r4⟩ => ⟨?_, r4⟩, fun ⟨h1, h2⟩ => ?_⟩
  · by_cases hv : v = 0
    · exact Or.inl hv
    · right
      have hv' : (v : G k f.n → ℂ) ≠ 0 := fun e => hv (DFunLike.coe_injective e)
      obtain ⟨N, hN, hNle⟩ := lvN Bs M
      refine ⟨(hB.cusp k f.n v).2 v.continuous r1 (fun z => ⟨η z, r2 z⟩) ⟨‖v‖, v.norm_coe_le_norm⟩ hv', ?_, N, hN,
        fun y g hy => r4 y g (near_mono hy (Set.Subset.refl _) hNle)⟩
      filter_upwards [hS₀, hcof] with u hu hu'
      obtain ⟨a, a1, a2⟩ := hu
      exact ⟨a, a1, sat_swap h₀.ne a2 (hsat φ₀ hc₀ hl₀ u hu') (r3 u hu')⟩
  · rcases h1 with h1 | h1
    · subst h1; exact R.zero
    · obtain ⟨hv, -, -⟩ := id h1
      obtain ⟨η', hη', hcen', hch'⟩ := (hB.chr k).1 ⟨f.n, f.pos, v, hv⟩
      have e : η' = η := GeneralLinearForms.Proofs₂.InnerProductTranslation.char_eq hwa hη' hη (hcof.mono fun u hu =>
        ⟨(β u).prod, (hch u _ (hsat φ₀ hc₀ hl₀ u hu)).2, (hch' u _ (hsat v h1 h2 u hu)).1,
          (hch u _ (hsat φ₀ hc₀ hl₀ u hu)).1⟩)
      exact ⟨⟨(hB.cusp k f.n v).1 hv, fun z g => by rw [← e]; exact hcen' z g⟩, fun u hu => hsat v h1 h2 u hu, h2⟩

theorem space (f : Form k) (M : (Ad k)ˣ) (X : Subgroup (G k f.n)) (χ : G k f.n → ℂ) (hX : ∀ x ∈ X, glInfiniteComponent x = 1) :
    ∃ 𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n), IsClosedInvariantFormSpace f M 𝒰 ∧ ∀ v, v ∈ 𝒰 ↔ IsUniformlyContinuousFormOfType f M X χ v := by
  have hB := s_converseTheoremPreliminaries_St_base
  have c1 := core f M
  have c2 : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k f.n => Continuous fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v :=
    IsClosedSubmodulePred.orb (fun x => RightTranslationOperator₂ (jE x)) fun x w => norm_rightTranslate_le _ w
  have c3 := isClosedSubmodulePred_equivariant X fun x => (χ x)⁻¹
  obtain ⟨𝒰, hcl, h𝒰⟩ := ((c1.and c2).and c3).congr (P' := IsUniformlyContinuousFormOfType f M X χ) fun v =>
    ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩
  refine ⟨𝒰, ⟨hcl, fun v hv => ?_⟩, h𝒰⟩
  obtain ⟨a, b, c, d⟩ := (h𝒰 v).1 hv
  refine ⟨a, b, c, fun x => (h𝒰 _).2 ⟨?_, lev_tr hB.cmp b x, ?_, fun y hy g => ?_⟩⟩
  · rcases a with a | a
    · left; rw [a, map_zero]
    · right; exact cl_tr hB.cmp a x
  · have e : ∀ x' : GL (Fin f.n) (EE k), RightTranslationOperator₂ (jE x') (RightTranslationOperator₂ (jE x) v) = RightTranslationOperator₂ (jE (x' * x)) v := fun x' => by
      ext g
      show v (g * jE x' * jE x) = v (g * jE (x' * x))
      rw [map_mul jE x' x, mul_assoc]
    simp only [e]
    exact c.comp (continuous_id.mul continuous_const)
  · show v (g * y * jE x) = (χ y)⁻¹ * v (g * jE x)
    rw [mul_assoc, comm hB.cmp (Or.inl (hX y hy)) (fun u => Or.inr (((hB.cmp k f.n).jE x).2 u)), ← mul_assoc]
    exact d y hy _

theorem smooth (A : UniformInfinitePlaces k ℂ ι) (hμ : μ.IsAddHaarMeasure) (f : Form k) (D φ' : G k f.n → ℂ) (X : Subgroup (G k f.n)) (χ : G k f.n → ℂ) (M₀ : (Ad k)ˣ) (a b : ℝ)
    (hX : ∀ x ∈ X, glInfiniteComponent x = 1) (hLI : IntegrableOnDetBands D) (hCl : InCuspidalClass f φ') (hLev : Lev Set.univ M₀ φ') (hEt : Ety X (fun x => (χ x)⁻¹) φ')
    (hb' : bd (fun h => D h * φ' h) a b ≠ 0) : ∃ v, IsUniformlyContinuousFormOfType f M₀ X χ v ∧ bd (fun h => D h * v h) a b ≠ 0 := by
  obtain ⟨β, hβ, hβ2⟩ := s_ArchimedeanModels_St_apP k ℂ μ ι A f hμ
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨C, hCb⟩ := hcf.bdd
  obtain ⟨hb1, hb2⟩ := hβ2 φ' hcf.cont C hCb
  have hv : ∀ j, ∃ v' : AdelicBoundedContinuous k f.n, (v' : G k f.n → ℂ) = ArchimedeanModels.archKernelOperatorProd μ A (β j) φ' ∧ (v' = 0 ∨ InCuspidalClass f v') ∧ Lev Set.univ M₀ v' ∧
      Continuous fun x : GL (Fin f.n) (RankinSelbergDefinitions.EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v' := fun j =>
    s_ArchimedeanModels_St_clS k ℂ μ ι A f M₀ (β j) hμ (hβ j) φ' hCl hLev
  have T : Tendsto (fun j => bd (fun h => D h * ArchimedeanModels.archKernelOperatorProd μ A (β j) φ' h) a b) atTop (𝓝 (bd (fun h => D h * φ' h) a b)) := by
    unfold bd
    refine tendsto_integral_of_dominated_convergence (fun h => ‖D h‖ * C) (fun j => ?_) ((hLI a b).norm.mul_const C) (fun j => ?_) ?_
    · obtain ⟨v', e, -⟩ := hv j
      rw [← e]
      exact (hLI a b).aestronglyMeasurable.mul v'.continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun h => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb1 j h) (norm_nonneg _)
    · exact Eventually.of_forall fun h => (hb2 h).const_mul (D h)
  obtain ⟨j, hj⟩ := (T.eventually_ne hb').exists
  obtain ⟨v', e, h2, h3, h4⟩ := hv j
  refine ⟨v', ⟨h2, h3, h4, ?_⟩, ?_⟩
  · rw [e]; exact isotypic_archKernelOperatorProd s_ArchimedeanModels_St_cmF A X _ hX _ _ hEt
  · rw [e]; exact hj

end GeneralLinearForms.OneLevel.Span
