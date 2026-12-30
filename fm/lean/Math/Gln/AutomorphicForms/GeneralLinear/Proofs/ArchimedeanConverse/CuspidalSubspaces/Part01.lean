import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.ClassTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ClosurePreservation (comm)
open GeneralLinearForms.Proofs₂.TestVectorFinitePlaces (archComponent_eq_one_of_near_zero₃ near_mono)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

theorem core (hB : ConverseTheoremPreliminaries.St_base) (hwa : AdelicAnalysis.CharacterWeakApproximation) (hsp : SphericalSatakeParametersAgree) (f : Form k) (M : (Ad k)ˣ) :
    IsClosedSubmodulePred fun v : AdelicBoundedContinuous k f.n => (v = 0 ∨ InCuspidalClass f v) ∧ Lev Set.univ M v := by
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

theorem norm_rightTranslate_le₂ {n : ℕ} (y : G k n) (w : AdelicBoundedContinuous k n) : ‖RightTranslationOperator₂ y w‖ ≤ ‖w‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun g => w.norm_coe_le_norm (g * y)

theorem main : ConverseTheoremPreliminaries.St_base → AdelicAnalysis.CharacterWeakApproximation → LocalZetaFunction.LevelIffLocalLevel → SphericalSatakeParametersAgree → ClosedStableFunctionSpace := by
  intro hB hwa _ hsp k _ _ _ _ f M X χ M₀ hC
  have c1 := core hB hwa hsp f M
  have c2 : IsClosedSubmodulePred fun v : AdelicBoundedContinuous k f.n => Continuous fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) v :=
    IsClosedSubmodulePred.orb (fun x => RightTranslationOperator₂ (jE x)) fun x w => norm_rightTranslate_le₂ _ w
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
    rw [mul_assoc, comm hB.cmp (Or.inl (hC.fin y hy).1) (fun u => Or.inr (((hB.cmp k f.n).jE x).2 u)), ← mul_assoc]
    exact d y hy _

end GeneralLinearForms.Proofs₂.CuspidalLevelSubspace
