import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.EulerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

variable (k)
theorem s_b (co' : St_cond k) (di : St_disc k) : RankinSelbergStripBound k := by
  intro M hM S ne un π γ lt hπ
  obtain ⟨uγ, b, H⟩ := di M hM S ne un π γ lt hπ
  have q2 := (numberFieldPlaces_residueCard_holds k).1
  refine ⟨fun f α e hf => ?_, b, fun R => ?_⟩
  · obtain ⟨a, l, C⟩ := co'.ex f S (par_eigen hf)
    obtain ⟨Λ, d, eΛ⟩ := of_discs (σ := M) (P := fun s => ∏' v : {v // v ∉ S}, (eulerFactorPolynomial (ten (α v) (γ v)) (qs v.1 s))⁻¹) fun R => by
      obtain ⟨_, H⟩ := H R
      obtain ⟨-, F, d, h⟩ := H f α a l e hf C
      exact ⟨F, d, fun s h1 h2 => ((h s h1).2 h2).tprod_eq.symm⟩
    obtain ⟨_, H⟩ := H 0
    refine ⟨Λ, part_of (D := f.n * π.n) (fun v hv => ⟨by simp [ten, (hf v hv).1, (hπ v hv).1], fun z hz => ?_⟩) d eΛ⟩
    simp only [ten, Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    rw [norm_mul, (H f α a l e hf C).1 v hv x hx, uγ v hv y hy]; linarith [q2 v]
  obtain ⟨C, H⟩ := H (|R| + M + 2)
  refine ⟨C, fun f α a l Λ e hf cf hΛ x y hx => ?_⟩
  obtain ⟨g, eg, hg, cg⟩ := co'.tw f S α a l y hf cf
  obtain ⟨-, F, d, h⟩ := H g _ a _ (eg.trans e) hg cg
  have M2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have a0 := abs_nonneg R
  have xR : ‖(x : ℂ)‖ < |R| + M + 2 := by rw [norm_real, Real.norm_eq_abs]; linarith [le_abs_self R]
  have := eq_of_right (σ := M) (s₀ := (M + 1 : ℝ)) (g := fun s => Λ (s + y * I)) Metric.isOpen_ball (convex_ball _ _) d
    (hΛ.1.comp (by fun_prop)).differentiableOn (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg] <;> linarith) (by simp)
    (fun s h1 h2 => ((h s (by simpa using h1)).2 h2).unique ?_) (mem_ball_zero_iff.2 xR)
  · simp only at this
    rw [← this]
    convert (h x xR).1 using 3
    · have := map_sum (Multiset.mapAddMonoidHom fun z : ℂ => z + y * I) l Finset.univ
      simp only [Multiset.coe_mapAddMonoidHom] at this
      simp [analyticConductor, ← this]
  · convert hΛ.2 (s + y * I) (by simp; linarith) using 3 with v
    have : qs v.1 (s + y * I) = qs v.1 (y * I) * qs v.1 s := by
      rw [qs, neg_add, cpow_add _ _ (ofReal_ne_zero.2 (by linarith [q2 v.1])), mul_comm]; rfl
    simp only [eulerFactorPolynomial, ten, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, this, Function.comp_def]
    congr! 4; ring

end GeneralLinearForms.Growth
