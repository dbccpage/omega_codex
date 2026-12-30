import Gln.GaussianModel.FiniteCovers.InfinitePlace.Defs
import Gln.GaussianModel.QuaternionForms.LocalFactors.UnitaryDecomposition
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.PeterWeyl

noncomputable section
namespace FiniteCoverTheory.Completion
open GaussianFoundations Filter Topology Complex Matrix
open GaussianFoundations.Zeros (URep toKer)
open QuaternionForms (IsUnitaryRep)
variable {Z : Flow} {G n : Type} [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] {a b : Z}

open scoped Matrix.Norms.L2Operator in
theorem norm_root (A : unitaryGroup n ℂ) : ∀ x ∈ A.1.charpoly.roots, ‖x‖ ≤ 1 := fun _ m =>
  (spectrum.norm_eq_one_of_unitary A.2 (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))).le

theorem charpoly_eq {A B : unitaryGroup n ℂ} (h : IsConj A B) : A.1.charpoly = B.1.charpoly := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  rw [Submonoid.coe_mul, charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem exists_isUnitaryRep (π : G →ₜ* unitaryGroup n ℂ) :
    ∃ ρ : Representation ℂ G (EuclideanSpace ℂ n), IsUnitaryRep ρ ∧ ∀ g, (π g).1.trace = (ρ g).trace ℂ _ := by
  refine ⟨⟨⟨fun g => (π g).1.toEuclideanLin, by ext; simp⟩, fun _ _ => by ext; simp⟩, ⟨fun g x => ?_, fun x => ?_⟩, fun g => ?_⟩
  · exact ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem (toEuclideanCLM (n := n) (𝕜 := ℂ)) (π g).2) x
  · exact (PiLp.continuous_toLp ..).comp (π.continuous.subtype_val.matrix_mulVec continuous_const)
  · exact (trace_toLin_eq _ (EuclideanSpace.basisFun n ℂ).toBasis).symm

theorem exists_unitary (ρ : URep Z) : ∃ (d : ℕ) (π : Z →ₜ* unitaryGroup (Fin d) ℂ), ∀ z, ρ.char z = (π z).1.trace := by
  let e := Fintype.equivFin ρ.ι
  let f : Z →* _ := .comp (reindexAlgEquiv ℂ ℂ e).toMonoidHom ρ.hom
  refine ⟨_, ⟨f.codRestrict _ fun z => mem_unitaryGroup_iff.2 ?_, (ρ.continuous.matrix_reindex e e).subtype_mk _⟩,
    fun z => (e.symm.sum_comp _).symm⟩
  rw [← show f z⁻¹ = star (f z) from congrArg (reindex e e) (ρ.unitary z), ← map_mul, mul_inv_cancel, map_one]

open QuaternionForms.Factors in
theorem induct_twists {P : (Z → ℂ) → Prop} (π : Z →ₜ* unitaryGroup n ℂ) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (h : ∀ (ρ : URep Z) (β : ℝ), P fun z => exp (β * Z.pos z * I) * ρ.char z) : P fun z => (π z).1.trace := by
  obtain ⟨ρ, u, e⟩ := exists_isUnitaryRep π
  rw [funext e]
  suffices ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ρ : Representation ℂ Z V}, IsUnitaryRep ρ →
    P fun z => (ρ z).trace ℂ V from this u
  intro V _ _ _ ρ u
  refine induct u zero add fun U s n => ?_
  obtain ⟨ψ, x, c, m, ne, e⟩ := exists_eigen u Z.realHom Z.continuous_real s n
  obtain ⟨β, f⟩ := real_char (ψ <| .ofAdd ·) c (by simp)
  obtain ⟨W, mem⟩ : ∃ W : Submodule ℂ V, ∀ x, x ∈ W ↔ x ∈ U ∧ ∀ t, ρ (Z.real t) x = exp (β * t * I) • x :=
    ⟨U ⊓ ⨅ t, Module.End.eigenspace (ρ (Z.real t)) (exp (β * t * I)), by simp⟩
  have t : Stable ρ W := fun z x m => (mem _).2 ⟨s _ x ((mem x).1 m).1, fun t => by
    rw [← Module.End.mul_apply, ← map_mul, Z.real_comm]; simp [((mem x).1 m).2]⟩
  refine ⟨W, fun x m => ((mem x).1 m).1, W.ne_bot_iff.2 ⟨x, (mem x).2 ⟨m, fun t => (e (.ofAdd t)).trans (by simp [f])⟩, ne⟩, t, ?_⟩
  let B := Module.finBasis ℂ W
  obtain ⟨σ, -, k, -⟩ := Zeros.exists_unitaryRep_trace_det_eq ⟨((LinearMap.toMatrixAlgEquiv B).toMonoidHom.comp (ρ.subrepresentation W t)).comp Z.ker.subtype,
    continuous_matrix fun i j => ((B.coord i).continuous_of_finiteDimensional.comp
      (((u.continuous (B j)).comp continuous_subtype_val).subtype_mk fun g => t g.1 _ (B j).2)).congr fun g =>
        (LinearMap.toMatrixAlgEquiv_apply B (ρ.subrepresentation W t g.1) i j).symm⟩
  convert h σ β using 2 with z
  rw [char_sub t, (k z).trans (LinearMap.trace_eq_matrix_trace ℂ B (ρ.subrepresentation W t (Z.phase z))).symm, ← smul_eq_mul, ← map_smul]
  congr 1; ext x
  exact .trans (by rw [← Module.End.mul_apply, ← map_mul, Z.real_mul_phase]; rfl) (((mem _).1 (t (Z.phase z) x x.2)).2 (Z.pos z))

theorem isConj_of_char (pos : Z.pos a = Z.pos b) (h : ∀ ρ : URep Z, ρ.char a = ρ.char b) : IsConj a b := by
  let C := Set.range fun g : Z.ker => g.1 * Z.phase a * g.1⁻¹
  have le (x y : Z.ker) : Metric.infDist (x * y).1 C ≤ Metric.infDist (y * x).1 C := (Metric.le_infDist (Set.range_nonempty _)).2 <| by
    rintro _ ⟨g, rfl⟩
    refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self (x * g))).trans_eq ?_
    rw [← dist_mul_right _ _ x.1]; simp [mul_assoc]
  have span {p} (m : p ∈ Submodule.span ℂ (Zeros.Irr Z)) : p (Z.phase a) = p (Z.phase b) :=
    m |> Submodule.span_induction (p := fun p _ => p (Z.phase a) = p (Z.phase b)) (by rintro _ ⟨ρ, -, rfl⟩; simpa using h ρ) rfl
      (by simp +contextual) (by simp +contextual)
  obtain ⟨g, e⟩ : Z.phase b ∈ C := ((isCompact_range (by fun_prop)).isClosed.mem_iff_infDist_zero (Set.range_nonempty _)).2 <|
    eq_of_forall_dist_le fun ε l => by
      obtain ⟨p, m, k⟩ := Zeros.Irr.dense (f := fun x : Z.ker => (Metric.infDist x.1 C : ℂ)) (by fun_prop)
        (fun x y => congrArg _ ((le x y).antisymm (le y x))) (half_pos l)
      have := norm_sub_le_of_le (k (toKer Z b)) (k (toKer Z a))
      simpa [Zeros.coe_toKer, span m, Metric.infDist_zero_of_mem (show Z.phase a ∈ C from ⟨1, by simp⟩)] using this
  refine isConj_iff.2 ⟨g, mul_left_cancel (a := Z.real (-Z.pos b)) (.trans ?_ e)⟩
  simp only [Z.phase_apply, pos, ← mul_assoc, Z.real_comm _ g]

theorem exists_colour (h : IsConj a b) : ∃ g : Z.ker, b = g * a * g.1⁻¹ := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  refine ⟨toKer Z g, eq_mul_inv_of_mul_eq ?_⟩
  rw [Zeros.coe_toKer, Z.phase_apply, ← mul_assoc, ← Z.real_comm]; group

theorem exists_tendsto_zpow : ∃ v : ℕ → ℂˣ, ∀ u, ∃ j : ℕ → ℤ, Tendsto (fun n => v n ^ j n) atTop (𝓝 u) := by
  have floor (x : ℝ) : Tendsto (fun n : ℕ => (⌊x * n⌋ / n : ℂ)) atTop (𝓝 x) := by
    refine ((tendsto_bdd_div_atTop_nhds_zero (.of_forall fun n : ℕ => Int.fract_nonneg (x * n)) (.of_forall fun _ => (Int.fract_lt_one _).le)
      tendsto_natCast_atTop_atTop).const_sub x).ofReal.congr' ((eventually_ne_atTop 0).mono fun n z => ?_) |>.trans (by simp)
    simp only [Int.fract]; push_cast; field_simp; ring
  refine ⟨fun n => .mk0 _ (exp_ne_zero (1 / n / n + 2 * Real.pi * I / n)), fun u =>
    ⟨fun n => ⌊(log u).im / (2 * Real.pi) * n⌋ + n * ⌊(log u).re * n⌋, Units.isEmbedding_val₀.tendsto_nhds_iff.2 ?_⟩⟩
  have y := floor ((log u).im / (2 * Real.pi))
  refine (((floor (log u).re).add (y.mul (tendsto_one_div_atTop_nhds_zero_nat.add_const (2 * Real.pi * I)))).cexp.congr'
    ((eventually_ne_atTop 0).mono fun n z => ?_)).trans (congrArg 𝓝 (.trans (congrArg _ ?_) (exp_log u.ne_zero))).le
  · rw [Function.comp, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← exp_int_mul, eq_comm]
    exact exp_eq_exp_iff_exists_int.2 ⟨⌊(log u).re * n⌋, by push_cast; field_simp; ring⟩
  · exact .trans (by push_cast; field_simp; ring) (re_add_im _)

theorem exists_conj_of_isConj (f f' : ℂˣ →ₜ* Z) (h : ∀ u, IsConj (f u) (f' u)) : ∃ g, ∀ u, f' u = g * f u * g⁻¹ := by
  obtain ⟨v, dense⟩ := exists_tendsto_zpow
  choose g e using fun n => exists_colour (h (v n))
  obtain ⟨c, s, mono, lim⟩ := CompactSpace.tendsto_subseq g
  replace lim := tendsto_subtype_rng.1 lim
  refine ⟨c, fun u => ?_⟩
  obtain ⟨j, t⟩ := dense u
  replace t := t.comp mono.tendsto_atTop
  exact tendsto_nhds_unique (((map_continuous f').tendsto u).comp t) (((lim.mul (((map_continuous f).tendsto u).comp t)).mul lim.inv).congr (by simp [e]))

end FiniteCoverTheory.Completion
