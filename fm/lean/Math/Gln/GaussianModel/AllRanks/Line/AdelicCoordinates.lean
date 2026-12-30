import Gln.GaussianModel.AllRanks.Line.TranslationGroups
import Gln.GaussianModel.AllRanks.TestFunctions.Ideles

noncomputable section
namespace Grand
open Maass MeasureTheory Filter Topology 𝔸 Matrix
open scoped Pointwise

variable {n : ℕ}

abbrev FarGroup (n : ℕ) : HaarGroup := Shift (Fin n → 𝔸)

instance [NeZero n] : NoncompactSpace (Fin n → 𝔸) := not_compactSpace_iff.1 fun _ =>
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace 𝔸) ((Function.surjective_eval (0 : Fin n)).compactSpace (continuous_apply (A := fun _ => 𝔸) 0))

theorem measurePreserving_zsmul_adeles (m : ℤ) (z : m ≠ 0) : MeasurePreserving fun x : Fin n → 𝔸 => m • x := ⟨(continuous_const_smul m).measurable, by
  have := map_mulVec_volume (ratGL (GeneralLinearGroup.scalar (Fin n) (.mk0 (m : ℚ) (by simpa))))
  rw [absDet_rationalGL, inv_one, ENNReal.ofReal_one, one_smul] at this
  convert this with x; ext1; simp [ratGL, Matrix.map_intCast]⟩

instance : Divisible (FarGroup n) := divisible_shift measurePreserving_zsmul_adeles

def 𝕋 : Type := 𝔸 ⧸ LinearMap.range (Algebra.linearMap ℚ 𝔸)

instance : AddCommGroup 𝕋 := inferInstanceAs (AddCommGroup (𝔸 ⧸ LinearMap.range (Algebra.linearMap ℚ 𝔸)))
instance : Module ℚ 𝕋 := inferInstanceAs (Module ℚ (𝔸 ⧸ LinearMap.range (Algebra.linearMap ℚ 𝔸)))
instance : TopologicalSpace 𝕋 := inferInstanceAs (TopologicalSpace (𝔸 ⧸ LinearMap.range (Algebra.linearMap ℚ 𝔸)))
instance : IsTopologicalAddGroup 𝕋 := inferInstanceAs (IsTopologicalAddGroup (𝔸 ⧸ LinearMap.range (Algebra.linearMap ℚ 𝔸)))

def phase : 𝔸 →ₗ[ℚ] 𝕋 := Submodule.mkQ _

theorem isOpenQuotientMap_phase : IsOpenQuotientMap phase := Submodule.isOpenQuotientMap_mkQ _
@[fun_prop] theorem continuous_phase : Continuous phase := isOpenQuotientMap_phase.continuous
theorem phase_eq_zero {x : 𝔸} : phase x = 0 ↔ ∃ q, algebraMap ℚ 𝔸 q = x := Submodule.Quotient.mk_eq_zero _

instance : ContinuousConstSMul ℚ 𝕋 :=
  ⟨fun q => isOpenQuotientMap_phase.continuous_comp_iff.1 (continuous_phase.comp (continuous_const_smul q))⟩

instance : T2Space 𝕋 := by
  let H := (LinearMap.range (Algebra.linearMap ℚ 𝔸)).toAddSubgroup
  have : DiscreteTopology H := discreteTopology_of_isOpen_singleton_zero ⟨_, (Metric.isOpen_ball (x := 0) (ε := 1)).prod isOpen_Zhat, Set.eq_singleton_iff_unique_mem.2 ⟨by simp, by
    rintro ⟨_, q, rfl⟩ ⟨a, b⟩
    obtain ⟨m, rfl⟩ := algebraMap_mem_Zhat.1 b
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by simpa using a))
    simp⟩⟩
  have : IsClosed (H : Set 𝔸) := H.isClosed_of_discreteTopology
  exact inferInstanceAs (T2Space (𝔸 ⧸ H))

instance : CompactSpace 𝕋 := ⟨(((isCompact_Icc (a := 0) (b := 1)).prod isCompact_Zhat).image continuous_phase).of_isClosed_subset isClosed_univ fun θ _ => by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_phase.surjective θ
  obtain ⟨t, h, -⟩ := existsUnique_mem_tile fun _ : Unit => x
  exact ⟨algebraMap ℚ 𝔸 (t ()) + x, (h () trivial).imp_left Set.mem_Icc_of_Ico, by rw [map_add, phase_eq_zero.2 ⟨_, rfl⟩, zero_add]⟩⟩

instance : SecondCountableTopology 𝕋 := inferInstanceAs (SecondCountableTopology (𝔸 ⧸ (LinearMap.range (Algebra.linearMap ℚ 𝔸)).toAddSubgroup))
instance : MeasureSpace 𝕋 := letI := borel 𝕋; haveI : BorelSpace 𝕋 := ⟨rfl⟩; ⟨Measure.addHaarMeasure ⊤⟩
instance : BorelSpace 𝕋 := ⟨rfl⟩
instance : (volume : Measure 𝕋).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _
instance : IsProbabilityMeasure (volume : Measure 𝕋) := ⟨Measure.addHaarMeasure_self⟩
instance : (volume : Measure ((Fin n → 𝔸) × 𝕋)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _

abbrev TwistGroup (n : ℕ) : HaarGroup := Shift ((Fin n → 𝔸) × 𝕋)

instance : Divisible (TwistGroup n) := divisible_shift fun m z => (measurePreserving_zsmul_adeles m z).prod <|
  (zsmulAddGroupHom (α := 𝕋) m).measurePreserving (μ := volume) (ν := volume) (continuous_zsmul m) (fun θ => ⟨(m : ℚ)⁻¹ • θ, by simp [← Int.cast_smul_eq_zsmul ℚ, z]⟩) rfl

theorem eventually_phase {U : Set 𝔸} (h : U ∈ 𝓝 0) : ∀ᶠ ξ in cocompact 𝔸, ∀ θ, ∃ u ∈ U, ∃ v ∈ U, phase (ξ * u) = θ + phase v := by
  obtain ⟨⟨ε, N⟩, ⟨p, z⟩, l⟩ := (Metric.nhds_basis_ball.prod_nhds hasBasis_multiples).mem_iff.1 h
  dsimp only at p z l
  obtain ⟨M, m⟩ := exists_nat_gt (N / ε)
  filter_upwards [((isCompact_closedBall 0 (N / ε)).prod (isCompact_multiples (q := (M.factorial : ℚ)⁻¹))).compl_mem_cocompact] with ξ far θ
  obtain ⟨x, b, rfl⟩ : ∃ x : 𝔸, x.2 ∈ multiples N ∧ phase x = θ := by
    obtain ⟨x, rfl⟩ := isOpenQuotientMap_phase.surjective θ
    obtain ⟨q, h⟩ := exists_sub_mem_multiples (q := N) (by simpa) x.2
    exact ⟨x - algebraMap ℚ 𝔸 q, h, by rw [map_sub, phase_eq_zero.2 ⟨q, rfl⟩, sub_zero]⟩
  suffices ∃ u ∈ U, ∃ q, ξ * u - x + algebraMap ℚ 𝔸 q ∈ U from
    this.imp fun u ⟨a, q, b⟩ => ⟨a, _, b, by rw [map_add, phase_eq_zero.2 ⟨q, rfl⟩]; simp⟩
  have near {d : ℝ} (p : 0 < d) : ∃ j : ℤ, |x.1 - j * d| < d := ⟨_, (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ p)).trans_lt (Int.sub_floor_div_mul_lt _ p)⟩
  obtain far | far := not_and_or.1 far
  · replace far : N / ε < |ξ.1| := by simpa using far
    have q : 0 < |ξ.1| := lt_of_le_of_lt (by positivity) far
    obtain ⟨j, h⟩ := near (d := N) (by positivity)
    refine ⟨((x.1 - j * N) / ξ.1, 0), l ⟨?_, zero_mem _⟩, N * j, l ⟨?_, add_mem (by simpa) (algebraMap_mem_multiples.2 ⟨j, rfl⟩)⟩⟩
    · simpa [div_lt_iff₀' q] using h.trans ((div_lt_iff₀ p).1 far)
    · simpa [mul_div_cancel₀ _ (abs_pos.1 q), mul_comm]
  obtain ⟨r, h⟩ := exists_sub_mem_Zhat ξ.2
  have big : M < r.den := not_le.1 fun l => far <| sub_add_cancel ξ.2 _ ▸ add_mem (multiples_inv_le (one_dvd _) M.factorial_ne_zero (by simpa using h))
    (let ⟨c, e⟩ := Nat.dvd_factorial r.pos l; algebraMap_mem_multiples.2 ⟨r.num * c, by
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity), e]; push_cast; rw [← r.mul_den_eq_num]; ring⟩)
  obtain ⟨j, c⟩ := near (d := N / r.den) (by positivity)
  obtain ⟨s, t, e⟩ := r.isCoprime_num_den
  have e' : (N * j / r.den : ℚ) = r * (N * (j * s : ℤ)) + N * (j * t : ℤ) := by
    have : (s * r.num + t * r.den : ℚ) = 1 := mod_cast e
    rw [← r.mul_den_eq_num] at this; rw [div_eq_iff (by simp)]; push_cast; linear_combination -(N * j) * this
  have i := algebraMap_mem_multiples (q := N).2 ⟨j * s, rfl⟩
  refine ⟨(0, -algebraMap ℚ 𝔸f (N * (j * s : ℤ))), l ⟨by simpa, neg_mem i⟩, N * j / r.den, l ⟨?_, ?_⟩⟩
  · refine lt_of_eq_of_lt ?_ (c.trans ((div_lt_comm₀ (by positivity) p).2 (m.trans (mod_cast big))))
    rw [Real.dist_eq, ← abs_neg]; congr 1; simp; ring
  · convert add_mem (sub_mem (neg_mem (one_mul (N : ℚ) ▸ mul_mem_multiples (mem_multiples_one.2 h) i)) b) (algebraMap_mem_multiples.2 ⟨j * t, rfl⟩) using 0
    rw [e', SetLike.mem_coe]; congr! 1; simp; ring

theorem tendsto_integral_phase {f : (Fin n → 𝔸) × 𝕋 → ℝ} (c : Continuous f) (s : HasCompactSupport f) :
    Tendsto (fun ξ : Fin n → 𝔸 => ∫ u, f (u, phase (ξ ⬝ᵥ u))) (cocompact _) (𝓝 (∫ x, f x)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨K, k, sub⟩ : ∃ K, IsCompact K ∧ ∀ u ∉ K, ∀ θ, f (u, θ) = 0 :=
    ⟨_, s.image continuous_fst, fun u n θ => image_eq_zero_of_notMem_tsupport fun h => n ⟨_, h, rfl⟩⟩
  obtain ⟨L, l, o⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  have big := k.add l.neg
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (volume.real (K + -L))
  have unif : ∀ᶠ a in 𝓝 0, ∀ x, ‖f (x + a) - f x‖ ≤ δ := by
    let _ := IsTopologicalAddGroup.leftUniformSpace ((Fin n → 𝔸) × 𝕋)
    obtain ⟨V, v, h⟩ := s.uniformContinuous_of_continuous c (Metric.dist_mem_uniformity q)
    exact mem_of_superset v fun a m x => (dist_comm ..).trans_le (h (a := (x, x + a)) (by simpa)).le
  obtain ⟨V, v, V', v', h⟩ := mem_nhds_prod_iff.1 unif
  have near := (eventually_all.2 fun i => ((continuous_single (A := fun _ => 𝔸) i).tendsto' 0 0 (by simp)).eventually (inter_mem v o)).and
    ((continuous_phase.tendsto' 0 0 (by simp)).eventually v')
  obtain ⟨B, b, far⟩ := mem_cocompact.1 (eventually_phase near)
  filter_upwards [(isCompact_univ_pi fun _ => b).compl_mem_cocompact] with ξ m
  obtain ⟨i, m⟩ : ∃ i, ξ i ∉ B := by simpa using m
  have int (θ) : Integrable fun u => f (u, phase (ξ ⬝ᵥ u) + θ) := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.intro k fun u n => sub u n _)
  have key (θ) : ‖(∫ u, f (u, phase (ξ ⬝ᵥ u))) - ∫ u, f (u, phase (ξ ⬝ᵥ u) + θ)‖ ≤ δ * volume.real (K + -L) := by
    obtain ⟨a, ha, w, hw, e⟩ := far m θ
    rw [← integral_add_right_eq_self _ (Pi.single i a), ← integral_sub (by simpa using (int 0).comp_add_right (Pi.single i a)) (int θ),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K + -L) fun u n => by
        rw [sub u fun m => n ⟨u, m, 0, by simpa using mem_of_mem_nhds o, add_zero u⟩,
          sub _ fun m => n ⟨_, m, -Pi.single i a, by simpa using (ha.1 i).2, by simp⟩, sub_self]]
    exact norm_setIntegral_le_of_norm_le_const big.measure_lt_top fun u _ => by
      simpa [e, add_assoc] using h (a := (Pi.single i a, phase w)) ⟨(ha.1 i).1, hw.2⟩ (u, phase (ξ ⬝ᵥ u) + θ)
  have skew : MeasurePreserving fun x : (Fin n → 𝔸) × 𝕋 => (x.1, phase (ξ ⬝ᵥ x.1) + x.2) :=
    (MeasurePreserving.id _).skew_product (g := fun u θ => phase (ξ ⬝ᵥ u) + θ) (Continuous.measurable (by fun_prop)) (.of_forall fun _ => map_add_left_eq_self ..)
  have all := skew.integrable_comp_of_integrable (c.integrable_of_hasCompactSupport s)
  have := norm_integral_le_of_norm_le_const (μ := volume) (.of_forall key)
  have e : ∫ x, f x = ∫ θ, ∫ u, f (u, phase (ξ ⬝ᵥ u) + θ) :=
    (skew.map_eq ▸ integral_map skew.aemeasurable c.aestronglyMeasurable :).trans (integral_prod_symm _ all)
  rw [integral_sub (integrable_const _) (by exact all.integral_prod_right), ← e] at this
  exact lt_of_le_of_lt (by simpa [mul_comm, Real.dist_eq] using this) small

end Grand
