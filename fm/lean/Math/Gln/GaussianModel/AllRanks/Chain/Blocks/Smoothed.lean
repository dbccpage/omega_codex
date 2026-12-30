import Gln.GaussianModel.AllRanks.Chain.Blocks.Graph
import Gln.GaussianModel.AllRanks.Chain.Blocks.RationalSubspaces

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Real Module BallForms
open Matrix hiding vec exp_neg vec_add vec_smul
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n j d : ℕ}

def part (f : κ → ι) : Euc ι →ₗ[ℝ] Euc κ := ⟨⟨fun u => .toLp 2 fun i => u (f i), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem exists_frame (f : Euc ι →ₗ[ℝ] Euc κ) (V : Submodule ℝ (Euc ι)) (h : ∀ u ∈ V, f u = 0 → u = 0) :
    ∃ (A : Euc (Fin (finrank ℝ V)) →ₗ[ℝ] Euc ι) (W : _), Function.Injective A ∧ A.range = V ∧ IsCompl V W ∧
      ∀ v, ∀ w ∈ W, ‖f (w + A v)‖ ^ 2 = ‖f w‖ ^ 2 + ‖v‖ ^ 2 := by
  let e := LinearEquiv.ofInjective (f ∘ₗ V.subtype) ((injective_iff_map_eq_zero _).2 fun u z => Subtype.ext (h u u.2 z))
  let R := (f ∘ₗ V.subtype).range
  let o := ((stdOrthonormalBasis ℝ R).reindex (finCongr e.finrank_eq.symm)).repr.symm
  let B := o.toLinearEquiv.trans e.symm
  refine ⟨V.subtype ∘ₗ B.toLinearMap, Rᗮ.comap f, V.injective_subtype.comp B.injective, by simp, ⟨?_, ?_⟩, fun v w m => ?_⟩
  · exact Submodule.disjoint_def.2 fun u a b => h u a (Submodule.disjoint_def.1 R.orthogonal_disjoint _ ⟨⟨u, a⟩, rfl⟩ b)
  · refine Submodule.codisjoint_iff_exists_add_eq.2 fun z => ?_
    obtain ⟨_, ⟨u, rfl⟩, w, m, q⟩ := R.exists_add_mem_mem_orthogonal (f z)
    exact ⟨u, z - u, u.2, by simpa [q], by simp⟩
  have : f ((V.subtype ∘ₗ B.toLinearMap) v) = o v := congrArg Subtype.val (e.apply_symm_apply (o v))
  rw [map_add, this, norm_add_sq_real, Submodule.inner_left_of_mem_orthogonal (o v).2 m, Submodule.norm_coe, o.norm_map]; ring

theorem lintegral_weight (r) {F : Euc (Fin d) → ℝ≥0∞} (m : Measurable F) : ∫⁻ v, .ofReal (weight d r v) * F v = ∫⁻ v, F (exp r • v) ∂gauss 1 := by
  have := lintegral_map (μ := volume) (f := fun v => .ofReal (weight 0 r v) * F v) (by fun_prop) (measurable_const_smul (exp r))
  rw [Measure.map_addHaar_smul _ (exp_pos r).ne', lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)] at this
  rw [gauss_one, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine .trans (lintegral_congr fun v => ?_) (this.trans (lintegral_congr fun v => congrArg (ENNReal.ofReal · * _) ?_))
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]; simp [weight, ← exp_nat_mul, exp_neg]
  · simpa [weight] using weight_smul 0 0 r v

namespace IsHaar

variable {H : Submodule ℚ (ι → 𝔸)} {μ : Measure (ι → 𝔸)} (h : IsHaar H.toAddSubgroup μ) (no : ∀ y, vec 0 y ∈ H → y = 0)

include h no

theorem mem_sheet {z} (m : z ∈ H) : z ∈ sheet H ↔ 𝔸.finite z = 0 := by
  refine ⟨fun s => no _ ?_, fun e => ⟨(mem_realPart h.isClosed).2 (e ▸ m), show 𝔸.finite z ∈ lattice ι 1 from e ▸ zero_mem _⟩⟩
  simpa only [← vec_sub, sub_self, sub_zero] using H.sub_mem (x := vec (real z) (𝔸.finite z)) m ((mem_realPart (u := real z) h.isClosed).1 s.1)

omit h no in
theorem measurableSet_sheet : MeasurableSet (sheet H : Set (ι → 𝔸)) :=
  (((realPart H).closed_of_finiteDimensional.preimage continuous_real).inter (isCompact_lattice.isClosed.preimage continuous_finite)).measurableSet

theorem lintegral_sheet {A : Euc κ →ₗ[ℝ] Euc ι} (i : Function.Injective A) (r : A.range = realPart H) :
    ∃ c > 0, ∀ F, Measurable F → ∫⁻ z in sheet H, F z ∂μ = .ofReal c * ∫⁻ v, F (vec (A v) 0) := by
  obtain ⟨c, p, e⟩ := h.map_real.exists_eq_smul (r ▸ isHaar_map A i)
  refine ⟨c, p, fun F m => ?_⟩
  have m' : Measurable fun u => F (vec u 0) := m.comp (Continuous.measurable (by fun_prop))
  rw [← lintegral_map m' A.continuous_of_finiteDimensional.measurable, ← smul_eq_mul, ← lintegral_smul_measure, ← e, lintegral_map m' (by fun_prop)]
  exact setLIntegral_congr_fun_ae measurableSet_sheet (h.ae_mem.mono fun z m s => by rw [← (h.mem_sheet no m).1 s]; rfl)

theorem lintegral_eq_tsum {T : Type} [Countable T] {Λ : T → ι → 𝔸} (m : ∀ t, Λ t ∈ H) (u : ∀ z ∈ H, ∃! t, 𝔸.finite (Λ t) = 𝔸.finite z) {F} (c : Measurable F) :
    ∫⁻ z, F z ∂μ = ∑' t, ∫⁻ z in sheet H, F (Λ t + z) ∂μ := by
  calc _ = ∫⁻ z, ∑' t, ((-Λ t + ·) ⁻¹' (sheet H : Set _)).indicator F z ∂μ := lintegral_congr_ae (h.ae_mem.mono fun z a => ?_)
    _ = _ := (lintegral_tsum fun t => (c.indicator (measurable_const_add _ measurableSet_sheet)).aemeasurable).trans (tsum_congr fun t => ?_)
  · obtain ⟨t, e, u⟩ := u z a
    have key (s) : -Λ s + z ∈ sheet H ↔ 𝔸.finite (Λ s) = 𝔸.finite z := by rw [h.mem_sheet no (H.add_mem (H.neg_mem (m s)) a), _root_.map_add, map_neg, neg_add_eq_zero]
    dsimp only
    classical
    simp only [indicator_apply, mem_preimage, SetLike.mem_coe, key]
    rw [tsum_eq_single t fun s n => ite_eq_right (mt (u s) n), ite_eq_left e]
  · rw [← h.lintegral_add (m t), ← lintegral_indicator measurableSet_sheet]; classical simp [indicator_apply]

end IsHaar

structure Graph.First (γ : Graph ι) : Prop where
  m_eq : γ.m = finrank ℝ (realPart γ.H)
  injective : ∀ z ∈ γ.H, arg z = 0 → z = 0

namespace Graph.First

theorem eq_zero {γ : Graph ι} (h : γ.First) (y) (m : vec 0 y ∈ γ.H) : y = 0 := congrArg finite (h.injective _ m rfl)

theorem real_eq_zero {γ : Graph ι} (h : γ.First) (u) (m : u ∈ realPart γ.H) (e : part .inl u = 0) : u = 0 :=
  congrArg real (h.injective _ ((mem_realPart γ.haar.isClosed).1 m) e)

theorem exists_blurred {γ : Graph (Fin n)} (h : γ.First) : ∃ j, ∃ b : BlurredBall n j, ∃ c > 0, ∀ r, γ.ball r = ENNReal.ofReal c • (b.flow r).measure := by
  obtain ⟨A, W, inj, range, compl, sq⟩ := exists_frame _ _ h.real_eq_zero
  obtain ⟨j, e, mem, li, gen⟩ := exists_integral_basis γ.haar.isClosed h.eq_zero compl.disjoint
  obtain ⟨c, p, sh⟩ := γ.haar.lintegral_sheet h.eq_zero inj range
  let Λ := Fintype.linearCombination ℚ e
  let X : Matrix (Fin γ.ℓ ⊕ Fin n) (Fin j) ℝ := .of fun a i => (e i a).1
  let gf : Matrix (Fin n) (Fin j) Zhat := .of fun a i => ⟨_, mem_lattice_one.1 (mem i).2.2 (.inr a)⟩
  have iX : Function.Injective X.mulVec := mulVec_injective_iff.2 (li.map' (WithLp.linearEquiv 2 ℝ _).toLinearMap (LinearEquiv.ker _))
  have mH (t) : Λ t ∈ γ.H := γ.H.sum_mem (t := .univ) fun i _ => γ.H.smul_mem (t i) (mem i).1
  have mW (t) : real (Λ t) ∈ W := Submodule.sum_mem ((W.restrictScalars ℚ).comap real) fun i _ => Submodule.smul_mem _ _ (mem i).2.1
  have re (t) : real (Λ t) = .toLp 2 (X *ᵥ fun i => t i) := by
    ext a; simp [Λ, X, Fintype.linearCombination_apply, mulVec, dotProduct, Rat.smul_def, mul_comm]
  have fi (t) : finite (pt (Λ t)) = gf.map Zhat.subtype *ᵥ ratToFinite t := by
    ext a; simp [Λ, gf, pt, Fintype.linearCombination_apply, mulVec, dotProduct, Algebra.smul_def, mul_comm, Prod.snd_sum]
  have cast (m : Fin j → ℤ) : Λ (fun i => m i) = ∑ i, m i • e i := by simp only [Λ, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  have zero (t) (z : finite (Λ t) = 0) : t = 0 := by
    have := (re t).symm.trans (Submodule.disjoint_def.1 compl.disjoint _ ((γ.haar.mem_sheet h.eq_zero (mH t)).2 z).1 (mW t))
    simpa [funext_iff] using iX ((congrArg WithLp.ofLp this).trans (mulVec_zero X).symm)
  have iΛ := (injective_iff_map_eq_zero (finite ∘ₗ Λ)).2 zero
  have uniq (z) (m : z ∈ γ.H) : ∃! t, finite (Λ t) = finite z := by
    obtain ⟨x, m, w, f⟩ := exists_real_mem γ.haar.isClosed compl m
    obtain ⟨D, n, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
    obtain ⟨v, q⟩ := gen ((D : ℚ) • x) (γ.H.smul_mem _ m) (W.smul_of_tower_mem (D : ℚ) w) (by simpa [n] using smul_mem_lattice D l)
    exact iΛ.existsUnique_of_mem_range ⟨(D : ℚ)⁻¹ • fun i => (v i : ℚ), by rw [LinearMap.comp_apply, map_smul, cast, q, inv_smul_smul₀ (mod_cast n), f]⟩
  obtain ⟨k, left⟩ := exists_left_inverse gf fun t l => (gen _ (mH t) (mW t) (mem_lattice.2 (Sum.rec (fun a => by
    rw [show finite (Λ t) (.inl a) = 0 from congrFun (γ.waste_eq (mH t)) a]; exact zero_mem _) (mem_lattice.1 (mem_of_eq_of_mem (fi t) l))))).imp fun m q =>
      iΛ (congrArg finite ((cast m).trans q).symm)
  let U := toEuclideanLin.symm (part .inr ∘ₗ A)
  let b : BlurredBall n j := ⟨⟨X.toRows₂, X.toRows₁ᵀ * X.toRows₁, U * Uᵀ, rankCondition_iff_matrix.1 inferInstance _ _ _ _ left,
    posSemidef_conjTranspose_mul_self _, posSemidef_self_mul_conjTranspose _, by
      convert Matrix.PosDef.conjTranspose_mul_self X iX using 1; ext; simp [mul_apply]⟩, gf, k, left⟩
  refine ⟨j, b, c, p, fun r => Measure.ext_of_lintegral _ fun F m => ?_⟩
  rw [γ.lintegral_ball m, γ.haar.lintegral_eq_tsum h.eq_zero mH uniq (by fun_prop), lintegral_smul_measure, BlurredBall.measure, lintegral_sum_measure, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  have cv : Continuous fun v => vec (b.pos (fun i => t i) + v) (b.fin t) := by fun_prop
  have cU := (toEuclideanLin U).continuous_of_finiteDimensional
  have G : gauss (b.flow r).q' = (gauss 1).map fun v => toEuclideanLin U (exp r • v) := by
    convert (map_gauss .one (exp r • U)).symm using 2
    · simp [b, BlurredBall.flow, flow, smul_smul, two_mul, exp_add]
    · ext1; simp
  have q : ‖part .inl (real (Λ t))‖ ^ 2 = b.quad fun i => t i := by
    rw [re, ← real_inner_self_eq_norm_sq, quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  rw [sh _ (by fun_prop), lintegral_smul_measure, lintegral_map m (by exact cv.measurable), G, lintegral_map (by exact m.comp cv.measurable) (by fun_prop)]
  refine congrArg _ (.trans ?_ (congrArg _ (lintegral_weight r (m.comp (cv.comp cU).measurable))))
  rw [smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun v => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le]
  refine congrArg₂ (ENNReal.ofReal · * F ·) ?_ (ext_parts ?_ ((add_zero (finite (pt (Λ t)))).trans (fi t)))
  · rw [weight, show arg (Λ t + vec (A v) 0) = part .inl (real (Λ t) + A v) from rfl, sq v _ (mW t), q, h.m_eq]
    simp only [weight, ← exp_add, quad, BlurredBall.flow, flow, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring_nf
  · change part .inr (real (Λ t) + A v) = _ + toEuclideanLin U v
    rw [LinearEquiv.apply_symm_apply, re]; rfl

end Graph.First

theorem exists_character (z : n ≠ 0) (b : BlurredBall n j) : ∃ ξ ≠ 0, ∀ t : Fin j → ℚ, psi (vec (b.pos fun i => t i) (b.fin t) ⬝ᵥ ξ) = 1 := by
  obtain ⟨u, r, ne, e⟩ : ∃ (u : Fin n → ℝ) (r : Fin j → ℚ), u ≠ 0 ∧ u ᵥ* b.g = fun i => (r i : ℝ) := by
    by_cases! h : ∀ u, u ᵥ* b.g = 0 → u = 0
    · have i := (injective_iff_map_eq_zero b.g.vecMulLinear).2 h
      obtain rfl := b.rank_le.antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective i)
      obtain ⟨u, e⟩ := LinearMap.surjective_of_injective i 1
      have : NeZero j := ⟨z⟩
      exact ⟨u, 1, fun z => by simp [z] at e, e.trans (by ext; simp)⟩
    · exact h.imp fun u h => ⟨0, h.2, h.1.trans (by ext; simp)⟩
  obtain ⟨k, left⟩ := b.primitive
  refine ⟨vec (.toLp 2 u) (ratToFinite r ᵥ* k.map Zhat.subtype), fun z => ne (congrArg (fun x => (real x).ofLp) z), fun t => .trans (congrArg psi ?_) (psi_rat r t)⟩
  rw [dotProduct_comm, 𝔸.dotProduct_eq, 𝔸.dotProduct_eq]
  refine Prod.ext ?_ ?_
  · change (b.g *ᵥ _) ⬝ᵥ u = _
    rw [dotProduct_comm, dotProduct_mulVec, e, dotProduct_comm]; rfl
  · simp only [finite_vec, finite_rat, b.fin_apply, dotProduct_mulVec, vecMul_vecMul, ← Matrix.map_mul, left]; simp

end Grand.Chain.Blocks
