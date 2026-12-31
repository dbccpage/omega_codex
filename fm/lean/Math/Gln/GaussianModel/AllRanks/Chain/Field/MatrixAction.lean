import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section

namespace Grand.Chain.Motion

open MeasureTheory Filter Topology NumberField 𝔸 Set Real BallForms SmoothedBallAction
open Matrix hiding vec

variable {n j j' : ℕ} {c : Chain n} {b : BlurredBall n j} {b' : BlurredBall n j'}

theorem exists_isBlurred (h : c.IsSmoothedChain b) (g : GL (Fin n) 𝔸) : ∃ b' : BlurredBall n j, (g • c).IsSmoothedChain b' ∧
    (∀ r, (b'.flow r).measure = (b.flow (r + c.G (g⁻¹ • origin n) / c.z)).measure.map (g.1 *ᵥ ·)) ∧
    ∀ (M : ℕ) [NeZero M] (t), (g • c).time M (c.radius M t) = t - c.G (g⁻¹ • origin n) := by
  obtain ⟨p, ρ, h⟩ := h
  have C := c.carries_smul g
  have U (s φ) : (g • c).upto s φ = _ := C.upto_eq s φ
  generalize c.G (g⁻¹ • origin n) = A at U ⊢
  obtain ⟨b', z, e⟩ := exists_map_eq (b.flow (A / c.z)) g (smul_ne_zero (exp_ne_zero _) h.ne_zero)
  simp only [flow_flow] at e
  have R : range (fun t => ρ (t + A)) = range ρ := (add_right_surjective A).range_comp ρ
  have k : (g • c).Centred b' c.z fun t => ρ (t + A) := by
    refine ⟨⟨p, z, h.mono.comp (strictMono_id.add_const A), R ▸ h.lower, fun t t' φ => ?_, fun s o t t' => ?_⟩, fun φ => ?_⟩
    · rw [U, U, sub_sub_sub_cancel_right, h.upto_sub, ← intervalIntegral.integral_comp_add_right]
      simp only [e, integral_map_mulVec, add_div]
    · rw [← show _ = (g • c).fwd.green (ρ (t + A)) (ρ (t' + A)) from C _ _]
      exact (measurableEmbedding_mulVec g).ae_map_iff.2 ((h.carried s (R ▸ o) _ _).mono fun _ => C.mem_stab)
    · refine ((h.tendsto (g⁻¹ • φ)).comp (tendsto_atBot_add_const_right _ A tendsto_id)).congr fun t => ?_
      simp [U]; ring
  refine ⟨b', k.isBlurred, e, fun M _ t => ?_⟩
  have := (h.atomic_iff.2 (mem_range_self t)).radius_time M
  rw [h.time_eq] at this
  rw [this, ← k.time_eq M (t - A), sub_add_cancel]

theorem exists_atom {g : GL (Fin n) 𝔸} (e : b.measure.map (g.1 *ᵥ ·) = b'.measure) : b'.q' = (realGL g).1 * b.q' * (realGL g).1ᵀ ∧
    ∀ t, ∃ t', b'.fin t' = (finiteGL g).1 *ᵥ b.fin t ∧ (b'.g *ᵥ fun i => t' i) = (realGL g).1 *ᵥ b.g *ᵥ (fun i => t i) ∧
      (b'.quad fun i => t' i) = b.quad fun i => t i := by
  have slice {A} (m : MeasurableSet A) (t) : b'.measure {x | real x ∈ A ∧ finite x = (finiteGL g).1 *ᵥ b.fin t} = .ofReal (exp (-π * b.quad fun i => t i)) *
      (gauss ((realGL g).1 * b.q' * (realGL g).1ᵀ)).map (realMap g.1 (b.pos fun i => t i) + ·) A := by
    have c := (realMap g.1).continuous.measurable
    rw [← e, (measurableEmbedding_mulVec g).map_apply]
    refine .trans (congrArg _ (Set.ext fun x => ?_)) ((measure_slice b (c m) t).trans (congrArg _ ?_))
    · simp only [mem_preimage, mem_ofPred, real_mulVec, finite_mulVec]
      exact and_congr_right' (mulVec_injective_of_isUnit (finiteGL g).isUnit).eq_iff
    · rw [Measure.map_apply (by fun_prop) (c m), Measure.map_apply (by fun_prop) m, ← map_gauss b.q'_nonneg]
      exact .trans (by simp [preimage]) (Measure.map_apply c (measurable_const_add _ m)).symm
  have key {t t'} (f : b'.fin t' = (finiteGL g).1 *ᵥ b.fin t) : (b'.quad fun i => t' i) = (b.quad fun i => t i) ∧ (gauss b'.q').map (b'.pos (fun i => t' i) + ·) =
      (gauss ((realGL g).1 * b.q' * (realGL g).1ᵀ)).map (realMap g.1 (b.pos fun i => t i) + ·) := by
    have h {A} (m : MeasurableSet A) := (measure_slice b' m t').symm.trans (f ▸ slice m t)
    have q : (b'.quad fun i => t' i) = b.quad fun i => t i := by
      simpa [Measure.map_apply (measurable_const_add _) .univ, (exp_pos _).le] using h .univ
    exact ⟨q, Measure.ext fun A m => (ENNReal.mul_right_inj (by simp [exp_pos]) ENNReal.ofReal_ne_top).1 (q ▸ h m)⟩
  refine ⟨gauss_inj b'.q'_nonneg (b.toBallForms.act (realGL g)).q'_nonneg ?_, fun t => ?_⟩
  · simpa only [pos_cast_zero, map_zero, zero_add, Measure.map_id'] using (key (t := 0) (t' := 0) (by simp)).2
  obtain ⟨t', f⟩ := (exists_fin_eq b').2 ((slice .univ t).trans_ne (by rw [Measure.map_apply (by fun_prop) .univ]; simp [exp_pos]))
  have mean (q) (u : Euc (Fin n)) : ∫ v, v ∂(gauss q).map (u + ·) = u := by
    rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const u) ProbabilityTheory.IsGaussian.integrable_fun_id]; simp [gauss]
  have : (b'.pos fun i => t' i) = realMap g.1 (b.pos fun i => t i) := by rw [← mean b'.q' (b'.pos _), (key f).2, mean]
  exact ⟨t', f, congrArg WithLp.ofLp this, (key f).1⟩

variable {F : Type} [Field F] [NumberField F]

theorem exists_eigenvector (A : F →ₐ[ℚ] Matrix (Fin n) (Fin n) ℂ) {V : Submodule ℂ (Fin n → ℂ)} (z : V ≠ ⊥) (h : ∀ a, ∀ v ∈ V, A a *ᵥ v ∈ V) :
    ∃ σ : F →+* ℂ, ∃ v ∈ V, v ≠ 0 ∧ ∀ a, A a *ᵥ v = σ a • v := by
  have B := Field.powerBasisOfFiniteOfSeparable ℚ F
  have := Submodule.nontrivial_iff_ne_bot.2 z
  obtain ⟨μ, e⟩ := Module.End.exists_eigenvalue ((A B.gen).mulVecLin.restrict (h B.gen))
  obtain ⟨v, e⟩ := e.exists_hasEigenvector
  have z : v.1 ≠ 0 := by simpa using e.2
  have all (a : F) : ∃ μ : ℂ, A a *ᵥ v.1 = μ • v.1 := by
    induction (B.adjoin_gen_eq_top ▸ Algebra.mem_top : a ∈ Algebra.adjoin ℚ {B.gen}) using Algebra.adjoin_induction with
    | mem a m => exact ⟨μ, m ▸ congrArg Subtype.val e.apply_eq_smul⟩
    | algebraMap r => exact ⟨r, by rw [A.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Rat.cast_smul_eq_qsmul]⟩
    | add a b _ _ x y => obtain ⟨μ, x⟩ := x; obtain ⟨ν, y⟩ := y; exact ⟨μ + ν, by rw [map_add, add_mulVec, x, y, add_smul]⟩
    | mul a b _ _ x y => obtain ⟨μ, x⟩ := x; obtain ⟨ν, y⟩ := y; exact ⟨ν * μ, by rw [map_mul, ← mulVec_mulVec, y, mulVec_smul, x, mul_smul]⟩
  choose σ S using all
  have i {a μ} (e : A a *ᵥ v.1 = μ • v.1) : σ a = μ := smul_left_injective ℂ z ((S a).symm.trans e)
  exact ⟨.mk' ⟨⟨σ, i (by simp)⟩, fun a b => i (by rw [map_mul, ← mulVec_mulVec, S, mulVec_smul, S, smul_smul, mul_comm])⟩
    fun a b => i (by rw [map_add, add_mulVec, S, S, ← add_smul]; rfl), v, v.2, z, S⟩

open ComplexOrder in
theorem exists_embedding (A : F →ₐ[ℚ] Matrix (Fin n) (Fin n) ℂ) {Q : Matrix (Fin n) (Fin n) ℂ} (p : Q.PosSemidef) (z : Q ≠ 0) {l : Fˣ → ℂ}
    (h : ∀ a : Fˣ, A a * Q * (A a)ᴴ = l a • Q) : ∃ σ : F →+* ℂ, ∀ a, l a = Complex.normSq (σ a) := by
  have k (a : Fˣ) : A a * Q = l a • (Q * (A a.1⁻¹)ᴴ) := by rw [← smul_mul_assoc, ← h, mul_assoc (_ * _), ← conjTranspose_mul, ← map_mul]; simp
  obtain ⟨σ, _, ⟨ξ, rfl⟩, o, e⟩ := exists_eigenvector A (V := LinearMap.range (toLin' Q)) (by simpa [LinearMap.range_eq_bot]) <| by
    rintro a _ ⟨ξ, rfl⟩
    obtain rfl | o := eq_or_ne a 0
    · simp
    lift a to Fˣ using o.isUnit
    exact ⟨l a • (A a.1⁻¹)ᴴ *ᵥ ξ, by simp only [toLin'_apply, mulVec_smul, mulVec_mulVec, k, smul_mulVec]⟩
  simp only [toLin'_apply, mulVec_mulVec] at o e
  have s (X : Matrix (Fin n) (Fin n) ℂ) : star ξ ⬝ᵥ Xᴴ *ᵥ ξ = star (star ξ ⬝ᵥ X *ᵥ ξ) := by rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  refine ⟨σ, fun a => ?_⟩
  have := congrArg (star ξ ⬝ᵥ · *ᵥ ξ) (k a)
  rw [show Q * (A a.1⁻¹)ᴴ = (A a.1⁻¹ * Q)ᴴ by rw [conjTranspose_mul, p.1]] at this
  simp only [smul_mulVec, dotProduct_smul, s, e, smul_eq_mul, star_mul'] at this
  rw [← s, p.1, ← mul_assoc, mul_left_inj' (mt p.dotProduct_mulVec_zero_iff.1 o), map_inv₀, star_inv₀, eq_mul_inv_iff_mul_eq₀ (by simp)] at this
  exact this.symm.trans (Complex.mul_conj _)

open ComplexOrder MatrixOrder in
theorem exists_infinitePlace (A : F →ₐ[ℚ] Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (p : Q.PosSemidef) (z : Q ≠ 0) {l : Fˣ → ℝ}
    (h : ∀ a : Fˣ, A a * Q * (A a)ᵀ = l a • Q) : ∃ w : InfinitePlace F, ∀ a, l a = w a.1 ^ 2 := by
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix
  have T (X) : (f X)ᴴ = f Xᵀ := by ext; simp [f]
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  obtain ⟨σ, S⟩ := exists_embedding (f.toRatAlgHom.comp A) (Q := f Q) (l := fun a => l a)
    (by rw [e, map_mul]; exact T B ▸ posSemidef_conjTranspose_mul_self (f B)) ((map_ne_zero_iff f (Matrix.map_injective Complex.ofReal_injective)).2 z) fun a => by
      change f (A a) * f Q * (f (A a))ᴴ = _
      rw [T, ← map_mul, ← map_mul, h]; ext; simp [f]
  exact ⟨.mk σ, fun a => (Complex.ofReal_injective (S a)).trans (Complex.normSq_eq_norm_sq _)⟩

end Grand.Chain.Motion
