import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.NullForms

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology Finset FormsAsCovers.Infinity
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open scoped Matrix
variable {P I : Type} [Divisors P] {k : ℕ} {S : Scope P I} {c : ℝ} {G : P → ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}
  (F : Flags c S.z S.W {q | 0 < G q} g Θ)

theorem IsCoord.mem {f} (h : IsCoord S.z f) : (fun _ => f) ∈ S.coords :=
  let ⟨_, le⟩ := h.1
  ⟨S.reals_fixed (fun q => (Complex.abs_re_le_norm _).trans (le q)) (by simpa [Pi.mul_def] using h.2 1),
    S.reals_fixed (fun q => (Complex.abs_im_le_norm _).trans (le q)) (by simpa [Pi.mul_def] using h.2 (-.I))⟩

structure Flags.Shows (M : Fin k → Fin k → I → P → ℂ) (x : I → P → ℝ) : Prop where
  coords (a b) : M a b ∈ S.coords
  moderate : x ∈ moderate P S.l
  eq (i) : ∃ v, F.Holo v ∧ ∃ c, ∀ q, 0 < G q → 0 < S.z q → x i q = S.z q * (Real.log (sqLen (v q)) + c) ∧ ∀ a b, M a b i q = ray (v q) a b

theorem Flags.shows_A {ι : Finset (Fin k)} (ne : ι.Nonempty) : F.Shows (fun a b _ => F.A ι b a) fun _ => F.x ι :=
  ⟨fun _ _ => (F.coord_A ..).mem, moderate_const (F.div_x ι), fun _ => ⟨_, .left isUnit_one ne, c, fun _ m z => by simp [F.x_eq m z ne, F.A_eq m z ne]⟩⟩

theorem Flags.shows_B : F.Shows (fun a b _ => F.B a b) fun _ => F.η :=
  ⟨fun _ _ => (F.coord_B ..).mem, moderate_const F.div_η, fun _ => ⟨_, .right isUnit_one, c, fun _ m z => by simp [F.η_eq m z, F.B_eq m z]⟩⟩

theorem Flags.aeval_thom : letI ξ := S.cl (fun _ => F.ξ) - (c : ℂ) • S.greens.a 1; letI η := S.cl (fun _ => F.η) - (c : ℂ) • S.greens.a 1
    letI σ := ∑ i, ∑ j, S.greens.a (S.co fun _ => F.E i j) * S.greens.a (S.co fun _ => F.B j i)
    (-2) ^ (k - 1) * MvPolynomial.eval₂ ((algebraMap ℂ S.A).comp Complex.ofRealHom) (fun u => S.cl fun _ => u) Θ = Thom.complete (η - ξ) (-(ξ * η) - σ) (k - 1) := by
  obtain ⟨u, e, slots⟩ := F.thom
  have half {u : P → ℝ} {v : I → P → ℝ} (e : ∀ i q, 2 * u q = v i q) : S.cl (fun _ => u) = (2⁻¹ : ℂ) • S.cl v := by
    rw [show (fun _ => u) = (2⁻¹ : ℝ) • v by ext; simp [← e], map_smul, ← Complex.coe_smul]; simp
  have main {u v : P → ℝ} (e : ∀ q, 2 * u q = v q - c * S.z q) : S.cl (fun _ => u) = (2⁻¹ : ℂ) • (S.cl (fun _ => v) - (c : ℂ) • S.greens.a 1) := by
    rw [← S.co_one, show S.greens.a (S.co 1) = _ from S.a_real (one_mem _), Complex.coe_smul, ← map_smul, ← map_sub]; exact half (by simp [e])
  have minor {u : P → ℝ} {f f' : P → ℂ} (a : IsCoord S.z f) (star : ∀ q, starRingEnd ℂ (f q) = f' q) (e : ∀ q, 2 * u q = S.z q * ((f q).re + (f q).im)) :
      S.cl (fun _ => u) = (2⁻¹ : ℂ) • (((1 - .I) / 2 : ℂ) • S.greens.a (S.co fun _ => f) + ((1 + .I) / 2 : ℂ) • S.greens.a (S.co fun _ => f')) := by
    rw [half (v := fun _ => S.z * ((fun q => (f q).re) + fun q => (f q).im)) fun _ => e]
    refine congrArg _ ((S.a_real (add_mem a.mem.1 a.mem.2)).symm.trans ?_)
    simp only [← map_smul, ← map_add]; congr 2; ext _ q; apply Complex.ext <;> simp [← star] <;> ring
  have scale (s t : S.A) : ∀ m, (-2) ^ m * Thom.complete s t m = Thom.complete ((-2 : ℂ) • s) ((4 : ℂ) • t) m := by
    simp only [Algebra.smul_def, map_neg, map_ofNat]
    exact Nat.twoStepInduction (by simp [Thom.complete]) (by simp [Thom.complete]) fun m a b => by simp only [Thom.complete, ← a, ← b]; ring
  have pair (x y : Fin k → Fin k → S.A) : ∑ i, ∑ j, (((1 - .I) / 2 : ℂ) • x j i + ((1 + .I) / 2 : ℂ) • x i j) * (((1 - .I) / 2 : ℂ) • y j i + ((1 + .I) / 2 : ℂ) • y i j) = ∑ i, ∑ j, x i j * y j i := by
    simp only [mul_add, add_mul, smul_mul_smul, sum_add_distrib, ← smul_sum]
    rw [sum_comm (f := fun i j => x j i * y j i), sum_comm (f := fun i j => x j i * y i j)]
    match_scalars <;> ring_nf <;> norm_num
  conv_lhs => rw [e, ← MvPolynomial.coe_eval₂Hom, Thom.thomPoly, Thom.chern, map_complete, scale]
  simp only [Thom.slots, map_sub, map_neg, map_mul, map_sum, map_add, ↓reduceIte, reduceCtorEq, Sum.inl.injEq, MvPolynomial.eval₂Hom_X', add_sub_cancel_right, Fintype.sum_prod_type,
    main (slots · |>.1), main (slots · |>.2.1), fun i j => minor (F.coord_E j i) (F.star_E j i) (slots · |>.2.2 i j |>.1),
    fun i j => minor (F.coord_B j i) (F.star_B j i) (slots · |>.2.2 i j |>.2), smul_mul_smul, ← smul_sum]
  rw [pair (fun i j => S.greens.a (S.co fun _ => F.E i j)) fun i j => S.greens.a (S.co fun _ => F.B i j)]
  congr 1 <;> module

variable {F} in
theorem Flags.Holo.exists_linear {v} (holo : F.Holo v) {pt : P → Point k} (h : ∃ h : Matrix (Fin k) (Fin k) ℂ, IsUnit h ∧ ∀ q, F.α q = (pt q).2.2 ∧ F.p q = h *ᵥ (pt q).2.1) :
    ∃ V : (Vec k × Vec k) →ₗ[ℂ] Vec k, (∀ q, v q = V (pt q).2) ∧ (∀ y : Point k, y.2.1 ≠ 0 ∧ (∀ j, y.2.2 j ≠ 0) → V y.2 ≠ 0) ∧
      ∃ w : ℝ, ∀ c d : ℂ, ‖c * d‖ = 1 → ∃ e ≠ (0 : ℂ), Real.log ‖e‖ = w * Real.log ‖c‖ ∧ ∀ x, V (rescale c d x).2 = e • V x.2 := by
  obtain ⟨h, unit, eq⟩ := h
  have ne {γ : Matrix (Fin k) (Fin k) ℂ} {v} (u : IsUnit γ) : v ≠ 0 → γ *ᵥ v ≠ 0 := ((Matrix.mulVec_injective_iff_isUnit.2 u).ne_iff' γ.mulVec_zero).2
  obtain @⟨γ, ι, u, j, mem⟩ | @⟨γ, u⟩ := holo
  · have e (v : Fin k → ℂ) : Matrix.diagonal (part ι 1) *ᵥ v = part ι v := by ext; simp [Matrix.mulVec_diagonal, part]
    refine ⟨γ.mulVecLin ∘ₗ (Matrix.diagonal (part ι 1)).mulVecLin ∘ₗ .snd .., by simp [e, eq], fun y h => ne u fun zero => h.2 j (by simpa [part, mem] using congrFun ((e _).symm.trans zero) j),
      -1, fun c d one => ⟨d, (True.Tubes.ne_of_phase one).2, by simp [eq_inv_of_mul_eq_one_right (norm_mul c d ▸ one)], by simp [rescale]⟩⟩
  · exact ⟨γ.mulVecLin ∘ₗ h.mulVecLin ∘ₗ .fst .., by simp [eq], fun y h => ne u (ne unit h.1), 1, fun c d one => ⟨c, (True.Tubes.ne_of_phase one).1, by simp, by simp [rescale]⟩⟩

theorem continuousAt_ray {V : (Vec k × Vec k) →ₗ[ℂ] Vec k} {y : Point k} (ne : V y.2 ≠ 0) (a b) : ContinuousAt (fun x => ray (V x.2) a b) y := by
  have := V.continuous_of_finiteDimensional
  exact .div (by fun_prop) (by unfold sqLen; fun_prop) (mod_cast (sqLen_pos ne).ne')

variable {F} {M N : Fin k → Fin k → I → P → ℂ} {x y : I → P → ℝ} (d : G ∈ (whole P).Div) (on : ∀ n q, 0 < S.Δ n q → S.z q ≤ G q)
include d on

theorem Flags.Shows.isRay (h : F.Shows M x) : S.greens.IsRay (.of fun a b => S.co (M a b)) (S.cl x) ∧ S.greens.IsRay (.of fun a b => S.co (M b a)) (S.cl x) := by
  have rank a b a' b' : S.co (M a b) * S.co (M a' b') = S.co (M a b') * S.co (M a' b) := by
    have mem := h.coords
    rw [← S.co_mul (mem ..) (mem ..), ← S.co_mul (mem ..) (mem ..), ← sub_eq_zero, ← map_sub, S.co_eq_zero (sub_mem (mul_mem (mem ..) (mem ..)) (mul_mem (mem ..) (mem ..)))]
    refine fun _ => S.eventually_iff.2 (.of_forall fun _ i _ => .of_forall fun _ q _ pos _ z => ?_)
    obtain ⟨v, -, _, e⟩ := h.eq i
    rw [show (M a b * M a' b' - M a b' * M a' b) i q = 0 by simp [(e q (z.trans_le (on _ _ pos)) z).2, ray]; ring, norm_zero]; positivity
  suffices flat : ∀ s t : Fin k → ℂ, S.greens.flat (∑ i, ∑ j, (s i * t j) • S.co (M i j)) (S.cl x) ∈ S.greens.null from
    ⟨⟨rank, flat⟩, fun _ _ _ _ => (rank ..).trans (mul_comm ..), fun s t => by rw [sum_comm]; simpa only [mul_comm, Matrix.of_apply] using flat t s⟩
  intro s t
  obtain ⟨r, er⟩ : ∃ r, r = ∑ i, ∑ j, (s i * t j) • M i j := ⟨_, rfl⟩
  have mem : r ∈ S.coords := er ▸ sum_mem fun _ _ => sum_mem fun _ _ => S.coords.smul_mem (h.coords ..) _
  obtain ⟨pt, leaf, frame⟩ := F.leaf
  refine Set.mem_of_eq_of_mem ?_ (null_of_leaf leaf d on (add_mem (sub_mem (frozen_a mem mem) (Submodule.smul_mem _ 2⁻¹ (frozen_bracket (one_mem _) mem mem))) (frozen_cl (mul_mem mem mem) h.moderate))
    fun i U y generic values => ?_)
  · rw [show ∑ i, ∑ j, (s i * t j) • S.co (M i j) = S.co r by simp [er]]
    simp [GreenClassMap.flat, S.co_mul mem mem, S.co_one, sq, ← Algebra.TensorProduct.one_def]
  obtain ⟨v, holo, c, e⟩ := h.eq i
  obtain ⟨V, eV, ne, w, weight⟩ := holo.exists_linear frame
  obtain ⟨ρ, eρ⟩ : ∃ ρ : Point k → ℂ, ∀ x, ρ x = ∑ i, ∑ j, s i * t j * ray (V x.2) i j := ⟨_, fun _ => rfl⟩
  have same q (m : 0 < G q) (z : 0 < S.z q) : r i q = ρ (pt q) := by simp [er, eρ, (e q m z).2, eV]
  have phase : IsUnitScalingInvariant ρ := fun c d one x => by obtain ⟨_, ne, -, e⟩ := weight c d one; rw [eρ, eρ, e, ray_smul ne]
  have val := values r ρ phase (funext eρ ▸ tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => (continuousAt_ray (ne y generic) a b).tendsto.const_mul _) same
  classical
  obtain ⟨L, eL, wL⟩ : ∃ L : Point k → ℝ, (∀ x, V x.2 ≠ 0 → L x = Real.log (sqLen (V x.2))) ∧ HasWeight (2 * w) L :=
    ⟨fun x => if V x.2 = 0 then 2 * w * Real.log (len x.2.1) else Real.log (sqLen (V x.2)), by simp +contextual, fun c d one x hp => by
      obtain ⟨_, ne, log, e⟩ := weight c d one
      simp only [e, smul_eq_zero_iff_right ne, sqLen_smul]
      split_ifs with zero
      · rw [rescale, len_smul, Real.log_mul (norm_ne_zero_iff.2 (True.Tubes.ne_of_phase one).1) (len_pos hp).ne']; ring
      · rw [Real.log_mul (by positivity) (sqLen_pos zero).ne', Real.log_pow, log]; ring⟩
  refine ⟨fun x => 2 * ρ y * ρ x - 2⁻¹ * (ρ x * ρ x) + ρ y ^ 2 * (L x + c), (isPluriharmonicAt_flat (ne y generic) s t c eρ).congr
    (((V.continuous_of_finiteDimensional.comp continuous_snd).continuousAt.eventually_ne (ne y generic)).mono fun x ne => by simp only [eL x ne]),
    fun a => ⟨(a * ρ y ^ 2).re * (2 * w), fun c d one x hp => ?_⟩, fun q m z => ?_⟩
  · rw [mul_assoc _ (2 * w), ← Complex.re_mul_ofReal]; simp only [← Complex.add_re, phase c d one x, wL c d one x hp]; congr 1; push_cast; ring
  obtain ⟨_, -, eq⟩ := frame
  have nonzero := (F.ne m z).2
  simp [valueAt_mul mem mem, val, same q m z, (e q m z).1, eV, eL _ (ne (pt q) ⟨fun zero => by
    obtain ⟨j, -⟩ := Function.ne_iff.1 generic.1
    simpa [eq, zero] using nonzero j, fun j => (eq q).1 ▸ (nonzero j).1⟩)]; ring

theorem Flags.Shows.agree (h : F.Shows M x) (h' : F.Shows N y) : S.greens.Agree (.of fun a b => S.co (M b a)) (.of fun a b => S.co (N a b)) := fun a b b' e f f' => by
  obtain ⟨pt, leaf, frame⟩ := F.leaf
  have key (s : Bool) : letI m b := cond s (M a b) (M b a); letI n f := cond s (N e f) (N f e); S.greens.cross (S.co (m b)) (S.co (m b')) (S.co (n f)) (S.co (n f')) ∈ S.greens.null := by
    have m b : cond s (M a b) (M b a) ∈ S.coords := by cases s <;> apply h.coords
    have n f : cond s (N e f) (N f e) ∈ S.coords := by cases s <;> apply h'.coords
    have term b b' f f' := frozen_bracket (mul_mem (m b') (n f')) (m b) (n f)
    refine Set.mem_of_eq_of_mem (by simp only [GreenClassMap.cross, S.co_mul (m _) (n _)]; rfl)
      (null_of_leaf leaf d on (add_mem (sub_mem (sub_mem (term b b' f f') (term b b' f' f)) (term b' b f f')) (term b' b f' f)) fun i U p generic values => ?_)
    have read {M x} (h : F.Shows M x) : ∃ V : (Vec k × Vec k) →ₗ[ℂ] Vec k, V p.2 ≠ 0 ∧ (IsUnitScalingInvariant fun x : Point k => ray (V x.2)) ∧ (∀ a b, valueAt (M a b) i U = ray (V p.2) a b) ∧
        ∀ q, 0 < G q → 0 < S.z q → ∀ a b, M a b i q = ray (V (pt q).2) a b := by
      obtain ⟨v, holo, _, e⟩ := h.eq i
      obtain ⟨V, eV, ne, _, weight⟩ := holo.exists_linear frame
      have phase : IsUnitScalingInvariant fun x : Point k => ray (V x.2) := fun c d one x => by obtain ⟨_, ne, -, e⟩ := weight c d one; simp only [e, ray_smul ne]
      have same q m z := eV q ▸ (e q m z).2
      exact ⟨V, ne p generic, phase, fun a b => values _ _ (fun c d one x => congrFun₂ (phase c d one x) a b) (continuousAt_ray (ne p generic) a b) (same · · · a b), same⟩
    obtain ⟨⟨V, v, v₁, v₂, v₃⟩, W, w, w₁, w₂, w₃⟩ := And.intro (read h) (read h')
    have pluri := isPluriharmonicAt_cross v w a b b' e f f'
    cases s
    on_goal 2 => replace pluri := pluri.star
    all_goals
      refine ⟨_, pluri, fun _ => ⟨0, fun c d one x _ => by simp only [v₁ c d one x, w₁ c d one x, zero_mul, add_zero]⟩, fun q m z => ?_⟩
      simp [valueAt_mul (h.coords ..) (h'.coords ..), v₂, w₂, v₃ q m z, w₃ q m z, conj_ray]; ring
  exact ⟨key false, key true⟩

end FormsAsCovers.Summit.Height
