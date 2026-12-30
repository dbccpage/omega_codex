import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
namespace ArtinAllFields.EF.An.Dir
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology Function
variable {p N : ℕ} [hp : Fact p.Prime] {I J S X : Type}

def IsClosedUnderUniformLimits₂ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] (𝒜 : Submodule ℂ_[p] (J → V)) : Prop :=
  ∀ c, (∀ ε > (0 : ℝ), ∃ d ∈ 𝒜, ∀ j, ‖d j - c j‖ ≤ ε) → c ∈ 𝒜

theorem p_lim (A : Type) [NormedField A] [NormedAlgebra ℚ_[p] A] : Tendsto (fun n => (p : A) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [LocalModelProperties.norm_p]; exact inv_lt_one_of_one_lt₀ (mod_cast hp.1.one_lt))

theorem IsClosedUnderUniformLimits₂.homog {𝒜 : Submodule ℂ_[p] (J → ℂ_[p])} (cl : IsClosedUnderUniformLimits₂ 𝒜) (deg : J → ℕ) {c : J → ℂ_[p]} {R : ℝ} (R0 : 0 ≤ R) (le : ∀ j, ‖c j‖ ≤ R ^ deg j)
    (h : ∀ᶠ n : ℕ in atTop, (fun j => ((p : ℂ_[p]) ^ n) ^ deg j * c j) ∈ 𝒜) (D : ℕ) : (fun j => if deg j = D then c j else 0) ∈ 𝒜 := by
  have step (D : ℕ) (h : ∀ᶠ n : ℕ in atTop, (fun j => if D ≤ deg j then ((p : ℂ_[p]) ^ n) ^ (deg j - D) * c j else 0) ∈ 𝒜) :
      (fun j => if deg j = D then c j else 0) ∈ 𝒜 := cl _ fun ε hε => by
    have t := (p_lim (p := p) ℂ_[p]).norm.mul_const R
    obtain ⟨n, m, a, b⟩ := (h.and ((t.eventually (eventually_le_nhds (b := 1) (by simp))).and
      ((t.mul_const (R ^ D)).eventually (eventually_le_nhds (b := ε) (by simpa))))).exists
    refine ⟨_, m, fun j => ?_⟩
    generalize (p : ℂ_[p]) ^ n = u at *
    obtain l | l | l := lt_trichotomy (deg j) D
    · simp [l.ne, l.not_ge, hε.le]
    · simp [l, hε.le]
    · rw [if_pos l.le, if_neg l.ne', sub_zero, norm_mul, norm_pow]
      grw [le j, ← pow_sub_mul_pow R l.le, ← mul_assoc, ← mul_pow, pow_le_of_le_one (by positivity) a (by omega), b]
  refine step D ?_
  induction D with
  | zero => simpa using h
  | succ D ih =>
    filter_upwards [ih] with n hn
    refine (𝒜.smul_mem_iff (pow_ne_zero n (Nat.cast_ne_zero (R := ℂ_[p]) |>.2 hp.1.ne_zero))).1 ?_
    convert sub_mem hn (step D ih) using 1
    funext j
    obtain l | l | l := lt_trichotomy (deg j) D
    · simp [l.ne, l.not_ge, l.not_gt]
    · simp [l]
    · simp [l, l.le, l.ne', show deg j - D = deg j - (D + 1) + 1 by omega]; ring

theorem single_mem [Finite S] [DecidableEq J] {𝒜 : Submodule ℂ_[p] (J → ℂ_[p])} (e : S → J) {v : X → J → ℂ_[p]} (m : ∀ x, v x ∈ 𝒜)
    (z : ∀ x, ∀ j ∉ Set.range e, v x j = 0) (li : LinearIndependent ℂ_[p] fun s x => v x (e s)) (s) : Pi.single (e s) 1 ∈ 𝒜 := by
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (Submodule.eq_top_iff'.1 (span_flip_eq_top_iff_linearIndependent.2 li) ((Pi.single (e s) 1 : J → ℂ_[p]) ∘ e))
  convert sum_mem (t := d.support) fun x _ => 𝒜.smul_mem (d x) (m x)
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨t, rfl⟩ := h
    simpa [Finsupp.sum, flip] using (congrFun hd t).symm
  · simp [z _ j h, show j ≠ e s from fun k => h ⟨s, k.symm⟩]

section
variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] (f : I → X → ℂ_[p])

def app : Submodule ℂ_[p] (I → V) where
  carrier := {c | ∀ ε > (0 : ℝ), ∃ d : X →₀ V, ∀ i, ‖(d.sum fun x v => f i x • v) - c i‖ ≤ ε}
  zero_mem' ε h := ⟨0, by simp [h.le]⟩
  add_mem' a b ε h := by
    obtain ⟨d, hd⟩ := a _ (half_pos h)
    obtain ⟨e, he⟩ := b _ (half_pos h)
    refine ⟨d + e, fun i => ?_⟩
    grw [Finsupp.sum_add_index' (by simp) (by simp), Pi.add_apply, add_sub_add_comm, norm_add_le, hd, he, add_halves]
  smul_mem' t c a ε h := by
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt h ‖t‖
    obtain ⟨d, hd⟩ := a δ δ0
    refine ⟨t • d, fun i => ?_⟩
    rw [Finsupp.sum_smul_index' (by simp)]
    simp only [smul_comm (f i _) t]
    grw [← Finsupp.smul_sum, Pi.smul_apply, ← smul_sub, norm_smul, hd, l]

theorem uCl_app : IsClosedUnderUniformLimits₂ (app V f) := fun c a ε h => by
  obtain ⟨e, b, he⟩ := a _ (half_pos h)
  obtain ⟨d, hd⟩ := b _ (half_pos h)
  exact ⟨d, fun i => by grw [norm_sub_le_norm_sub_add_norm_sub _ (e i), hd, he, add_halves]⟩

theorem eval_mem (x) : (f · x) ∈ app ℂ_[p] f := fun ε h => ⟨.single x 1, by simp [h.le]⟩

variable {V} in
theorem null_mem [DecidableEq I] {c : I → V} (t : Tendsto c cofinite (𝓝 0)) (h : ∀ i, Pi.single i 1 ∈ app ℂ_[p] f) : c ∈ app V f := by
  have m (i) : Pi.single i (c i) ∈ app V f := fun ε hε => by
    obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt hε ‖c i‖
    obtain ⟨d, hd⟩ := h i δ δ0
    refine ⟨d.mapRange (· • c i) (zero_smul _ _), fun j => ?_⟩
    grw [Finsupp.sum_mapRange_index (by simp), ← l, ← hd j, mul_comm, ← norm_smul]
    simp [sub_smul, Finsupp.sum, Finset.sum_smul, mul_smul, Pi.single_apply]
  refine uCl_app V f _ fun ε hε => ⟨_, sum_mem (t := (eventually_cofinite.1 (Metric.tendsto_nhds.1 t ε hε)).toFinset) fun i _ => m i, fun j => ?_⟩
  rw [Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with k
  · simp [hε.le]
  · exact le_of_lt (by simpa using k)
end

variable {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool)

def co (i : F.Idx N) (x : Matrix (Fin N) (Fin N) K) : ℂ_[p] := embIn ℂ_[p] (F.emb (s, i.1)) (x i.2.1 i.2.2)
def mono (m : F.Idx N → ℕ) (x : Matrix (Fin N) (Fin N) K) : ℂ_[p] := ∏ i, co F s i x ^ m i

theorem indep_mono : LinearIndependent ℂ_[p] fun (j : (F.Idx N → ℕ) × (F.Idx N → ℕ)) x => mono F (!s) j.1 x * mono F s j.2 x := by
  let χ (s) (m : F.Idx N → ℕ) : (Fin N → Fin N → K) →* ℂ_[p] :=
    ⟨⟨fun x => ∏ i : F.Idx N, embIn ℂ_[p] (F.emb (s, i.1)) (x i.2.1 i.2.2) ^ m i, by simp⟩, by simp [mul_pow, Finset.prod_mul_distrib]⟩
  refine (linearIndependent_monoidHom (Fin N → Fin N → K) ℂ_[p]).comp (fun j : _ × _ => χ (!s) j.1 * χ s j.2) fun j j' e => ?_
  let κ (j : (F.Idx N → ℕ) × (F.Idx N → ℕ)) (r σ) : ℤ := if side σ = s then j.2 ((F.emb.symm σ).2, r) else j.1 ((F.emb.symm σ).2, r)
  have a (s m r) (z : K) : χ s m (fun a b => if (a, b) = r then z else 1) = ∏ i, embIn ℂ_[p] (F.emb (s, i)) z ^ m (i, r) :=
    (Fintype.prod_prod_type _).trans (by simp [apply_ite (embIn ℂ_[p] _)])
  have b (j r z) : (algHom (κ j r) z : ℂ_[p]) = (χ (!s) j.1 * χ s j.2) fun a b => if (a, b) = r then z else 1 := by
    rw [MonoidHom.mul_apply, a, a, algHom_apply, F.prod_sides s, mul_comm]; simp [κ]
  have c (r) : κ j r = κ j' r := (isAlg_algHom _).2.symm.trans (.trans (congrArg integerWeights
    (ContinuousMonoidHom.ext fun z => Units.ext (by rw [b, b]; exact DFunLike.congr_fun e _))) (isAlg_algHom _).2)
  ext i
  · simpa [κ] using congrFun (c i.2) (F.emb (!s, i.1))
  · simpa [κ] using congrFun (c i.2) (F.emb (s, i.1))

theorem dense_gl : DenseRange (Units.val : GL (Fin N) K → _) := fun a => by
  have i : Injective fun n : ℕ => (p : K) ^ n := fun m n e => Nat.pow_right_injective hp.1.two_le (by simp only at e ⊢; exact_mod_cast e)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => (p : K) ^ n • 1 + a)
    (by simpa using ((p_lim (p := p) K).smul_const (1 : Matrix (Fin N) (Fin N) K)).add_const a) ?_
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [i.tendsto_cofinite.eventually (-a).finite_spectrum.eventually_cofinite_notMem] with n hn
  rwa [spectrum.notMem_iff, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] at hn

@[fun_prop] theorem continuous_mono (m : F.Idx N → ℕ) : Continuous (mono F s m) := continuous_finset_prod _ fun i _ =>
  ((cEmb (F.emb (s, i.1))).toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.matrix_elem i.2.1 i.2.2)).pow _

theorem indep_inv : LinearIndependent ℂ_[p] fun (m : F.Idx N → ℕ) (x : GL (Fin N) K) => mono F s m x⁻¹.val.transpose := by
  have := (indep_mono (N := N) F s).comp _ (Prod.mk_right_injective 0)
  rw [linearIndependent_iff'] at this ⊢
  refine fun T c e => this T c (funext fun x => ?_)
  have z : (fun x : Matrix (Fin N) (Fin N) K => ∑ m ∈ T, c m * mono F s m x.transpose) = 0 :=
    dense_gl.equalizer (by fun_prop) continuous_const (funext fun x => by
      simpa only [Finset.sum_apply, Pi.smul_apply, inv_inv, smul_eq_mul, comp_apply, Pi.zero_apply] using congrFun e x⁻¹)
  simpa [mono] using congrFun z x.transpose

theorem mono_single {𝒜 : Submodule ℂ_[p] ((F.Idx N → ℕ) × (F.Idx N → ℕ) → ℂ_[p])} (cl : IsClosedUnderUniformLimits₂ 𝒜)
    (h : ∀ᶠ x in 𝓝 0, (fun j => mono F (!s) j.1 x * mono F s j.2 x) ∈ 𝒜) (j) : Pi.single j 1 ∈ 𝒜 := by
  classical
  let deg (j : (F.Idx N → ℕ) × (F.Idx N → ℕ)) := ∑ i, j.1 i + ∑ i, j.2 i
  have m (x) : (fun k => if deg k = deg j then mono F (!s) k.1 x * mono F s k.2 x else 0) ∈ 𝒜 := by
    obtain ⟨R, hR⟩ := Finite.exists_le fun i : Bool × F.Idx N => ‖co F i.1 i.2 x‖₊
    refine cl.homog deg R.coe_nonneg (fun k => ?_) ?_ _
    · simp only [mono, deg, pow_add, ← Finset.prod_pow_eq_pow_sum, norm_mul, norm_prod, norm_pow]
      gcongr with i _ i _
      exacts [hR (!s, i), hR (s, i)]
    · have t := (p_lim (p := p) K).smul_const x
      rw [zero_smul] at t
      filter_upwards [t.eventually h] with n hn
      convert hn using 2 with k
      simp only [mono, co, deg, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      ring
  have le (m : F.Idx N → ℕ) (i) : m i ≤ ∑ i, m i := Finset.single_le_sum (by simp) (by simp)
  have : Finite {k // deg k = deg j} := (Set.finite_Iic ((fun _ => deg j, fun _ => deg j) : (F.Idx N → ℕ) × (F.Idx N → ℕ))).subset
    (t := {k | deg k = deg j}) fun k (e : deg k = _) =>
      ⟨fun i => (le _ i).trans ((Nat.le_add_right _ _).trans e.le), fun i => (le _ i).trans ((Nat.le_add_left _ _).trans e.le)⟩
  refine single_mem (S := {k // deg k = deg j}) Subtype.val m (fun x k hk => if_neg fun e => hk ⟨⟨k, e⟩, rfl⟩) ?_ ⟨j, rfl⟩
  simp only [fun k : {k // deg k = deg j} => k.2, if_true]
  exact (indep_mono F s).comp _ Subtype.val_injective

theorem poly_single [Finite S] [DecidableEq S] {R : S → Matrix (Fin N) (Fin N) K → ℂ_[p]} {𝒜 : Submodule ℂ_[p] ((F.Idx N → ℕ) × S → ℂ_[p])} (cl : IsClosedUnderUniformLimits₂ 𝒜)
    (li : LinearIndependent ℂ_[p] R) (pol : ∀ q, R q ∈ Algebra.adjoin ℂ_[p] (.range (co F s)))
    (h : ∀ᶠ x in 𝓝 0, (fun j => mono F (!s) j.1 x * R j.2 x) ∈ 𝒜) (j) : Pi.single j 1 ∈ 𝒜 := by
  have this (q) : R q ∈ Submodule.span ℂ_[p] (.range (mono F s)) := by
    refine Submodule.span_mono (fun f hf => ?_) ((Algebra.adjoin_eq_span _ _).le (pol q))
    obtain ⟨m, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hf
    exact ⟨m, funext fun x => by simp [mono]⟩
  choose c hc using fun q => Finsupp.mem_span_range_iff_exists_finsupp.1 (this q)
  obtain ⟨T, hT⟩ : ∃ T : ((F.Idx N → ℕ) × (F.Idx N → ℕ) → ℂ_[p]) →ₗ[ℂ_[p]] (F.Idx N → ℕ) × S → ℂ_[p],
      ∀ v j, T v j = ∑ k ∈ (c j.2).support, c j.2 k * v (j.1, k) := ⟨.pi fun j => ∑ k ∈ (c j.2).support, c j.2 k • LinearMap.proj (j.1, k), by simp⟩
  have m (k) : T (Pi.single (j.1, k) 1) ∈ 𝒜 := by
    refine mono_single F s (𝒜 := 𝒜.comap T) (fun v hv => cl _ fun ε hε => ?_) (h.mono fun x hx => ?_) _
    · obtain ⟨B, hB⟩ := Finite.exists_le fun q => ∑ k ∈ (c q).support, ‖c q k‖
      obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt hε B
      obtain ⟨d, m, hd⟩ := hv δ δ0
      refine ⟨T d, m, fun j => ?_⟩
      grw [hT, hT, ← Finset.sum_sub_distrib, ← l, ← hB j.2, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun k _ => by grw [← mul_sub, norm_mul, hd]
    · rw [Submodule.mem_comap]
      convert hx using 1
      funext j
      simp [hT, ← hc, Finsupp.sum, Finset.mul_sum, mul_left_comm]
  refine single_mem (Prod.mk j.1) m (fun k i hi => ?_) ?_ j.2
  · simp [hT, show i.1 ≠ j.1 from fun e => hi ⟨i.2, by rw [← e]⟩]
  · have e (q k) : T (Pi.single (j.1, k) 1) (j.1, q) = c q k := by simp +contextual [hT, Pi.single_apply]
    simp only [e]
    rw [← funext hc] at li
    exact (LinearIndependent.of_comp (v := c) (Finsupp.linearCombination ℂ_[p] (mono F s)) li).map' Finsupp.lcoeFun
      (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)

theorem inv_single (h : F.Idx N → ℕ) {𝒜 : Submodule ℂ_[p] ((F.Idx N → ℕ) × Set.Iic h → ℂ_[p])} (cl : IsClosedUnderUniformLimits₂ 𝒜) (a : GL (Fin N) K) {t : K} (t0 : t ≠ 0)
    {U} (hU : U ∈ 𝓝 a.val) (H : ∀ x : GL (Fin N) K, x.val ∈ U → (fun j => mono F (!s) j.1 (t • (x.val - a.val)) * mono F s j.2.1 x⁻¹.val.transpose) ∈ 𝒜) (j) :
    Pi.single j 1 ∈ 𝒜 := by
  let G : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N × Fin N) K) := .of fun r c => .C (a r c) + .C t⁻¹ * .X (r, c)
  let ev (i) (P : MvPolynomial (Fin N × Fin N) K) (u : Matrix (Fin N) (Fin N) K) := embIn ℂ_[p] (F.emb (s, i)) (P.eval fun r => u r.1 r.2)
  have mem (i P) : ev i P ∈ Algebra.adjoin ℂ_[p] (.range (co F s)) := by
    induction P using MvPolynomial.induction_on with
    | C z => simp only [ev, MvPolynomial.eval_C]; exact Subalgebra.algebraMap_mem _ (embIn ℂ_[p] (F.emb (s, i)) z)
    | add _ _ a b => simp only [ev, map_add]; exact add_mem a b
    | mul_X _ r a => simp only [ev, map_mul, MvPolynomial.eval_X]; exact mul_mem a (Algebra.subset_adjoin ⟨(i, r), rfl⟩)
  let R (q : Set.Iic h) := ∏ i : F.Idx N, ev i.1 (G.det ^ (h i - q.1 i) * G.adjugate i.2.2 i.2.1 ^ q.1 i)
  let Δ (x : GL (Fin N) K) := ∏ i : F.Idx N, embIn ℂ_[p] (F.emb (s, i.1)) (x.val.det ^ h i)
  have Δ0 (x) : Δ x ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 (pow_ne_zero _ x.det_ne_zero)
  have e (q) (x : GL (Fin N) K) : R q (t • (x.val - a.val)) = Δ x * mono F s q.1 x⁻¹.val.transpose := by
    simp only [R, Δ, mono, co, ev, Finset.prod_apply, ← Finset.prod_mul_distrib]
    set φ := MvPolynomial.eval fun r : Fin N × Fin N => (t • (x.val - a.val)) r.1 r.2
    have g : φ.mapMatrix G = x.val := Matrix.ext fun r c => by simp [φ, G, t0]
    have b (r c) : φ (G.adjugate r c) = x.val.det * x⁻¹.val.transpose c r :=
      (congrFun₂ (φ.map_adjugate G) r c).trans (by rw [g]; simp [Matrix.inv_def, x.det_ne_zero])
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [φ.map_mul, φ.map_pow, φ.map_pow, b, φ.map_det, g, mul_pow, ← mul_assoc, pow_sub_mul_pow _ (q.2 i), map_mul, map_pow _ _ (q.1 i)]
  refine poly_single F s (R := R) cl ?_ (fun q => prod_mem fun i _ => mem _ _) ?_ j
  · refine .of_comp (LinearMap.pi fun x : GL (Fin N) K => (Δ x)⁻¹ • LinearMap.proj (t • (x.val - a.val))) ?_
    convert (indep_inv F s).comp (Subtype.val : Set.Iic h → _) Subtype.val_injective using 1
    · funext q x; simp [e, Δ0]
  · have c : Tendsto (fun u : Matrix (Fin N) (Fin N) K => a.val + t⁻¹ • u) (𝓝 0) (𝓝 a.val) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [c.eventually_mem hU, c.eventually (continuous_id.matrix_det.continuousAt.eventually_ne a.det_ne_zero)] with u hu d
    obtain ⟨x, m, rfl⟩ : ∃ x : GL (Fin N) K, x.val ∈ U ∧ t • (x.val - a.val) = u := ⟨.mkOfDetNeZero _ d, hu, by simp [t0]⟩
    convert 𝒜.smul_mem (Δ x) (H x m) using 1
    exact funext fun j => by rw [e]; exact mul_left_comm _ _ _

end ArtinAllFields.EF.An.Dir
