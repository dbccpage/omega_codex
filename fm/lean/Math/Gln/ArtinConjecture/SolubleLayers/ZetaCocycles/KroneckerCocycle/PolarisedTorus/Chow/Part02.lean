import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Chow.Part01
section
open Filter Topology Set Complex
open scoped Real
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}

def IsLat (Λ : Submodule ℤ (Fin g → ℂ)) : Prop := (∃ R : ℝ, ∀ v, ∃ a ∈ Λ, ‖v + a‖ ≤ R) ∧ IsClosed (Λ : Set (Fin g → ℂ))

noncomputable def herm (E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ) (v a : Fin g → ℂ) : ℂ := E a v

variable (Λ E) in
structure IsTheta (m : ℕ) (θ : (Fin g → ℂ) → ℂ) : Prop where
  diff : Differentiable ℂ θ
  per : ∀ a ∈ Λ, ∀ v, θ (v + a) = exp (m * π * (2 * herm E v a + herm E a a)) * θ v
  an : ∀ v, AnalyticAt ℂ θ v

noncomputable def fac (E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ) (m : ℕ) (a v : Fin g → ℂ) : ℂ :=
  exp (m * π * (2 * herm E v a + herm E a a))

theorem fac_ne (m : ℕ) (a v : Fin g → ℂ) : fac E m a v ≠ 0 := exp_ne_zero _
theorem fac_add (m n : ℕ) (a v : Fin g → ℂ) : fac E (m + n) a v = fac E m a v * fac E n a v := by
  simp only [fac, ← exp_add]; congr 1; push_cast; ring
theorem fac_mul (j m : ℕ) (a v : Fin g → ℂ) : fac E (j * m) a v = fac E m a v ^ j := by
  simp only [fac, ← exp_nat_mul]; congr 1; push_cast; ring

theorem herm_lin (a : Fin g → ℂ) : ∃ L : (Fin g → ℂ) →L[ℂ] ℂ, ∀ v, herm E v a = L v := ⟨E a, fun _ => rfl⟩

theorem fac_deriv (m : ℕ) (a : Fin g → ℂ) : ∃ L : (Fin g → ℂ) →L[ℂ] ℂ,
    ∀ v, HasFDerivAt (fac E m a) (fac E m a v • L) v := by
  obtain ⟨L, hL⟩ := herm_lin (E := E) a
  refine ⟨(m * π * 2 : ℂ) • L, fun v => ?_⟩
  have : fac E m a = fun v => exp (((m * π * 2 : ℂ) • L) v + m * π * herm E a a) := by
    ext v; simp only [fac, hL v, smul_apply, smul_eq_mul]; congr 1; ring
  rw [this]
  exact (((m * π * 2 : ℂ) • L).hasFDerivAt.add_const _).cexp

theorem fac_diff (m : ℕ) (a : Fin g → ℂ) : Differentiable ℂ (fac E m a) := fun v =>
  let ⟨_, h⟩ := fac_deriv (E := E) m a; (h v).differentiableAt

variable (Λ E) in
def Th (m : ℕ) : Submodule ℂ ((Fin g → ℂ) → ℂ) where
  carrier := {f | IsTheta Λ E m f}
  add_mem' := fun {f h} hf hh => ⟨hf.1.add hh.1, fun a ha v => by
    simp only [Pi.add_apply, hf.2 a ha, hh.2 a ha]; ring, fun v => (hf.3 v).add (hh.3 v)⟩
  zero_mem' := ⟨differentiable_const 0, fun a ha v => by simp, fun _ => analyticAt_const⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun a ha v => by
    simp only [Pi.smul_apply, hf.2 a ha, smul_eq_mul]; ring, fun v => analyticAt_const.mul (hf.3 v)⟩

theorem Th.per {m : ℕ} {f} (hf : f ∈ Th Λ E m) {a} (ha : a ∈ Λ) (v) : f (v + a) = fac E m a v * f v :=
  hf.2 a ha v
theorem Th.mk' {m : ℕ} {f} (h1 : ∀ v, AnalyticAt ℂ f v) (h2 : ∀ a ∈ Λ, ∀ v, f (v + a) = fac E m a v * f v) :
    f ∈ Th Λ E m := ⟨fun v => (h1 v).differentiableAt, h2, h1⟩
theorem Th.mul {m n : ℕ} {f h} (hf : f ∈ Th Λ E m) (hh : h ∈ Th Λ E n) : f * h ∈ Th Λ E (m + n) :=
  Th.mk' (fun v => (hf.3 v).mul (hh.3 v)) fun a ha v => by
    simp only [Pi.mul_apply, Th.per hf ha, Th.per hh ha, fac_add]; ring
theorem Th.one : 1 ∈ Th Λ E 0 := Th.mk' (fun _ => analyticAt_const) fun a _ v => by simp [fac]
theorem Th.pow {m : ℕ} {f} (hf : f ∈ Th Λ E m) (j : ℕ) : f ^ j ∈ Th Λ E (j * m) := by
  induction j with
  | zero => simpa using Th.one
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact Th.mul ih hf
theorem Th.prod {ι : Type} (s : Finset ι) (m : ι → ℕ) (f : ι → (Fin g → ℂ) → ℂ)
    (hf : ∀ i ∈ s, f i ∈ Th Λ E (m i)) : ∏ i ∈ s, f i ∈ Th Λ E (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Th.one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact Th.mul (hf k (by simp)) (ih fun k hk => hf k (by simp [hk]))

theorem lat_red (hΛ : IsLat Λ) : ∃ R : ℝ, ∀ v, ∃ a ∈ Λ, ‖v + a‖ ≤ R := hΛ.1

theorem lat_closed (hΛ : IsLat Λ) : IsClosed (Λ : Set (Fin g → ℂ)) := hΛ.2

theorem Th.const (hΛ : IsLat Λ) {f} (hf : f ∈ Th Λ E 0) (v) : f v = f 0 := by
  obtain ⟨R, hR⟩ := lat_red hΛ
  refine hf.1.apply_eq_apply_of_bounded
    (((isCompact_closedBall 0 R).image hf.1.continuous).isBounded.subset ?_) _ _
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, ha, h⟩ := hR w
  exact ⟨w + a, by simpa using h, by simp [Th.per hf ha, fac]⟩

theorem ident {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f h : Y → ℂ}
    (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) {p : Y} (hp : f p ≠ 0)
    (h0 : ∀ y, f y ≠ 0 → h y = 0) (q : Y) : h q = 0 := by
  let l : ℂ → Y := fun z => p + z • (q - p)
  have hl : Differentiable ℂ l := by fun_prop
  have h1 : AnalyticOnNhd ℂ (h ∘ l) univ := fun z _ => (hh.comp hl).analyticAt z
  have h2 : (h ∘ l) =ᶠ[𝓝 0] 0 := by
    have : ∀ᶠ z in 𝓝 0, (f ∘ l) z ≠ 0 :=
      (hf.comp hl).continuous.continuousAt.eventually_ne (by simpa [l] using hp)
    exact this.mono fun z hz => h0 _ hz
  simpa [l] using h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h2
    (mem_univ 1)

theorem Th.finite {m N : ℕ} (h : ∀ n (θ : Fin n → (Fin g → ℂ) → ℂ), (∀ i, IsTheta Λ E m (θ i)) →
    LinearIndependent ℂ θ → n ≤ N) :
    ∃ (M : ℕ) (θ : Fin (M + 1) → (Fin g → ℂ) → ℂ), Submodule.span ℂ (range θ) = Th Λ E m := by
  have : Module.Finite ℂ (Th Λ E m) := by
    rw [← Module.rank_lt_aleph0_iff]
    refine (rank_le (n := N) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0)
    exact h s.card (fun i => (s.equivFin.symm i).1.1) (fun i => (s.equivFin.symm i).1.2)
      ((hs.map' (Th Λ E m).subtype (Submodule.ker_subtype _)).comp _ s.equivFin.symm.injective)
  obtain ⟨n, θ, hθ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 this)
  exact ⟨n, Fin.cons 0 θ, by rw [Fin.range_cons, Submodule.span_insert_zero, hθ]⟩
end ArtinSoluble.ThetaChow
end

section
open Filter Topology Set Complex
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints
variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}
  {m : ℕ} {s : Fin k → (Fin g → ℂ) → ℂ}

def AffineConeMap (s : Fin k → (Fin g → ℂ) → ℂ) (y : ℂ × (Fin g → ℂ)) : Fin k → ℂ := fun i => y.1 * s i y.2

def rel (Λ : Submodule ℤ (Fin g → ℂ)) (s : Fin k → (Fin g → ℂ) → ℂ) : Setoid (ℂ × (Fin g → ℂ)) :=
  ⟨fun y z => z.2 - y.2 ∈ Λ ∧ AffineConeMap s y = AffineConeMap s z, fun y => ⟨by simp, rfl⟩,
    fun h => ⟨by simpa using neg_mem h.1, h.2.symm⟩,
    fun h h' => ⟨by simpa using add_mem h'.1 h.1, h.2.trans h'.2⟩⟩

variable (Λ E m s) in
structure Sys : Prop where
  lat : IsLat Λ
  th : ∀ i, s i ∈ Th Λ E m
  basePointFree₂ : ∀ v, ∃ i, s i v ≠ 0

theorem Sys.diff (h : Sys Λ E m s) : Differentiable ℂ (AffineConeMap s) :=
  differentiable_pi.2 fun i => differentiable_fst.mul ((h.th i).1.comp differentiable_snd)

theorem Sys.gam (h : Sys Λ E m s) {a} (ha : a ∈ Λ) (y : ℂ × (Fin g → ℂ)) :
    rel Λ s y (y.1 / fac E m a y.2, y.2 + a) := by
  refine ⟨by simpa using ha, funext fun i => ?_⟩
  have := fac_ne (E := E) m a y.2
  simp only [AffineConeMap, Th.per (h.th i) ha]; field_simp

theorem Sys.fst (h : Sys Λ E m s) {y z} (hr : rel Λ s y z) : y.1 = z.1 * fac E m (z.2 - y.2) y.2 := by
  obtain ⟨i, hi⟩ := h.basePointFree₂ y.2
  have h1 := congrFun hr.2 i
  have h2 := Th.per (h.th i) hr.1 y.2
  rw [add_sub_cancel] at h2
  simp only [AffineConeMap, h2] at h1
  exact mul_right_cancel₀ hi (by rw [h1]; ring)

theorem Sys.red (h : Sys Λ E m s) : ∃ R ε : ℝ, 0 < ε ∧
    ∀ y, ∃ z, rel Λ s y z ∧ ‖z.2‖ ≤ R ∧ ε * ‖z.1‖ ≤ ‖AffineConeMap s y‖ := by
  obtain ⟨R, hR⟩ := lat_red h.lat
  have hc : Continuous fun v => ‖fun i => s i v‖ :=
    (continuous_pi fun i => (h.th i).1.continuous).norm
  obtain ⟨ε, hε, h1⟩ := (isCompact_closedBall (0 : Fin g → ℂ) R).exists_forall_le' (a := 0)
    hc.continuousOn fun v _ => by
      obtain ⟨i, hi⟩ := h.basePointFree₂ v
      exact norm_pos_iff.2 fun hh => hi (congrFun hh i)
  refine ⟨R, ε, hε, fun y => ?_⟩
  obtain ⟨a, ha, h2⟩ := hR y.2
  refine ⟨_, h.gam ha y, h2, ?_⟩
  rw [(h.gam ha y).2]
  have : ∀ z : ℂ × (Fin g → ℂ), AffineConeMap s z = z.1 • fun i => s i z.2 := fun _ => rfl
  rw [this, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h1 _ (by simpa using h2)) (norm_nonneg _)

theorem Sys.prop (h : Sys Λ E m s) (a : Fin k → ℂ) : ∃ K, IsCompact K ∧
    ∀ᶠ a' in 𝓝 a, ∀ y, AffineConeMap s y = a' → ∃ z ∈ K, rel Λ s y z := by
  obtain ⟨R, ε, hε, h1⟩ := h.red
  refine ⟨Metric.closedBall 0 ((‖a‖ + 1) / ε) ×ˢ Metric.closedBall 0 R,
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ?_⟩
  have : ∀ᶠ a' in 𝓝 a, ‖a'‖ < ‖a‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [this] with b hb y hy
  obtain ⟨z, h2, h3, h4⟩ := h1 y
  refine ⟨z, ⟨?_, by simpa using h3⟩, h2⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀ hε]
  rw [hy] at h4; linarith

theorem Sys.cov (h : Sys Λ E m s) (U : Set (Fin k → ℂ))
    (he : ∀ y, AffineConeMap s y ∈ U → ∃ e : (ℂ × (Fin g → ℂ)) ≃L[ℂ] (Fin k → ℂ),
      HasStrictFDerivAt (AffineConeMap s) (e : (ℂ × (Fin g → ℂ)) →L[ℂ] (Fin k → ℂ)) y) :
    Cov (rel Λ s) (AffineConeMap s) U where
  cont := h.diff.continuous
  inv := fun _ _ hr => hr.2
  prop := h.prop
  etale := he
  closed := ((lat_closed h.lat).preimage
      (f := fun p : (ℂ × (Fin g → ℂ)) × ℂ × (Fin g → ℂ) => p.2.2 - p.1.2) (by fun_prop)).inter
    (isClosed_eq (h.diff.continuous.comp continuous_fst) (h.diff.continuous.comp continuous_snd))
  opn := fun y z _ hr => by
    refine ⟨_, ?_, ?_, h.gam hr.1⟩
    · exact ((continuous_fst.div ((fac_diff m _).continuous.comp continuous_snd)
        fun _ => fac_ne _ _ _).prodMk (by fun_prop)).continuousAt
    · have := fac_ne (E := E) m (z.2 - y.2) y.2
      refine Prod.ext ?_ (by simp)
      simp only [h.fst hr]; field_simp

theorem Sys.good (h : Sys Λ E m s) {j : ℕ} {f} (hf : f ∈ Th Λ E (j * m)) :
    Good (rel Λ s) (AffineConeMap s) fun y => f y.2 * y.1 ^ j := by
  have inv : ∀ y z, rel Λ s y z → f y.2 * y.1 ^ j = f z.2 * z.1 ^ j := fun y z hr => by
    have h2 := Th.per hf hr.1 y.2
    rw [add_sub_cancel] at h2
    rw [h.fst hr, h2, fac_mul]; ring
  refine ⟨inv, (hf.1.comp differentiable_snd).mul (differentiable_fst.pow j), ?_⟩
  obtain ⟨R, ε, hε, h1⟩ := h.red
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) R).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  refine HasPolynomialGrowth₄.of_bound (C / ε ^ j) j fun y => ?_
  obtain ⟨z, h2, h3, h4⟩ := h1 y
  have h5 := hC z.2 (by simpa using h3)
  rw [inv y z h2, norm_mul, norm_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  refine mul_le_mul h5 (pow_le_pow_left₀ (norm_nonneg _) ?_ j) (by positivity) ((norm_nonneg _).trans h5)
  rw [le_div_iff₀ hε]; linarith

theorem Good.sum {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {r : Setoid Y} {Φ : Y → Fin k → ℂ}
    (S : Finset ι) (F : ι → Y → ℂ) (hF : ∀ i, Good r Φ (F i)) : Good r Φ fun y => ∑ i ∈ S, F i y :=
  ⟨fun y z hr => Finset.sum_congr rfl fun i _ => (hF i).inv y z hr,
    Differentiable.fun_sum fun i _ => (hF i).diff,
    (HasPolynomialGrowth₄.sum S _ fun i _ => (hF i).pg).mono fun _ => norm_sum_le _ _⟩

open Polynomial

noncomputable def ev (y : ℂ × (Fin g → ℂ)) : ((Fin g → ℂ) → ℂ)[X] →+* ℂ :=
  eval₂RingHom (Pi.evalRingHom (fun _ => ℂ) y.2) y.1

theorem ev_monomial (y : ℂ × (Fin g → ℂ)) (j : ℕ) (f) : ev y (monomial j f) = f y.2 * y.1 ^ j := by
  simp [ev]

theorem ev_sum (y : ℂ × (Fin g → ℂ)) (p) : ev y p = ∑ j ∈ p.support, p.coeff j y.2 * y.1 ^ j := by
  simp [ev, eval₂_eq_sum, Polynomial.sum_def]

theorem ev_inj {p : ((Fin g → ℂ) → ℂ)[X]} (h : ∀ y, ev y p = 0) : p = 0 := by
  ext j v
  have : p.map (Pi.evalRingHom (fun _ => ℂ) v) = 0 :=
    Polynomial.funext fun t => by rw [eval_map, eval_zero]; exact h (t, v)
  simpa using congrArg (coeff · j) this

variable (Λ E m) in
def GradedThetaRing : Subalgebra ℂ ((Fin g → ℂ) → ℂ)[X] where
  carrier := {p | ∀ j, p.coeff j ∈ Th Λ E (j * m)}
  mul_mem' := fun {p q} hp hq j => by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, add_mul]
    exact Th.mul (hp _) (hq _)
  add_mem' := fun {p q} hp hq j => by rw [coeff_add]; exact add_mem (hp j) (hq j)
  algebraMap_mem' := fun c j => by
    rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with hj
    · subst hj; simpa using Th.one
    · exact zero_mem _

theorem mono_mem {j : ℕ} {f} (hf : f ∈ Th Λ E (j * m)) : monomial j f ∈ GradedThetaRing Λ E m := fun i => by
  rw [coeff_monomial]
  split_ifs with hj
  · subst hj; exact hf
  · exact zero_mem _

theorem Sys.good_ev (h : Sys Λ E m s) {p} (hp : p ∈ GradedThetaRing Λ E m) : Good (rel Λ s) (AffineConeMap s) fun y => ev y p := by
  simp only [ev_sum]
  exact Good.sum _ _ fun j => h.good (hp j)
end ArtinSoluble.ThetaChow
end

section
open Filter Topology Set Complex
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints
variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ}
  {m : ℕ}

theorem cd2 {f : (Fin g → ℂ) → ℂ} (hf : ∀ v, AnalyticAt ℂ f v) : ContDiff ℂ 2 f :=
  contDiff_iff_contDiffAt.2 fun v => (hf v).contDiffAt

theorem Sys.cd {s : Fin k → (Fin g → ℂ) → ℂ} (h : Sys Λ E m s) : ContDiff ℂ 1 (AffineConeMap s) :=
  contDiff_pi.2 fun i => contDiff_fst.mul (((cd2 (h.th i).3).of_le (by norm_num)).comp contDiff_snd)

theorem Sys.fd {s : Fin k → (Fin g → ℂ) → ℂ} (h : Sys Λ E m s) (y w : ℂ × (Fin g → ℂ)) (i : Fin k) :
    fderiv ℂ (AffineConeMap s) y w i = w.1 * s i y.2 + y.1 * fderiv ℂ (s i) y.2 w.2 := by
  have h1 := (hasFDerivAt_pi'.1 (h.diff y).hasFDerivAt i).fderiv
  have h2 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := y)).mul
    (((h.th i).1 y.2).hasFDerivAt.comp y hasFDerivAt_snd)).fderiv
  have h3 := congrArg (· w) (h1.symm.trans h2)
  simp at h3
  rw [h3]; ring

theorem Sys.step {s : Fin (k + 1) → (Fin g → ℂ) → ℂ} (h : Sys Λ E m s) (hk : g < k) {y}
    (hi : Function.Injective (fderiv ℂ (AffineConeMap s) y)) :
    ∃ s' : Fin k → (Fin g → ℂ) → ℂ, Sys Λ E m s' ∧ Function.Injective (fderiv ℂ (AffineConeMap s') y) := by
  have d1 := (h.cd.restrict_scalars ℝ).dimH_range_le
  have d2 := (((fderiv ℂ (AffineConeMap s) y).contDiff (n := 1)).restrict_scalars ℝ).dimH_range_le
  have d3 : dimH (range (AffineConeMap s) ∪ range (fderiv ℂ (AffineConeMap s) y)) < Module.finrank ℝ (Fin (k + 1) → ℂ) := by
    rw [dimH_union]
    refine (max_le d1 d2).trans_lt ?_
    have : Module.finrank ℝ (ℂ × (Fin g → ℂ)) < Module.finrank ℝ (Fin (k + 1) → ℂ) := by
      simp [Module.finrank_pi_fintype]; omega
    exact_mod_cast this
  obtain ⟨p, hp⟩ := (dense_compl_of_dimH_lt_finrank d3).nonempty
  rw [mem_compl_iff, mem_union, not_or] at hp
  obtain ⟨i₀, h0⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hh
    exact hp.2 ⟨0, by rw [map_zero]; exact (funext hh).symm⟩
  let L : (Fin (k + 1) → ℂ) →L[ℂ] Fin k → ℂ := ContinuousLinearMap.pi fun j =>
    p i₀ • ContinuousLinearMap.proj (i₀.succAbove j) - p (i₀.succAbove j) • ContinuousLinearMap.proj i₀
  have hL : ∀ x, L x = 0 → x = (x i₀ / p i₀) • p := fun x hx => by
    ext i
    refine Fin.succAboveCases i₀ ?_ (fun j => ?_) i
    · simp [h0]
    · have := congrFun hx j
      simp [L] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
  have hL' : ∀ x, L x = 0 → x ≠ 0 → ∃ c : ℂ, c • x = p := fun x hx hx0 => by
    have h1 := hL x hx
    have h2 : x i₀ / p i₀ ≠ 0 := fun hh => hx0 (by rw [h1, hh, zero_smul])
    exact ⟨(x i₀ / p i₀)⁻¹, by rw [inv_smul_eq_iff₀ h2]; exact h1⟩
  have hP : AffineConeMap (fun j v => L (fun i => s i v) j) = L ∘ AffineConeMap s := by
    ext z j; simp [AffineConeMap, L]; ring
  refine ⟨fun j v => L (fun i => s i v) j, ⟨h.lat, fun j => ?_, fun v => ?_⟩, ?_⟩
  · exact sub_mem (Submodule.smul_mem _ (p i₀) (h.th (i₀.succAbove j)))
      (Submodule.smul_mem _ (p (i₀.succAbove j)) (h.th i₀))
  · by_contra! hh
    obtain ⟨i, hi⟩ := h.basePointFree₂ v
    obtain ⟨c, hc⟩ := hL' _ (funext hh) fun h' => hi (congrFun h' i)
    exact hp.1 ⟨(c, v), hc⟩
  · rw [hP, (L.hasFDerivAt.comp y (h.diff y).hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    obtain ⟨c, hc⟩ := hL' _ hw fun h' => hw0 ((injective_iff_map_eq_zero _).1 hi w h')
    exact hp.2 ⟨c • w, by rw [map_smul]; exact hc⟩

theorem Sys.proj {y} : ∀ (k : ℕ) (s : Fin k → (Fin g → ℂ) → ℂ), Sys Λ E m s →
    Function.Injective (fderiv ℂ (AffineConeMap s) y) →
    ∃ s' : Fin (g + 1) → (Fin g → ℂ) → ℂ, Sys Λ E m s' ∧ Function.Injective (fderiv ℂ (AffineConeMap s') y)
  | 0, s, h, _ => (h.basePointFree₂ 0).choose.elim0
  | k + 1, s, h, hi => by
    rcases lt_trichotomy g k with hk | rfl | hk
    · obtain ⟨s', h1, h2⟩ := h.step hk hi
      exact Sys.proj k s' h1 h2
    · exact ⟨s, h, hi⟩
    · have := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (AffineConeMap s) y).toLinearMap) hi
      simp at this; omega

noncomputable def FirstJetMatrix (s : Fin (g + 1) → (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun p i => Fin.cases (motive := fun _ => ℂ) (s i v) (fun j => fderiv ℂ (s i) v (Pi.single j 1)) p

variable {s : Fin (g + 1) → (Fin g → ℂ) → ℂ}

theorem vecMul_wronskianMatrix (v : Fin g → ℂ) (x : Fin (g + 1) → ℂ) (i) :
    Matrix.vecMul x (FirstJetMatrix s v) i = x 0 * s i v + fderiv ℂ (s i) v (fun j => x j.succ) := by
  have : (fun j : Fin g => x j.succ) = ∑ j : Fin g, x j.succ • (Pi.single j 1 : Fin g → ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]
  simp [Matrix.vecMul, dotProduct, FirstJetMatrix, Fin.sum_univ_succ]

theorem Sys.det_wronskianMatrix_ne_zero (h : Sys Λ E m s) {v} (hi : Function.Injective (fderiv ℂ (AffineConeMap s) (1, v))) :
    (FirstJetMatrix s v).det ≠ 0 := fun h0 => by
  obtain ⟨x, hx, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have := (injective_iff_map_eq_zero _).1 hi (x 0, fun j => x j.succ) (funext fun i => by
    rw [h.fd]; simpa [vecMul_wronskianMatrix] using congrFun h1 i)
  refine hx (funext fun i => Fin.cases (congrArg Prod.fst this) (fun j => ?_) i)
  exact congrFun (congrArg Prod.snd this) j

theorem Sys.etale (h : Sys Λ E m s) {y : ℂ × (Fin g → ℂ)} (hy : (FirstJetMatrix s y.2).det * y.1 ^ (g + 1) ≠ 0) :
    ∃ e : (ℂ × (Fin g → ℂ)) ≃L[ℂ] (Fin (g + 1) → ℂ),
      HasStrictFDerivAt (AffineConeMap s) (e : (ℂ × (Fin g → ℂ)) →L[ℂ] (Fin (g + 1) → ℂ)) y := by
  have ht : y.1 ≠ 0 := fun hh => hy (by simp [hh])
  have hi : Function.Injective (fderiv ℂ (AffineConeMap s) y).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have : (Fin.cons w.1 (y.1 • w.2) : Fin (g + 1) → ℂ) = 0 := by
      by_contra hh
      refine left_ne_zero_of_mul hy (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hh, funext fun i => ?_⟩)
      have := congrFun hw i
      rw [ContinuousLinearMap.coe_coe, h.fd] at this
      rw [vecMul_wronskianMatrix]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show (fun j => (y.1 • w.2) j) = y.1 • w.2 from rfl, map_smul]
      exact this
    refine Prod.ext (congrFun this 0) (funext fun j => ?_)
    simpa [ht] using congrFun this j.succ
  refine ⟨(LinearMap.linearEquivOfInjective _ hi (by simp [add_comm])).toContinuousLinearEquiv, ?_⟩
  exact h.cd.contDiffAt.hasStrictFDerivAt one_ne_zero

theorem Sys.det_wronskianMatrix_mem_thetaSpace (h : Sys Λ E m s) : (fun v => (FirstJetMatrix s v).det) ∈ Th Λ E ((g + 1) * m) := by
  refine Th.mk' (fun v => ?_) fun a ha v => ?_
  · simp only [Matrix.det_apply']
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
    simp only [FirstJetMatrix, Matrix.of_apply]
    refine Fin.cases ((h.th i).3 v) (fun j => ?_) (σ i)
    simp only [Fin.cases_succ]
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : Fin g → ℂ)).analyticAt _).comp ((h.th i).3 v).fderiv
  · obtain ⟨L, hL⟩ := fac_deriv (E := E) m a
    have : (FirstJetMatrix s (v + a)).det = (fac E m a v • FirstJetMatrix s v).det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (Fin.cases (motive := fun _ => ℂ) 0 fun j => L (Pi.single j 1)) 0 rfl fun p i => ?_
      refine Fin.cases ?_ (fun j => ?_) p
      · simp [FirstJetMatrix, Th.per (h.th i) ha]
      · have h1 : (fun v => s i (v + a)) = fun v => fac E m a v * s i v := funext (Th.per (h.th i) ha)
        have h2 := ((hL v).mul ((h.th i).1 v).hasFDerivAt).fderiv
        have h3 : fderiv ℂ (s i) (v + a) = fderiv ℂ (fac E m a * s i) v := by
          rw [← fderiv_comp_add_right, h1]; rfl
        simp [FirstJetMatrix, h3, h2]; ring
    rw [this, Matrix.det_smul, fac_mul, Fintype.card_fin]
end ArtinSoluble.ThetaChow
end
