import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part03
noncomputable section
open Filter Topology Polynomial
namespace PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
open PadicSections.GrothendieckTeichmullerTheory.X
theorem exists_meridian_commute_at_infinity (l : BaseFacts) {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
    (a : SurfaceSideData D ι y) {ρ R : ℝ} {T k : ℂ} (ρ0 : 0 < ρ) (R1 : 1 < R) (hT : T = (ρ : ℂ)⁻¹) (hk : ((2 * R : ℝ) : ℂ) = k)
    (T1' : 1 ≤ ‖T‖ ^ d) (big : ∀ t p : ℂ, ρ⁻¹ / 2 ≤ ‖t‖ → R * ‖t‖ ^ d ≤ ‖p‖ → ∀ g ∈ D.SurfaceFormSet, fv ι g (t, p) ≠ 0)
    (τ : C(unitInterval, FormSurface ι D.SurfaceFormSet)) (τv : ∀ s, (τ s).1 = ((ρ * unitCirclePoint₂ s)⁻¹, k * (ρ * unitCirclePoint₂ s)⁻¹ ^ d)) {Q}
    (hq : Q ∈ P a.b (τ 0)) : ∃ u, IsMeridianOfCurve a none u ∧ Commute u (a.Φ (Q⁻¹ * curveClass₂ τ * Q)) := by
  have ρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast ρ0.ne'
  have ρi := inv_pos.2 ρ0
  have nT : ‖T‖ = ρ⁻¹ := by simp [hT, ρ0.le]
  have nk : ‖k‖ = 2 * R := by rw [← hk, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have nt : ∀ s : ℝ, ‖(ρ * unitCirclePoint₂ s)⁻¹‖ = ‖T‖ := fun s => by simp [nT, norm_unitCirclePoint_eq_one₂, ρ0.le]
  have ci : Continuous fun s : ℝ => (ρ * unitCirclePoint₂ s)⁻¹ := Continuous.inv₀ (by fun_prop) fun s => mul_ne_zero ρn (unitCirclePoint_ne_zero₂ s)
  have ci' : Continuous fun s : ℝ => (unitCirclePoint₂ s)⁻¹ := Continuous.inv₀ (by fun_prop) unitCirclePoint_ne_zero₂
  have kp : 0 < 2 * R * ‖T‖ ^ d := by nlinarith
  have ek : k * T ^ d = ((2 * R * ‖T‖ ^ d : ℝ) : ℂ) := by rw [← hk, nT, hT]; push_cast; ring
  let Y := {p : ℂ // ‖p‖ = 2 * R * ‖T‖ ^ d}
  let F : C(unitInterval × Y, FormSurface ι D.SurfaceFormSet) := ⟨fun z => ⟨((ρ * unitCirclePoint₂ z.1)⁻¹, z.2.1 * (unitCirclePoint₂ z.1)⁻¹ ^ d),
    big _ _ (by rw [nt, nT]; linarith) (by
      rw [nt, norm_mul, z.2.2]; simp only [norm_pow, norm_inv, norm_unitCirclePoint_eq_one₂, inv_one, one_pow]; nlinarith)⟩, by
    have c0 := continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := Y))
    exact ((ci.comp c0).prodMk ((continuous_subtype_val.comp continuous_snd).mul
      ((ci'.comp c0).pow d))).subtype_mk _⟩
  have hc : ∀ s : ℝ, ‖k * T ^ d * (unitCirclePoint₂ s)⁻¹‖ = 2 * R * ‖T‖ ^ d := fun s => by simp [nk, norm_unitCirclePoint_eq_one₂]
  let c : C(unitInterval, Y) := ⟨fun s => ⟨k * T ^ d * (unitCirclePoint₂ s)⁻¹, hc s⟩,
    (continuous_const.mul (ci'.comp continuous_subtype_val)).subtype_mk _⟩
  have eg : ∀ s, τ s = F (s, c 0) := fun s => Subtype.ext (by rw [τv]; simp [F, c, circle_param_zero₂, hT]; ring)
  have := hty l.ta.homotopy_holds F (F.comp ⟨fun w => (0, w), by fun_prop⟩) (fun _ => rfl)
    (fun w => Subtype.ext (by simp [F, circle_param_zero₂, circle_param_one₂])) τ τ eg eg
    (mem_Pi.1 (clc_mem_profiniteFundamentalGroup c rfl (by simp [c, circle_param_zero₂, circle_param_one₂])))
  rw [profinitePathMap_clc_eq_clc_comp] at this
  let σ : C(unitInterval, FormSurface ι D.SurfaceFormSet) := (F.comp ⟨fun w => (0, w), by fun_prop⟩).comp c
  refine ⟨_, ⟨T, (2 * R * ‖T‖ ^ d)⁻¹, _, inv_pos.2 kp, ?_, ⟨σ, σ, fun s => and_self_iff.2 ?_, Q,
    (show τ 0 = σ 0 from eg 0) ▸ hq, rfl, rfl⟩, rfl⟩, (commute_inv_conj this Q).map a.Φ⟩
  · have c1 : ∀ᶠ t in 𝓝 T, ρ⁻¹ / 2 < ‖t‖ := ContinuousAt.eventually_lt (by fun_prop)
      (by fun_prop) (by rw [nT]; linarith)
    have c2 : ∀ᶠ t in 𝓝 T, ‖t‖ ^ d < 2 * ‖T‖ ^ d := ContinuousAt.eventually_lt (by fun_prop)
      (by fun_prop) (by linarith)
    filter_upwards [c1, c2] with t c1 c2 η η0 η1
    refine big t η⁻¹ c1.le ?_
    rw [norm_inv]
    have := (le_inv_comm₀ (norm_pos_iff.2 η0) kp).1 η1
    nlinarith
  · rw [Complex.ofReal_inv, ← ek]
    change ((ρ * unitCirclePoint₂ 0)⁻¹, k * T ^ d * (unitCirclePoint₂ s)⁻¹ * (unitCirclePoint₂ 0)⁻¹ ^ d) = (T, ((k * T ^ d)⁻¹ * unitCirclePoint₂ s)⁻¹)
    rw [circle_param_zero₂, mul_one, ← hT, mul_inv, inv_inv, inv_one, one_pow, mul_one]
set_option maxHeartbeats 800000 in
theorem t4 (l : BaseFacts) (ev : EVo) (rad : DiscComplementGroup) (arc2 : ArcsWithBaseTurns) : T4 := by
  intro K _ ι d f hd hm hi hn spl D y a typ
  obtain ⟨e1, ⟨ε, R, ε0, e2⟩, θ0, θp, e3⟩ := ev K ι d f hd hm hi hn spl D
  have e4 : ∀ᶠ t in Bornology.cobounded ℂ, ∀ x : D.S, ‖ι x.1‖ < ‖t‖ := eventually_all.2 fun x =>
    tendsto_norm_cobounded_atTop.eventually_gt_atTop _
  have e5 : ∀ᶠ t in Bornology.cobounded ℂ, 1 ≤ ‖t‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop _
  have ok := (e1 (ε / 2) (half_pos ε0)).and (e2.and (e3.and (e4.and e5)))
  obtain ⟨ε1, R1⟩ : ε < 1 ∧ 1 < R := by
    obtain ⟨t, -, h, -, -, h'⟩ := ok.exists
    have := h _ D.mem.2.2.1
    have p : 0 < ‖t‖ ^ d := pow_pos (by linarith) _
    simp only [eval₂_X_pow, norm_pow, degree_X_pow, lt_irrefl, or_false] at this
    constructor <;> nlinarith [this.1, this.2]
  obtain ⟨gd, hgd, g1, g2, g3, g4, g5, g6⟩ : ∃ gd : ℂ → Prop, (∀ᶠ t in Bornology.cobounded ℂ, gd t) ∧
      (∀ t, gd t → ∀ g ∈ D.Gr, g.degree < d → ‖g.eval₂ ι t‖ < ε / 2 * ‖t‖ ^ d) ∧
      (∀ t, gd t → ∀ p : ℂ, ε / 2 * ‖t‖ ^ d ≤ ‖p‖ → ∀ l ∈ D.Pl, ‖ι l.1 * p + l.2.eval₂ ι t‖ < ‖t * p‖) ∧
      (∀ t, gd t → ∀ g ∈ D.Gr, ‖g.eval₂ ι t‖ < R * ‖t‖ ^ d ∧ (ε * ‖t‖ ^ d < ‖g.eval₂ ι t‖ ∨ g.degree < d)) ∧
      (∀ t, gd t → ∀ g ∈ D.Gr, g ≠ X ^ d → θ0 < ‖g.eval₂ ι t - t ^ d‖) ∧
      (∀ t, gd t → ∀ x : D.S, ‖ι x.1‖ < ‖t‖) ∧ ∀ t, gd t → 1 ≤ ‖t‖ ^ d :=
    ⟨_, ok, fun _ h => h.1.1, fun _ h => h.1.2, fun _ h => h.2.1, fun _ h => h.2.2.1, fun _ h => h.2.2.2.1,
      fun _ h => one_le_pow₀ h.2.2.2.2⟩
  clear ok e1 e2 e3 e4 e5
  have inU : ∀ t p, gd t → ε / 2 * ‖t‖ ^ d ≤ ‖p‖ → (∀ g ∈ D.Gr, p ≠ g.eval₂ ι t) →
      ∀ g ∈ D.SurfaceFormSet, fv ι g (t, p) ≠ 0 := fun t p h h1 h2 => (inS D ι t p).2
    ⟨fun x hx e => (g5 t h ⟨x, hx⟩).ne (by rw [e]), h2, fun l hl e => (g2 t h p h1 l hl).ne (by rw [e])⟩
  have big : ∀ t p, gd t → R * ‖t‖ ^ d ≤ ‖p‖ → ε / 2 * ‖t‖ ^ d ≤ ‖p‖ ∧ ∀ g ∈ D.SurfaceFormSet, fv ι g (t, p) ≠ 0 :=
    fun t p h h1 => by
      have : ε / 2 * ‖t‖ ^ d ≤ ‖p‖ := by nlinarith [g6 t h]
      exact ⟨this, inU t p h this fun g hg e => by linarith [(g3 t h g hg).1, congrArg norm e]⟩
  obtain ⟨F0, f0, v0⟩ := sd0 a
  obtain ⟨F1, f1, v1⟩ := sd1 a
  obtain ⟨F2, f2, v2⟩ := sd2 a
  have Rn : ((2 * R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 * R ≠ 0)
  generalize hk : ((2 * R : ℝ) : ℂ) = k at Rn
  have nk : ‖k‖ = 2 * R := by rw [← hk, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have bk : ∀ t, gd t → R * ‖t‖ ^ d ≤ ‖k * t ^ d‖ := fun t h => by
    rw [norm_mul, nk, norm_pow]; nlinarith [g6 t h]
  let G1 : Option D.Gr → ℂ[X] := fun o => o.elim (C k * X ^ d) fun g => g.1.map ι
  let G2 : Option D.Pl → ℂ[X] := fun o => o.elim (C k * X ^ (d + 1)) fun g => C (ι g.1.1 * k) * X ^ d + g.1.2.map ι
  have G1v : ∀ (z : FormSurface ι D.SurfaceFormSet), z.1.2 = k * z.1.1 ^ d → (F1 z).1 = fun i => (G1 i).eval z.1.1 := fun z h => by
    ext (_ | i) <;> simp [G1, v1, h, eval_map]
  have G2v : ∀ (z : FormSurface ι D.SurfaceFormSet), z.1.2 = k * z.1.1 ^ d → (F2 z).1 = fun i => (G2 i).eval z.1.1 := fun z h => by
    ext (_ | i) <;> simp [G2, v2, h, eval_map] <;> ring
  obtain ⟨i1, i2⟩ : Function.Injective G1 ∧ Function.Injective G2 := by
    obtain ⟨t, h⟩ := hgd.exists
    let z : FormSurface ι D.SurfaceFormSet := ⟨(t, k * t ^ d), (big t _ h (bk t h)).2⟩
    exact ⟨fun i j e => (F1 z).2 (by rw [G1v z rfl]; simp only [e]),
      fun i j e => (F2 z).2 (by rw [G2v z rfl]; simp only [e])⟩
  obtain ⟨ε1', p1, a1⟩ := arc2 _ _ _ (asymptotic_neg_natDegree G1 i1)
  obtain ⟨ε2', p2, a2⟩ := l.p3.arc _ _ _ (asymptotic_neg_natDegree G2 i2)
  filter_upwards [Ioo_mem_nhdsGT θp, Ioo_mem_nhdsGT one_half_pos] with θ ⟨hθ, θ1⟩ ⟨_, θ2⟩
  filter_upwards [ev_far hgd, Ioo_mem_nhdsGT p1, Ioo_mem_nhdsGT p2] with ρ far ⟨ρ0, ρ1⟩ ⟨_, ρ2⟩
  rintro _ _ ⟨_, _, ⟨γ, δ, hγ, π, hπ, rfl, rfl⟩, rfl, rfl⟩
  have ρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast ρ0.ne'
  have nρ : ‖(ρ : ℂ)‖ = ρ := by simp [ρ0.le]
  have ρi := inv_pos.2 ρ0
  obtain ⟨T, hT⟩ : ∃ T : ℂ, T = (ρ : ℂ)⁻¹ := ⟨_, rfl⟩
  have nT : ‖T‖ = ρ⁻¹ := by rw [hT, norm_inv, nρ]
  have nt : ∀ s : ℝ, ‖(ρ * unitCirclePoint₂ s)⁻¹‖ = ‖T‖ := fun s => by simp [nT, norm_unitCirclePoint_eq_one₂, ρ0.le]
  have gT : ∀ t, ‖t‖ = ‖T‖ → gd t := fun t h => far t (by rw [h, nT]; linarith)
  have gT0 := gT T rfl
  have T1' := g6 T gT0
  have nθ : ∀ s : ℝ, ‖θ * unitCirclePoint₂ s‖ = θ := fun s => by simp [norm_unitCirclePoint_eq_one₂, hθ.le]
  have lowp : ∀ t η : ℂ, gd t → ‖η‖ = θ → ε / 2 * ‖t‖ ^ d ≤ ‖t ^ d + η‖ := fun t η h hη => by
    have := norm_sub_le (t ^ d + η) η
    rw [add_sub_cancel_right, norm_pow] at this
    nlinarith [g6 t h]
  let U := {z : FormSurface ι D.SurfaceFormSet // gd z.1.1 ∧ ε / 2 * ‖z.1.1‖ ^ d ≤ ‖z.1.2‖}
  let vU : C(U, FormSurface ι D.SurfaceFormSet) := ⟨Subtype.val, continuous_subtype_val⟩
  have γv : ∀ s, (γ s).1 = ((ρ * unitCirclePoint₂ s)⁻¹, (ρ * unitCirclePoint₂ s)⁻¹ ^ d + θ) := fun s => by rw [(hγ s).1]; simp [X.tor]
  have δv : ∀ s, (δ s).1 = (T, T ^ d + θ * unitCirclePoint₂ s) := fun s => by rw [(hγ s).2, hT]; simp [X.tor]
  let J := {g : D.Gr // g.1 = 0 ∨ ¬ g.1.degree < d}
  let j0 : J := ⟨⟨0, D.mem.1⟩, Or.inl rfl⟩
  let j1 : J := ⟨⟨X ^ d, D.mem.2.2.1⟩, Or.inr (by simp)⟩
  have : Nontrivial J := ⟨j1, j0, fun h => pow_ne_zero d X_ne_zero (congrArg (fun j : J => j.1.1) h)⟩
  let cS : PlaneConfiguration J := ⟨fun g => g.1.1.eval₂ ι T, fun g g' h => Subtype.ext (Option.some_injective _
    ((F1 (δ 0)).2 (by simpa [v1, δv] using h)))⟩
  classical
  let r : J → ℝ := fun g => if g = j0 then ε / 2 * ‖T‖ ^ d else 0
  have cb : ∀ g, g ≠ j0 → ε * ‖T‖ ^ d < ‖cS.1 g‖ := fun g h => (g3 T gT0 _ g.1.2).2.resolve_right
    (g.2.resolve_left fun e => h (Subtype.ext (Subtype.ext e)))
  have c0 : cS.1 j0 = 0 := by simp [cS, j0]
  have on := rad J cS r ((2 * R + 1) * ‖T‖ ^ d) (fun i => by simp only [r]; split_ifs <;> positivity)
    (fun i j h => by
      have := norm_pos_iff.2 (sub_ne_zero.2 (cS.2.ne h))
      simp only [r]; split_ifs with h1 h2 h2
      · exact (h (h1.trans h2.symm)).elim
      · rw [h1, c0, zero_sub, norm_neg]; nlinarith [cb j h2]
      · rw [h2, c0, sub_zero]; nlinarith [cb i h1]
      · linarith)
    (fun i => by
      have : ‖cS.1 i‖ < _ := (g3 T gT0 _ i.1.2).1
      simp only [r]; split_ifs <;> nlinarith)
  let W := {z : PuncturedLine cS // ‖z.1‖ ≤ (2 * R + 1) * ‖T‖ ^ d ∧ ∀ i, r i ≤ ‖z.1 - cS.1 i‖}
  have rW : ∀ p : ℂ, (∀ i, r i ≤ ‖p - cS.1 i‖) ↔ ε / 2 * ‖T‖ ^ d ≤ ‖p‖ := fun p =>
    ⟨fun h => by simpa [r, c0] using h j0, fun h i => by
      simp only [r]; split_ifs with e
      · simpa [e, c0] using h
      · positivity⟩
  let ψ : C(W, U) := ⟨fun w => ⟨⟨(T, w.1.1), inU _ _ gT0 ((rW _).1 w.2.2) fun g hg e => by
      by_cases h : g.degree < d
      · linarith [g1 T gT0 g hg h, (rW _).1 w.2.2, congrArg norm e]
      · exact w.1.2 ⟨⟨⟨g, hg⟩, Or.inr h⟩, e.symm⟩⟩, gT0, (rW _).1 w.2.2⟩,
    by exact ((continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  let φ := vU.comp ψ
  have φv : ∀ w, (φ w).1 = (T, w.1.1) := fun _ => rfl
  let δW : C(unitInterval, W) := ⟨fun s => ⟨⟨T ^ d + θ * unitCirclePoint₂ s, fun ⟨g, h⟩ =>
      ((inS D ι _ _).1 (δv s ▸ (δ s).2)).2.1 _ g.1.2 h.symm⟩, (norm_add_le _ _).trans (by
      rw [nθ, norm_pow]; nlinarith), (rW _).2 (lowp _ _ gT0 (nθ s))⟩, by fun_prop⟩
  have eδ : δ = φ.comp δW := ContinuousMap.ext fun s => Subtype.ext (δv s)
  let w1 : W := ⟨⟨k * T ^ d, fun ⟨g, h⟩ => ((inS D ι _ _).1 (big _ _ gT0 (bk T gT0)).2).2.1 _ g.1.2 h.symm⟩,
    by rw [norm_mul, nk, norm_pow]; nlinarith, (rW _).2 (big _ _ gT0 (bk T gT0)).1⟩
  have ci : Continuous fun s : ℝ => (ρ * unitCirclePoint₂ s)⁻¹ := Continuous.inv₀ (by fun_prop) fun s => mul_ne_zero ρn (unitCirclePoint_ne_zero₂ s)
  have ci' : Continuous fun s : ℝ => (unitCirclePoint₂ s)⁻¹ := Continuous.inv₀ (by fun_prop) unitCirclePoint_ne_zero₂
  let γU : C(unitInterval, U) := ⟨fun s => ⟨γ s, by rw [γv]; exact ⟨gT _ (nt s), lowp _ _ (gT _ (nt s))
    (by simp [hθ.le])⟩⟩, by exact γ.continuous.subtype_mk _⟩
  let τU : C(unitInterval, U) := ⟨fun s => ⟨⟨((ρ * unitCirclePoint₂ s)⁻¹, k * (ρ * unitCirclePoint₂ s)⁻¹ ^ d), (big _ _ (gT _ (nt s))
    (bk _ (gT _ (nt s)))).2⟩, gT _ (nt s), (big _ _ (gT _ (nt s)) (bk _ (gT _ (nt s)))).1⟩,
    (Continuous.subtype_mk ((ci.prodMk (continuous_const.mul (ci.pow d))).comp continuous_subtype_val) _).subtype_mk _⟩
  let τ := vU.comp τU
  have τv : ∀ s, (τ s).1 = ((ρ * unitCirclePoint₂ s)⁻¹, k * (ρ * unitCirclePoint₂ s)⁻¹ ^ d) := fun _ => rfl
  have γ0 : γ 0 = φ (δW 0) := Subtype.ext (by rw [γv, φv]; simp [δW, circle_param_zero₂, hT])
  have γ1 : γ 1 = φ (δW 0) := Subtype.ext (by rw [γv, φv]; simp [δW, circle_param_zero₂, circle_param_one₂, hT])
  have τ0 : τ 0 = φ w1 := Subtype.ext (by rw [τv, φv]; simp [w1, circle_param_zero₂, hT])
  have τ1 : τ 1 = φ w1 := Subtype.ext (by rw [τv, φv]; simp [w1, circle_param_one₂, hT])
  have mγ : curveClass₂ γU ∈ ProfiniteFundamentalGroup (ψ (δW 0)) := clc_mem_profiniteFundamentalGroup _ (Subtype.ext γ0) (Subtype.ext γ1)
  have mτ : curveClass₂ τU ∈ ProfiniteFundamentalGroup (ψ w1) := clc_mem_profiniteFundamentalGroup _ (Subtype.ext τ0) (Subtype.ext τ1)
  have mδ : curveClass₂ δW ∈ ProfiniteFundamentalGroup (δW 0) := clc_mem_profiniteFundamentalGroup _ rfl (by simp [δW, circle_param_zero₂, circle_param_one₂])
  have := (l.b.cn J).2.2 cS
  obtain ⟨β, hβ, -⟩ := on (δW 0) w1 (cls_mem (PathConnectedSpace.somePath _ _))
  have hq : profinitePathMap φ β * π ∈ P a.b (φ w1) := P.mul (P.map φ hβ) (γ0 ▸ hπ)
  obtain ⟨xγ, xT, xc⟩ := rotate_inner_points_commute l (F2.comp vU) {none}ᶜ (by
    rintro z (_ | i) hi (_ | j) hj <;> simp at hi hj
    simpa [v2, vU] using g2 _ z.2.1 _ z.2.2 _ i.2) (ψ w1)
  obtain ⟨Tγ, TT, Tc⟩ := rotate_inner_points_commute l (F1.comp φ) (Lo D) (by
    rintro z _ ⟨i, hi, rfl⟩ (_ | j) hj
    · simpa [v1, φv] using (g1 T gT0 _ i.2 hi).trans_le ((rW _).1 z.2.2)
    · have := (g3 T gT0 _ j.2).2.resolve_right fun h => hj ⟨j, h, rfl⟩
      simp only [ContinuousMap.comp_apply, v1, φv]
      nlinarith [g1 T gT0 _ i.2 hi]) w1
  have xc' : ∀ p ∈ ProfiniteFundamentalGroup (ψ w1), Commute (profinitePathMap a.f2 (profinitePathMap vU p)) (profinitePathMap mk (cls xγ)) := fun p hp => by
    rw [← profinitePathMap_comp, f2]; exact xc p hp
  have Tc' : ∀ p ∈ ProfiniteFundamentalGroup w1, Commute (profinitePathMap (a.f1.comp φ) p) (profinitePathMap mk (cls Tγ)) := fun p hp => by
    rw [f1]; exact Tc p hp
  have iX : IsClusterTwist {none}ᶜ (a.f2 (φ w1)) (profinitePathMap mk (cls xγ)) := by rw [f2]; exact isT_turn xT
  have iT : IsClusterTwist (Lo D) (a.f1 (φ w1)) (profinitePathMap mk (cls Tγ)) := by rw [f1]; exact isT_turn TT
  have gc : ∀ u : C(unitInterval, FormSurface ι D.SurfaceFormSet), profinitePathMap a.f1 (curveClass₂ u) = profinitePathMap mk (curveClass₂ (F1.comp u)) := fun u => by
    rw [profinitePathMap_clc_eq_clc_comp, profinitePathMap_clc_eq_clc_comp, f1]; rfl
  have k0 : ∀ p, profinitePathMap a.f0 (profinitePathMap φ p) = 1 := fun p => by
    rw [← profinitePathMap_comp]
    refine gmap_eq_one_of_const _ (a.f0 (φ w1)) (fun w => ?_) p
    rw [f0]; exact congrArg mk (Subtype.ext (funext fun i => by cases i <;> simp [v0, φv]))
  obtain ⟨o, L, g, tr, e, tu, hL⟩ := a1 ρ (F1 (φ w1)) ⟨F1.comp τ, by simp [τ0], by simp [τ1]⟩ ρn
    (by rwa [nρ]) fun s => G1v (τ s) rfl
  rw [cls_eq _ (F1.comp τ) fun _ => rfl, ← gc] at e
  have tr' : Tor o L (a.f1 (φ w1)) g := f1 ▸ tr
  have dl : ∀ i ∈ Lo D, (G1 i).degree < d := by rintro _ ⟨i, hi, rfl⟩; simpa [G1] using hi
  have dh : ∀ i ∉ Lo D, (G1 i).degree = d := by
    rintro (_ | i) hi
    · exact degree_C_mul_X_pow d Rn
    · simpa [G1] using le_antisymm (degree_le_of_natDegree_le (D.deg.1 _ i.2)) (not_lt.1 fun h => hi ⟨i, h, rfl⟩)
  have L0 : some j0.1 ∈ Lo D := ⟨_, by simp [j0], rfl⟩
  have nL : none ∉ Lo D := by simp [Lo]
  have LL : Lo D ∈ L := (hL _ ⟨_, L0, some ⟨1, D.mem.2.1⟩, ⟨_, by simpa using hd, rfl⟩, by simp [j0]⟩
    (fun h => nL (h ▸ trivial))).2 fun i hi j hj ne m hm => by
      have h1 := natDegree_eq_of_degree_eq_some ((degree_sub_eq_right_of_degree_lt
        ((dl i hi).trans_eq (dh m hm).symm)).trans (dh m hm))
      have h2 := (natDegree_lt_iff_degree_lt (sub_ne_zero.2 (i1.ne ne))).2
        ((degree_sub_le _ _).trans_lt (max_lt (dl i hi) (dl j hj)))
      omega
  have eT := tu _ LL Tγ TT
  have : Nontrivial D.Pl := ⟨⟨_, D.mem.2.2.2.2.1⟩, ⟨_, D.mem.2.2.2.2.2⟩, by simp⟩
  have mt : IsPositiveMultiTwistPower (a.f2 (φ w1)) {none}ᶜ (profinitePathMap a.f2 (curveClass₂ τ)) := by
    have d2 : ∀ i, (G2 (some i)).natDegree ≤ d := fun i => (natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) (natDegree_map_le.trans (D.deg.2 _ i.2)))
    have := (a2 ρ (F2 (φ w1)) ⟨F2.comp τ, by simp [τ0], by simp [τ1]⟩ ρn (by rwa [nρ])
      fun s => G2v (τ s) rfl).2 {none}ᶜ (by
        obtain ⟨i, j, h⟩ := exists_pair_ne D.Pl
        exact ⟨some i, by simp, some j, by simp, by simpa⟩) (by
        rintro (_ | i) hi (_ | j) hj - (_ | m) hm <;> simp at hi hj hm
        have h0 : (G2 none).natDegree = d + 1 := natDegree_C_mul_X_pow _ _ Rn
        have h1 := natDegree_sub_eq_right_of_natDegree_lt (p := G2 (some i)) (q := G2 none) (by have := d2 i; omega)
        have h2 := natDegree_sub_le_of_le (d2 i) (d2 j)
        omega)
    rw [cls_eq _ (F2.comp τ) fun _ => rfl, profinitePathMap_clc_eq_clc_comp] at this
    rw [profinitePathMap_clc_eq_clc_comp, f2]; exact this
  have eτ : profinitePathMap vU (curveClass₂ τU) = curveClass₂ τ := profinitePathMap_clc_eq_clc_comp _ _
  have xτ := eτ ▸ (xc' _ mτ).symm
  have tn : IsClusterTwist {none, some j1.1} (a.f1 (φ (δW 0))) (profinitePathMap a.f1 (curveClass₂ δ)) := by
    have := isT_in j1.1 (F1.comp δ) (fun g => g.1.eval₂ ι T) θ
      (fun s g => by simp [v1, δv]) (fun s => by simp [v1, δv, j1]) fun g hg => by
        simpa [j1, abs_of_pos hθ] using θ1.trans (g4 T gT0 _ g.2 fun h => hg (Subtype.ext h))
    rw [gc, f1]; rwa [eδ] at this ⊢
  have eδ' : curveClass₂ δ = profinitePathMap φ (curveClass₂ δW) := by rw [eδ, profinitePathMap_clc_eq_clc_comp]
  have nT' := Tc' _ (pi_mv mδ hβ)
  have cγδ : Commute (curveClass₂ γ) (curveClass₂ δ) := by
    let Y := {η : ℂ // ‖η‖ = θ}
    let F : C(unitInterval × Y, FormSurface ι D.SurfaceFormSet) := ⟨fun z => ⟨((ρ * unitCirclePoint₂ z.1)⁻¹, (ρ * unitCirclePoint₂ z.1)⁻¹ ^ d + z.2.1),
      inU _ _ (gT _ (nt _)) (lowp _ _ (gT _ (nt _)) z.2.2) fun g hg e => by
        have h2 := z.2.2
        by_cases h : g = X ^ d
        · rw [h, eval₂_X_pow, add_eq_left] at e; rw [e, norm_zero] at h2; linarith
        · have := g4 _ (gT _ (nt z.1)) g hg h
          rw [← e, add_sub_cancel_left] at this; linarith⟩, by
      have c1 := ci.comp (continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := Y)))
      exact (c1.prodMk ((c1.pow d).add (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    let c : C(unitInterval, Y) := ⟨fun s => ⟨θ * unitCirclePoint₂ s, nθ s⟩, by fun_prop⟩
    have eg : ∀ s, γ s = F (s, c 0) := fun s => Subtype.ext (by rw [γv]; simp [F, c, circle_param_zero₂])
    have := hty l.ta.homotopy_holds F (F.comp ⟨fun w => (0, w), by fun_prop⟩) (fun _ => rfl)
      (fun w => Subtype.ext (by simp [F, circle_param_zero₂, circle_param_one₂])) γ γ eg eg
      (mem_Pi.1 (clc_mem_profiniteFundamentalGroup c rfl (by simp [c, circle_param_zero₂, circle_param_one₂])))
    rw [profinitePathMap_clc_eq_clc_comp] at this
    convert Commute.symm this
    ext1 s; exact Subtype.ext (by rw [δv]; simp [F, c, circle_param_zero₂, hT])
  generalize hQ : profinitePathMap φ β * π = Q at hq
  have eπ : π = (profinitePathMap φ β)⁻¹ * Q := by rw [← hQ]; group
  refine ⟨a.Φ (Q⁻¹ * curveClass₂ τ * Q), (profinitePathMap a.f2 Q)⁻¹ * profinitePathMap mk (cls xγ) * profinitePathMap a.f2 Q,
    (profinitePathMap a.f1 Q)⁻¹ * profinitePathMap mk (cls Tγ) * profinitePathMap a.f1 Q, ⟨⟨Phi_conj_mem_H a hq (clc_mem_profiniteFundamentalGroup τ τ0 τ1), ?_, ?_, ?_⟩,
    ⟨isT_mv' iX (P.map _ hq), ?_⟩, isT_mv' iT (P.map _ hq), ?_⟩,
    ⟨⟨fun i hi => ?_, ?_⟩, Phi_conj_mem_H a hπ (clc_mem_profiniteFundamentalGroup γ rfl (γ1.trans γ0.symm)), ?_, (commute_inv_conj cγδ π).map (profinitePathMap a.f1), ?_, ?_⟩,
    fun x' T' h => ⟨?_, ?_⟩, fun t ht ct => ?_⟩
  · exact exists_meridian_commute_at_infinity l a ρ0 R1 hT hk T1' (fun t p h h' => (big t p (far t h) h').2) τ τv (τ0 ▸ hq)
  · have := isT_out (F0.comp τ) (fun i => ι i.1) T (fun s g => by simp [v0])
      (fun s => by simp [v0, τv, hT, mul_comm]) (g5 T gT0)
    rw [T0, Φ0, map_mul, map_mul, map_inv]
    refine isT_mv' ?_ (P.map a.f0 hq)
    rw [profinitePathMap_clc_eq_clc_comp] at this ⊢
    rw [← τ0, f0]; exact this
  · intro i j hi hj w hw
    rw [Φ1, map_mul (profinitePathMap a.f1), map_mul (profinitePathMap a.f1), map_inv, profiniteInt_hom_conj l, gc]
    refine winding_clc_eq_zi hw _ (by simp [τ0, τ1]) (k * (ρ : ℂ)⁻¹ ^ d) (mul_ne_zero Rn (pow_ne_zero _ (inv_ne_zero ρn))) _
      fun s => ?_
    simp [v1, τv, hi, hj]; ring
  · simpa only [↓Φ2, map_mul, map_inv] using commute_inv_conj xτ (profinitePathMap a.f2 Q)
  · have := cen_mv (P.inv (P.map a.f1 hq)) ((tc l _ o L _ g tr' _ LL _ iT).2 eT.symm)
    simpa only [↓Φ1, map_mul, map_inv, e, inv_inv] using this
  · obtain rfl : i = j1.1 := Subtype.ext hi
    rw [Φ1, map_mul, map_mul, map_inv]
    exact isT_mv' tn (P.map a.f1 (γ0 ▸ hπ))
  · simpa [↓Φ1, eπ, eδ', profinitePathMap_comp, mul_assoc] using commute_inv_conj nT' (profinitePathMap a.f1 Q)
  · have : profinitePathMap a.f0 (curveClass₂ γ) = profinitePathMap a.f0 (curveClass₂ τ) := by
      rw [profinitePathMap_clc_eq_clc_comp, profinitePathMap_clc_eq_clc_comp, f0]; congr 1; ext1 s
      exact congrArg mk (Subtype.ext (funext fun i => by cases i <;> simp [v0, γv, τv]))
    simp [↓Φ0, eπ, k0, this]
  · have := commute_inv_conj (xc' _ (pi_mv mγ (P.map ψ hβ))) (profinitePathMap a.f2 Q)
    have eg : profinitePathMap vU (curveClass₂ γU) = curveClass₂ γ := profinitePathMap_clc_eq_clc_comp _ _
    simp only [map_mul, map_inv, ← profinitePathMap_comp vU ψ, eg] at this
    simpa [↓Φ2, eπ, mul_assoc] using this
  · intro i j hi hj w hw
    rw [Φ1, map_mul (profinitePathMap a.f1), map_mul (profinitePathMap a.f1), map_inv, profiniteInt_hom_conj l, gc]
    refine winding_clc_eq_zi hw _ (by simp [γ0, γ1]) θ (by exact_mod_cast hθ.ne') 0 fun s => ?_
    simp [v1, γv, hi, hj]
  · have c := h.hx.2
    rw [Φ2, map_mul, map_mul, map_inv] at c
    rw [← clusterTwist_unique_of_commute l mt iX (isT_mv h.hx.1 (P.map _ hq)) xτ (cm_cj' c)]; group
  · have c := cen_mv (P.map a.f1 hq) h.hT.2
    rw [Φ1, map_mul, map_mul, map_inv, e] at c
    rw [← eT, ← (tc l _ o L _ g tr' _ LL _ (isT_mv h.hT.1 (P.map _ hq))).1 (by simpa [mul_assoc] using c)]
    group
  · have sb : ∀ i j, Sib [Lo D] Set.univ i j ↔ i = j ∨ (i ∈ Lo D ∧ j ∈ Lo D) := fun i j => by
      have : Lo D ⊂ Set.univ := Set.ssubset_univ_iff.2 fun h => nL (h ▸ trivial)
      simp [Sib, this]
    have em : multiTwist [Lo D] g = profinitePathMap mk (cls Tγ) := by simp [multiTwist, eT]
    obtain ⟨q, hq', eq⟩ := vw l (o := o) (L := [Lo D]) (g := g) (A := Set.univ) (Function.Embedding.subtype _) j1
      (a.f1.comp φ) cS ⟨Subtype.val, continuous_subtype_val⟩ w1
      ⟨tr'.1, by simp [Lam, AreCompatibleSets], by simpa using tr'.2.2 _ LL⟩ ⟨Or.inr rfl, fun _ => trivial, fun i _ => by
        simp only [sb]
        by_cases hi : i ∈ Lo D
        · refine ⟨some j0, Or.inr ⟨hi, L0⟩, fun j hj => ?_⟩
          have hj : _ ∈ Lo D := hj.elim (fun e => e ▸ hi) fun h => h.2
          rcases j with _ | j
          · exact (nL hj).elim
          · obtain ⟨m, hm, e⟩ := hj
            cases e
            exact congrArg some (Subtype.ext (Subtype.ext (j.2.resolve_right fun h => h hm)))
        · refine existsUnique_of_exists_of_unique ?_ fun j j' h h' => (Function.Embedding.injective _)
            ((h.resolve_right fun h => hi h.1).symm.trans (h'.resolve_right fun h => hi h.1))
          rcases i with _ | i
          exacts [⟨none, Or.inl rfl⟩, ⟨some ⟨i, Or.inr fun h => hi ⟨i, h, rfl⟩⟩, Or.inl rfl⟩]⟩
      (fun i h => ((sb _ _).1 h).resolve_right fun h => nL h.2) (on w1 w1)
      (fun w => by
        rw [f1]; exact congrArg mk (Subtype.ext (funext fun i => by
          rcases i with _ | i
          exacts [(v1 _).1, (v1 _).2 _])))
      (fun w => by
        rw [f1]; exact congrArg mk (Subtype.ext (funext fun i => ((v1 _).2 i).trans ((v1 (φ w1)).2 i).symm)))
      (fun q hq => em ▸ Tc' q hq) (isT_mv (ht j1.1 rfl) (P.map a.f1 hq))
      (isT_mv tn (P.map (a.f1.comp φ) hβ)) (em ▸ cm_cj' ct)
      (by rw [em]; simpa [eδ', profinitePathMap_comp] using nT')
    refine ⟨_, Phi_conj_mem_H a hq (pi_map φ hq'), by simp [↓Φ0, k0], ?_, ?_⟩
    · have := commute_inv_conj (xc' _ (pi_map ψ hq')) (profinitePathMap a.f2 Q)
      rw [← profinitePathMap_comp vU] at this
      simpa only [↓Φ2, map_mul, map_inv] using this
    · simp only [profinitePathMap_comp] at eq
      simp only [↓Φ1, map_mul, map_inv, eπ, mul_inv_rev, inv_inv]
      calc _ = (profinitePathMap a.f1 Q)⁻¹ * (profinitePathMap a.f1 (profinitePathMap φ q) * (profinitePathMap a.f1 Q * t * (profinitePathMap a.f1 Q)⁻¹) *
          (profinitePathMap a.f1 (profinitePathMap φ q))⁻¹) * profinitePathMap a.f1 Q := by group
        _ = _ := by rw [eq]; group
end PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
