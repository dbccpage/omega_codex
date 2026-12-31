import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem punct (q : ℂ) {r : ℝ} (hr : 0 < r) : IsPathConnected (Metric.ball q r \ {q}) := by
  have c := ((convex_halfSpace_re_lt (Real.log r)).isPathConnected
    ⟨(Real.log r - 1 : ℝ), by simp⟩).image (f := fun z => q + Complex.exp z) (by fun_prop)
  convert c using 1
  ext w
  constructor
  · rintro ⟨h, n⟩
    have n' : w - q ≠ 0 := sub_ne_zero.2 n
    refine ⟨Complex.log (w - q), ?_, by simp [Complex.exp_log n']⟩
    show (Complex.log (w - q)).re < _
    rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 n') (mem_ball_iff_norm.1 h)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_ball_iff_norm.2 ?_, by simp⟩
    rw [add_sub_cancel_left, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hz

private theorem fil (L : BaseFacts) {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (ζ : Y → ℂ) (ζ' : Y' → ℂ)
    (i : C(Y, Y')) (hζ : IsEmbedding ζ) (hζ' : IsEmbedding ζ') (hi : ∀ y, ζ' (i y) = ζ y)
    (ev : ∀ z, ∀ᶠ w in 𝓝 z, w ≠ z → w ∈ Set.range ζ) (x : Y) : profinitePathMap i '' ProfiniteFundamentalGroup x = ProfiniteFundamentalGroup (i x) := by
  have op : ∀ S : Set ℂ, Set.range ζ ⊆ S → IsOpen S := fun S hS => isOpen_iff_mem_nhds.2 fun z hz => by
    filter_upwards [ev z] with w h
    by_cases e : w = z
    exacts [e ▸ hz, hS (h e)]
  have sub : Set.range ζ ⊆ Set.range ζ' := by rintro _ ⟨y, rfl⟩; exact ⟨i y, hi y⟩
  have oe : IsOpenEmbedding ζ' := ⟨hζ', op _ sub⟩
  have ie : IsEmbedding i := IsEmbedding.of_comp i.continuous hζ'.continuous (by
    rwa [show ζ' ∘ i = ζ from funext hi])
  let W := Set.range i
  let h : Y ≃ₜ W := ie.toHomeomorph
  have hW : ∀ p, p ∈ W ↔ ζ' p ∈ Set.range ζ := fun p =>
    ⟨by rintro ⟨y, rfl⟩; exact ⟨y, (hi y).symm⟩, fun ⟨y, e⟩ => ⟨y, hζ'.injective ((hi y).trans e)⟩⟩
  have oW : IsOpen W := by
    rw [show W = ζ' ⁻¹' Set.range ζ from Set.ext hW]
    exact (op _ subset_rfl).preimage hζ'.continuous
  have n' : T.HasSimplyConnectedBasis Y' := (L.ta.hNiceOf _ (L.ta.hThin ℂ _ (op _ sub)).1).2.2 Y' _
    hζ'.toHomeomorph.isLocalHomeomorph
  have bl : ∀ p, ∀ U ∈ 𝓝 p, ∃ r > 0, ∀ z ∈ Metric.ball (ζ' p) r,
      z ∈ ζ' '' U ∧ (z ≠ ζ' p → z ∈ Set.range ζ) := fun p U hU =>
    Metric.mem_nhds_iff.1 (inter_mem (oe.image_mem_nhds.2 hU) (ev _))
  have fat : T.IsLocallyNonseparatingDenseOpen W := ⟨oW, fun p U hU => by
    obtain ⟨r, hr, b⟩ := bl p U hU
    refine ⟨ζ' ⁻¹' Metric.ball (ζ' p) r, hζ'.continuous.continuousAt (Metric.ball_mem_nhds _ hr),
      fun z hz => (hζ'.injective.mem_set_image).1 (b _ hz).1, hζ'.isInducing.isPathConnected_iff.2 ?_⟩
    have : ζ' '' (ζ' ⁻¹' Metric.ball (ζ' p) r ∩ W) = Metric.ball (ζ' p) r ∩ Set.range ζ := by
      ext z
      constructor
      · rintro ⟨y, ⟨a, c⟩, rfl⟩; exact ⟨a, (hW y).1 c⟩
      · rintro ⟨a, y, rfl⟩; exact ⟨i y, ⟨by simpa [hi] using a, y, rfl⟩, hi y⟩
    rw [this]
    by_cases m : ζ' p ∈ Set.range ζ
    · rw [Set.inter_eq_left.2 fun z hz => by
        by_cases e : z = ζ' p
        exacts [e ▸ m, (b z hz).2 e]]
      exact Metric.isPathConnected_ball hr
    · convert punct (ζ' p) hr using 1
      ext z
      exact ⟨fun a => ⟨a.1, fun e => m (Set.mem_singleton_iff.1 e ▸ a.2)⟩, fun a => ⟨a.1, (b z a.1).2 a.2⟩⟩⟩
  ext g
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact mem_Pi.2 (P.map i (mem_Pi.1 hr))
  · intro hg
    obtain ⟨p, hp, rfl⟩ := (L.ta.hFillOn Y' W (L.ta.hNiceOf _ n').1 fat (h x) (h x)).2 (mem_Pi.1 hg)
    have h1 := P.map (h.symm : C(W, Y)) hp
    have h2 : (h.symm : C(W, Y)) (h x) = x := h.symm_apply_apply x
    rw [h2] at h1
    refine ⟨_, mem_Pi.2 h1, ?_⟩
    have h3 : i.comp (h.symm : C(W, Y)) = T.sv W :=
      ContinuousMap.ext fun w => congrArg Subtype.val (h.apply_symm_apply w)
    rw [← profinitePathMap_comp, h3]

private theorem emb {K : Type} (x : X K) (u : K) (f : V → ℂ) (d : ℂ → V) (hf : Continuous f) (hd : Continuous d)
    (h : ∀ v, d (f v) = v) : IsEmbedding fun y : MovingPointFibre x u => f (y.1.1.2 u) := by
  refine IsEmbedding.of_comp (g := fun z => (x.1.1, Function.update x.1.2 u (d z))) (by fun_prop)
    (continuous_const.prodMk (continuous_const.update u hd)) ?_
  have : ((fun z => (x.1.1, Function.update x.1.2 u (d z))) ∘ fun y : MovingPointFibre x u => f (y.1.1.2 u)) =
      Subtype.val ∘ Subtype.val := by
    funext y
    refine Prod.ext y.2.1.symm (funext fun i => ?_)
    by_cases e : i = u
    · subst e; simp [h]
    · simp [e, y.2.2 i e]
  rw [this]
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

private theorem eventually_eq_of_eq_int (t : ℝ) : ∀ᶠ s : ℝ in 𝓝 t, ∀ m : ℤ, s = m → s = t := by
  filter_upwards [Ioo_mem_nhds (show (⌈t⌉ : ℝ) - 1 < t by linarith [Int.ceil_lt_add_one t]) (Int.lt_floor_add_one t)]
  rintro s ⟨a, b⟩ m rfl
  have a' : ⌈t⌉ - 1 < m := by exact_mod_cast a
  have b' : m < ⌊t⌋ + 1 := by exact_mod_cast b
  exact le_antisymm (Int.le_floor.1 (by omega)) (Int.ceil_le.1 (by omega))

private theorem diagonalVector_apply (c : ℝ) (k : Fin 2) : dg c k = c := by
  fin_cases k <;> simp [dg]

private theorem v0k (k : Fin 2) : v0 k = 2 / 3 := diagonalVector_apply _ k

private def mkU (τ : ℍ) (v : V) (h : ¬ Lat 1 v) : X Unit := ⟨(τ, fun _ => v), fun _ => h, fun _ _ h => (h rfl).elim⟩

private theorem onto (L : BaseFacts) {K : Type} (x : X Unit) (y : X K) (u : K) (i : C(MovingPointFibre x (), MovingPointFibre y u)) (s : ℝ) (hs : s ≠ 0)
    (hi : ∀ z, (i z).1.1.2 u = v0 + s⁻¹ • z.1.1.2 ()) (z) : profinitePathMap i '' ProfiniteFundamentalGroup z = ProfiniteFundamentalGroup (i z) := by
  let c : V → ℂ := fun v => v 0 + v 1 * Complex.I
  let d : ℂ → V := fun z => ![z.re, z.im]
  have hc : Continuous c := by fun_prop
  have hd : Continuous d := by fun_prop
  have dc : ∀ v, d (c v) = v := fun v => by
    funext k; fin_cases k <;> simp [c, d]
  refine fil L _ _ i (emb x () c d hc hd dc) (emb y u (fun v => c (s • (v - v0))) (fun z => v0 + s⁻¹ • d z)
    (by fun_prop) (by fun_prop) fun v => by simp [dc, smul_smul, hs]) (fun z => by simp [hi, smul_smul, hs]) (fun z => ?_) z
  filter_upwards [(Complex.continuous_re.tendsto z).eventually (eventually_eq_of_eq_int _),
    (Complex.continuous_im.tendsto z).eventually (eventually_eq_of_eq_int _)] with w a b n
  refine ⟨⟨mkU x.1.1 (d w) fun h => n ?_, rfl, fun _ h => (h rfl).elim⟩, ?_⟩
  · obtain ⟨m, hm⟩ := h 0
    obtain ⟨m', hm'⟩ := h 1
    exact Complex.ext (a _ hm) (b _ hm')
  · exact Complex.re_add_im w

private theorem inv (e : El) {K : Type} [Finite K] (N : ℕ) (φ : C(X Unit, X K)) (h1 : ∀ z, (φ z).1.1 = z.1.1)
    (h : ∀ i, ∃ (c r : ℝ) (a b : ℤ), c * N = a ∧ r * N = b ∧ ∀ z k, (φ z).1.2 i k = c + r * z.1.2 () k) : e.Inv N φ := by
  choose c r a a' ha ha' h using h
  refine ⟨fun z z' => ⟨h1 z, fun hz => ?_⟩, fun z z' g t hc hd => ?_⟩
  · funext i k
    rw [h, h, hz]
  choose b hb using hc.1
  choose s hs using hc.2
  refine ((e.cov.fib _ _ _).2 ⟨g, 1, fun i k => -a i * (b 0 k + b 1 k) + a' i * s k,
    hd.1, by rw [h1, h1]; exact hd.2.1, fun i => ?_⟩).symm
  funext k
  rw [h, hd.2.2 ()]
  have h2 : g.1 0 k + g.1 1 k = 1 + 2 * N * (b 0 k + b 1 k) := by
    have := hb 0 k
    have := hb 1 k
    have h3 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 k + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 k = 1 := by
      fin_cases k <;> rfl
    linarith
  have h2' : (g.1 0 k : ℝ) + g.1 1 k = 1 + 2 * N * (b 0 k + b 1 k) := by exact_mod_cast h2
  simp [rm, hs, h, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (-c i) * h2' + 2 * s k * ha' i - 2 * (b 0 k + b 1 k) * ha i

private theorem nl {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ¬ Lat 1 (dg t) := fun h => by
  obtain ⟨m, hm⟩ := h 0
  rw [diagonalVector_apply] at hm
  rw [hm] at h0 h1
  have a : 0 < 1 * m := by exact_mod_cast h0
  have b : 1 * m < 1 := by exact_mod_cast h1
  omega

private theorem okk {K : Type} (A : K → V) (hA : IsAdmissibleTuple A) (s : ℕ) (hs : (s : ℝ) ≠ 0) (h3 : ∀ k, ∃ m : ℤ, s * v0 k = m)
    (h : ∀ i k, ∃ m : ℤ, s * A i k = m) (v : V) (hv : ¬ Lat 1 v) :
    IsAdmissibleTuple fun o : Option K => o.elim (v0 + (s : ℝ)⁻¹ • v) A := by
  have hs' := mul_inv_cancel₀ hs
  have key : ∀ (n ε δ : ℤ) (w u : V), ε * ε = 1 → (∀ k, ∃ m : ℤ, s * w k = m) →
      (∀ k, u k = ε * (v0 k + (s : ℝ)⁻¹ * v k) + δ * w k) → ¬ Lat n u := fun n ε δ w u he hw hu hl => hv fun k => by
    obtain ⟨a, ha⟩ := hl k
    obtain ⟨b, hb⟩ := hw k
    obtain ⟨c, hc⟩ := h3 k
    have he' : (ε : ℝ) * ε = 1 := by exact_mod_cast he
    refine ⟨ε * s * n * a - c - ε * δ * b, ?_⟩
    rw [hu] at ha
    push_cast at ha ⊢
    linear_combination ε * s * ha - hc - ε * δ * hb - s * (v0 k + (s : ℝ)⁻¹ * v k) * he' - v k * hs'
  refine ⟨?_, ?_⟩
  · rintro (_ | i)
    exacts [key 1 1 0 v0 _ rfl h3 fun k => by simp, hA.1 _]
  · rintro (_ | i) (_ | j) n
    · exact (n rfl).elim
    · exact ⟨key 2 1 (-1) _ _ rfl (h j) fun k => by simp; ring, key 2 1 1 _ _ rfl (h j) fun k => by simp⟩
    · exact ⟨key 2 (-1) 1 _ _ rfl (h i) fun k => by simp; ring, key 2 1 1 _ _ rfl (h i) fun k => by simp; ring⟩
    · exact hA.2 _ _ fun e => n (congrArg some e)

theorem movingPointDivisionMap_of_baseFacts (l : BaseFacts) (h0 : E0) (hp : UniformizationBaseFact) : MovingPointDivisionMap := by
  intro e K J _ _ a
  have hn : 0 < a.n := a.den.1.1
  filter_upwards [eventually_gt_atTop (2 * a.n)] with q hq _
  filter_upwards [eventually_gt_atTop (6 * q * a.n)] with q' hq' _
  have q0 : 0 < q := by omega
  have q1 : 0 < 6 * q * a.n := by positivity
  have q2 : 0 < q' := by omega
  have hw : ¬ Lat 1 (dg (2 * a.n / q)) := nl (by positivity) ((div_lt_one (by positivity)).2 (by exact_mod_cast hq))
  have hx : ¬ Lat 1 (dg (6 * q * a.n / q')) :=
    nl (by positivity) ((div_lt_one (by positivity)).2 (by exact_mod_cast hq'))
  have qr : (q : ℝ) ≠ 0 := by positivity
  have qr' : (q' : ℝ) ≠ 0 := by positivity
  have s0 : ((3 * q : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨φ, hφ⟩ := (hp e _ a.ρ a.two.adm.1).1
  let A : K → V := fun i => v0 + (a.ρ (some i) : ℝ) • dg (2 * a.n / q)
  have hA : IsAdmissibleTuple A := by
    have h := (φ (mkU I _ hw)).2
    rw [funext (hφ (mkU I _ hw)).2] at h
    exact ⟨fun i => h.1 (some i), fun i j n => h.2 (some i) (some j) (by simpa using n)⟩
  have hi : ∀ r : ℚ, (∃ m : ℤ, r * a.n = m) → ∃ m : ℤ, ((3 * q : ℕ) : ℝ) * (2 / 3 + r * (2 * a.n / q)) = m := by
    rintro r ⟨m, hm⟩
    have hm' : (r : ℝ) * a.n = m := by exact_mod_cast hm
    refine ⟨2 * q + 6 * m, ?_⟩
    push_cast
    rw [← hm']
    field_simp
    ring
  have ok := okk A hA (3 * q) s0 (fun k => ⟨2 * q, by rw [v0k]; push_cast; ring⟩) fun i k => by
    simpa only [A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v0k, diagonalVector_apply] using hi _ (a.den.1.2 (some i))
  let κ : C(X Unit, RationalTupleSpace a.ρ) := ⟨fun z => ⟨(mkU z.1.1 _ hw, ⟨(z.1.1, _), ok _ (z.2.1 ())⟩), rfl, fun _ => rfl⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_pi ?_)) _)) _
    rintro (_ | i)
    · show Continuous fun z : X Unit => v0 + ((3 * q : ℕ) : ℝ)⁻¹ • z.1.2 ()
      fun_prop
    · exact continuous_const⟩
  have hΨ : ∀ z, (a.Ψ (κ z)).1 = (z.1.1, fun j => v0 + (a.α j : ℝ) • (v0 + ((3 * q : ℕ) : ℝ)⁻¹ • z.1.2 () - v0) +
      (a.β j : ℝ) • dg (2 * a.n / q)) := fun z => by
    rw [(a.h _).2.2.2]
    exact Prod.ext ((a.h _).2.2.1 _).1 (funext ((a.h _).2.2.1 _).2)
  let x := mkU I _ hx
  refine ⟨κ, x, ⟨rfl, rfl, ?_⟩, inv e _ _ (fun z => ?_) ?_, inv e _ _ (fun z => ?_) fun j => ?_,
    fun k => ⟨(6 * q * a.n : ℕ), fun h => ?_, ?_⟩, ?_⟩
  · show v0 + ((3 * q : ℕ) : ℝ)⁻¹ • dg (6 * q * a.n / q') = _
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagonalVector_apply]
    push_cast
    field_simp
    ring
  · rw [ContinuousMap.comp_apply, (a.h _).2.1]; rfl
  · rintro (_ | i)
    · refine ⟨2 / 3, ((3 * q : ℕ) : ℝ)⁻¹, 2 * q * a.n, a.n, by push_cast; ring, by push_cast; field_simp, fun z k => ?_⟩
      rw [ContinuousMap.comp_apply, (a.h _).2.1, ← v0k k]; rfl
    · obtain ⟨m, hm⟩ := hi _ (a.den.1.2 (some i))
      refine ⟨2 / 3 + a.ρ (some i) * (2 * a.n / q), 0, m * a.n, 0,
        by push_cast at hm ⊢; linear_combination a.n * hm, by simp, fun z k => ?_⟩
      rw [ContinuousMap.comp_apply, (a.h _).2.1]
      show A i k = _
      simp [A, v0k, diagonalVector_apply]
  · rw [ContinuousMap.comp_apply, hΨ]
  · obtain ⟨m, hm⟩ := hi _ (a.den.2.2.2 j)
    obtain ⟨b, hb⟩ := a.den.2.1.2 j
    have hb' : (a.α j : ℝ) * a.n = b := by exact_mod_cast hb
    refine ⟨2 / 3 + a.β j * (2 * a.n / q), a.α j * ((3 * q : ℕ) : ℝ)⁻¹, m * a.n, b,
      by push_cast at hm ⊢; linear_combination a.n * hm, by rw [← hb']; push_cast; field_simp, fun z k => ?_⟩
    rw [ContinuousMap.comp_apply, hΨ]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, diagonalVector_apply, v0k]
    ring
  · exact (Nat.le_of_dvd q1 (Int.natCast_dvd_natCast.1 h)).not_gt hq'
  · show dg _ k = _
    rw [diagonalVector_apply]; push_cast; rfl
  · let i : C(MovingPointFibre x (), MovingPointFibre (κ x).1.2 none) := ⟨fun y => ⟨(κ y.1).1.2, y.2.1, by
      rintro (_ | i) h
      exacts [(h rfl).elim, rfl]⟩, Continuous.subtype_mk (by fun_prop) _⟩
    have h1 : profinitePathMap i '' ProfiniteFundamentalGroup (fb0 x ()) = ProfiniteFundamentalGroup (fb0 (κ x).1.2 none) := onto l x _ none i _ s0 (fun _ => rfl) _
    have e1 : (a.χ.comp κ).comp (fb x ()) = (fb _ none).comp i := ContinuousMap.ext fun y => (a.h _).2.1
    have e2 : (a.Ψ.comp κ).comp (fb x ()) = (a.ψ (κ x)).comp i := ContinuousMap.ext fun y =>
      Subtype.ext ((hΨ y.1).trans (Prod.ext (y.2.1.trans ((a.h (κ x)).2.2.1 (i y)).1.symm)
        (funext ((a.h (κ x)).2.2.1 (i y)).2).symm))
    rw [El.FibreMapGraph, ← h1, ← ((h0 e Unit x x).2.1 x).2, Set.image_image, Set.image_image]
    refine Set.image_congr fun r _ => ?_
    rw [El.pr, ← profinitePathMap_comp, ← profinitePathMap_comp, e1, e2, profinitePathMap_comp, profinitePathMap_comp]
end R
end PadicSections.GrothendieckTeichmullerTheory
