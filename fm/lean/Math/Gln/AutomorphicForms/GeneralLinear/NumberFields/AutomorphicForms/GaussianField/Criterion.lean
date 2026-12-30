import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.ProductBounds
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.SteinbergConverse

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.Steinberg
variable {k : Type} [Field k] [NumberField k]

theorem finOrder {Λ : ℂ → ℂ} (d : Differentiable ℂ Λ) (h : ∀ A : ℝ, ∃ C p : ℝ, ∀ x y : ℝ, |x| ≤ A → ‖Λ (x + y * I)‖ ≤ C * (1 + |y|) ^ p) : Arcs.FinOrder Λ := by
  refine ⟨d, fun A => ?_⟩
  obtain ⟨C, p, h⟩ := h A
  refine ⟨|C| * Real.exp (p ^ 2), 2, fun s hs => ?_⟩
  have := h s.re s.im hs
  rw [re_add_im] at this
  rw [mul_assoc, ← Real.exp_add]
  refine this.trans (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _))
  rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, Real.rpow_two]
  have a := Real.log_le_sub_one_of_pos (show 0 < 1 + |s.im| by positivity)
  have b := Real.log_nonneg (show 1 ≤ 1 + |s.im| by simp)
  have c := abs_im_le_norm s
  nlinarith [sq_nonneg (p - Real.log (1 + |s.im|)), sq_nonneg p]

theorem euler_tw {S : Finset (Pl k)} {m : ℕ} {τ β : Sys k} (h : Flat S m τ) (e : ∀ v ∉ S, β v = τ v) {a : Pl k → ℂ} (n : ∀ v, ‖a v‖ = if v ∈ S then 0 else 1) :
    IsEuler S (fun v => eulerFactorPolynomial ((τ v).map (a v * ·))) (Arcs.eulerTw a β) := fun s hs => by
  have p := (Link.G.conv (S := S) (a := fun v => (τ v).map (a v * ·)) (n := m) (fun v hv => ⟨by simpa using (h v hv).1, fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    simp [n, hv, (h v hv).2 y hy]⟩) (show 1 < s.re by linarith)).hasProd
  convert p using 1
  rw [Arcs.eulerTw, ← tprod_subtype_eq_of_mulSupport_subset (s := {v | v ∉ S}) fun v hv c => hv (by
    have : a v = 0 := by simpa [c] using n v
    simp [this, Arcs.pol])]
  refine tprod_congr fun v => ?_
  rw [e v v.2, Arcs.pol, eulerFactorPolynomial, Multiset.map_map]
  congr 3
  funext z
  simp only [Function.comp_apply, mul_left_comm z, mul_assoc]
  rfl

theorem s_criterion : St_criterion := by
  intro k k' _ _ _ _ _ n e e1
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · exact ⟨2, by simp, fun D S' c c' π π' M _ _ h => h.pos.false.elim⟩
  obtain ⟨m, hm, conv⟩ := U.converse k (n * e) (mul_pos n0 e1)
  refine ⟨m, hm, fun D S' c c' π π' M G G' hπ hπ' H => conv D fun θ hθ => ?_⟩
  have em : e < m := by nlinarith
  obtain ⟨b₁, b0, hb⟩ := G.left hπ' em
  choose B B0 hB using hb
  obtain ⟨A, hA⟩ := G.slow m (by omega)
  obtain ⟨t, t1, t2⟩ := exists_between hθ
  obtain ⟨C₁, hC⟩ := s_cond k' S' c' G' M 1 (A ^ e) b₁ (fun j => B j) t t1
  obtain ⟨b, b0', hK⟩ := G'.right hπ M
  have half : ∀ j : ℕ, 1 ≤ j → |(1 / 2 - j : ℝ)| ≤ j := fun j h => by
    have : (1 : ℝ) ≤ j := by exact_mod_cast h
    rw [abs_le]; constructor <;> linarith
  have main : ∀ R : ℝ, ∃ K ≥ (0 : ℝ), ∀ α τ, U.TestOf D m α → IsCuspidalSystemOfRank D.S m τ → τ =ᶠ[cofinite] sysOf α → ∃ Λ, IsEntirePartialLFunction₃ D.S (tn (cj D.sys) τ) Λ ∧
      ∀ x y : ℝ, |x| ≤ R → ‖Λ (x + y * I)‖ ≤ K * c τ y ^ (e * t * (n * R + b)) := fun R => by
    obtain ⟨K, K0, hK⟩ := hK R
    refine ⟨K * |C₁| ^ (n * R + b), by positivity, fun α τ hα hτ ae => ?_⟩
    obtain ⟨Y, ⟨r, d, l, F, nl, lM⟩, s1, s2⟩ := H α τ hα hτ ae
    obtain ⟨Λ, hΛ, bd⟩ := hK Y r d l F nl lM
    obtain ⟨L, hL, -⟩ := hB 0 τ hτ
    have c0 := fun y => zero_le_one.trans (G.one τ y)
    have key := hC Y r d l L (fun y => c τ y ^ e) F (fun i => by have := nl i; omega) lM ⟨hL.1, (s1 L).2 hL.2⟩
      (fun y => ⟨one_le_pow₀ (G.one τ y), fun y' h => by rw [← mul_pow]; exact pow_le_pow_left₀ (c0 _) (hA τ hτ y y' h) _⟩) fun j j1 _ y => by
        obtain ⟨L', hL', bd⟩ := hB j τ hτ
        obtain rfl := hL.uniq hL'
        have := bd _ y (half j j1)
        push_cast at this
        rw [← Real.rpow_natCast_mul (c0 y)]
        refine this.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (G.one τ y) ?_) (B0 _))
        have : (1 : ℝ) ≤ e := by exact_mod_cast e1
        nlinarith [half j j1]
    refine ⟨Λ, ⟨hΛ.1, (s2 Λ).1 hΛ.2⟩, fun x y hx => (bd x y hx).trans ?_⟩
    have p1 : 1 ≤ ∏ i, c' (d i) y := by simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) fun i _ => G'.one (d i) y
    have R0 : 0 ≤ R := (abs_nonneg _).trans hx
    rw [mul_assoc K, Real.rpow_mul (c0 y), ← Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (c0 y) _), Real.rpow_natCast_mul (c0 y)]
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le p1 (by gcongr)).trans (Real.rpow_le_rpow (by linarith) ((key y).trans ?_) (by positivity))) K0
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (pow_nonneg (c0 y) _) _)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop ((t * b + 2) / (θ - t))] with j j2 jb
  rw [div_le_iff₀ (by linarith)] at jb
  obtain ⟨i, ev, i1, i2⟩ : ∃ i : ℕ, Even i ∧ t * (j + b) ≤ i ∧ i ≤ θ * j := ⟨2 * ⌈t * (j + b) / 2⌉₊, even_two_mul _, by
    push_cast; linarith [Nat.le_ceil (t * (j + b) / 2)], by
    push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ t * (j + b) / 2 by positivity)]⟩
  have ji : (j : ℝ) ≤ i := by nlinarith [j.cast_nonneg (α := ℝ)]
  obtain ⟨C₂, low⟩ := G.low m (by omega) i (j2.trans (by exact_mod_cast ji)) ev
  obtain ⟨K, K0, hj⟩ := main j
  refine ⟨K * C₂ ^ (n * e), fun α hα φ hφ φ0 => ?_⟩
  obtain ⟨cf, β, eig, rt, g⟩ := Arcs.t_local m (by omega) α φ hφ φ0
  choose g hg using g
  obtain ⟨-, τ, hτ, ae⟩ := s_testOf k _ D m (by omega) α hα
  obtain rfl : lr τ = β := ((s_lr k (unr k)).congr _ _ ((ae.and (Arcs.LocalZetaIntegralTheory.sat_ae hφ)).mono fun v h =>
    h.1.trans (FunctorialLifts₂.sat_eq (g := ⟨m, _, φ, cf⟩) h.2).symm)).trans (GeneralLinearForms.B.hasRoots (s_lr k (unr k)) ⟨m, _, φ, cf⟩ β eig rt).2
  obtain ⟨Λ, hΛ, bd⟩ := hj α τ hα hτ ae
  obtain ⟨L, hL, lo⟩ := low τ hτ
  have c0 := fun y => zero_le_one.trans (G.one τ y)
  refine ⟨_, g, hg, Λ, L, finOrder hΛ.1 fun R => ?_, hL, ⟨2, fun s hs => (hΛ.2 s hs).unique (euler_prod _ (fun i => euler_tw hτ.flat hτ.lr fun v => by
    rw [RCLike.norm_conj, D.norm]) (fun v _ => ?_) s hs)⟩, fun s hs => ?_⟩
  · obtain ⟨K, K0, h⟩ := main R
    obtain ⟨Λ', h', bd⟩ := h α τ hα hτ ae
    obtain rfl := hΛ.uniq h'
    obtain ⟨C, N, hN⟩ := G.poly m (by omega) τ hτ
    refine ⟨K * |C| ^ (e * t * (n * R + b)), N * (e * t * (n * R + b)), fun x y hx => (bd x y hx).trans ?_⟩
    have R0 : 0 ≤ R := (abs_nonneg _).trans hx
    rw [mul_assoc K, Real.rpow_natCast_mul (x := 1 + |y|) (by positivity), ← Real.mul_rpow (abs_nonneg _) (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (c0 y) ((hN y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)) K0
  · rw [tn, ten, cj, Data.sys, Multiset.map_map, Multiset.bind_map]; rfl
  · obtain ⟨y, hy, lo⟩ := lo s.im
    have := bd s.re s.im (hs ▸ half j (by omega))
    rw [re_add_im] at this
    refine ⟨1 / 2 - i + y * I, ⟨by simp; linarith, by simp [hs]; linarith, by simpa using hy⟩, this.trans ?_⟩
    rw [mul_assoc K, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (pow_nonneg (c0 _) _) lo _)) K0
    rw [← pow_mul, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (G.one _ _) ?_
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast n0
    have : t * (n * j + b) ≤ n * i := by nlinarith [mul_nonneg (show 0 ≤ t by linarith) b0']
    push_cast
    nlinarith [e.cast_nonneg (α := ℝ)]

theorem crit (gr : St_growth) : Crit := by
  intro k k' _ _ _ _ n e a π' π S₀ S₀' e1 ha hπ hπ' H
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨m, hm, cr⟩ := s_criterion k k' n e e1
  obtain ⟨ℓ, ⟨p, dg, M, P₀, H⟩, big, pl⟩ := ((H m hm).and_eventually ((eventually_ge_atTop 256).and (s_places k))).exists
  obtain ⟨T, S₁, u₀, u, δ, ϖ, hT, c, un, sub, h₀, hu, ne, un₀, typ⟩ := pl p
  obtain ⟨S₂, g⟩ := gr k
  obtain ⟨S₂', g'⟩ := gr k'
  let P := P₀ ∪ ((S₀ ∪ S₁ ∪ S₂ ∪ (eventually_cofinite.1 ha).toFinset).image (·.under (𝓞 ℚ)) ∪ (S₀' ∪ S₂').image (·.under (𝓞 ℚ)))
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ k).1 P
  obtain ⟨S', o'⟩ := (numberFieldPlaces_aux_holds ℚ k').1 P
  have s : _ ⊆ S := fun v hv => (o v).2 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)))
  have s' : _ ⊆ S' := fun v hv => (o' v).2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
  simp only [Finset.union_subset_iff] at s s'
  obtain ⟨⟨⟨s0, hS⟩, s2⟩, s3⟩ := s
  replace ha : ∀ v ∉ S, (a v).card = n * e ∧ ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => by_contra fun h => hv (s3 (by simpa using h))
  have ex : ∀ v, ∃ f : ℕ → ℂ, (∀ i, ‖f i‖ = if v ∈ S then 0 else 1) ∧ (v ∉ S → ((Multiset.range (n * e)).map f).map conj = a v) := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, by simp [hv], fun h => (h hv).elim⟩
    obtain ⟨l, hl⟩ := Quotient.exists_rep (a v)
    obtain ⟨h1, h2⟩ := ha v hv
    rw [← hl] at h1 h2 ⊢
    refine ⟨fun i => conj (l.getD i 1), fun i => ?_, fun _ => ?_⟩
    · by_cases h : i < l.length
      · simpa [hv, h] using h2 _ (List.getElem_mem h)
      · simp [hv, h]
    · rw [← h1, Multiset.map_map]
      exact congrArg Multiset.ofList (List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h])
  choose f nrm eq using ex
  have up {v : Pl k} (hv : v ∈ S₁ \ T) : v ∈ S \ T := Finset.sdiff_subset_sdiff hS le_rfl hv
  let D : Data k (n * e) := ⟨S, T, u₀, u, δ, ϖ, ℓ, fun i v => f v i, ⟨big, c, hT, fun v hv => ⟨dg v ((hT v).1 hv), un v hv⟩⟩,
    ⟨sub.trans hS, up h₀, up hu, ne, un₀.1, fun D hD v hv => un₀.2 D hD v fun c => hv (hS c)⟩, typ, fun i v => nrm v i⟩
  obtain ⟨c, G⟩ := g S s2
  obtain ⟨c', G'⟩ := g' S' s'.2
  refine (weaklyAutomorphic_conj (cr D S' c c' π π' M G G' (hπ.mono s'.1) (hπ'.mono s0) fun α τ hα hτ ae => ?_)).congr ((ev_notMem S).mono eq)
  obtain ⟨Y, hY, E⟩ := H P Finset.subset_union_left S S' o o' α τ (s_testOf k _ D m (by omega) α hα).1 hτ ae
  have fa : Flat S (n * e) a := fun v hv => ⟨(ha v hv).1.le, (ha v hv).2⟩
  refine ⟨Y, hY, fun Λ => (s_euler _ P S' _ _ o' hY.flat Λ).trans ((euler_congr (fun p hp => (E p hp).1) Λ).trans
    (s_euler _ P S _ _ o ((hπ'.mono s0).flat.tn hτ.flat) Λ).symm), fun Λ => (s_euler _ P S' _ _ o' ((hπ.mono s'.1).flat.tn hY.flat) Λ).trans
    ((euler_congr (fun p hp => (E p hp).2) Λ).trans ((s_euler _ P S _ _ o (fa.tn hτ.flat) Λ).symm.trans (euler_congr (fun v hv => ?_) Λ)))⟩
  exact congrArg (ten · (τ v)) (eq v hv).symm

end GeneralLinearForms.NoTransfers
