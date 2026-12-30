import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

namespace Seeds

variable {Φ M α : Type} [OpField Φ] [AddCommGroup M] [Module Φᵐᵒᵖ M] [IsLat Φ M] {f g : Module.End Φᵐᵒᵖ M}

def rankOf (f : Module.End Φᵐᵒᵖ M) : ℝ := (Rk f.range ⊥).toReal

theorem ofReal_rank (f : Module.End Φᵐᵒᵖ M) : .ofReal (rankOf f) = Rk f.range ⊥ := ENNReal.ofReal_toReal (Rk.ne_top _ _)

omit [IsLat Φ M] in
@[simp] theorem rank_null : rankOf (0 : Module.End Φᵐᵒᵖ M) = 0 := by simp [rankOf]

omit [IsLat Φ M] in
theorem rank_swap (f g : Module.End Φᵐᵒᵖ M) : rankOf (f - g) = rankOf (g - f) := by rw [rankOf, ← neg_sub, LinearMap.range_neg, rankOf]

theorem rank_sum_le (f g : Module.End Φᵐᵒᵖ M) : rankOf (f + g) ≤ rankOf f + rankOf g :=
  ENNReal.toReal_le_add ((Rk.mono_left (LinearMap.range_add_le f g)).trans (Rk.sup_le_add ..)) (Rk.ne_top _ _) (Rk.ne_top _ _)

theorem rank_triangle (f g h : Module.End Φᵐᵒᵖ M) : rankOf (f - h) ≤ rankOf (f - g) + rankOf (g - h) := sub_add_sub_cancel f g h ▸ rank_sum_le ..

theorem rank_left (f g : Module.End Φᵐᵒᵖ M) : rankOf (f * g) ≤ rankOf f := ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.mono_left (LinearMap.range_comp_le_range ..))

theorem rank_right (f g : Module.End Φᵐᵒᵖ M) : rankOf (f * g) ≤ rankOf g :=
  ENNReal.toReal_mono (Rk.ne_top _ _) ((Rk.mono_left (LinearMap.range_comp g f).le).trans (gauge_smul_le Rk f _))

theorem eq_of_rank (c : ℝ) (h : ∀ ε > 0, rankOf (f - g) ≤ c * ε) : f = g := sub_eq_zero.1 <| LinearMap.range_eq_bot.1 <| le_bot_iff.1 <| QuaternionForms.saturated_bot <|
  (ofReal_rank _).symm.trans <| ENNReal.ofReal_eq_zero.2 <| le_of_forall_gt fun _ p => let ⟨ε, z, l⟩ := exists_pos_mul_lt p c; (h ε z).trans_lt l

omit [IsLat Φ M] in
theorem Rk_range_le (f g : Module.End Φᵐᵒᵖ M) : Rk f.range g.range ≤ Rk (f - g).range ⊥ :=
  (Rk.mono_left (by simpa using LinearMap.range_add_le (f - g) g)).trans ((Rk.sup_self (f - g).range _).trans_le (Rk.anti_right bot_le))

omit [IsLat Φ M] in
theorem Rk_map_hom_le (y : Φ →+* Module.End Φᵐᵒᵖ M) {Y : Submodule Φᵐᵒᵖ M} (h : ∀ φ, Y.map (y φ) ≤ Y) (φ : Φ) (fin : Rk Y ⊥ ≠ ∞ := by exact Rk.ne_top _ _) :
    Rk (Y.map (y φ)) ⊥ ≤ .ofReal ‖φ‖ * Rk Y ⊥ := by
  let _ : Consts Φ Φ := ⟨.id Φ⟩
  let _ := Module.compHom M y
  have : SMulCommClass Φ Φᵐᵒᵖ M := ⟨fun a => (y a).map_smul⟩
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (((continuous_const_add ‖φ‖).tendsto' 0 _ (add_zero _)).mono_left nhdsWithin_le_nhds))
    (.inr fin)) (eventually_nhdsWithin_of_forall fun ε p => ?_)
  obtain ⟨_, -, k⟩ := exists_smul_le Φ M (Rk (A := Φ)) φ p
  exact k Y fun c _ => h c

theorem rank_hom_le (y : Φ →+* Module.End Φᵐᵒᵖ M) (φ : Φ) : rankOf (y φ) ≤ ‖φ‖ * rankOf (1 : Module.End Φᵐᵒᵖ M) := by
  simpa [rankOf, Module.End.one_eq_id] using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rk.ne_top _ _)) (Rk_map_hom_le y (fun _ => le_top) φ)

theorem exists_limit {l : Filter α} [l.NeBot] {f : α → Module.End Φᵐᵒᵖ M} (h : ∀ ε > 0, ∃ s ∈ l, ∀ a ∈ s, ∀ b ∈ s, rankOf (f a - f b) < ε) :
    ∃ g, ∀ ε > 0, ∀ᶠ a in l, rankOf (f a - g) ≤ ε := by
  obtain ⟨n, p, i, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective Φᵐᵒᵖ M
  let entry (f : Module.End Φᵐᵒᵖ M) (j : Fin n × Fin n) : Φ := (i (f (p (Pi.single j.1 1))) j.2).unop
  let unit (j : Fin n × Fin n) (c : Φ) : Module.End Φᵐᵒᵖ M := (LinearMap.proj j.1 ∘ₗ i).smulRight (op c • p (Pi.single j.2 1))
  have expand (v) : ∑ j, i v j • p (Pi.single j 1) = v := by simpa only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] using! congr($e v)
  have sum (f) : ∑ j, unit j (entry f j) = f := LinearMap.ext fun v => by
    simp only [LinearMap.sum_apply, Fintype.sum_prod_type, unit, entry, LinearMap.smulRight_apply, ← Finset.smul_sum, MulOpposite.op_unop, expand]
    simpa only [map_sum, map_smul] using! congrArg f (expand v)
  have le (f j) : ‖entry f j‖ ≤ rankOf f := by
    let π : M →ₗ[Φᵐᵒᵖ] Φ := ⟨⟨fun v => (i v j.2).unop, by simp⟩, by simp⟩
    refine (ENNReal.ofReal_le_iff_le_toReal (Rk.ne_top _ _)).1 (le_of_eq_of_le (by simp : _ = Rk (img (entry f j)) ⊥) (le_trans (Rk.mono ?_ (by simp)) (Rk.map_le π ..)))
    exact fun _ m => let ⟨c, k⟩ := mem_img.1 m; ⟨_, ⟨op c • p (Pi.single j.1 1), rfl⟩, by rw [map_smul, map_smul]; exact k.symm⟩
  have this (j) : ∃ c, Tendsto (fun a => entry (f a) j) l (𝓝 c) := cauchy_map_iff_exists_tendsto.1 <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε z =>
    let ⟨s, m, h⟩ := h ε z
    ⟨_, image_mem_map m, forall_mem_image.2 fun a x => forall_mem_image.2 fun b y => by simpa [dist_eq_norm, entry] using (le _ j).trans_lt (h a x b y)⟩⟩
  choose c lim using this
  refine ⟨∑ j, unit j (c j), fun ε z => ((tendsto_finsetSum .univ fun j _ => tendsto_iff_norm_sub_tendsto_zero.1 (lim j)).eventually_le_const (by simpa using z)).mono
    fun a => le_trans ?_⟩
  conv_lhs => rw [← sum (f a), ← Finset.sum_sub_distrib]
  refine (Finset.le_sum_of_subadditive _ rank_null.le rank_sum_le ..).trans (Finset.sum_le_sum fun j _ => ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
    (le_trans (Rk.mono_left ?_) (Rk_smul_le _ (p (Pi.single j.2 1)) ⊥)))
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_span_singleton.2 ⟨i v j.1, by simp [unit, sub_smul, smul_sub]⟩

end Seeds

namespace Fibration.Square

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (S : B.Square) {ε : ℝ}

local notation "𝔽" => X.self.Fn
local notation "Φ" => UltraPower X.F tripleUltrafilter

def graph {R : Type} [Ring R] (A : Set 𝔽) (x : 𝔽 → R) (y : Φ → R) : AddSubmonoid (S.E × R) :=
  .closure (image2 (fun a b => (twice S.x a * twice S.y b, x a * y (raise b))) A A)

variable {S}

structure Slight.Acts (C : S.Slight) {M : Type} [AddCommGroup M] [Module Φᵐᵒᵖ M] (A : Set 𝔽) (x : 𝔽 → Module.End Φᵐᵒᵖ M) (y : Φ →+* Module.End Φᵐᵒᵖ M) : Prop where
  mul {a b} : a ∈ A → b ∈ A → x (a * b) = x a * x b
  unit {σ : 𝔽ˣ} : σ.1 ∈ allDegreeSections X → IsUnit (x σ)
  comm {a φ} : a ∈ A → a ⫫ φ → Commute (x a) (y φ)
  modulus {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ N : Set (S.E × Module.End Φᵐᵒᵖ M), N ⊆ S.graph A x y →
    N.Finite → C.Exact δ (Prod.fst '' N) → Rk (⨆ p ∈ N, p.2.range) ⊥ ≤ .ofReal ε

namespace Slight.Acts

variable {C : S.Slight} {M : Type} [AddCommGroup M] [Module (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ M] [IsLat (UltraPower X.F tripleUltrafilter) M] {A : Set X.self.Fn}
  {x : X.self.Fn → Module.End (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ M} {y : UltraPower X.F tripleUltrafilter →+* Module.End (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ M}

omit [IsLat (UltraPower X.F tripleUltrafilter) M] in
theorem single (h : C.Acts A x y) (p : 0 < ε) : ∃ δ > 0, ∀ f ∈ S.graph A x y, C.Exact δ {f.1} → rankOf f.2 ≤ ε := (h.modulus p).imp fun _ h =>
  ⟨h.1, fun f m e => ENNReal.toReal_le_of_le_ofReal p.le (by simpa only [iSup_singleton] using h.2 {f} (singleton_subset_iff.2 m) (finite_singleton f) (by rwa [image_singleton]))⟩

theorem exists_near (h : C.Acts (allDegreeSections X) x y) : ∃ e : 𝔽 → Module.End Φᵐᵒᵖ M, ∀ ε > 0, ∃ δ > 0, ∀ ⦃a b : 𝔽⦄ ⦃σ : 𝔽ˣ⦄, IsTight a → σ.1 ∈ allDegreeSections X → b ∈ allDegreeSections X →
    ‖σ * a - b‖ ≤ δ → rankOf (x σ * e a - x b) ≤ ε := by
  let Good (a : 𝔽) (δ : ℝ) := {p : 𝔽ˣ × 𝔽 | p.1.1 ∈ allDegreeSections X ∧ p.2 ∈ allDegreeSections X ∧ ‖p.1 * a - p.2‖ ≤ δ}
  let f (p : 𝔽ˣ × 𝔽) := Ring.inverse (x p.1) * x p.2
  have eq {a δ p} (m : p ∈ Good a δ) : x p.1 * f p = x p.2 := Ring.mul_inverse_cancel_left _ _ (h.unit m.1)
  have cauchy {ε : ℝ} (z : 0 < ε) : ∃ δ > 0, ∀ a, IsTight a → ∀ p ∈ Good a δ, ∀ q ∈ Good a δ, rankOf (f p - f q) < ε := by
    obtain ⟨δ, pos, small⟩ := h.single (ε := ε / 3) (by positivity)
    have key {a p q} (m : p ∈ Good a (δ / 2)) (n : q ∈ Good a (δ / 2)) (c : Commute p.1.1 q.1.1) : rankOf (f p - f q) ≤ ε / 3 := by
      have := small _ (add_mem (AddSubmonoid.subset_closure ⟨_, mul_mem n.1 m.2.1, 1, one_mem _, rfl⟩)
        (AddSubmonoid.subset_closure ⟨_, mul_mem m.1 n.2.1, -1, neg_mem (one_mem _), rfl⟩)) ((Exact.left C (finite_singleton (q.1 * p.2 - p.1 * q.2)) fun _ e => e.symm.dvd).mono (by
          grw [show q.1 * p.2 - p.1 * q.2 = p.1 * (q.1 * a - q.2) - q.1 * (p.1 * a - p.2) by simp [mul_sub, c.left_comm], norm_sub_le, rank_mul_le_right p.1.1,
            rank_mul_le_right q.1.1, m.2.2, n.2.2, add_halves]) (by simp [sub_eq_add_neg]))
      grw [← Ring.inverse_mul_cancel_left _ (f p - f q) ((h.unit n.1).mul (h.unit m.1)), rank_right, mul_sub, mul_assoc, eq m, ← h.mul n.1 m.1, ← c.eq, h.mul m.1 n.1, mul_assoc, eq n]
      simpa [h.mul n.1 m.2.1, h.mul m.1 n.2.1, sub_eq_add_neg] using this
    refine ⟨_, half_pos pos, fun a t p m q n => ?_⟩
    obtain ⟨T, c, lies⟩ := exists_lies (p.1.1, q.1.1)
    obtain ⟨σ, i, off, b, k⟩ := t _ (half_pos pos) T c
    linarith [key (q := (σ, b)) m ⟨i, k⟩ (commute_of_lies (lies_prod.1 lies).1 off), key (q := (σ, b)) n ⟨i, k⟩ (commute_of_lies (lies_prod.1 lies).2 off),
      rank_triangle (f p) (f (σ, b)) (f q), rank_swap (f q) (f (σ, b))]
  have basis (a) : (⨅ δ > 0, 𝓟 (Good a δ)).HasBasis (0 < ·) (Good a) := hasBasis_biInf_principal' (fun _ p _ q =>
    ⟨_, lt_min p q, fun _ h => ⟨h.1, h.2.1, (le_min_iff.1 h.2.2).1⟩, fun _ h => ⟨h.1, h.2.1, (le_min_iff.1 h.2.2).2⟩⟩) ⟨1, one_pos⟩
  have some {a} (t : IsTight a) := (basis a).neBot_iff.2 fun p => let ⟨σ, i, _, b, k⟩ := t _ p ∅ countable_empty; ⟨(σ, b), i, k⟩
  choose! e lim using fun a (t : IsTight a) =>
    have := some t
    exists_limit (f := f) fun _ z => let ⟨_, p, h⟩ := cauchy z; ⟨_, (basis a).mem_of_mem p, h a t⟩
  refine ⟨e, fun ε z => (cauchy (half_pos z)).imp fun δ k => ⟨k.1, fun a b σ t i j l => ?_⟩⟩
  have := some t
  obtain ⟨p, near, m⟩ := ((lim a t _ (half_pos z)).and ((basis a).mem_of_mem k.1)).exists
  grw [← eq (p := (σ, b)) ⟨i, j, l⟩, ← mul_sub, rank_right, rank_swap, rank_triangle _ (f p), k.2 a t (σ, b) ⟨i, j, l⟩ p m, near, add_halves]

theorem exists_tight (h : C.Acts (allDegreeSections X) x y) : ∃ e, C.Acts {a | IsTight a} e y ∧ EqOn e x (allDegreeSections X) := by
  obtain ⟨e, near⟩ := h.exists_near
  have cancel {σ : 𝔽ˣ} (m : σ.1 ∈ allDegreeSections X) (f g) : rankOf (f - g) ≤ rankOf (x σ * f - x σ * g) := by
    grw [← mul_sub, ← rank_right (Ring.inverse (x σ)) (_ * _), Ring.inverse_mul_cancel_left _ _ (h.unit m)]
  have same : EqOn e x (allDegreeSections X) := fun a m => eq_of_rank 1 fun ε p => let ⟨δ, z, k⟩ := near ε p
    (cancel (σ := 1) (one_mem _) ..).trans (by simpa [← h.mul (one_mem _) m] using k (σ := 1) (.of_mem m) (one_mem _) m (by simp [z.le]))
  have commute {a} (t : IsTight a) {T : Set Site} (c : T.Countable) (l : Lies Tᶜ a) {f} (k : ∀ s ∈ allDegreeSections X, Lies Tᶜ s → Commute (x s) f) : Commute (e a) f :=
    eq_of_rank 2 fun ε p => by
      obtain ⟨δ, z, near⟩ := near ε p
      obtain ⟨σ, i, off, b, j, small⟩ := t δ z T c
      obtain ⟨γ, fix, lies⟩ := Lies.exists_copy ((lying 𝔽 _).mul_mem off l) c (Nominal.lies b)
      have := near t i (copy_mem_allDegreeSections γ j) (by rwa [← fix, ← smul_sub, rank_smul])
      grw [cancel i, rank_triangle _ (x (γ • b) * f), ← mul_assoc, ← sub_mul, rank_left, (k _ i off).left_comm, (k _ (copy_mem_allDegreeSections γ j) lies).eq, ← mul_sub, rank_right,
        rank_swap (x _), this, two_mul]
  refine ⟨e, ⟨fun {a b} s t => eq_of_rank 3 fun ε p => ?_, fun m => same m ▸ h.unit m, fun t ap => let ⟨T, c, l, k⟩ := ap.exists_countable
    commute t c l fun _ m o => h.comm m (.symm ⟨T, k, o⟩), fun {ε} p => ?_⟩, same⟩
  · obtain ⟨δ, z, near⟩ := near ε p
    obtain ⟨σ, i, -, u, j, l⟩ := s _ (half_pos z) ∅ countable_empty
    obtain ⟨T, c, lies⟩ := exists_lies a
    obtain ⟨τ, m, off, v, n, k⟩ := t _ (half_pos z) T c
    obtain ⟨T', c', la, lτ⟩ := Apart.exists_countable ⟨T, lies, off⟩
    have comm := commute s c' la (f := x τ) fun r w o => by rw [Commute, SemiconjBy, ← h.mul w m, ← h.mul m w, (commute_of_lies lτ o).eq]
    grw [cancel (σ := σ * τ) (mul_mem i m), rank_triangle _ (x (u * v)), near (σ := σ * τ) (IsTight.mul s t) (mul_mem i m) (mul_mem j n) (by
      grw [Units.val_mul, (commute_of_lies lies off).symm.mul_mul_mul_comm, rank_mul_sub_le, l, k, add_halves]), Units.val_mul, h.mul i m, comm.symm.mul_mul_mul_comm, h.mul j n,
      rank_swap, rank_triangle _ (x u * (x τ * e b)), ← sub_mul, ← mul_sub, rank_left (_ - _), rank_right (x u), near s i j (l.trans (half_le_self z.le)),
      near t m n (k.trans (half_le_self z.le))]
    linarith
  let Clear (a : {a : 𝔽 // IsTight a}) (δ : Ioi (0 : ℝ)) := {σ : 𝔽ˣ | Commute a.1 σ.1 ∧ ∃ b ∈ allDegreeSections X, ‖σ * a.1 - b‖ ≤ δ}
  let 𝓕 := ⨅ p : _ × _, 𝓟 (Clear p.1 p.2)
  have some : ∃ᶠ σ in 𝓕, σ.1 ∈ allDegreeSections X := (hasBasis_iInf_principal_finite _).frequently_iff.2 fun s f => by
    obtain ⟨⟨δ, z, l⟩, T, c, lies⟩ := And.intro (f.eventually_all.2 fun p _ => eventually_le_nhds (mem_Ioi.1 p.2.2)).exists_gt (exists_lies_all (f.image (·.1.1)).countable)
    obtain ⟨σ, m, off, k⟩ := IsTight.common (f.image (·.1.1)) (forall_mem_image.2 fun p _ => p.1.2) z c
    exact ⟨σ, mem_iInter₂.2 fun p i => ⟨commute_of_lies (lies _ ⟨p, i, rfl⟩) off, (k _ ⟨p, i, rfl⟩).imp fun _ h => ⟨h.1, h.2.trans (l p i)⟩⟩, m⟩
  have clear {f} (m : f ∈ S.graph {a | IsTight a} e y) : ∀ η > 0, ∀ᶠ σ : 𝔽ˣ in 𝓕, σ.1 ∈ allDegreeSections X → ∃ g ∈ S.graph (allDegreeSections X) x y,
      C.Exact η {twice S.x σ * f.1 * twice S.y σ - g.1} ∧ rankOf (x σ * f.2 * y (raise σ.1) - g.2) ≤ η := by
    induction m using AddSubmonoid.closure_induction with
    | zero => exact fun η z => .of_forall fun _ _ => ⟨0, zero_mem _, (Exact.empty.of_span (finite_singleton 0) (by simp)).mono z.le (by simp), by simp [z.le]⟩
    | add f f' _ _ a b =>
      refine fun η z => ((a _ (half_pos z)).and (b _ (half_pos z))).mono fun σ k m => ?_
      obtain ⟨⟨g, i, s, l⟩, g', j, t, u⟩ := And.intro (k.1 m) (k.2 m)
      refine ⟨_, add_mem i j, ?_⟩
      simpa only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, add_sub_add_comm, add_halves] using
        And.intro (s.add t) ((rank_sum_le ..).trans (add_le_add l u))
    | mem f m =>
      intro η z
      obtain ⟨⟨a, s, b, t, rfl⟩, δ, pos, near⟩ := And.intro m (near _ (half_pos z))
      obtain ⟨θ, θ0, tiny⟩ := exists_pos_mul_lt (half_pos z) (rankOf (1 : Module.End Φᵐᵒᵖ M))
      have mem {a} (t : IsTight a) : _ ∈ 𝓕 := mem_iInf_of_mem (⟨a, t⟩, ⟨_, lt_min (lt_min pos θ0) (half_pos z)⟩) (mem_principal_self _)
      filter_upwards [mem s, mem t] with σ ⟨_, u, i, l⟩ ⟨(c : Commute b _), v, j, k⟩ m
      simp only [le_min_iff] at l k
      refine ⟨_, AddSubmonoid.subset_closure ⟨u, i, v, j, rfl⟩, by simpa only [← c.eq, map_mul, mul_assoc, add_halves] using Exact.near C l.2 k.2, ?_⟩
      have : 0 ≤ rankOf (1 : Module.End Φᵐᵒᵖ M) := ENNReal.toReal_nonneg
      dsimp only
      grw [← mul_assoc, mul_assoc (_ * _), ← map_mul, ← map_mul, c.eq, rank_triangle _ (x u * y (raise (σ * b))), ← sub_mul, ← mul_sub, rank_left (_ - _), rank_right (x u),
        near s m i l.1.1, ← map_sub, ← map_sub, rank_hom_le, OpHom.rank_map, k.1.2]
      linarith
  obtain ⟨δ, z, small⟩ := h.modulus (half_pos p)
  refine ⟨_, half_pos z, fun N sub f slight => ?_⟩
  have := f.fintype
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (lt_min (half_pos z) (half_pos p)) (Fintype.card N)
  rw [lt_min_iff] at tiny
  obtain ⟨σ, m, k⟩ := (some.and_eventually (eventually_all.2 fun f : N => clear (sub f.2) η η0)).exists
  choose g i s l using (k · m)
  have := small (range g) (range_subset_iff.2 i) (finite_range g) ((Exact.congr ((slight.mul σ).of_span (finite_range _) (range_subset_iff.2 fun f : N =>
    Submodule.smul_mem _ (op σ.1) (subset_span ⟨_, ⟨_, f.2, rfl⟩, rfl⟩))) s).mono (by linarith) (range_comp ..).ge)
  grw [← Rk.map_eq ((Module.End.isUnit_iff _).1 (h.unit m)).1, Submodule.map_bot, Rk.triangle _ (⨆ p ∈ range g, p.2.range), this, iSup_subtype' (p := (· ∈ N)), Submodule.map_iSup,
    Rk.iSup_le_sum, Finset.sum_le_card_nsmul _ _ (.ofReal η) fun f _ => ?_, ← ENNReal.ofReal_nsmul, Finset.card_univ, nsmul_eq_mul, tiny.2,
    ← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, add_halves]
  grw [← l f, ofReal_rank, ← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ((Module.End.isUnit_iff _).1 ((σ.isUnit.map raise).map y)).2)]
  exact (Rk.anti_right (le_iSup₂_of_le _ (mem_range_self f) le_rfl)).trans (Rk_range_le ..)

end Slight.Acts

end Fibration.Square

end FormsAsCovers.Summit.Diagonal
