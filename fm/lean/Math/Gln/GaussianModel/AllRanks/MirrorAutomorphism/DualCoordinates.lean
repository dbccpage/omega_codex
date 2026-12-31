import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameFrequencies
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.FarValuesVote
import Gln.GaussianModel.AllRanks.Descent.Main

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Grand.Descent Filter Topology Lin.Sub Far 𝔸 Matrix MeasureTheory
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n M : ℕ} [HasField n] [NeZero n] {κ ε : ℝ} {e : TwistFormula L n} {u : Label (Const L) ℝ} {S R : Set Site}

abbrev scaled (t : Pos) (e : TwistFormula L n) : TwistFormula L n := e.relabel (t * ·) fun _ E => t.1 • E

structure Bounds (e : TwistFormula L n) (κ : ℝ) (M : ℕ) : Prop where
  pos : 0 < κ
  le (s x) : e.label s x ≤ κ
  mass (a s) : (e.label s).mass < M * (e.kind a).1

variable (e) in
theorem exists_bounds : ∃ κ M, Bounds e κ M := by
  choose c h using fun s => (e.label s).hasCompactSupport_points.exists_bound_of_continuous (by fun_prop)
  obtain ⟨κ, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun s => eventually_ge_atTop (c s))).exists
  obtain ⟨M, m⟩ := (eventually_all.2 fun a => eventually_all.2 fun s =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (e.kind a).2).eventually_gt_atTop (e.label s).mass).exists
  exact ⟨κ, M, p, fun s x => (le_abs_self _).trans ((h s x).trans (l s)), m⟩

theorem Bounds.scaled (h : Bounds e κ M) (t : Pos) : Bounds (scaled t e) (t.1 * κ) M :=
  ⟨mul_pos t.2 h.pos, fun s x => by simpa [t.2.le, t.2] using h.le s x, fun a s => by simpa [t.2.le, t.2, mul_left_comm (M : ℝ)] using h.mass a s⟩

@[simp] theorem scaled_one : scaled 1 e = e :=
  show _ = e.relabel id fun _ => id from congrArg₂ e.relabel (funext one_mul) (funext₂ fun _ E => DFunLike.ext _ E (by simp))

def HasLang {k : Lin} [Tensor k] (T T' : FarModel k n) : Prop := ∀ {Λ : Type} [Finite Λ] (E : Λ → Divisor (TwistGroup n) ((Fin n → 𝔸) × 𝕋)) (w : Pos) {κ ε}
  {M : ℕ}, 0 ≤ κ → (∀ l x, E l x ≤ κ) → (∀ l, (E l).mass < M * w.1) → 0 < ε → ∀ᶠ α in thin (FarGroup n), ∀ (t w' : Pos) (q : ℕ), 1 ≤ t.1 → 2 ≤ q → q * α.mass = w'.1 →
    2 * t.1 * κ < w'.1 → ∃ R : Λ → k.Sub (Fin (q * M) ⊕ Unit), ∀ᶠ ξ in cocompact _,
      Akin ε (fun l => (R l).relImage ((T'.kernels w' (α.about ξ)).pow _)) fun l => T.kernelsAtFrequency ((twist n).1 *ᵥ ξ) (t * w) (t.1 • E l)

theorem hasLang (m : Mirror W n) : HasLang m.model m.symm.model := fun E w _ _ _ a b c d => m.thin_lang E w a b c d

variable [IsRich L] {k Ω : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding (Const L) k} (F : FarModel k n) {F' : FarModel k n} {g : IsGeneric W j F'}
  [World Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} [C.IsLine] (x : g.line.Ext C) (v : C.Var)

variable (u S) in
def error (e : TwistFormula L n) (A : Ω.Sub Unit) (ξ : Fin n → 𝔸) : ℝ := dist (v.val (x.pt ξ) A) (x.emb (e.formulaMixtureVote u S j (F.kernelsAtFrequency ((twist n).1 *ᵥ ξ))))

theorem tendsto_pt : Tendsto x.pt (cocompact _) (far (FarGroup n) P) :=
  (farAt_eq_cocompact C (x.pt 0) ▸ tendsto_farAt (G := FarGroup n) (x.pt 0)).congr fun g : FarGroup n =>
    (map_smul x.pt g 0).symm.trans (congrArg x.pt (add_zero _))

variable {F x v} (m : HasLang F F') (h : IsOver x v) (w : v.IsFunctionFieldOf) (b : IsUniformDisjointLabel u S R) (r : On S e.rel) (B : Bounds e κ M)
include m h w b r B

theorem exists_near (p : 0 < ε) : ∃ s ∈ thin (FarGroup n), ∀ t : Pos, 1 ≤ t.1 → ∃ A, (v.Subbundle₃ A ∧ v.ht A ≤ Fintype.card e.Slots * (M * (3 * (t.1 * κ)))) ∧
    (∀ᶠ ξ in cocompact _, error u S F x v (scaled t e) A ξ ≤ 2 * ε) ∧ ∀ β ∈ s, HalfOscillationLe v A β (2 * ε * β.mass) := by
  let e₀ : Formula (Const L) e.Frames e.Slots Unit := ⟨⟨e.Slots, e.Frames, e.frame, id, id⟩, e.rel⟩
  obtain ⟨δ, d0, near⟩ := vote_exists_dist_coordInvariant_le (Ω := k) (e := e₀) b r p
  obtain ⟨D, osc⟩ := vote_exists_halfOscillationLe_coordInvariant (e := e₀) (j := x.emb.comp j) w b r (fun _ => h.const _) p
  obtain ⟨α, a0, small, lang⟩ := (thin_mass_pos.and ((tendsto_mass_thin.eventually_le_const B.pos).and
    (eventually_all.2 fun a => m e.label (e.kind a) B.pos.le B.le (B.mass a) d0))).exists
  obtain ⟨η, η0, fine⟩ := exists_pos_mul_lt p (D * (M / α.mass))
  refine ⟨_, thin_mass_pos.and (thin_oscLe (v := v) α η0), fun t one => ?_⟩
  have _ : κ ≤ t.1 * κ := le_mul_of_one_le_left B.pos.le one
  obtain ⟨q, lo, hi⟩ : ∃ q : ℕ, 2 * t.1 * κ < q * α.mass ∧ q * α.mass ≤ 3 * (t.1 * κ) := ⟨⌊2 * t.1 * κ / α.mass⌋₊ + 1,
    (div_lt_iff₀ a0).1 (mod_cast Nat.lt_floor_add_one _), by
      push_cast; linarith [(le_div_iff₀ a0).1 (Nat.floor_le (a := 2 * t.1 * κ / α.mass) (div_nonneg (by linarith) a0.le))]⟩
  let w' : Pos := ⟨q * α.mass, by linarith⟩
  choose Z lang using fun a => lang a t w' q one (Nat.cast_le.1 (le_of_mul_le_mul_right (by push_cast; linarith) a0)) rfl lo
  have mem := g.frame_mem w'
  have f := h.frames _ mem
  have bdl := v.subbundle_kernel f α
  have width : (x.frame (g.frame w')).width = w' := (congrArg (·.width) (x.restrict_frame mem)).trans (g.frame_width w')
  have unit : (x.frame (g.frame w')).unit = w'.1⁻¹ := (congrArg (·.unit) (x.restrict_frame mem)).trans (g.frame_unit w')
  let T a s := (x.emb (Z a s)).relImage (((x.frame (g.frame w')).K (α.about v.pt)).pow _)
  have ht a s : v.Subbundle₃ (T a s) ∧ v.ht (T a s) ≤ M * (3 * (t.1 * κ)) := ((isNonincreasing_height_le_for_cost v).relImage (h.const _) ((isNonincreasing_height_le_for_cost v).pow _
    ⟨bdl, v.ht_K_le f (width ▸ w'.2.le) α⟩)).imp_right fun l => l.trans (by
      simp [width, unit, mul_comm α.mass, Curve.IsAdditive.bound_eq, w'.2.ne']; nlinarith [M.cast_nonneg (α := ℝ)])
  refine ⟨_, vote_height_coordInvariant_le (e := e₀) (j := x.emb.comp j) w b r (fun _ => h.const _) ht, ?_, fun β o => (osc T _ ht β _ o.1 fun a s =>
    ((isNonincreasing_halfOscillationLe_for_cost v o.1).relImage (h.const _) ((isNonincreasing_halfOscillationLe_for_cost v o.1).pow _ ⟨bdl, o.2 _ f⟩)).2).mono ?_⟩
  swap
  · have : (q * M : ℕ) * (x.frame (g.frame w')).unit = M / α.mass := by
      have : (q : ℝ) ≠ 0 := left_ne_zero_of_mul w'.2.ne'
      simp only [unit, Nat.cast_mul]; simp only [w']; field_simp
    rw [← this] at fine; nlinarith [o.1]
  have val a s : Tendsto (fun ξ => dist (v.val (x.pt ξ) (T a s)) (x.emb ((Z a s).relImage ((F'.kernels w' (α.about ξ)).pow _)))) (cocompact _) (𝓝 0) := by
    have d (K : Ω.Sub Unit) : (directSumSub₂ fun _ : Fin (q * M) => K) = K.pow _ := by ext; simp
    simpa [Function.comp_def, d, v.val_K _ f, x.K_about mem, IsGeneric.frame_K] using (tendsto_val_relImage (h.const (Z a s)) fun _ => bdl.1).comp (tendsto_pt x)
  filter_upwards [eventually_all.2 lang, (((vote_tendsto_val_coordInvariant (e := e₀) (j := x.emb.comp j) b r (fun _ => h.const _) fun a s => (ht a s).1.1).comp
    (tendsto_pt x)).add (tendsto_finsetSum .univ fun s _ => val (e.frame s) s)).eventually_le_const (u := ε) (by simpa)] with ξ lang l
  have d := near j _ _ lang
  rw [← x.emb.dist_eq, Formula.map_formulaMixtureVote (e := e₀) b r] at d
  have eq : (scaled t e).formulaMixtureVote u S j (F.kernelsAtFrequency ((twist n).1 *ᵥ ξ)) = _ := e₀.vote_mixture_relabel (t * e.kind ·) (fun _ s => t.1 • e.label s) j (F.kernelsAtFrequency ((twist n).1 *ᵥ ξ))
  have near := Formula.dist_formulaMixtureVote_le (e := e₀) b r (x.emb.comp j) (fun a s => v.val (x.pt ξ) (T a s))
    fun a s => x.emb ((Z a s).relImage ((F'.kernels w' (α.about ξ)).pow _))
  rw [error, eq, two_mul]
  exact (dist_triangle4 ..).trans (add_le_add ((add_le_add le_rfl near).trans l) d)

theorem exists_limit : ∃ A, (v.Subbundle₃ A ∧ v.ht A ≤ Fintype.card e.Slots * (M * (3 * κ))) ∧ Tendsto (error u S F x v e A) (cocompact _) (𝓝 0) :=
  exists_function_of_near (tendsto_pt x) fun ε p => by
    obtain ⟨_, -, a⟩ := exists_near m h w b r B (half_pos p)
    obtain ⟨A, a, l, -⟩ := a 1 le_rfl
    rw [scaled_one, mul_div_cancel₀ _ two_ne_zero] at l
    exact ⟨A, by simpa using a, l⟩

theorem equicontinuous {A : ℕ → Ω.Sub Unit} {t : ℕ → Pos} (one : ∀ k, 1 ≤ (t k).1) (bdl : ∀ k, v.Subbundle₃ (A k))
    (l : ∀ k, Tendsto (error u S F x v (scaled (t k) e) (A k)) (cocompact _) (𝓝 0)) : Maass.Descent.Equicontinuous v A := (equicontinuous_iff bdl).2 fun ε p => by
  have p : 0 < ε / 6 := by positivity
  obtain ⟨s, mem, a⟩ := exists_near m h w b r B p
  filter_upwards [mem, thin_mass_pos] with β i z k
  obtain ⟨X, ⟨a, -⟩, d, o⟩ := a _ (one k)
  exact (oscLe_of_dist (δ := 4 * (ε / 6)) (o β i) a (bdl k) z
    ((dist_le_of_values (tendsto_pt x) (bdl k).1 a.1 ((l k).eventually_le_const p) d).trans_lt (by linarith))).mono (by linarith)

end
end Grand.Mirror
