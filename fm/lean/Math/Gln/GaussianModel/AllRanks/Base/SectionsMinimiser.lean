import Gln.GaussianModel.AllRanks.Base.Transport
import Gln.GaussianModel.AllRanks.Base.MinimiserHeights

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent (HalfOscillationLe)

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {H : General v L}
  {w m μ κ η δ ε t : ℝ} {T : Frame Ω G P} {A : Ω.Sub Unit} {α : Profile G} {ι : Type} [Finite ι] {𝓑 : Set (Ω.Sub ι)}

variable (v) in
structure Follows (w m δ : ℝ) (α : Profile G) (A : Ω.Sub Unit) (T : Frame Ω G P) : Prop where
  whole : Whole v w T
  pos : 0 < m
  le : m * (1 - rk A) ≤ 2
  out : ∃ T', Whole v w T' ∧ Disjoint T'.sites T.sites ∧ On T'.sitesᶜ A ∧
    ∃ R, v.const R ∧ exc (v.Γ T (T'.K (α.about v.pt))) R ≤ δ ∧ m * exc R (A ⊔ T'.K (α.about v.pt)) ≤ δ

theorem Sharp.mono (h : Sharp v w m ε A) (l : ε ≤ η) : Sharp v w m η A := fun B b p x => by linear_combination h p x + (1 + b) * l

theorem HasBoundedHeightMinimisers.mono (h : HasBoundedHeightMinimisers H μ m κ ε A) (k : 0 ≤ κ) (l : ε ≤ η) : HasBoundedHeightMinimisers H μ m κ η A := h.imp fun S h => ⟨h.1, h.2.1, fun B f o Λ p => by
  obtain ⟨Λ', i, K, c, a, b⟩ := h.2.2 B f o Λ p
  have := zero_le_one.trans p
  exact ⟨Λ', i, K, c, by linear_combination a + 4 * Λ * l, by linear_combination b + κ * l⟩⟩

variable [IsRich Ω]

variable (v) in
theorem eventually_relations (w0 : 0 < w) (p : 0 < η) : ∀ᶠ α : Profile G in thin G, ∀ {m A T}, Follows v w m (η * (α.mass / w)) α A T →
    ∃ S : Set Site, S.Countable ∧ ∀ {B : Ω.Sub Unit} {b}, On Sᶜ B → 0 ≤ b → TargetLe v B (b * w) → HalfOscillationLe v B α (η * α.mass) →
      ∃ R, v.const R ∧ exc R (v.Γ T B) ≤ (1 + b) * η ∧ rk (v.Γ T B) ≤ rk R + 2 * η ∧ m * exc R (A ⊔ B) ≤ 3 * η := by
  filter_upwards [eventually_congruent v w0 ∅ p, thin_mass_pos] with α ⟨u, mass, congr⟩ pos m A T ⟨h, m0, two, T', h', d, oA, R, cR, eR, sR⟩
  obtain ⟨V, lV, cV, oV⟩ := On.exists_countable oA
  refine ⟨T.sites ∪ T'.sites ∪ V, (T.countable.union T'.countable).union cV, fun {B b} o b0 x osc => ?_⟩
  have oB : On T.sitesᶜ B := On.mono o (by grind)
  have oB' : On T'.sitesᶜ B := On.mono o (by grind)
  have iB : Indep B A := (On.indep_compl oV (On.mono o (by grind))).symm
  have iΓ : Indep (v.Γ T' B) A := (On.indep_compl oV (On.mono (v.on_Γ T' o) (by grind))).symm
  have missU : T'.D T α ⊓ T.K (u.about v.base) = ⊥ := Frame.D_inf_K d (by simp [mass, h.width])
  have jets := osc T' h'.mem oB'
  have near := (excess_le_dist₂ ..).trans (dist_comm (α := Ω.Sub Unit) .. ▸ (congr h h' d).2.2.2.1.le)
  have r {T} (h : Whole v w T) : rk (T.K (u.about v.base)) = α.mass / w := by rw [T.rk_K_of_le (by simp [mass, h.width]), h.unit, h.width, u.mass_about, mass]; ring
  have miss : T'.K (u.about v.base) ⊓ T'.K (α.about v.pt) = ⊥ := by
    rw [← T'.K_add (v.disjoint_about (v.rational_base.div u) α).symm, T'.K_eq_bot]; simp [mass, h'.width]
  have missD : T'.D T α ⊓ T'.K (u.about v.base) = ⊥ := by rw [← T'.D_symm, Frame.D_inf_K d.symm (by simp [mass, h'.width])]
  have rank : rk (v.Γ T' B) = rk (v.Γ T B) := by rw [v.rk_Γ h.mem ⟨x.1.1, oB⟩, v.rk_Γ h'.mem ⟨x.1.1, oB'⟩, h.unit, h'.unit, h.width, h'.width]
  have oΓ : On T.sitesᶜ (v.Γ T' B) := On.mono (v.on_Γ T' oB) (by grind)
  have rU := r h; have rU' := r h'; have cU := h.mem.2 u; have cU' := h'.mem.2 u; have fK := v.field_K h'.mem α; have cΓ := v.const_Γ T' B
  have oU := T.on_K (u.about v.base); have oU' := T'.on_K (u.about v.base); have oK := T'.on_K (α.about v.pt)
  simp only [← v.Γ_K h.mem h'.mem d.symm] at near missD missU
  simp only [Frame.jets, Frame.mark, pow_unit, h'.top, inf_top_eq, h'.unit] at jets
  rw [div_inv_eq_mul, ← le_div_iff₀ w0, mul_div_assoc] at jets
  have z := div_pos pos w0
  generalize α.mass / w = e, T.K (u.about v.base) = U, T'.K (u.about v.base) = U', T'.K (α.about v.pt) = K, v.Γ T' B = Γ at *
  have drop {X Y : Ω.Sub Unit} (l : X ≤ U') (o : On T'.sitesᶜ Y) : exc X (K ⊔ Y) = exc X Y := by
    rw [← Hulls.excess_inf_right_of_le₂ l, inf_sup_off oU' oK o, miss, bot_sup_eq, Hulls.excess_inf_right_of_le₂ l]
  obtain ⟨S, lS, cS, oA', oB''⟩ : ∃ S ⊆ T'.sitesᶜ, S.Countable ∧ On S A ∧ On S B :=
    let ⟨_, l, c, o⟩ := On.exists_countable oB'; ⟨_, Set.union_subset lV l, cV.union c, On.inl oV, On.inr o⟩
  obtain ⟨X, cX, eX⟩ := exists_cancelled (K := (Γ ⊓ U ⊔ v.Γ T K ⊓ R) ⊓ U') v.rich cU' (fun e => by simp [← rU', e] at z) (T.countable.union cS) (On.mono oU' (by grind))
    (v.const.inf (v.const.sup (v.const.inf cΓ cU) (v.const.inf (v.const_Γ ..) cR)) cU') (by simp)
  rw [rU'] at eX near
  refine ⟨X, cX, le_of_mul_le_mul_right ?_ z, le_of_mul_le_mul_right ?_ z, le_of_mul_le_mul_right ?_ z⟩
  · have dΓ : v.dom T Γ := ⟨v.const_le cΓ, oΓ⟩
    have dK : v.dom T K := ⟨fK, On.compl oK d.symm⟩
    have dU : v.dom T U' := ⟨v.const_le cU', On.compl oU' d.symm⟩
    have dB : v.dom T B := ⟨x.1.1, oB⟩
    obtain ⟨Y, y, BY, le, small⟩ : ∃ Y, v.dom T Y ∧ B ≤ Y ∧ (Γ ⊓ U ⊔ v.Γ T K ⊓ R) ⊓ U' ≤ v.Γ T Y ∧ exc Y B ≤ η * e := by
      refine ⟨(Γ ⊔ K) ⊓ U' ⊔ B, Class.sup _ (Class.inf _ (Class.sup _ dΓ dK) dU) dB, le_sup_right, le_trans ?_ (v.Γ_mono T le_sup_left), ?_⟩
      · rw [v.Γ_inf h.mem (Class.sup _ dΓ dK) dU]
        exact inf_le_inf (sup_le (le_trans (by simp [v.Γ_const h.mem cΓ oΓ, h.top]) (v.Γ_mono T le_sup_left)) (inf_le_left.trans (v.Γ_mono T le_sup_right)))
          (by simp [v.Γ_const h.mem cU' dU.2, h.top])
      · grw [excess_sup_le₂, ← drop inf_le_right oB', inf_le_left, excess_sup_le₂, jets, excess_eq_zero₂.2 le_sup_left]; simp
    have s := v.subbundle_step y.1 w
    have i := v.Subbundle₃.inf s x.1
    grw [eX _ (v.on_Γ T oB''), le, excess_of_ge₂ (v.Γ_mono T BY), v.rk_Γ h.mem y, v.rk_Γ h.mem dB, h.unit, h.width, ← mul_sub, inv_mul_le_iff₀ w0]
    linear_combination v.h0_eq_step y.1 w + v.le_ht i w + v.h0_mono i.1 x.1.1 inf_le_right w + v.ht_sup_inf s x.1 + x.2 (v.Subbundle₃.sup s x.1) le_sup_right -
      w * excess_eq_rank_sub_rank_inf₂ (v.step Y w) B - b * w * exc.eq_def (v.step Y w) B + (1 + b) * w * (small + excess_mono₃ (v.step_le y.1 w) (le_refl B))
  · have h₁ := eX ⊥ (Class.bot _)
    have h₂ : exc ((Γ ⊓ U ⊔ v.Γ T K) ⊓ U') ((Γ ⊓ U ⊔ v.Γ T K ⊓ R) ⊓ U') ≤ η * e := by grw [excess_inf_inf, excess_sup_sup]; simpa
    have h₃ := (excess_mono₃ (sup_le_sup_right (inf_le_right : Γ ⊓ U ≤ U) _) le_rfl).trans near
    have h₄ := rk_sup_add_inf U' (v.Γ T K)
    have h₅ := rk_sup_add_inf (Γ ⊓ U) (v.Γ T K)
    rw [inf_comm, missD, rk_bot] at h₄
    rw [inf_assoc, inf_comm U, missU, inf_bot_eq, rk_bot, (On.indep_compl oU oΓ).symm.rk_inf, rank, rU] at h₅
    rw [exc, show Γ ⊓ U ⊔ v.Γ T K ⊔ (U' ⊔ v.Γ T K) = Γ ⊓ U ⊔ v.Γ T K ⊔ U' by ac_rfl] at h₃
    have h₆ := excess_triangle₄ ((Γ ⊓ U ⊔ v.Γ T K) ⊓ U') ((Γ ⊓ U ⊔ v.Γ T K ⊓ R) ⊓ U') ⊥
    simp only [excess_bot₂] at h₁ h₆
    linarith [rk_sup_add_inf (Γ ⊓ U ⊔ v.Γ T K) U']
  · have h₁ := excess_sup_pow₂ iΓ (Indep.sup_left (On.indep_compl oK oA) iB)
    have r0 := sub_nonneg.2 (rk_le_one A)
    rw [pow_unit] at h₁
    rw [mul_assoc, eX _ (On.inr ((On S).sup oA' oB'')), ← drop inf_le_right ((On _).sup oA oB')]
    have h₂ : exc ((Γ ⊓ U ⊔ v.Γ T K ⊓ R) ⊓ U') (K ⊔ (A ⊔ B)) ≤ exc (Γ ⊔ A ⊔ R) (K ⊔ B ⊔ A ⊔ (A ⊔ K)) :=
      excess_mono₃ (inf_le_left.trans (sup_le_sup (inf_le_left.trans le_sup_left) inf_le_right)) (le_of_eq (by ac_rfl))
    linear_combination m * (h₂ + excess_sup_sup (Γ ⊔ A) R (K ⊔ B ⊔ A) (A ⊔ K) + h₁ + (1 - rk A) * jets) + sR + η * e * two

variable (H) in
theorem eventually_tilt (w0 : 0 < w) (p : 0 < η) (μ0 : 0 < μ) (κ0 : 0 ≤ κ) (t1 : 1 ≤ t) : ∀ᶠ α : Profile G in thin G, ∀ {m A T},
    Follows v w m (η * (α.mass / w)) α A T → Sharp v w m η A → HasBoundedHeightMinimisers H μ m κ η A → ∃ S : Set Site, S.Countable ∧ ∀ {B : Ω.Sub Unit}, On Sᶜ B →
      TargetLe v B (t * w) → HalfOscillationLe v B α (η * α.mass) → tiltHt μ (H.emb (v.Γ T B)) ≤ 256 * t * (H.gauge μ B + κ) + (κ + 304 * (1 + t) * μ) * η := by
  filter_upwards [eventually_relations v w0 p] with α rel m A T f sharp ⟨S, cS, oA, cheap⟩
  obtain ⟨U, cU, rel⟩ := rel f
  refine ⟨S ∪ U ∪ T.sites, (cS.union cU).union T.countable, fun {B} o x osc => ?_⟩
  have t0 := zero_le_one.trans t1
  have m0 := f.pos
  have oB : On Sᶜ B := On.mono o (by grind)
  obtain ⟨R, cR, near, rank, share⟩ := rel (On.mono o (by grind)) t0 x osc
  obtain ⟨Λ, ⟨lo, hi⟩, K, cK, cost, tilt⟩ := cheap B x.1.1 oB (8 * (1 + t)) (by linarith)
  have Λ0 : 0 ≤ Λ := by linarith
  have s0 := exc_nonneg K (A ⊔ B)
  have tη := mul_nonneg t0 p.le
  have h₁ : 8 * (1 + t) * (m * exc K (A ⊔ B)) ≤ rk K - rk R + 80 * (1 + t) * η := by
    linear_combination cost + rawHull_le (N := ⊤) (A := A ⊔ B) (mul_nonneg Λ0 m0.le) cR + excess_top_unit₂ R + Λ * share + 3 * η * hi + m * exc K (A ⊔ B) * lo
  have h₂ : exc K R ≤ 15 * (1 + t) * η + 4 * (1 + t) * (m * exc K (A ⊔ B)) := by
    have e := v.rk_Γ f.whole.mem ⟨x.1.1, On.mono o (by grind)⟩
    rw [f.whole.unit, f.whole.width] at e
    linear_combination ((sharp t0 x).trans_eq (pairHull_eq (On.indep_compl oA oB))).trans (rawHull_le (by positivity) (v.const.sup cK cR)) + excess_top_unit₂ (K ⊔ R) +
      4 * (1 + t) * (m * excess_sup_le₂ K R (A ⊔ B) + share) + exc.eq_def K R + rank - e + 2 * tη
  have h₃ : dist K (v.Γ T B) ≤ 304 * (1 + t) * η := by
    linarith [dist_eq_two_mul_excess K (v.Γ T B), excess_triangle₄ K R (v.Γ T B), excess_triangle₄ K R ⊥, excess_bot₂ K, excess_bot₂ R, show 0 ≤ (1 + t) * (m * exc K (A ⊔ B)) by positivity]
  have g0 := (H.isGauge μ0).nonneg B
  linear_combination (H.isConvex_tilt μ0.le ⊤).le_add ⟨v.const_Γ T B, le_top⟩ ⟨cK, le_top⟩ + tilt + μ * (h₃ + dist_comm (v.Γ T B) K) +
    128 * (1 + t) * κ * rk_nonneg B + 128 * (H.gauge μ B + κ) * t1

end Grand.Base
