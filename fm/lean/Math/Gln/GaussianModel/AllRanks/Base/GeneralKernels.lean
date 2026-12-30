import Gln.GaussianModel.AllRanks.Base.SectionsMinimiser
import Gln.GaussianModel.AllRanks.Base.Sizes

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent (HalfOscillationLe)

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {H : General v L}
  {w m μ κ δ ε t : ℝ} {T : Frame Ω G P} {A : Ω.Sub Unit} {α : Profile G} {ι : Type} [Finite ι] {𝓑 : Set (Ω.Sub ι)} {B : Ω.Sub ι}

theorem tilt_Γ_copy (o : On T.sitesᶜ B) {g g'} (o' : On (T.move g).sitesᶜ (perm g' B)) :
    tiltHt μ (H.emb (v.Γ (T.move g) (perm g' B))) = tiltHt μ (H.emb (v.Γ T B)) := by
  obtain ⟨S, l, c, o⟩ := On.exists_countable (On.inter o (on_perm.1 o'))
  obtain ⟨τ, e, e'⟩ := Site.exists_glue₂ T.countable c g g' (by grind) (by simp only [Frame.move_sites] at l; grind)
  rw [← On.congr o e', show T.move g = T.move τ from Frame.ext (funext fun E => (On.congr (T.on_K E) e).symm) rfl rfl (Set.image_congr e).symm, v.Γ_move,
    H.emb.map_perm _ (v.const_Γ ..), tiltHt_perm]

variable [IsRich Ω]

theorem Whole.Γ_pack (h : Whole v w T) {Φ : Ω.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (c : v.const Φ) (b : v.Subbundle₃ B) (o : On T.sitesᶜ B) (oΦ : On T.sitesᶜ Φ) (i : Indep B Φ)
    (j : Indep (v.Γ T B) Φ) : pack Φ (v.Γ T B) = v.Γ T (pack Φ B) := by
  have x : v.dom T B := ⟨b.1, o⟩
  have y : v.dom T Φ := ⟨v.const_le c, oΦ⟩
  refine eq_of_le_of_rk_le (le_trans ?_ (v.map_Γ_le ..)) (by rw [p.rk_pack j, v.rk_Γ h.mem x, v.rk_Γ h.mem (Class.pack _ y x), h0_pack p c b i, mul_div])
  simp [v.Γ_inf h.mem y (Class.comap _ x), v.Γ_comap h.mem x, v.Γ_const h.mem c oΦ, h.top, pack]

theorem exists_accuracy {k : SubField Ω} (r : k.Rich) (le : k ≤ neutralConstants H) (u : UniformlyNearlyConstantOnCells v 𝓑) (w0 : 0 < w) (μ0 : 0 < μ) (κ0 : 0 ≤ κ) (t1 : 1 ≤ t) (p : 0 < ε) :
    ∃ η > 0, ∀ᶠ α : Profile G in thin G, ∀ {m A T}, Follows v w m (η * (α.mass / w)) α A T → Sharp v w m η A → HasBoundedHeightMinimisers H μ m κ η A → ∀ g, ∀ B ∈ 𝓑, ∀ s,
      On (T.move g).sitesᶜ B → TargetLe v B (t * w) → H.Le (H.tilt μ B) s → tiltHt μ (H.emb (v.Γ (T.move g) B)) ≤ 256 * t * (2 * s + κ * Nat.card ι) + ε := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (Nat.card ι * (κ + 304 * (1 + t) * μ))
  refine ⟨η, η0, ?_⟩
  filter_upwards [eventually_tilt H w0 η0 μ0 κ0 t1, u η η0, thin_mass_pos] with α tilt osc pos m A T f sharp cheap g B mem s o x size
  obtain ⟨S, cS, tilt⟩ := tilt f sharp cheap
  obtain ⟨τ, oB⟩ := exists_on_compl (cS.union T.countable) B
  have t0 := zero_le_one.trans t1
  have oT : On T.sitesᶜ (perm τ B) := On.mono oB (by simp)
  replace size := (H.size_of_tilt x.1.1 μ0 size).perm τ
  replace osc := (osc B mem).perm x.1 pos τ
  replace x := x.perm τ
  rw [← perm_inv_perm τ B] at o ⊢
  rw [tilt_Γ_copy oT o]
  clear o mem
  generalize perm τ B = B at *
  cases isEmpty_or_nonempty ι
  · have := size.size_nonneg
    rw [show v.Γ T B = ⊤ from rk_eq_card.1 ((rk_le_card _).antisymm (by simp)), tiltHt_neutral μ0.le (by simp)]; positivity
  obtain ⟨U, cU, oU⟩ := exists_on B
  have cR := (cS.union T.countable).union cU
  obtain ⟨Φ, p, kΦ, oΦ⟩ : ∃ Φ : Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On (S ∪ T.sites ∪ U)ᶜ Φ :=
    let ⟨Φ, p, c⟩ := r.packings ι; let ⟨g, o⟩ := exists_on_compl cR Φ; ⟨_, p.perm g, by simpa, o⟩
  obtain ⟨E, kE, oE, compl⟩ := r.exists_isCompl_off (le_baseConstantPart (k.packBase kΦ)) cR ((On _).packBase oΦ)
  have ⟨c, n⟩ := le kΦ
  have ⟨cQ, nQ⟩ := le (k.packBase kΦ)
  have ⟨cE, nE⟩ := le kE
  have b := (v.const_iff.1 c).1
  have cΓ := v.const_Γ T B
  have i := On.indep_compl (On.inr oU) oΦ
  have oΓ : On (S ∪ T.sites ∪ U) (v.Γ T B) := On.mono (v.on_Γ T oU) (Set.union_subset_union_left _ Set.subset_union_right)
  have oΦ' : On (S ∪ T.sites)ᶜ Φ := On.mono oΦ (Set.compl_subset_compl.2 Set.subset_union_left)
  have oΦT : On T.sitesᶜ Φ := On.mono oΦ' (by simp)
  have osc₀ : HalfOscillationLe v Φ α 0 := fun T m o => by simp [Frame.jets, Frame.mark, v.Γ_const m c o, excess_eq_zero₂.2 (le_sup_right (b := Φ ⊓ _))]
  have h₁ := tilt (On.mono ((On _).pack oΦ' oB) (by simp)) (targetLe_pack p c x i)
    (((osc₀.inf b pos (osc.comap x.1 pos .fst) (v.Subbundle₃.comap x.1)).map (v.Subbundle₃.inf b (v.Subbundle₃.comap x.1)) pos .snd).mono (by simp))
  have h₂ : H.Size (pack Φ (B ⊓ (packBase Φ).pow ι)) _ _ := ((General.Size.neutral c n).inf ((size.inf_pow cQ nQ i.base).comap .fst)).map .snd
  have h₃ := tiltHt_inf_pow μ0.le nQ nE (.of_eq (by simp [← H.emb.map_inf cQ cE, compl.inf_eq_bot]) (by simp [← H.emb.map_sup cQ cE, compl.sup_eq_top]))
    (On.indep_compl (H.emb.on cΓ oΓ) (H.emb.on cQ ((On _).packBase oΦ))) (On.indep_compl (H.emb.on cΓ oΓ) (H.emb.on cE oE))
  have cP := v.const.pack c cΓ
  have h₄ : tiltHt μ (H.emb (unpack Φ (pack Φ (v.Γ T B)))) ≤ tiltHt μ (H.emb (pack Φ (v.Γ T B))) := Theta.tiltHt_le_of_size μ0.le fun z => by
    rw [unpack, H.emb.map_map _ (v.const.inf c (v.const.comap cP)), H.emb.map_inf c (v.const.comap cP), H.emb.map_comap _ cP, inf_comm]
    exact ((z.comap _).inf_neutral n).map _
  rw [p.packs.unpack_pack, H.emb.map_inf cΓ (v.const.pow cQ), H.emb.map_pow cQ, h₃, H.emb.rk_eq cQ,
    f.whole.Γ_pack p c x.1 oT oΦT i (On.indep_compl oΓ oΦ)] at h₄
  rw [p.packs.pack_inf_base] at h₂
  have n0 : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  grw [h₁, H.gauge_le μ0.le (h₂.le μ μ0.le), p.rk_base, inv_mul_le_iff₀ n0] at h₄
  grw [h₄, ← small]
  exact le_of_eq (by field_simp; ring)

namespace View
variable {φ : Flow v} (h : View φ)

noncomputable def after (p : 0 < t) : v.Hom h.var (.ofEquiv (.refl G) t p) :=
  ⟨h.hom.emb.comp (φ.emb t) fun _ _ _ => (φ.hom p).field, fun c => h.hom.const (φ.const p c), fun w =>
    let ⟨T, m, w, o⟩ := v.wide w; let ⟨T', m', k⟩ := h.exists_frame p ⟨m, o⟩; ⟨T, ⟨m, o⟩, T', m', w, k⟩⟩

@[simp] theorem after_apply (p : 0 < t) : (h.after p).emb B = h.hom.emb (φ.emb t B) := rfl

omit [IsRich Ω] in
theorem exists_neutral : ∃ k ≤ neutralConstants h.height, k.Rich :=
  ⟨(h.hom.emb.restrict (φ.le_const.trans v.const_le)).range, fun _ _ _ ⟨_, x, e⟩ => e ▸ ⟨h.hom.const (φ.le_const x), h.neutral x⟩, φ.rich.range _⟩

namespace Takes
variable {h} {p : 0 < t} {T' : Frame h.field G h.Pt} (k : h.Takes p T T')
include k

theorem moved (m : T ∈ v.frames) (g) : h.Takes p (T.move g) (T'.move g) := ⟨h.var.move_mem k.1 g, k.2.move (σ := (h.after p).emb) (v.field_K m) g⟩

omit [IsRich Ω] in
theorem whole (m : Whole v w T) : Whole h.var (t * w) T' := ⟨k.1, by simp [k.2.width, m.width], by simp [← k.2.K_zero, m.top]⟩

theorem exists_disjoint (m : T ∈ v.frames) {R : Set Site} (c : R.Countable) (d : Disjoint R T.sites) : ∃ g, h.Takes p T (T'.move g) ∧ Disjoint R (T'.move g).sites :=
  let ⟨g, f, d⟩ := exists_perm_disjoint T.countable T'.countable c d; ⟨g, Roch.move_eq f ▸ k.moved m g, d⟩

theorem follows (f : Follows v 1 m δ α A T) (a : v.field A) (l : δ ≤ ε) : ∃ g, Follows h.var t m ε (t • α) (h.hom.emb (φ.emb t A)) (T'.move g) := by
  obtain ⟨x, m0, two, U, y, dU, oA, R, c, e, s⟩ := f
  obtain ⟨g, k, d⟩ := k.exists_disjoint x.mem U.countable dU
  obtain ⟨S, lS, cS, oS⟩ := On.exists_countable oA
  obtain ⟨U', mem, maps⟩ := h.exists_frame p y.mem
  obtain ⟨g', k', d'⟩ := Takes.exists_disjoint ⟨mem, maps⟩ y.mem ((T'.move g).countable.union cS)
    (Set.disjoint_union_left.2 ⟨d.symm, Set.subset_compl_iff_disjoint_right.1 lS⟩)
  have fK := v.field_K y.mem α
  have K := k'.2.K α
  rw [Set.disjoint_union_left] at d'
  simp only [level_profile, ← h.after_apply p] at K ⊢
  refine ⟨g, mul_one t ▸ k.whole x, m0, by rwa [(h.after p).emb.rk_eq a], _, mul_one t ▸ k'.whole y, d'.1.symm, (h.after p).emb.on a (On.compl oS d'.2.symm),
    _, (h.after p).const c, le_trans ?_ l, le_trans ?_ l⟩
  · rwa [← K, (h.after p).Γ_eq x.mem k.1 k.2 ⟨fK, On.compl (U.on_K _) dU.symm⟩ (On.compl (U.on_K _) d.symm),
      (h.after p).emb.exc_apply_apply (v.const_le (v.const_Γ ..)) (v.const_le c)]
  · rwa [← K, ← (h.after p).emb.map_sup a fK, (h.after p).emb.exc_apply_apply (v.const_le c) (v.field.sup a fK)]

end Takes
end View
end Grand.Base
