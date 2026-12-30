import Gln.GaussianModel.AllRanks.Base.Thick
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.MaassForms.RichFields.HallStatement
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {k F : SubField Ω} {A B N Q : Ω.Sub Unit} {Λ t ε : ℝ} {S : Set Site}

theorem pow_unit {L : Lin} (X : L.Sub Unit) : X.pow Unit = X := by simp

noncomputable def pairHull (k : SubField Ω) (Λ : ℝ) (A B : Ω.Sub Unit) : ℝ := (sys ⊤ A * sys ⊤ B).raw k Λ

theorem pairHull_eq : Indep A B → pairHull k Λ A B = rawHull k Λ ⊤ (A ⊔ B) := fun ⟨_, a, b⟩ => by
  rw [pairHull, sys_mul (Class.top _) a (Class.top _) b, Sys.raw_sys_eq_unnormalisedHull, top_inf_eq]

@[simp] theorem pairHull_perm_left (g) : pairHull k Λ (perm g A) B = pairHull k Λ A B := by rw [pairHull, pairHull, ← sys_perm g ⊤ A]; simp
@[simp] theorem pairHull_perm_right (g) : pairHull k Λ A (perm g B) = pairHull k Λ A B := by rw [pairHull, pairHull, ← sys_perm g ⊤ B]; simp

theorem inf_sup_off (n : On S N) (a : On S A) (b : On Sᶜ B) : N ⊓ (A ⊔ B) = N ⊓ A ⊔ N ⊓ B := by simpa using kernel_inf_sup n a (Class.top _) b

theorem down_mul (c : Cancel S ⊥ N) (a : On S A) (b : On (S ∪ c.new)ᶜ B) : c.down (A ⊔ B) = c.down A ⊔ B := by
  have b' : On Sᶜ B := On.mono b (by simp)
  have e (X : Ω.Sub Unit) : c.down (N ⊓ X) = c.down X := by simpa [inf_comm] using c.down_inf_source X
  rw [← e, inf_sup_off c.on_top a b', c.down_sup (c.off_new ((On S).inf c.on_top a)) ((On _).inf (c.off_new c.on_top) (On.mono b (by simp))) (by simp), e, e,
    c.down_off b]

theorem exists_cancel_map (c : Cancel S ⊥ N) (σ : PartialFieldEmb F Ω') (h : c.In k.toClass) (l : k ≤ F) (n : F N) {k' : Class Ω'}
    (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → k' (σ X)) :
    ∃ c' : Cancel S ⊥ (σ N), c'.In k' ∧ c'.new = c.new ∧ ∀ X : Ω.Sub Unit, F X → c'.down (σ X) = σ (c.down X) :=
  ⟨c.transport σ.toPHom 1 (h.mono l) (Class.bot _) n (fun x o => by simpa using σ.on x o) (by simp) σ.map_bot rfl,
    ⟨(σ.graph_onMap (l h.1) ▸ m h.1 : k' (σ.onMap c.ψ).graph), m h.2⟩, by simp, fun _ x => c.transport_down _ _ _ _ _ _ _ _ _ x⟩

variable [Complete Ω] [Complete Ω']

theorem exists_cancelled {K : Ω.Sub ι} (r : k.Rich) (q : k Q) (n : Q ≠ ⊥) (s : S.Countable) (o : On Sᶜ Q) (x : k K) (l : K ≤ Q.pow ι) :
    ∃ K', k K' ∧ ∀ Z, On S Z → exc K' Z * rk Q = exc K Z := by
  obtain ⟨T, d, t, o⟩ := On.exists_countable o
  obtain ⟨U, u, oK⟩ := exists_on K
  obtain ⟨c, m, e⟩ := r.exists_cancel (Class.bot _) q n.bot_lt t (Class.bot _) o (s.union u)
  refine ⟨c.down K, m.down (Class.bot _) x, fun Z z => ?_⟩
  rw [c.excess_down_left_eq_div (On.mono oK (by grind)) (On.mono z (by grind))]
  simp [l, n]

theorem rawHull_pack_le {Φ : Ω.Sub (ι ⊕ Unit)} {N A : Ω.Sub ι} (p : IsPacking Φ) (m : k Φ) (n : k N) (i : Indep N Φ) (j : Indep A Φ) (l : 0 ≤ Λ) :
    rawHull k Λ (pack Φ N) (pack Φ A) ≤ rawHull k Λ N A / Nat.card ι := by
  have h := isMinimiser n l A
  have o := indep_minimiser (k := k) l i j
  grw [rawHull_le l (k.pack m h.mem), p.excess_pack_eq_div_card i o, p.excess_pack_eq_div_card o j, h.eq, add_div, mul_div]

theorem rawHull_pack {Φ : Ω.Sub (ι ⊕ Unit)} {A : Ω.Sub ι} (r : k.Rich) (p : IsPacking Φ) (m : k Φ) (i : Indep A Φ) (l : 0 ≤ Λ) :
    rawHull k Λ ⊤ (pack Φ A) = rawHull k Λ ⊤ A / Nat.card ι := by
  refine (p.packs.pack_top ▸ rawHull_pack_le p m (Class.top _) (by simp) i l).antisymm (le_rawHull fun K x => ?_)
  obtain ⟨S, T, s, -, d, oA, oΦ⟩ := i.exists_countable
  obtain ⟨K', x', e⟩ := exists_cancelled r (k.packBase m) p.base_ne_bot s ((On _).packBase (On.compl oΦ d)) (k.unpack m x) (p.packs.unpack_le K)
  have a := e ⊥ (Class.bot _)
  have b := (e A oA).trans_le (excess_mono₃ le_rfl (p.packs.unpack_pack A ▸ inf_le_left : unpack Φ (pack Φ A) ≤ A))
  have c := rawHull_le (N := ⊤) (A := A) l x'
  have := p.nonempty
  rw [excess_bot₂, excess_bot₂, p.packs.rk_unpack, p.rk_base] at a
  rw [p.packs.exc_unpack_unpack, p.rk_base] at b
  simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at c ⊢
  linear_combination (Nat.card ι : ℝ)⁻¹ * c - a + Λ * b + mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne' : (Nat.card ι : ℝ) ≠ 0)

theorem rawHull_down (r : k.Rich) (s : S.Countable) (c : Cancel S ⊥ N) (m : c.In k.toClass) (n : k N) (o : On c.newᶜ A) (l : 0 ≤ Λ) :
    rawHull k Λ ⊤ (c.down A) = rawHull k Λ N A / rk N := by
  have e := c.scale
  rw [rk_bot, sub_zero] at e
  refine le_antisymm ?_ (le_rawHull fun K x => ?_)
  · have h := isMinimiser n l A
    have oK := on_minimiser (k := k) l (c.off_new c.on_top) o
    grw [rawHull_le l (m.down (Class.bot _) h.mem), c.excess_down_right_eq_div (Class.top _) oK, c.excess_down_le oK o, h.eq]
    simp [add_div, mul_div]
  have : NeZero c.n := ⟨fun z => by simp [z] at e⟩
  obtain ⟨U, u, oA⟩ := exists_on A
  obtain ⟨Φ, p, mΦ⟩ := r.packings (Fin c.n)
  obtain ⟨g, oΦ⟩ := exists_on_compl ((s.union c.countable).union u) Φ
  have i : Indep (N ⊓ c.Q) (perm g Φ) := On.indep_compl (On.inl ((On _).inf (On.inl c.on_top) (On.inr c.on_Q))) oΦ
  have j : Indep A (perm g Φ) := On.indep_compl (On.inr oA) oΦ
  have h := rawHull_pack_le (N := (N ⊓ c.Q).pow _) (A := A.pow _) (p.perm g) (k.perm_mem g mΦ) (k.pow (k.inf n m.2)) ((Apart _).pow i) ((Apart _).pow j) l
  rw [(p.perm g).packs.pack_pow i.symm, (p.perm g).packs.pack_pow j.symm, pow_unit, pow_unit,
    unnormalisedHull_inf_const r l n m.2 (c.off_new c.on_top) o (by simpa using c.on_Q), le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos _))] at h
  have iso : GraphIso c.ψ.graph ⊥ ⊤ ⊥ ((N ⊓ c.Q).pow _) := by
    have a := c.injective
    have b := c.range
    simp only [show (⊥ : Ω.Sub Unit).pow (Fin c.n) = ⊥ by simp, sup_bot_eq, bot_sup_eq] at a b
    constructor <;> ext x
    · simpa using mem_map_fst.2 ⟨c.ψ x, by simp⟩
    · rw [mem_comap_inl]; simpa using congr(x ∈ $a)
    · rw [mem_map_snd, ← b]; simp
    · rw [mem_comap_inr]; simp [eq_comm]
  have le : c.ψ.graph.relImage (c.down A) ≤ A.pow _ := fun y h => by
    obtain ⟨x, m, rfl⟩ : ∃ x ∈ c.down A, c.ψ x = y := by simpa using h
    simpa using c.mem_down.1 m
  replace h := h.trans (rawHull_le l (k.relImage m.1 x))
  grw [← le, iso.excess_relImage le_top bot_le, ← iso.relImage_source, iso.excess_relImage le_top bot_le] at h
  rw [Nat.card_fin] at h
  rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left e]; linarith

theorem exists_better {K : Ω.Sub ι} {X : Ω'.Sub ι} (σ : PartialFieldEmb F Ω') (l : k ≤ F) (x : k K) (o : On Sᶜ X) (c : ℝ) :
    ∃ Y, k Y ∧ On Sᶜ Y ∧ rk (σ K ⊓ X) - c * rk X ≤ rk (K ⊓ Y) - c * rk Y := by
  obtain ⟨K, rfl⟩ := k.exists_incl x
  let j := σ.after k.incl fun _ _ X => l (k.incl_mem X)
  refine ⟨k.incl (Hall.crowd S c K), k.incl_mem _, k.incl.on Hall.crowd_off, (Hall.le_surplus o c (j K)).trans ?_⟩
  simp only [Hall.surplus, Hall.crowd_map, ← Hom.map_inf, Emb.rk_eq, le_rfl]

variable [IsRich Ω] [IsRich Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {C : Curve Ω G P} {C' : Curve Ω' G P'}
  {v : C.Var} {v' : C'.Var} {l : G.Level G} {T : Frame Ω G P}

omit [IsRich Ω] in
theorem rk_Γ_inf (m : T ∈ v.frames) (p : 0 ≤ T.width) (a : v.Subbundle₃ A) (b : v.const B) (oA : On T.sitesᶜ A) (oB : On T.sitesᶜ B) :
    rk (T.K 0) * rk (A ⊓ B) - rk (v.Γ T A ⊓ B) ∈ Set.Icc 0 (T.unit * v.ht A) := by
  have ⟨c, z⟩ := v.const_iff.1 b
  have i := v.Subbundle₃.inf a c
  have u := T.unit_pos
  rw [show v.Γ T A ⊓ B = v.Γ T (A ⊓ B) by rw [v.Γ_inf m ⟨a.1, oA⟩ ⟨c.1, oB⟩, v.Γ_const m b oB]; have := v.Γ_le T A; order,
    v.rk_Γ m ⟨i.1, (On _).inf oA oB⟩, T.rk_K_of_le (by simpa), Divisor.mass_zero]
  exact ⟨by linear_combination T.unit * (v.h0_le_add i.1 p + v.h0_of_nonpos (A ⊓ B) le_rfl),
    by linear_combination T.unit * (v.le_ht i T.width + v.ht_sup_inf a c + v.ht_nonneg (v.Subbundle₃.sup a c) + z)⟩

theorem exists_const_le (ρ : v.Hom v' l) (a : v.field A) (X : Ω'.Sub Unit) (x : v'.const X) (p : 0 < ε) (t : ℝ) :
    ∃ Y, v.const Y ∧ exc Y A - t * rk Y ≤ exc X (ρ.emb A) - t * rk X + 2 * ε := by
  obtain ⟨B, b, d⟩ := v.exists_subbundle_dist_lt₃ a p
  obtain ⟨S, s, oB, oX⟩ := Site.exists_large ((eventually_on B).and (eventually_on X))
  obtain ⟨T, m, T', m', w, k, dis⟩ : ∃ T ∈ v.frames, ∃ T' ∈ v'.frames, max 1 (v.ht B / ε) ≤ T.width ∧ l.Maps (ρ.emb ·) T v.pt T' v'.pt ∧
      Disjoint S (T.sites ∪ T'.sites) := by
    obtain ⟨T, m, T', m', w, k⟩ := ρ.wide (max 1 (v.ht B / ε))
    obtain ⟨g, d⟩ := Site.exists_disjoint (T.countable.union T'.countable) s
    exact ⟨_, v.move_mem m g, _, v'.move_mem m' g, w, k.move (v.field_K m) g, by simpa [Set.image_union] using d⟩
  rw [max_le_iff, div_le_iff₀ p] at w
  have w0 := one_pos.trans_le w.1
  have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 dis.symm
  obtain ⟨Y, y, oY, h⟩ := exists_better ρ.emb v.const_le (v.const_Γ T B) (On.compl oX dis.symm) (rk (T.K 0) * (1 - t))
  have h₁ := (rk_Γ_inf m w0.le b y (On.compl oB d₁) (On.mono oY (by simp))).1
  have h₂ := (rk_Γ_inf m' (k.width ▸ (mul_pos l.scale_pos w0).le) ((ρ.subbundle_emb_iff b.1).2 b) x (ρ.emb.on b.1 (On.compl oB d₂)) (On.compl oX d₂)).2
  rw [ρ.Γ_eq m m' k ⟨b.1, On.compl oB d₁⟩ (On.compl oB d₂), ← k.K_zero, ρ.emb.rk_eq (v.const_le (v.const_K_zero m)), ρ.ht_eq b.1, ← mul_assoc,
    ← k.unit (v.field_K m) w0] at h₂
  rw [T.rk_K_of_le (by simpa using w0.le), Divisor.mass_zero] at h h₁ h₂
  have u := T.unit_pos
  have : exc Y B - t * rk Y ≤ exc X (ρ.emb B) - t * rk X + ε := le_of_mul_le_mul_left (by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y, inf_comm X]; linear_combination h + h₁ + h₂ + T.unit * w.2) (mul_pos u w0)
  exact ⟨Y, y, by linarith [excess_triangle₄ Y B A, excess_triangle₄ X (ρ.emb A) (ρ.emb B), ρ.emb.exc_apply_apply a b.1, dist_eq_excess_add_excess A B]⟩

theorem rawHull_hom (ρ : v.Hom v' l) (n : v.const N) (a : v.field A) (p : 0 ≤ Λ) : rawHull v'.const Λ (ρ.emb N) (ρ.emb A) = rawHull v.const Λ N A := by
  have f := v.const_le n
  obtain one | one := le_total Λ 1
  · rw [unnormalisedHull_of_le_one n p one, unnormalisedHull_of_le_one (ρ.const n) p one, ρ.emb.exc_apply_apply f a]
  have q := one_pos.trans_le one
  refine (unnormalisedHull_point_le ρ.emb.toPPoint v.const_le (fun _ => ρ.const) f a p).antisymm
    (le_unnormalisedHull_of_le (ρ.const n) p fun X x (le : X ≤ ρ.emb N) => le_of_forall_pos_le_add fun ε z => ?_)
  obtain ⟨Y, y, h⟩ := exists_const_le ρ (v.field.inf f a) X x (half_pos (div_pos z q)) Λ⁻¹
  rw [ρ.emb.map_inf f a, Hulls.excess_inf_right_of_le₂ le, Hulls.excess_inf_eq_add₂] at h
  refine (rawHull_le p (v.const.inf y n)).trans (show _ ≤ exc (ρ.emb N) X + Λ * exc X (ρ.emb A) + ε from ?_)
  rw [excess_of_ge₂ le, excess_of_ge₂ inf_le_right, ρ.emb.rk_eq f]
  have := exc_nonneg Y N
  linear_combination Λ * h + exc Y N * one - excess_eq_rank_sub_rank_inf₂ Y N + (rk Y - rk X + ε) * mul_inv_cancel₀ q.ne'

end Grand.Base
