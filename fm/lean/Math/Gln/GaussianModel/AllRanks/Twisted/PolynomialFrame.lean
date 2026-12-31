import Gln.GaussianModel.AllRanks.Twisted.FarCrossRatioValues
import Gln.GaussianModel.AllRanks.Twisted.MarkChoice
import Gln.GaussianModel.AllRanks.Twisted.Conjugation
import Gln.GaussianModel.AllRanks.Twisted.PolynomialDiagonals

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function Values
open GaussianFoundations.Integers (constants)

variable {k E L : Lin} [Tensor k] [Tensor E] [World L] {ι : Type} [Finite ι] {R O : Set Site} {j : SitedFieldEmbedding k E} {e : SitedFieldEmbedding k L}

theorem val_down {N : k.Sub Unit} (c : Cancel R ⊥ N) {y : Point E L} (ov : y.Over j e) {X : E.Sub ι} (o : On c.newᶜ X) (l : X ≤ (j N).pow ι) :
    y ((mapCancel c j).down X) = (mapCancel c e).down (y X) := by
  refine eq_of_le_of_rk_le ?_ ?_
  · rw [down_eq_preimage, down_eq_preimage, j.map_graph, e.map_graph, ← y.map_left]; exact ov.toPPoint.preimage_le (c.along ι) trivial
  · rw [Cancel.rk_down_of_le _ (by simpa using y.on o) (by simp) (by simpa [ov.1] using y.mono l), y.rk_eq, y.rk_eq, Cancel.rk_down_of_le _ (by simpa) (by simp) l]
    simp

variable [Tame L] {G : HaarGroup} [Points G G] {C : Curve L G G} {T T' U U₀ : Frame L G G} {w δ η r s : ℝ}

theorem Whole.exists_auto (t : Whole C w T) (t' : Whole C w T') (c : R.Countable) (o : ∀ ψ, On R (T.K ψ) ∧ On R (T'.K ψ)) (spare : O.Infinite) (d : Disjoint R O)
    (ψ) (S : Finset (Profile G)) (p : 0 < δ) : ∃ τ : Auto L, On (R ∪ O) τ.1.graph ∧ τ • T.K ψ = T'.K ψ ∧ ∀ χ ∈ S, dist (τ • T.K χ) (T'.K χ) ≤ δ := by
  classical
  obtain ⟨a, near⟩ : ∃ a : Auto L, ∀ χ ∈ insert ψ S, dist (a • T.K χ) (T'.K χ) ≤ δ / 2 := by
    obtain ⟨A, Q, Q', Θ, -, dj, oQ, oQ', -, n, -, iso, h⟩ := (C.isCopy t.mem t'.mem (t'.width.trans t.width.symm)).exists_iso (t.width ▸ t.pos)
      (fun χ : (insert ψ S : Finset _) => χ.1) (show 0 < δ / 4 by positivity) c
    replace dj := dj.mono_left Set.subset_union_right
    rw [t.top, t'.top, top_inf_eq, top_inf_eq] at iso
    obtain ⟨a, -, -, l⟩ := exists_extends (R := Θ) rich_top trivial Set.countable_empty (by simp)
    rw [iso.kernel, iso.slack, rk_bot, add_zero] at l
    have im {X} (le : X ≤ Q) : Θ.relImage X = a • X := eq_of_le_of_rk_le (relImage_mono (excess_eq_zero₂.1 (l.antisymm (exc_nonneg ..))) le_rfl)
      (by simp [iso.rk_relImage, inf_eq_left.2 le])
    obtain ⟨τ, -, f⟩ := exists_events_eq a n.1 c c (On.compl oQ dj) (by rw [← im le_rfl, iso.relImage_source]; exact On.compl oQ' dj)
    refine ⟨τ, fun χ m => le_of_mul_le_mul_left ?_ ((rk_nonneg Q).lt_of_ne' (by simpa using n.1))⟩
    have f := f (o χ).1 (o χ).2; have h := (excess_mono₃ le_rfl inf_le_left).trans ((excess_le_dist₂ ..).trans (h ⟨χ, m⟩))
    rw [pow_unit] at f; rw [im inf_le_right, ← f] at h; rw [dist_eq_two_mul_excess, Auto.rk_smul, t.rk_K, t'.rk_K]; linarith
  obtain ⟨b, -, -, eb, l⟩ := exists_smul_eq (X := a • T.K ψ) (Y := T'.K ψ) rich_top trivial trivial (by rw [Auto.rk_smul, t.rk_K, t'.rk_K]) Set.countable_empty
    (by simp) (by simp)
  obtain ⟨B, cB, oB⟩ := Twisted.exists_sites (b * a).1.graph
  obtain ⟨g, f, into⟩ := Copying.exists_into (Ω := L) c cB spare d
  have fix {X : L.Sub Unit} : On R X → perm g X = X := fun ⟨_, l, _, k⟩ => k g fun s m => f s (l m)
  have eq (χ) : dist (Auto.copy g (b * a) • T.K χ) (T'.K χ) = dist (b • a • T.K χ) (T'.K χ) := by
    rw [← (perm g).dist_eq (b • _), ← mul_smul, ← copy_smul, fix (o χ).1, fix (o χ).2]
  refine ⟨Auto.copy g (b * a), by rw [Auto.graph_copy]; exact (into oB).1, dist_eq_zero.1 (by rw [eq, eb, dist_self]), fun χ m => ?_⟩
  have := dist_smul_le_graph b 1 (a • T.K χ); rw [one_smul] at this
  rw [eq]; linarith [dist_triangle (b • a • T.K χ) (a • T.K χ) (T'.K χ), near χ (by simp [m]), near ψ (by simp)]

omit [Tame L] in
theorem smul_swap {J : Type} [Fintype J] (D : J → L.Sub Unit) {s : J → Auto L} {a : Auto L} (h : ∀ j, Commute a (s j)) : a • swap D s = swap (a • D ·) s :=
  rel_ext fun x y => by simp only [Auto.rel_smul, rel_swap, Auto.mem_smul, smul_sub, ← mul_smul, (h _).inv_left.eq]

namespace ShearData
variable [Waves G] {V : Set G} {A : Curve k G G} {q : Quad G} (P : ShearData V A q η) {B : Profile G}

structure PolynomialFramePair (C : Curve L G G) (T U : Frame L G G) (B : Profile G) (r s : ℝ) : Prop where
  whole : Whole C q.width T
  neutral : Neutral (T.K q.ψ)
  sites : T.sites ⊆ P.T.sites
  spare : ∃ R O : Set Site, R ∪ O = P.T.sites ∧ O.Infinite ∧ Disjoint R O ∧ ∀ ψ, On R (T.K ψ) ∧ On R (P.T.K ψ)
  thin : Whole C P.D.ε U
  apart : Disjoint P.sites U.sites
  kernel_bound_cost : ∀ χ ≤ P.D.ε • B, cost (U.K χ) ≤ r
  inter_bound_cost : ∀ χ ≤ P.D.ε • B, χ.mass ≤ P.D.ε → cost (T.K q.ψ ⊓ T.D U χ) ≤ 2 * s * rk (T.K q.ψ) * (χ.mass / P.D.ε) + 4 * r
  nonneg : 0 ≤ s

variable {P}

theorem PolynomialFramePair.cost_eventually_diagonal_le (h : P.PolynomialFramePair C T U₀ B r s) (bd : P.Bounds B r) (pl : Plain V C) : ∀ᶠ ξ in cocompact G, ∀ (Z : PhaseProfile G → L.Sub Unit) (U),
    Like C P.D.ε P.D.S₂ P.D.δ₂ (P.D.ε • ·.profileAtFrequency ξ) Z → (∀ χ ∈ P.D.S₂, On P.sitesᶜ (Z χ) ∧ cost (Z χ) ≤ r) → Whole C P.D.ε U → Disjoint P.sites U.sites →
      (∀ χ ∈ P.D.S₁, dist (U.K (P.D.ε • χ.profileAtFrequency ξ)) (Z χ) ≤ 3 * P.D.δ₁) →
        ∑ i, cost (T.K q.ψ ⊓ T.D U (P.D.ε • (P.D.A i).profileAtFrequency ξ)) ≤ 2 * s * rk (T.K q.ψ) + 7 * P.δ := by
  obtain ⟨𝒢, m, link⟩ := P.D.links
  filter_upwards [m, P.D.rigid, P.D.cells.parts] with ξ m rigid parts Z U like hZ u d near
  have sm {χ : Profile G} (l : χ ≤ B) : P.D.ε • χ ≤ P.D.ε • B := fun v => mul_le_mul_of_nonneg_left (l v) (by simp)
  obtain ⟨a, ca, na⟩ := link pl (.const _ (.id L)) P.D.ε r (fun χ => U₀.K (P.D.ε • χ.profileAtFrequency ξ)) Z (fun _ => ξ) trivial
    (.of_forall fun _ => ⟨m, ⟨U₀, h.thin, fun _ _ => (dist_self _).trans_le P.D.δ₂_pos.le⟩, like⟩) fun χ m => ⟨h.kernel_bound_cost _ (sm (bd.thin χ m ξ)), (hZ χ m).2⟩
  obtain ⟨g, og, eg⟩ := exists_copy_dist (I := P.D.S₁) P.countable (fun χ => On.compl (U₀.on_K (P.D.ε • χ.1.profileAtFrequency ξ)) h.apart) (fun χ => (hZ χ (P.D.subset χ.2)).1) a
  obtain ⟨U', u', d', eU⟩ := h.thin.exists_smul_off pl.full _ og h.apart
  have sub : T.sites ⊆ P.sites := h.sites.trans Set.subset_union_left
  have k := rigid pl h.whole u u' (d.mono_left sub) (d'.mono_left sub) fun χ m =>
    (dist_triangle_right ..).trans ((add_le_add (near χ m) (eU _ ▸ (eg ⟨χ, m⟩).trans_le (na χ m))).trans (by linarith [P.D.δ₂_pos, P.D.δ₂_le]))
  have one (i) : cost (T.K q.ψ ⊓ T.D U (P.D.ε • (P.D.A i).profileAtFrequency ξ)) ≤ 2 * s * rk (T.K q.ψ) / P.D.ε * (P.D.ε • (P.D.A i).profileAtFrequency ξ).mass + 6 * P.D.δ₁ +
      dist (T.D U (P.D.ε • (P.D.A i).profileAtFrequency ξ)) (T.D U' (P.D.ε • (P.D.A i).profileAtFrequency ξ)) := by
    have fix (X) := (Auto.smul_of_off og (On.mono (T.on_K X) sub)).symm
    grw [cost_complexity_le_add_dist _ (T.K q.ψ ⊓ T.D U' (P.D.ε • (P.D.A i).profileAtFrequency ξ)), dist_inf_inf, dist_self, zero_add]; gcongr
    conv_lhs => rw [smul_D _ fix eU, fix, ← Auto.smul_inf]
    grw [cost_complexity_smul_le, cost_sizeBound_graph_copy, h.inter_bound_cost _ (sm (bd.parts i ξ)) ((Divisor.mass_mono (parts.le i)).trans P.D.mass.le)]
    linear_combination ca + bd.price + 4 * (bd.le + P.D.δ₂_le)
  have := h.nonneg; have := rk_nonneg (T.K q.ψ); have z := P.D.ε_pos
  grw [Finset.sum_le_sum fun i _ => one i, Finset.sum_add_distrib, Finset.sum_add_distrib, k, ← Finset.mul_sum,
    show ∑ i, (P.D.ε • (P.D.A i).profileAtFrequency ξ).mass ≤ _ from parts.sum_le, P.D.mass, div_mul_cancel₀ _ z.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [P.D.card_le]

theorem PolynomialFramePair.exists_values (h : P.PolynomialFramePair C T U₀ B r s) (bd : P.Bounds B r) (ab : LiesOver V A e C) (x : Values E L (cocompact G)) (ov : ∀ ξ, (x.val ξ).Over j e)
    (nd : (P.dials.map e).fst.In Neutral) {Z : PhaseProfile G → E.Sub Unit} {Y : PhaseProfile G → P.J → E.Sub Unit} {S ρ} (ρ₀ : 0 < ρ) (oY : ∀ a i, On P.dials.S₁ᶜ (Y (P.B a) i))
    (oZ : ∀ χ ∈ P.D.S₂, On P.sitesᶜ (Z χ))
    (hZ : ∀ᶠ ξ in cocompact G, Like C P.D.ε P.D.S₂ P.D.δ₂ (P.D.ε • ·.profileAtFrequency ξ) (x.val ξ <| Z ·) ∧ ∀ χ ∈ P.D.S₂, cost (x.val ξ (Z χ)) ≤ r)
    (gl : ∀ᶠ ξ in cocompact G, P.D.Glued C P.sites (nearby C q.width P.sites (P.T.map e) S ρ) ξ (x.val ξ <| Z ·) (x.val ξ <| Y · ·))
    (small : 6000 * η ≤ δ * rk (P.T.K q.ψ)) : ∃ 𝒢 ∈ cocompact G, ∀ b ∈ 𝒢, rk (P.T.K q.ψ) ≤ rk (P.ratio j Y b) + 5018 * η ∧
      ∀ (R : Set Site) (c : Cancel P.T.sites ⊥ (P.T.K q.ψ)), R.Countable → On R (P.ratio j Y b) → Disjoint R c.new → ∃ τ : Auto L, ∀ ξ ∈ 𝒢,
        P.Balanced (δ * rk (P.T.K q.ψ)) (ξ * b) → ∀ a, Presents (constants L) δ (P.model e T (ξ * b)) a → ∃ n : Auto L,
          cost n.1.graph ≤ 2600 * (s + δ) + 200 * δ ∧ dist (n • a.1.graph) (τ • x.val ξ ((mapCancel c j).down (P.ratio j Y b))) ≤ 2600 * δ := by
  classical
  have p := P.δ_pos; have le := P.δ_le; have t₀ := ab.whole P.whole
  have δ₀ : 0 < δ := pos_of_mul_pos_left (by linarith) (rk_nonneg (P.T.K q.ψ))
  obtain ⟨𝒢, m𝒢, room⟩ := P.exists_room
  refine ⟨_, inter_mem m𝒢 (gl.and (hZ.and (P.D.cells.parts.and (h.cost_eventually_diagonal_le bd ab.toPlain)))), fun b ⟨mb, _⟩ => ?_⟩
  have far : ∀ᶠ ξ in cocompact G, P.Room ξ b ∧ ∃ g, P.Seen (C := C) e (P.T.map e) ξ (x.val ξ <| Y · ·) g := by
    filter_upwards [m𝒢, gl, P.D.cells.parts] with ξ m ⟨U, u, d, _, k⟩ parts
    exact ⟨room ξ m b mb, (P.exists_seen e ab.toPlain t₀ le_rfl u d parts (Y := (x.val ξ <| Y · ·)) (fun a i => (x.val ξ).on (oY a i)) fun a =>
      k _ ⟨t₀, Set.subset_union_left, by simp [ρ₀.le]⟩ _ (P.mem_B a)).imp fun _ => And.left⟩
  have rank : rk (P.T.K q.ψ) ≤ rk (P.ratio j Y b) + 5018 * η := by
    obtain ⟨ξ, ⟨r, g, s⟩, bal⟩ := (far.and (P.eventually_balanced p b)).exists
    linarith [(P.dist_ratio x ov oY far s (by simp [Agrees, p.le]) r bal).2]
  refine ⟨rank, fun R c cR oR dR => ?_⟩
  obtain ⟨R₀, O, eq, inf, dj, o⟩ := h.spare
  obtain ⟨S', l, mem⟩ := ((eventually_ge_atTop S).and (P.S.eventually_all.2 fun χ _ => eventually_all.2 fun i =>
    eventually_finset_mem_atTop ((χ.turn (P.θ i)).profileAtFrequency b))).exists
  obtain ⟨τ, oτ, eτ, nτ⟩ := h.whole.exists_auto t₀ (P.T.countable.mono (eq ▸ Set.subset_union_left)) (fun ψ => ⟨(o ψ).1, e.on (o ψ).2⟩) inf dj q.ψ S' (lt_min ρ₀ p)
  rw [eq] at oτ
  obtain ⟨T₁, t₁, s₁, e₁⟩ := h.whole.exists_smul ab.full τ P.T.countable oτ h.sites
  have rP : rk (T.K q.ψ) = rk (P.T.K q.ψ) := (h.whole.rk_K _).trans (P.whole.rk_K _).symm
  have z : 0 < rk (P.T.K q.ψ) := by simpa only [rk_bot, sub_zero] using c.pos
  obtain ⟨c', nc, dc⟩ := (Tame.rich (L := L)).exists_cancel (Tame.old ⊥) h.neutral (bot_lt_iff_ne_bot.2 fun e => by simp [← rP, e] at z) T.countable (Class.bot _)
    (T.on_K _) (P.T.countable.union cR)
  obtain ⟨σ, -, hσ⟩ := exists_rescale rich_top (mapCancel c e) c' ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ τ⁻¹ cR (P.T.countable.union cR) (by simpa) dc.symm
  replace eτ : τ⁻¹ • e (P.T.K q.ψ) = T.K q.ψ := inv_smul_eq_iff.2 eτ.symm
  refine ⟨σ, fun ξ ⟨m, ⟨U, u, d, thin, k⟩, ⟨like, cZ⟩, parts, co⟩ bal a ⟨a₁, Q, pr⟩ => ?_⟩
  obtain ⟨g, seen, sw⟩ := P.exists_seen e ab.toPlain t₁ s₁.le u d parts (Y := (x.val ξ <| Y · ·)) (fun a i => (x.val ξ).on (oY a i)) fun a =>
    k _ ⟨t₁, s₁ ▸ Set.subset_union_left, fun ψ m => e₁ ψ ▸ (nτ ψ (l m)).trans (min_le_left ..)⟩ _ (P.mem_B a)
  have near := (P.dist_ratio x ov oY far seen (fun χ m i => e₁ _ ▸ (nτ _ (mem χ m i)).trans (min_le_right ..)) (room ξ m b mb) bal).1
  have oτ' := On.compl oτ P.apart.symm
  rw [show P.model e T₁ (ξ * b) = τ • P.model e T (ξ * b) by simp only [model, smul_mix (P.dials.map e).on_Q oτ', Quad.cross, smul_cross, e₁]] at near
  have oX := (x.val ξ).on oR
  have oX' : On (P.T.sites ∪ R) (τ⁻¹ • x.val ξ (P.ratio j Y b)) := Auto.smul_mem (On.inl (Auto.inv_mem oτ)) (On.inr oX)
  have lX : x.val ξ (P.ratio j Y b) ≤ (e (P.T.K q.ψ)).pow _ := by simpa [(ov ξ).1] using (x.val ξ).mono (show P.ratio j Y b ≤ _ from cross_le)
  have lX' := Auto.smul_mono τ⁻¹ lX; rw [Auto.smul_pow, eτ] at lX'
  have key : σ • (mapCancel c e).down (x.val ξ (P.ratio j Y b)) = c'.down (τ⁻¹ • x.val ξ (P.ratio j Y b)) := by
    have := hσ oX oX'; rw [inf_eq_left.2 lX, inf_eq_left.2 lX', eτ, excess_self₃, dist_self, e.rk_eq] at this
    refine eq_of_le_of_rk_le (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_mul_le_mul_left (by linarith only [this]) z))) ?_
    rw [Auto.rk_smul, Cancel.rk_down_of_le _ (On.compl oX' dc) (by simp) lX', Cancel.rk_down_of_le _ (On.compl oX (by simpa using dR.symm)) (by simp) lX]
    simp only [Auto.rk_smul, rP, e.rk_eq, le_rfl]
  rw [val_down c (ov ξ) (On.compl oR dR.symm) cross_le, key]
  have := h.nonneg
  refine (Presents.exists_conj (δ := 13 * δ) (s := 2 * s + δ) (n := τ⁻¹ * g * τ) (V' := T.K q.ψ) ⟨a₁, Q, pr.1, pr.2.1, pr.2.2.1, pr.2.2.2.1, pr.2.2.2.2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [δ₀]) (rk_nonneg _))⟩ c' nc (On.compl oX' dc) ((Partition.mix_le_iff' _).2 fun _ => inf_le_left.trans cross_le) lX' ?_
    (by rw [Auto.rk_smul, (x.val ξ).rk_eq, rP]; linarith only [rank, small, le, p]) ?_).imp fun n k => ⟨by linarith only [k.1, this], by linarith only [k.2]⟩
  · rw [mul_smul, mul_smul, dist_smul, rP]; linarith only [near, small, le, p]
  have e₂ (ψ) : T.K ψ = τ⁻¹ • T₁.K ψ := by rw [e₁, inv_smul_smul]
  rw [← dist_smul τ⁻¹, smul_swap _ fun i => Auto.commute (On.indep_compl (On.inl ((P.dials.map e).on_fst.2 i)) (Auto.inv_mem oτ')).symm,
    Auto.smul_graph, inv_inv] at sw
  simp only [← smul_D τ⁻¹ e₂ fun ψ => (Auto.smul_of_on (Auto.inv_mem oτ) (On.compl (U.on_K ψ) (d.mono_left Set.subset_union_left))).symm] at sw
  have fx := seen.fix q.ψ; rw [← dist_smul τ⁻¹, ← e₂, e₁, ← mul_smul, ← mul_smul] at fx
  grw [cost_sizeBound_part_le_sum_add_dist_swap (fun i => T.D U (P.D.ε • (P.D.A i).profileAtFrequency ξ)) h.neutral nd.2 fun i => Auto.smul_of_on (On.inl ((P.dials.map e).on_fst.2 i)) (P.off_K h.sites _),
    sw, fx, co _ U like (fun χ m => ⟨(x.val ξ).on (oZ χ m), cZ χ m⟩) u d thin, rP]
  linarith only [small, le, p]

end ShearData
end Grand.Twisted
