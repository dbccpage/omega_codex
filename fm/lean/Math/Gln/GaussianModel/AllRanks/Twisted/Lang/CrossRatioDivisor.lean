import Gln.GaussianModel.AllRanks.Twisted.Lang.GenericCell

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Mirror Filter Topology Theta
open Finset hiding mem_pow mem_inf
open scoped Pointwise
noncomputable section
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P I : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {α : Profile G} {r t δ ε : ℝ} {φ χ φ' χ' ω f s j j' jz jp Δ : Ω.Map Unit Unit} {E : Ω.Sub Unit} {b m m' : G → ℝ}

def Close (δ : ℝ) (φ χ : Ω.Map Unit Unit) : Prop := dist φ.graph χ.graph ≤ 2 * δ

namespace Close
protected theorem refl (φ : Ω.Map Unit Unit) : Close 0 φ φ := by simp [Close]
protected theorem symm (h : Close δ φ χ) : Close δ χ φ := (dist_comm ..).trans_le h
protected theorem trans (h : Close δ φ χ) (k : Close ε χ χ') : Close (δ + ε) φ χ' := (dist_triangle ..).trans ((add_le_add h k).trans_eq (mul_add ..).symm)
protected theorem mul (h : Close δ φ χ) (k : Close ε φ' χ') : Close (δ + ε) (φ * φ') (χ * χ') := by
  simpa only [Close, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, mul_add] using (dist_relComp ..).trans (add_le_add h k)
end Close

theorem exists_close (f : v.field φ.graph) (l : rk φ.ker ≤ δ) : ∃ a : Auto Ω, v.field a.1.graph ∧ Close δ φ a := by
  obtain ⟨a, m, b, d⟩ := v.rich_field.exists_bijective_near f
  refine ⟨.ofMap a b, m, Close.symm (d.trans ?_)⟩
  simpa [← relPreimage_bot, Lin.Map.ker, Lin.Map.preimage] using l

theorem rk_cross_le (X Y B B' : Ω.Sub Unit) : rk (cross X Y B B') ≤ rk Y + rk (X ⊓ B') + rk (Y ⊓ B) := by
  have a : (cross X Y B B').map .fst ≤ Y := map_le_iff.2 fun x m => by simpa using mem_pow.1 (cross_le m) (.inl ())
  rw [← rk_map_fst_add, ← relImage_bot]
  grw [a, cross, relImage_relComp, rk_relImage, relImage_bot, relation_inr_eq, relation_inr_eq, ← rk_nonneg (_ ⊓ (congruenceRel B X Y).comap _), inf_le_left (b := Lin.Sub.map _ _)]
  linarith

variable (v) in
def halves (b m : G → ℝ) (r δ : ℝ) : Set (Auto Ω) :=
  (small v r (2 * δ))⁻¹ * {a | IsSpread v b m (3 * δ) (4 * δ) a.1.graph} * small v r (2 * δ) * small v r (2 * δ)

namespace Graded
variable (g : Graded v)

structure IsPart (s Δ e : Ω.Map Unit Unit) (ψ ψ' : Profile G) (t δ : ℝ) : Prop where
  fibre : g.fibre e.graph
  commute : Commute s e ∧ Commute Δ e
  mass_eq : ψ.mass = ψ'.mass
  near : t - ψ.mass ∈ Set.Icc 0 δ
  zeros : g.polys (g.T.width - t) ≤ (Δ * e).preimage (g.T.K (ψ.about v.base))
  poles : g.polys (g.T.width - t) ≤ s.preimage (g.T.K (ψ'.about v.base))

def IsDiagonal (E : Ω.Sub Unit) (s Δ : Ω.Map Unit Unit) (b m : G → ℝ) (t δ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → Ω.Map Unit Unit) (ψ : I → Profile G) (ψ' : Profile G), (∀ x ∈ E, ∑ i, e i x = x) ∧ ∑ i, rk (e i).range = rk E ∧
    ∫ ξ, |∑ i, rk (e i).range / rk E * (ψ i ξ - ψ' ξ) - m ξ| ≤ δ ∧ ∀ i, g.IsPart s Δ (e i) (ψ i) ψ' t δ ∧ (e i).range ≤ E ∧ ∀ ξ, |ψ i ξ - ψ' ξ| ≤ b ξ

structure IsUnit (E : Ω.Sub Unit) (t : ℝ) (φ : Ω.Map Unit Unit) : Prop extends g.IsPoly t φ where
  mem : ∀ x ∈ E, φ x ∈ E
  injective : ∀ x ∈ E, φ x = 0 → x = 0

structure IsSide (E : Ω.Sub Unit) (ω f s j : Ω.Map Unit Unit) (b m : G → ℝ) (r t δ : ℝ) : Prop extends g.IsPoly r j where
  mem (x) : j x ∈ E
  commute : Commute s (j * f)
  factor : ∃ j₀ w n Δ, g.IsPoly r j₀ ∧ g.fibre w.graph ∧ (∀ x, j₀ x ∈ E) ∧ g.IsUnit E r n ∧ g.IsUnit E t Δ ∧ j * ω = w * j₀ ∧ j * f = Δ * n * j₀ ∧
    g.IsDiagonal E s Δ b m t δ

variable {g} [C.IsAdditive]

theorem IsDiagonal.isSpread (h : g.IsDiagonal E s Δ b m t δ) (p : g.IsPoly t s) (q : g.IsPoly t Δ) (pos : 0 < δ) :
    ∀ᶠ α in thin G, α.mass + t ≤ g.T.width → ∀ (J : g.Jets α E) R, dist (J.c.down (ratioRel (g.cell α) (g.polys α.mass ⊓ E) Δ s)) R ≤ ε →
      IsSpread v b m (3 * δ) ε R := by
  obtain ⟨I, _, e, ψ, ψ', one, sum, mean, h⟩ := h
  choose h le lb using h
  filter_upwards [eventually_all.2 fun i => hasDiv_link_wide (v := v) (h i).mass_eq pos] with α k l J R d
  have y i : g.fibre (e i).range := Class.HasMap.image (h i).fibre (Class.top _)
  have z := J.c.pos
  rw [rk_bot, sub_zero] at z
  have u := g.polys_mem J.le
  have r i : rk (J.c.down (e i).range) = rk (e i).range / rk E := by
    rw [J.c.rk_down (J.c.off_new (On.inr (y i).2)), pow_unit, inf_left_comm, inf_eq_left.2 (le i), pow_bot, excess_bot₂, rk_bot, sub_zero, J.rk_eq,
      g.rk_polys α.mass_nonneg J.le (y i), mul_div_mul_left _ _ (left_ne_zero_of_mul (J.rk_eq ▸ z.ne'))]
  refine ⟨I, _, fun i => J.c.down (e i).range, fun i => ⇑(ψ i) - ⇑ψ', fun i => J.c.down (ratioRel (g.cell α) (g.polys α.mass ⊓ (e i).range) Δ s), ?_,
    fun i => ⟨J.const.down (Class.bot _) (y i).1, fun x m => mem_pow.2 ?_, ?_, lb i⟩, by simp only [r, Pi.sub_apply]; exact mean.trans (by linarith only [pos]),
    le_of_eq_of_le (congrArg (dist · R) ?_) d⟩
  · simp only [r, ← sum_div, sum, div_self (right_ne_zero_of_mul (J.rk_eq ▸ z.ne'))]
  · rw [mem_iff_rel, rel_down] at m
    rintro (_ | _) <;> refine (mem_down_unit _).2 fun a => ?_
    exacts [(rel_ratioRel.1 (m a)).1.1.2, (rel_ratioRel.1 (m a)).1.2.2]
  · obtain ⟨U, m, w, n, o, f⟩ := g.sub l
    have c {φ} (p : g.IsPoly t φ) := HasDiv.of_const v.rational_base (Class.inf _ p.const (Class.comap (f := .fst) _ (Class.inf _ u.1 (y i).1)))
    have := (c p).relSymm.relComp (((k i U m (by convert (h i).near using 1; linarith)).inf_pow (y i).1
      (On.indep (link_mem (U.on_K _) (U.on_K _) (U.on_K _)) (y i).2 (o ▸ g.disjoint))).relComp (c q))
    refine ((HasDiv.move (by simpa only [neg_zero, zero_add, add_zero] using this) (dist_eq_zero.2 (rel_ext fun x x' => ?_)).le).down J.c J.const
      (J.on_ratioRel q p (y i))).mono ?_ ?_
    · have a x (m : x ∈ g.polys α.mass) (k : x ∈ (e i).range) : (Δ x ∈ g.T.K ((ψ i).about v.base) ∧ s x ∈ g.T.K (ψ'.about v.base)) ∧
          Δ x ∈ (e i).range ∧ s x ∈ (e i).range := by
        have w : g.polys α.mass ≤ g.polys (g.T.width - t) := g.mono (by linarith)
        obtain ⟨x, n, rfl⟩ := Lin.Map.mem_image.1 ((image_pow (On.indep (h i).fibre.2 u.2 g.disjoint.symm)).ge (mem_inf.2 ⟨k, mem_pow.2 fun _ => m⟩))
        exact ⟨⟨(Lin.Map.mem_preimage (f := Δ * e i)).1 ((h i).zeros (w (mem_pow.1 n ()))), Lin.Map.mem_preimage.1 ((h i).poles (w m))⟩,
          Lin.Map.mem_image.2 ⟨Δ x, trivial, congr($((h i).commute.2.eq) x).symm⟩, Lin.Map.mem_image.2 ⟨s x, trivial, congr($((h i).commute.1.eq) x).symm⟩⟩
      simp only [rel_relComp, rel_relSymm, rel_inf, Lin.Map.rel_graph, rel_comap_fst, rel_link, pow_eq_prod, rel_prod, rel_ratioRel, f, mem_inf]
      refine ⟨by grind, fun ⟨⟨m, m'⟩, k⟩ => ⟨_, ⟨_, ⟨rfl, m⟩, ?_⟩, rfl, m'⟩⟩
      have b := q.mem_polys m.1 l; have b' := p.mem_polys m'.1 l
      exact ⟨⟨⟨⟨(a x m.1 m.2).1.1, b⟩, (a x' m'.1 m'.2).1.2, b'⟩, k, sub_mem b b'⟩, (a x m.1 m.2).2.1, (a x' m'.1 m'.2).2.2⟩
    all_goals rw [div_le_iff₀ z, r, n, J.rk_eq]; have := right_ne_zero_of_mul (J.rk_eq ▸ z.ne'); exact le_of_eq (by (try rw [add_zero]); field_simp)
  have (A : Finset I) : (A.sup fun i => J.c.down (ratioRel (g.cell α) (g.polys α.mass ⊓ (e i).range) Δ s)) =
      J.c.down (A.sup fun i => ratioRel (g.cell α) (g.polys α.mass ⊓ (e i).range) Δ s) := by
    induction A using cons_induction with
    | empty => simp
    | cons i A _ k => rw [sup_cons, sup_cons, k, J.c.down_sup (J.on_ratioRel q p (y i)) (Class.finsetSup _ fun i _ => J.on_ratioRel q p (y i))
        (inf_le_left.trans (by rw [← pow_eq_prod]; gcongr; exact le i))]
  refine (this _).trans (congrArg _ (le_antisymm (Finset.sup_le fun i _ => inf_le_inf_right _ (by simp only [← pow_eq_prod]; gcongr; exact le i))
    (rel_le_iff.2 fun x x' m => ?_)))
  obtain ⟨⟨m, m'⟩, k⟩ := rel_ratioRel.1 m
  have : Sum.elim x x' = ∑ i, Sum.elim (e i x) (e i x') := by
    conv_lhs => rw [← one x m.2, ← one x' m'.2]
    ext (_ | _) <;> simp
  rw [Lin.Sub.Rel, this]
  refine sum_mem fun i n => SetLike.le_def.1 (le_sup n) (rel_ratioRel.2 ?_)
  have a {X x} (o : On g.T.sites X) := apply_mem (x := x) (On.indep (h i).fibre.2 o g.disjoint.symm)
  exact ⟨⟨⟨a u.2 m.1, by simp⟩, a u.2 m'.1, by simp⟩, by
    simpa only [map_sub, ← Lin.Map.mul_apply, (h i).commute.1.eq, (h i).commute.2.eq] using a (g.T.on_K _) k⟩

theorem IsSide.exists_half (h : g.IsSide E ω f s j b m r t δ) (o : g.fibre ω.graph) (p : g.IsPoly t s) (z : 0 < δ) (one : δ ≤ 1) (l : 2 * r + 2 * t < δ * g.T.width) :
    ∀ᶠ α in thin G, ∀ (J : g.Jets α E) s' (a : Auto Ω), J.Acts s s' → Close δ s' a → v.field a.1.graph →
      rk ((j * ω).preimage (g.cell α) ⊓ (g.polys α.mass ⊓ E)) / rk (g.polys α.mass ⊓ E) ≤ δ → ∃ c ∈ halves v b m r δ, v.field c.1.graph ∧
        ∃ Z : Ω.Sub Unit, 1 - 6 * δ ≤ rk Z ∧ ∀ x ∈ Z, ∀ u, j (f (coord J.c u x) - ω (coord J.c u ((c * a) • x))) ∈ g.cell α := by
  obtain ⟨j₀, w, n, Δ, pj, ow, mj, un, uΔ, e, e', d⟩ := h.factor
  filter_upwards [d.isSpread (ε := 4 * δ) p uΔ.1 z, tendsto_mass_thin.eventually_le_const (sub_pos.2 l)] with α d le J s' a as ca fa k
  have := h.nonneg; have := p.nonneg; have := α.mass_nonneg
  have : δ * g.T.width ≤ g.T.width := mul_le_of_le_one_left (by nlinarith) one
  have pG := zero_add r ▸ h.toIsPoly.mul (.of_fibre o)
  obtain ⟨G', aG⟩ := J.exists_acts pG fun _ _ => h.mem _
  obtain ⟨j', aj⟩ := J.exists_acts pj fun _ _ => mj _
  obtain ⟨n', an⟩ := J.exists_acts un.1 un.mem
  obtain ⟨Δ', aΔ⟩ := J.exists_acts uΔ.1 uΔ.mem
  obtain ⟨G₁, fG, cG⟩ := exists_close (aG.field pG) ((aG.rk_ker pG).trans_le k)
  obtain ⟨j₁, fj, cj⟩ := exists_close (aj.field pj) ((aj.rk_ker pj).trans_le (le_trans (div_le_div_of_nonneg_right (rk_mono (inf_le_inf_right _ fun x m =>
    Lin.Map.mem_preimage.2 (e ▸ apply_mem (φ := w) (On.indep ow.2 (g.T.on_K _) g.disjoint.symm) (Lin.Map.mem_preimage.1 m)))) (rk_nonneg _)) k))
  obtain ⟨n₁, fn, cn⟩ := exists_close (an.field un.1) (an.rk_ker_le (δ := δ) un.1 un.injective (by linarith) (by linarith))
  obtain ⟨Δ₁, fΔ, cΔ⟩ := exists_close (aΔ.field uΔ.1) (aΔ.rk_ker_le (δ := δ) uΔ.1 uΔ.injective (by linarith) (by linarith))
  have sm {φ φ' a} (h : J.Acts φ φ') (p : g.IsPoly r φ) (m : ∀ x ∈ E, φ x ∈ E) (c : Close δ φ' (a : Auto Ω)) : a ∈ small v r (2 * δ) :=
    ((h.hasDiv p m (by linarith)).move c).mono le_rfl (by simp)
  have aF := e' ▸ (aΔ.mul an uΔ.1 un.1 (by linarith)).mul aj (uΔ.1.mul un.1) pj (by linarith)
  have pF := e' ▸ (uΔ.1.mul un.1).mul pj
  have comm := (h.commute.eq ▸ as.mul aF p pF (by linarith)).unique (aF.mul as pF p (by linarith))
  refine ⟨G₁⁻¹ * (a⁻¹ * Δ₁) * n₁ * j₁, Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.2 (sm aG pG (fun _ _ => h.mem _) cG))
    (d (by linarith) J _ ?_)) (sm an un.1 un.mem cn)) (sm aj pj (fun _ _ => mj _) cj), by solve_by_elim (maxDepth := 12) [Auto.mul_mem, Auto.inv_mem],
    (G' * (G₁⁻¹ * (a⁻¹ * Δ₁) * n₁ * j₁ * a).1 - Δ' * n' * j').ker, ?_, fun x m u => ?_⟩
  · grw [aΔ.down_eq as, Auto.graph_mul, Auto.graph_inv, dist_relComp, relSymm, relSymm, dist_comap_le]
    exact (add_le_add ca cΔ).trans (by linarith)
  · have x := ((cG.mul (.refl (G₁⁻¹.1 * a⁻¹.1))).mul (((cΔ.mul cn).mul cj).mul ca).symm).trans (χ' := a⁻¹.1 * (a.1 * (Δ' * n' * j')))
      (by simpa only [Units.mul_inv_cancel_left, comm] using (Close.refl a⁻¹.1).mul (ca.mul (.refl (Δ' * n' * j'))))
    have y := (G' * (G₁⁻¹ * (a⁻¹ * Δ₁) * n₁ * j₁ * a).1 - Δ' * n' * j').rk_ker_add_range
    simp only [Close, Lin.Map.dist_graph, Units.inv_mul_cancel_left, Units.val_mul, mul_assoc, Nat.card_unique, Nat.cast_one] at x y ⊢
    linarith
  rw [map_sub]
  exact (aF.eq_iff aG).1 (sub_eq_zero.1 (Lin.Map.mem_preimage.1 m)).symm u

variable (g) in
def IsCross (E : Ω.Sub Unit) (ω jz jp j j' : Ω.Map Unit Unit) (b m : G → ℝ) (r t δ : ℝ) : Prop :=
  ∃ f s, g.IsPoly t f ∧ g.IsUnit E t s ∧ g.IsPoly (g.T.width / 2) jz ∧ jz * f = 0 ∧ jp * ω = 0 ∧ On (g.T.sites ∪ g.sites) jp.graph ∧
    g.IsSide E ω f s j b m r t δ ∧ g.IsSide E ω f s j' b 0 r t δ

def kernel (c : Cancel g.T.sites ⊥ (g.polys α.mass)) (j : Ω.Map Unit Unit) : Ω.Sub Unit := c.down (j.preimage (g.cell α))

theorem exists_presents [Fintype I] {jz j : I → Ω.Map Unit Unit} (h : ∀ i, g.IsCross E ω (jz i) jp (j i) j' b m r t δ) (oE : g.fibre E) (ne : E ≠ ⊥)
    (o : g.fibre ω.graph) (inj : ∀ x ∈ E, ω x = 0 → x = 0) (z : 0 < δ) (one : δ ≤ 1) (lt : 2 * r + 2 * t < δ * g.T.width) {l σ}
    (pow : HasPow v (halves v b m r δ * (halves v b 0 r δ)⁻¹) l σ ε ε) :
    ∀ᶠ α in thin G, ∀ c : Cancel g.T.sites ⊥ (g.polys α.mass), c.In v.const.toClass → Disjoint c.new g.sites → rk (kernel c jp) ≤ (1 + δ) * rk E →
      (∀ i, ∀ x ∈ [jz i, jp], ∀ y ∈ [j i, j'], rk (kernel c x ⊓ kernel c y) ≤ δ * rk E) → ∀ Q : Partition Ω I, Q.In v.const.toClass →
      (∀ i, Q.Off (cross (kernel c (jz i)) (kernel c jp) (kernel c (j i)) (kernel c j'))) → ∃ a : Auto Ω, v.field a.1.graph ∧
        Presents v.const (27 * δ) (Q.mix fun i => cross (kernel c (jz i)) (kernel c jp) (kernel c (j i)) (kernel c j')) a ∧
          HasDiv v v.base σ (matrixClass a ^ l).graph ε ε := by
  choose f s pf us pz ez ep op h h' using h
  filter_upwards [eventually_all.2 fun i => ((h i).exists_half o (us i).1 z one lt).and ((h' i).exists_half o (us i).1 z one lt),
    tendsto_mass_thin.eventually_le_const (half_pos (sub_pos.2 lt))] with α half le c mc dis rp rq Q mQ off
  obtain ⟨i, -⟩ := Q.exists_ne_bot
  have := (h i).nonneg; have := (pf i).nonneg; have := α.mass_nonneg
  have : δ * g.T.width ≤ g.T.width := mul_le_of_le_one_left (by nlinarith) one
  obtain ⟨d, e, md, me, dd, rel⟩ := exists_twice c v.rich mc g.T.countable g.countable (g.disjoint.union_left dis) oE.1 oE.2 ne o.1 o.2 inj
  let J : g.Jets α E := ⟨e, me, oE, by linarith⟩
  have rω {X} (l : X ≤ E) : rk (ω.image X) = rk X := by
    rw [← ω.rk_exact X, right_eq_add, rk_eq_zero]; exact bot_unique fun x m => inj x (l m.1) (Lin.Map.mem_preimage.1 m.2)
  have oK := g.T.on_K (α.about v.pt)
  have oc {j : Ω.Map Unit Unit} (h : On (g.T.sites ∪ g.sites) j.graph) : On c.newᶜ (j.preimage (g.cell α)) :=
    On.mono (Class.HasMap.preimage h (On.inl oK)) (c.disjoint.union_left dis.symm).subset_compl_right
  have od {j : Ω.Map Unit Unit} (h : On (g.T.sites ∪ g.sites) j.graph) : On d.newᶜ (kernel c j) :=
    On.mono (c.on_down (Class.HasMap.preimage h (On.inl oK))) (by clear * - dd; sites)
  rw [show 27 * δ = 2 * (12 * δ) + 3 * δ by ring]
  refine exists_presents_mix d md pow (fun i => cross_mem (od (pz i).on) (od (op i)) (od (h i).on) (od (h' i).on)) (fun i => ?_) (fun i => ?_) mQ off
  · grw [rk_cross_le, rω le_rfl, rp, rq i _ (by simp) _ (by simp), rq i _ (by simp) _ (by simp)]; linarith
  obtain ⟨s', as⟩ := J.exists_acts (us i).1 (us i).mem
  obtain ⟨a, fa, ca⟩ := exists_close (as.field (us i).1) (as.rk_ker_le (δ := δ) (us i).1 (us i).injective (by linarith) (by linarith))
  have k y (m : y ∈ [j i, j']) (p : g.IsPoly r y) : rk ((y * ω).preimage (g.cell α) ⊓ (g.polys α.mass ⊓ E)) / rk (g.polys α.mass ⊓ E) ≤ δ := by
    have u := (g.polys_mem J.le).2
    rw [(On.indep u oE.2 g.disjoint).rk_inf, ← div_div]
    refine div_le_of_le_mul₀ (rk_nonneg _) z.le (le_trans ?_ (rq i jp (by simp) y m))
    rw [kernel, kernel, ← c.down_inf (by simp), c.rk_down (Class.inf _ (oc (op i)) (oc p.on)), pow_bot, excess_bot₂, rk_bot, sub_zero,
      ← rω (inf_le_right.trans inf_le_right)]
    refine div_le_div_of_nonneg_right (rk_mono (Lin.Map.image_le_iff.2 fun x m => ?_)) (rk_nonneg _)
    simpa [← Lin.Map.mul_apply, ep i, apply_mem (On.indep o.2 u g.disjoint.symm) m.2.1] using m.1
  obtain ⟨n, mn, fn, Z, rZ, eZ⟩ := (half i).1 J s' a as ca fa (k _ (by simp) (h i).1)
  obtain ⟨n', mn', fn', Z', rZ', eZ'⟩ := (half i).2 J s' a as ca fa (k _ (by simp) (h' i).1)
  refine ⟨n * n'⁻¹, Set.mul_mem_mul mn (Set.inv_mem_inv.2 mn'), Auto.mul_mem fn (Auto.inv_mem fn'), ?_⟩
  rw [excess_eq_rank_sub_rank_inf₂, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one, sub_le_comm]
  refine le_trans ?_ (rk_mono (Lin.Map.image_le_iff.2 fun x (m : x ∈ Z ⊓ Z') => (Lin.Map.mem_preimage (f := (n' * a).1.pair (n * a).1)).2 ?_))
  · rw [Lin.Map.rk_image_eq _ _ fun x y e => (Auto.bijective (n' * a)).1 (funext fun u => by simpa using congr($e (.inl u)))]
    linarith [rk_sup_add_inf Z Z', rk_le_one (Z ⊔ Z')]
  rw [Lin.Map.pair_apply]
  refine rel_inf.2 ⟨by simp only [Lin.Map.rel_graph, Auto.apply_eq, mul_smul, inv_smul_smul],
    d.down_mono (down_cross_le c (oc (pz i).on) (oc (op i)) (oc (h i).on) (oc (h' i).on)) (rel _ _ _ fun u => ?_)⟩
  obtain ⟨R, -, r⟩ := g.exists_rem J.le
  have p x : ω x ∈ jp.preimage (g.cell α) := by simp [← Lin.Map.mul_apply, ep i]
  have q {φ t'} (h : g.IsPoly t' φ) (l : t' ≤ g.T.width / 2) := h.mem_cell (sub_mem ((pf i).mem_polys (mem_inf.1 (coord_mem e u x).1).1 (by linarith))
    (g.mono (by linarith) (r _).1)) (by linarith) (r _).2
  have y : R (f i (coord e u x)) ∈ (jz i).preimage (g.cell α) ⊓ g.polys α.mass :=
    ⟨Lin.Map.mem_preimage.2 (by simpa [← Lin.Map.mul_apply _ (jz i) (f i), ez] using q (pz i) le_rfl), (r _).1⟩
  refine rel_relComp.2 ⟨_, rel_congruence_iff.2 ⟨⟨p _, y⟩, Lin.Map.mem_preimage.2 ?_⟩, rel_congruence_iff.2 ⟨⟨y, p _⟩, Lin.Map.mem_preimage.2 ?_⟩⟩
  · simpa only [← map_sub j', J, sub_sub_sub_cancel_left, Auto.apply_eq] using sub_mem (q (h' i).1 (by linarith)) (eZ' x m.2 u)
  simpa only [← map_sub (j i), J, sub_sub_sub_cancel_left, Auto.apply_eq] using sub_mem (eZ x m.1 u) (q (h i).1 (by linarith))

end Graded
end
end Grand.Twisted
