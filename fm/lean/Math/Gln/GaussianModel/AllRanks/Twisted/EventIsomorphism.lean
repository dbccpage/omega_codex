import Gln.GaussianModel.AllRanks.Twisted.Cancellation
import Gln.GaussianModel.AllRanks.Heights.Embeddings
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
open GaussianFoundations.Integers (constants)

variable {Ω L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {I : Type*} {S R R' A : Set Site} {N V V' : L.Sub Unit}
  {X Y : L.Sub ι} {s δ : ℝ}

def cost (X : L.Sub ι) : ℝ := tiltHt 1 X

@[simp] theorem cost_complexity_nonneg (X : L.Sub ι) : 0 ≤ cost X := tiltHt_nonneg zero_le_one X
@[simp] theorem cost_complexity_perm (g) (X : L.Sub ι) : cost (perm g X) = cost X := tiltHt_perm ..
theorem cost_sizeBound_eq_zero_of_neutral (n : Neutral X) : cost X = 0 := tiltHt_neutral zero_le_one n
theorem cost_complexity_le_add_dist (X Y : L.Sub ι) : cost X ≤ cost Y + dist X Y := by simpa [cost] using tiltHt_le_add zero_le_one X Y
theorem cost_subadditive_inf (X Y : L.Sub ι) : cost (X ⊓ Y) ≤ cost X + cost Y := tiltHt_inf_le zero_le_one X Y
theorem cost_complexity_sup_le (X Y : L.Sub ι) : cost (X ⊔ Y) ≤ cost X + cost Y := tiltHt_sup_le zero_le_one X Y
theorem cost_complexity_map_le (f : Mat ι κ) (X : L.Sub ι) : cost (X.map f) ≤ cost X := Grand.Height.tiltHt_le_of_hasSize zero_le_one (·.map f)
theorem cost_complexity_comap_le (f : Mat κ ι) (X : L.Sub ι) : cost (X.comap f) ≤ cost X := Grand.Height.tiltHt_le_of_hasSize zero_le_one (·.comap f)
theorem le_add_of_hasSize_for_cost (h : HasSize X s δ) : cost X ≤ s + δ := by simpa [cost] using h.tiltHt_le zero_le_one
theorem hasSize_of_sizeBound_le_for_cost (h : cost X ≤ s) : HasSize X s s := by simpa using hasSize_tiltHt one_pos h
@[simp] theorem cost_sizeBound_top : cost (⊤ : L.Sub ι) = 0 := cost_sizeBound_eq_zero_of_neutral (Class.top _)
@[simp] theorem cost_sizeBound_graph_copy (g) (a : Auto L) : cost (Auto.copy g a).1.graph = cost a.1.graph := by rw [Auto.graph_copy, cost_complexity_perm]

theorem cost_sizeBound_le_one (X : L.Sub Unit) : cost X ≤ 1 := by grw [cost_complexity_le_add_dist X ⊤, dist_of_le le_top]; simp

theorem cost_sizeBound_finsetInf_le_sum (s : Finset I) (X : I → L.Sub ι) : cost (s.inf X) ≤ ∑ i ∈ s, cost (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ h => grw [Finset.inf_cons, Finset.sum_cons, cost_subadditive_inf, h]

theorem cost_sizeBound_relComp_le (X : L.Sub (κ ⊕ μ)) (Y : L.Sub (ι ⊕ κ)) : cost (X.relComp Y) ≤ cost X + cost Y := by
  grw [relComp, relSymm, cost_complexity_map_le, cost_subadditive_inf, cost_complexity_comap_le, cost_complexity_comap_le, cost_complexity_comap_le, add_comm]

theorem cost_complexity_graph_mul_le (a b : Auto L) : cost (a * b).1.graph ≤ cost a.1.graph + cost b.1.graph := Auto.graph_mul a b ▸ cost_sizeBound_relComp_le ..

theorem cost_sizeBound_graph_inv_le (a : Auto L) : cost a⁻¹.1.graph ≤ cost a.1.graph := Auto.graph_inv a ▸ cost_complexity_comap_le ..

theorem cost_complexity_smul_le (a : Auto L) (X : L.Sub Unit) : cost (a • X) ≤ cost X + cost a.1.graph := by
  grw [Auto.smul_unit, Lin.Map.image, relImage, cost_complexity_map_le, cost_subadditive_inf, cost_complexity_comap_le]

theorem cost_sizeBound_congruence_le (K X Y : L.Sub Unit) : cost (congruenceRel K X Y) ≤ cost X + cost Y + cost K := by
  grw [congruenceRel, Lin.Sub.prod, cost_subadditive_inf, cost_subadditive_inf, cost_complexity_comap_le, cost_complexity_comap_le, cost_complexity_comap_le]

theorem cost_rank_mul_complexity_down_le (c : Cancel S ⊥ N) (m : c.In Neutral) (o : On c.newᶜ X) : rk N * cost (c.down X) ≤ cost X := by
  obtain ⟨B, b, s, e⟩ := exists_tiltHt' zero_le_one X
  have p := c.pos; have := rk_nonneg N
  grw [cost, tiltHt_le zero_le_one (c.down_mem_class m (Class.bot _) b), c.ht_down_le m (Class.bot _) b (s _ o), c.dist_down_le (s _ o) o, cost, ← e]
  rw [rk_bot, sub_zero] at p ⊢; exact le_of_eq (by field_simp)

def part (a : Auto Ω) (V : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) := V.comap .fst ⊓ a.1.graph

@[simp] theorem rel_part {a : Auto Ω} {V x y} : (part a V).Rel x y ↔ x ∈ V ∧ a • x = y := by simp [part, Auto.apply_eq]

theorem cost_sizeBound_part_le (a : Auto L) (V) : cost (part a V) ≤ cost V + cost a.1.graph := by grw [part, cost_subadditive_inf, cost_complexity_comap_le]

theorem cost_sizeBound_part_mul_le (a b : Auto L) (V) : cost (part (a * b) V) ≤ cost (part a (b • V)) + cost (part b V) := by
  convert cost_sizeBound_relComp_le (part a (b • V)) (part b V) using 2; exact rel_ext fun x y => by simp [mul_smul, and_assoc]

theorem cost_sizeBound_part_inv_le (a : Auto L) (V) : cost (part a⁻¹ (a • V)) ≤ cost (part a V) := by
  rw [show part a⁻¹ (a • V) = (part a V).relSymm from rel_ext fun x y => by
    simp only [rel_part, rel_relSymm, Auto.mem_smul]; constructor <;> rintro ⟨h, rfl⟩ <;> simpa]
  exact cost_complexity_comap_le ..

theorem cost_sizeBound_smul_le_part (a : Auto L) (V) : cost (a • V : L.Sub Unit) ≤ cost (part a V) := cost_complexity_map_le .snd (part a V)

theorem cost_sizeBound_le_part (a : Auto L) (V) : cost V ≤ cost (part a V) := by simpa using (cost_sizeBound_smul_le_part ..).trans (cost_sizeBound_part_inv_le a V)

theorem cost_sizeBound_part_le_add_exc (a : Auto L) {X : L.Sub (Unit ⊕ Unit)} (l : X ≤ V.comap .fst) :
    cost (part a V) ≤ cost X + 2 * exc X a.1.graph + rk V - rk X := by
  have r := rk_graph_inf_prod a V ⊤
  simp only [Lin.Sub.prod, comap_top, inf_top_eq, Auto.rk_smul] at r
  grw [cost_complexity_le_add_dist _ X, dist_comm, dist_eq_two_mul_excess, part, excess_inf_le₂, excess_eq_zero₂.2 l, inf_comm, r]; linarith

variable (L) in
class Tame : Prop where
  rich : (constants L).Rich
  old {ι : Type} [Finite ι] (X : L.Sub ι) : old (constants L) X

variable [Tame L]

instance (priority := 40) Tame.isRich : IsRich L := ⟨(Tame.rich (L := L)).hasPackingsAndSwaps_of_le_of_le le_top fun _ _ X _ => Tame.old X⟩

theorem exists_auto_smul_eq (n : Neutral N) (e : rk V = rk N) (c : A.Countable) (o : On Aᶜ V) (o' : On Aᶜ N) :
    ∃ a : Auto L, On Aᶜ a.1.graph ∧ a • V = N ∧ cost (part a V) ≤ cost V := by
  obtain ⟨K, k, h⟩ := (Tame.rich (L := L)).exists_common_compl (Y := fun b => cond b V N) (fun _ => Tame.old _) (by simp [e])
  have v : IsCompl V K := h true; have w : IsCompl N K := h false
  obtain ⟨a, -, -, l⟩ := exists_extends (R := congruenceRel K V N) rich_top trivial Set.countable_empty (by simp)
  rw [relation_inl_eq, relation_inr_eq, v.inf_eq_bot, w.inf_eq_bot, rk_bot] at l
  have s : a • V = N := eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (by
    linarith [exc_smul_le_add_exc_congruence (K := K) a (le_refl V) (le_refl N), excess_eq_zero₂.2 (w.sup_eq_top ▸ le_top : V ≤ N ⊔ K)]) (by simp))) (by simp [e])
  obtain ⟨g, f, z⟩ := exists_copy_off c (X := fun b => cond b V N) (Bool.rec o' o) a
  have f' : perm g V = V := f true
  refine ⟨_, z, by rw [← f', copy_smul, s]; exact f false, ?_⟩
  have r := rk_map_le .fst (congruenceRel K V N); rw [map_fst_congruence, w.sup_eq_top, inf_top_eq] at r
  rw [show part (Auto.copy g a) V = perm g (part a V) by simp [part, Auto.graph_copy, f'], cost_complexity_perm]
  linarith [cost_sizeBound_part_le_add_exc a (show congruenceRel K V N ≤ V.comap .fst from inf_le_left.trans inf_le_left), cost_sizeBound_congruence_le K V N, cost_sizeBound_eq_zero_of_neutral n, cost_sizeBound_eq_zero_of_neutral k]

theorem exists_events_eq (p : Auto L) (n : V ≠ ⊥) (c : R.Countable) (c' : R'.Countable) (o : On Rᶜ V) (o' : On R'ᶜ (p • V)) :
    ∃ τ : Auto L, rk V * cost τ.1.graph ≤ 3 * cost (part p V) ∧ ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, On R X → On R' Y →
      rk V * exc (τ • X) Y = exc (p • (X ⊓ V.pow ι)) Y := by
  obtain ⟨N, m, oN, e, -⟩ := exists_rk_near (Tame.rich (L := L)) (Class.bot _) (rk_nonneg V) (rk_le_one V) (c.union c') (Class.bot _)
  obtain ⟨S, s, cS, oS⟩ := exists_sites_in oN
  obtain ⟨a, oa, ea, la⟩ := exists_auto_smul_eq m e.symm c o (by sites)
  obtain ⟨b, ob, eb, lb⟩ := exists_auto_smul_eq m (by simp [e]) c' o' (by sites)
  obtain ⟨T, cT, oT⟩ := exists_sites (b * p * a⁻¹).1.graph
  have pos : rk V ≠ 0 := by simpa
  obtain ⟨d, md, dj⟩ := (Tame.rich (L := L)).exists_cancel (Tame.old ⊥) m (bot_lt_iff_ne_bot.2 (by simpa [← e] using pos)) cS (Class.bot _) oS
    ((c.union c').union cT)
  obtain ⟨τ, g, t⟩ := exists_down d (On.compl oT (by sites)) (by rw [mul_smul, inv_smul_eq_iff.2 ea.symm, mul_smul, eb])
  refine ⟨τ, ?_, fun {ι} _ X Y x y => ?_⟩
  · have : τ.1.graph = d.down (part (b * p * a⁻¹) N) := g.trans (le_antisymm
      ((d.down_inf_source _).ge.trans (d.down_mono (le_inf (inf_le_right.trans (pow_eq_prod N ▸ inf_le_left)) inf_le_left))) (d.down_mono inf_le_right))
    grw [this, ← e, cost_rank_mul_complexity_down_le d md (by unfold part; sites), ← ea, cost_sizeBound_part_mul_le, cost_sizeBound_part_inv_le, inv_smul_smul, cost_sizeBound_part_mul_le]
    linarith [cost_sizeBound_le_part p V, cost_sizeBound_smul_le_part p V]
  · have : On (T ∪ R) ((b * p * a⁻¹) • X) := Auto.smul_mem (On.inl oT) (On.inr x)
    have q : (b * p * a⁻¹) • X ⊓ N.pow ι = b • p • (X ⊓ V.pow ι) := by
      simp only [mul_smul, Auto.smul_of_off (Auto.inv_mem oa) x, Auto.smul_inf, Auto.smul_pow, eb]
    conv_lhs => rw [← d.down_off (Y := X) (by sites), t, d.excess_down_left_eq_div (by sites) (by sites), q, pow_bot, sup_bot_eq, ← Auto.smul_of_off ob y]
    rw [Auto.excess_smul₂, rk_bot, sub_zero, e]; field_simp

omit [Tame L] in
theorem two_mul_exc_smul_self_le (b : Auto L) (X : L.Sub ι) : 2 * exc (b • X) X ≤ Nat.card ι * dist b.1.graph (1 : Auto L).1.graph := by
  have : X ⊓ (b.1 - 1).ker.pow ι ≤ b • X := fun x h => Lin.Map.mem_image.2 ⟨x, h.1, funext fun i =>
    congrFun (sub_eq_zero.1 (Lin.Map.mem_preimage.1 (mem_pow.1 h.2 i))) ()⟩
  have := (excess_mono₃ (le_refl X) this).trans ((excess_inf_le₂ ..).trans (add_le_add le_rfl (excess_mono₃ le_top le_rfl)))
  rw [excess_self₃, excess_of_ge₂ le_top, rk_top, rk_pow, excess_swap₂, Auto.rk_smul] at this
  have r := (b.1 - 1).rk_ker_add_range; rw [Nat.card_unique, Nat.cast_one] at r
  rw [Lin.Map.dist_graph, Units.val_one]; linear_combination 2 * this - 2 * Nat.card ι * r

theorem exists_events (p : Auto L) (n : V ≠ ⊥) (c : R.Countable) (c' : R'.Countable) (o : On Rᶜ V) (o' : On R'ᶜ V') :
    ∃ τ : Auto L, rk V * cost τ.1.graph ≤ 3 * cost (part p V) + 6 * dist (p • V) V' ∧ ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, On R X → On R' Y →
      rk V * exc (τ • X) Y ≤ exc (p • (X ⊓ V.pow ι)) Y + Nat.card ι * dist (p • V) V' := by
  obtain ⟨N, -, oN, e, d⟩ := exists_rk_near (X := V') rich_top trivial (rk_nonneg V) (rk_le_one V) c' o'
  obtain ⟨b, -, -, eb, l⟩ := exists_smul_eq (X := p • V) (Y := N) rich_top trivial trivial (by simp [e]) Set.countable_empty (by simp) (by simp)
  have : dist b.1.graph (1 : Auto L).1.graph ≤ 2 * dist (p • V) V' := by
    have := abs_rk_sub_le (p • V) V'; rw [Auto.rk_smul, abs_sub_comm] at this; linarith [dist_triangle (p • V) V' N]
  obtain ⟨τ, s, t⟩ := exists_events_eq (b * p) n c c' o (by rwa [mul_smul, eb])
  refine ⟨τ, ?_, fun {ι} _ X Y x y => ?_⟩
  · have u := Grand.dist_relComp b.1.graph (1 : Auto L).1.graph p.1.graph p.1.graph
    rw [← Auto.graph_mul, ← Auto.graph_mul, one_mul, dist_self] at u
    have v := dist_inf_inf (V.comap .fst) (b * p).1.graph (V.comap .fst) p.1.graph; rw [dist_self, ← part, ← part] at v
    linarith [cost_complexity_le_add_dist (part (b * p) V) (part p V)]
  · rw [t x y, mul_smul]
    linear_combination excess_triangle₄ (b • p • (X ⊓ V.pow ι)) (p • (X ⊓ V.pow ι)) Y + two_mul_exc_smul_self_le b (p • (X ⊓ V.pow ι)) / 2 + Nat.card ι / 2 * this

end Grand.Twisted
