import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder

noncomputable section
namespace Grand.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Values Lin.Sub Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P ι κ : Type} [Finite ι] [Finite κ] [MulAction G P] [Points G P] {C : Maass.Curve k G P}
  {A B X Y : k.Sub ι} {ε : ℝ}

structure Cell (v : C.Var) where
  frame : Frame k G P
  profile : Profile G
  K : k.Sub Unit
  mem : frame ∈ v.frames
  const : v.const K
  le : K ≤ frame.K 0
  on : On frame.sites K
  rk_eq : rk K = frame.unit * max (frame.width - profile.mass) 0

variable {v : C.Var}

namespace Cell
variable (c : Cell v)

@[simps] def move (g : Equiv.Perm Site) : Cell v :=
  ⟨c.frame.move g, c.profile, perm g c.K, Curve.Ground.move_mem c.mem g, v.const.perm_mem g c.const, (perm g).mono c.le, On.image c.on g, by simp [c.rk_eq]⟩

def size : ℝ := c.frame.unit * c.profile.mass

def mark (X : k.Sub ι) : k.Sub ι := c.K.pow ι ⊔ X ⊓ (c.frame.K 0).pow ι

theorem corank (l : c.profile.mass ≤ c.frame.width) : rk (c.frame.K 0) - rk c.K = c.size := by
  simp [c.rk_eq, Frame.rk_K, size, l, c.profile.mass_nonneg.trans l, mul_sub]

theorem indep (o : On c.frame.sitesᶜ X) : Indep X c.K := (On.indep_compl c.on o).symm

theorem rk_mark (l : c.profile.mass ≤ c.frame.width) (o : On c.frame.sitesᶜ X) : rk (c.mark X) = rk (c.K.pow ι) + c.size * rk X := by
  rw [mark, rk_layer_pow (indep_K o 0) (c.indep o) c.le, c.corank l, rk_pow, mul_comm c.size]

end Cell

variable (v) in
structure Cells where
  set : Set (Cell v)
  move_mem {c} : c ∈ set → ∀ g, c.move g ∈ set
  wide : ∃ᶠ α in thin G, ∀ w, ∃ c ∈ set, c.profile = α ∧ w ≤ c.frame.width
  follows {c} : c ∈ set → ∀ ε > 0, ∀ᶠ β in thin G, ∀ d ∈ set, d.profile = β → Disjoint c.frame.sites d.frame.sites →
    exc (c.frame.D d.frame c.profile) (d.K ⊔ c.K ⊓ d.frame.K 0) ≤ d.size * ε

namespace Cells
variable (Z : Cells v)

def filter : Filter (Cell v) where
  sets := {s | ∀ᶠ α in thin G, ∃ (w : ℝ) (R : Set Site), R.Countable ∧ ∀ c ∈ Z.set, c.profile = α → w ≤ c.frame.width → Disjoint c.frame.sites R → c ∈ s}
  univ_sets := Eventually.of_forall (f := thin G) fun _ => ⟨0, ∅, by simp⟩
  sets_of_superset h l := Eventually.mono (f := thin G) h fun _ ⟨w, R, r, h⟩ => ⟨w, R, r, fun c m e a b => l (h c m e a b)⟩
  inter_sets h h' := (Eventually.and (f := thin G) h h').mono fun _ ⟨⟨w, R, r, h⟩, w', R', r', h'⟩ => ⟨max w w', R ∪ R', r.union r', fun c m e a b =>
    ⟨h c m e (le_of_max_le_left a) (b.mono_right le_sup_left), h' c m e (le_of_max_le_right a) (b.mono_right le_sup_right)⟩⟩

instance : Z.filter.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => by
  obtain ⟨α, a, w, R, r, h⟩ := (Z.wide.and_eventually h).exists
  obtain ⟨c, m, e, l⟩ := a w
  obtain ⟨g, d⟩ := Site.exists_disjoint c.frame.countable r
  exact ⟨_, h _ (Z.move_mem m g) e l d.symm⟩

theorem good : ∀ᶠ c in Z.filter, c ∈ Z.set ∧ 0 < c.size ∧ c.profile.mass ≤ c.frame.width :=
  thin_mass_pos.mono fun α p => ⟨α.mass, ∅, by simp, fun c m e l _ => ⟨m, mul_pos c.frame.unit_pos (e ▸ p), e ▸ l⟩⟩

theorem away {R : Set Site} (r : R.Countable) : ∀ᶠ c in Z.filter, Disjoint c.frame.sites R := Eventually.of_forall (f := thin G) fun _ => ⟨0, R, r, fun _ _ _ _ => id⟩

theorem off (X : k.Sub ι) : ∀ᶠ c in Z.filter, On c.frame.sitesᶜ X := let ⟨_, r, o⟩ := exists_on X; (Z.away r).mono fun _ => On.compl o

theorem tendsto_move (g : Equiv.Perm Site) : Tendsto (·.move g) Z.filter Z.filter := fun _ h => Eventually.mono (f := thin G) h fun _ ⟨w, R, r, h⟩ =>
  ⟨w, g ⁻¹' R, r.preimage g.injective, fun _ m e l d => h _ (Z.move_mem m g) e l (Set.disjoint_image_left.2 d)⟩

structure Up (A X : k.Sub ι) : Prop where
  bdl : v.Subbundle₃ A
  small : ∀ ε > 0, ∀ᶠ c in Z.filter, exc (v.Γ c.frame A) (c.mark X) ≤ c.size * ε

theorem le_jets [IsRich k] (a : v.Subbundle₃ A) (p : 0 < ε) : ∀ᶠ c in Z.filter, c.size * (rk A - ε) ≤ exc (v.Γ c.frame A) (c.K.pow ι) := thin_mass_pos.mono fun α q => by
  obtain ⟨w, h⟩ := v.fill a α.mass (mul_pos p q)
  obtain ⟨R, r, o⟩ := exists_on A
  refine ⟨max w α.mass, R, r, ?_⟩
  rintro c - rfl l d
  have e := c.corank (le_of_max_le_right l)
  refine le_trans (le_of_eq ?_) (h _ c.mem (le_of_max_le_left l) (On.compl o d) ((SitedFieldEmbedding.id k).toPartialFieldEmb _) c.K c.le c.on (e.trans (mul_comm ..)).le)
  rw [e, Cell.size]; ring

namespace Up
variable {Z}

theorem const (x : v.const X) : Z.Up X X := ⟨bundle_const₂ v x, fun ε p => by
  filter_upwards [Z.good, Z.off X] with c ⟨_, q, _⟩ o
  rw [v.Γ_const c.mem x o, Cell.mark, excess_eq_zero₂.2 le_sup_right]; positivity⟩

theorem inf (h : Z.Up A X) (h' : Z.Up B Y) : Z.Up (A ⊓ B) (X ⊓ Y) := ⟨v.Subbundle₃.inf h.1 h'.1, fun ε p => by
  filter_upwards [h.2 _ (half_pos p), h'.2 _ (half_pos p), Z.off X, Z.off Y] with c a b o o'
  unfold Cell.mark at *
  grw [layer_pow_inf (indep_K o 0) (c.indep o) (indep_K o' 0) (c.indep o') c.le,
    le_inf (v.Γ_mono c.frame (inf_le_left (a := A) (b := B))) (v.Γ_mono _ inf_le_right), excess_inf_inf]; linarith⟩

theorem comap (h : Z.Up A X) (f : Mat κ ι) : Z.Up (A.comap f) (X.comap f) := ⟨v.Subbundle₃.comap h.1, fun ε p => by
  filter_upwards [h.2 _ p, Z.off A, Z.off X] with c a o o'
  grw [Cell.mark, ← layer_pow_comap (c.indep o') c.le, v.Γ_comap c.mem ⟨h.1.1, o⟩, excess_inf_right_le, excess_comap_le₄]; exact a⟩

theorem inter {A X : κ → k.Sub ι} (h : ∀ a, Z.Up (A a) (X a)) : Z.Up (inter A) (inter X) := by
  unfold Lin.Sub.inter
  induction (@Finset.univ κ (.ofFinite κ)) using Finset.cons_induction with
  | empty => exact const v.const.top
  | cons a s _ ih => simpa using (h a).inf ih

theorem copy (h : Z.Up A X) (g) : Z.Up (perm g A) (perm g X) := ⟨(v.subbundle_perm g).2 h.1, fun ε p => by
  filter_upwards [(Z.tendsto_move g⁻¹).eventually (h.2 ε p)] with c a
  rw [← (perm g⁻¹).excess_hom_eq, ← v.Γ_move]; simpa [Cell.mark, Cell.size] using a⟩

variable [IsRich k] {c : Cell v}

theorem kernel (m : c ∈ Z.set) : Z.Up (c.frame.K (c.profile.about v.pt)) c.K := ⟨v.subbundle_kernel c.mem _, fun ε p => (Z.follows m ε p).mono fun _ h =>
  ⟨0, _, c.frame.countable, fun d n e _ s => by simpa [v.Γ_K d.mem c.mem s, Cell.mark, Copying.pow_unit] using h d n e s.symm⟩⟩

theorem kernels (m : c ∈ Z.set) : Z.Up ((c.frame.K (c.profile.about v.pt)).pow ι) (c.K.pow ι) := inter fun _ => (kernel m).comap _

theorem rk_le (h : Z.Up A X) : rk A ≤ rk X := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨c, a, b, m, o⟩ := ((h.2 _ (half_pos p)).and ((Z.le_jets h.1 (half_pos p)).and (Z.good.and (Z.off X)))).exists
  have := excess_triangle₄ (v.Γ c.frame A) (c.mark X) (c.K.pow ι)
  rw [excess_of_ge₂ (a := c.mark X) le_sup_left, c.rk_mark m.2.2 o] at this
  exact le_of_mul_le_mul_left (by linarith) m.2.1

theorem jets_le (m : c ∈ Z.set) (a : v.dom c.frame A) : exc (v.Γ c.frame A) (c.K.pow ι) ≤ exc (v.Γ c.frame A) ((c.frame.K (c.profile.about v.pt)).pow ι) ∧
    exc (v.Γ c.frame A) ((c.frame.K (c.profile.about v.pt)).pow ι) ≤ c.size * rk A := by
  refine ⟨by grw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ((const (v.const_Γ c.frame A)).inf (kernels m)).rk_le], ?_⟩
  rw [counts_pt v c.mem a, Cell.size, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [v.h0_le_add a.1 (sub_le_self c.frame.width c.profile.mass_nonneg)]) c.frame.unit_pos.le

theorem map (h : Z.Up A X) (f : Mat ι κ) (e : rk (A.map f) + rk X ≤ rk (X.map f) + rk A) : Z.Up (A.map f) (X.map f) := ⟨v.Subbundle₃.map h.1, fun ε p => by
  have q : 0 < ε / 3 := by positivity
  filter_upwards [h.2 _ q, Z.le_jets h.1 q, Z.off (A.map f), Z.good, Z.off X] with c a b o' ⟨m, n, l⟩ o
  have j := jets_le m ⟨v.field.map h.1.1, o'⟩
  have r (S : k.Sub ι) : (S ⊔ c.K.pow ι).map f ⊔ c.K.pow κ = S.map f ⊔ c.K.pow κ := by
    rw [Lin.Sub.map_sup, sup_assoc, sup_of_le_right (a := Lin.Sub.map f (pow ι _))]
    simpa using layer_pow_map (X := (⊥ : k.Sub ι)) (Q := ⊥) (Q' := c.K) (by simp) f
  have d := (excess_sup_right_le _ _ (c.K.pow κ)).trans (excess_map_le₃ f (c.mark X) (v.Γ c.frame A ⊔ c.K.pow ι))
  rw [r, show (c.mark X).map f ⊔ _ = c.mark (X.map f) from (sup_comm ..).trans (layer_pow_map (indep_K o 0) f)] at d
  have t := excess_triangle₄ (v.Γ c.frame (A.map f)) ((v.Γ c.frame A).map f ⊔ c.K.pow κ) (c.mark (X.map f))
  rw [excess_sup_eq_sub (v.map_Γ_le ..), exc.eq_1 (Lin.Sub.map f _)] at t
  rw [excess_swap₂ _ (c.mark X), excess_swap₂ _ (c.mark (X.map f)), excess_sup_eq_of_le (X := c.mark X) le_sup_left, c.rk_mark l o, c.rk_mark l ((On _).map o)] at d
  rw [exc] at b
  linarith [mul_le_mul_of_nonneg_left e n.le, mul_pos n p]⟩

theorem sup (h : Z.Up A X) (h' : Z.Up B Y) (e : rk (X ⊓ Y) ≤ rk (A ⊓ B)) : Z.Up (A ⊔ B) (X ⊔ Y) := by
  have a := rk_sup_add_inf A B; have x := rk_sup_add_inf X Y
  rw [Lin.Sub.sup_eq_map A, Lin.Sub.sup_eq_map X] at *
  exact .map (A := A.prod B) (X := X.prod Y) ((h.comap _).inf (h'.comap _)) _ (by simp only [rk_prod]; linarith)

theorem preimage (h : Z.Up A X) {f : k.Map κ ι} (c : v.const f.graph) : Z.Up (f.preimage A) (f.preimage X) := by
  have e (X : k.Sub ι) : rk ((X.comap .snd ⊓ f.graph).map .fst) = rk (X.comap .snd ⊓ f.graph) := by
    rw [← rk_map_fst_add (X.comap .snd ⊓ f.graph), Lin.Sub.comap_inf]; simp
  exact ((h.comap .snd).inf (const c)).map .fst (by rw [e, e, add_comm])

end Up

variable [IsRich k]

theorem exists_near (b : v.Subbundle₃ B) (p : 0 < ε) : ∃ A X, Z.Up A X ∧ rk X = rk A ∧ v.const X ∧ dist B A ≤ 4 * ε := by
  obtain ⟨R, r, o⟩ := exists_on B
  obtain ⟨w, h⟩ := v.dist_Γ_val b p
  have near : ∀ᶠ c in Z.filter, dist (v.Γ c.frame B ⊔ (c.frame.K (c.profile.about v.pt)).pow ι) (c.frame.mark (c.profile.about v.pt) B) ≤ ε * c.size :=
    h.mono fun α h => ⟨w, R, r, fun c _ e l d => by simpa [← e, v.val_pt b.1, Cell.size, mul_assoc] using h _ c.mem l (On.compl o d) v.pt⟩
  obtain ⟨c, near, low, ⟨m, q, l⟩, d⟩ := (near.and ((Z.le_jets b p).and (Z.good.and (Z.away r)))).exists
  have j := Up.jets_le m ⟨b.1, On.compl o d⟩
  have up := Up.kernels (ι := ι) m
  obtain ⟨S, s, sl, z, -, rS⟩ := v.rich.exists_compl_in (v.field_le_overfield_const (v.const_le (v.const.pow c.const))) (v.const_Γ c.frame B)
  obtain ⟨U, u, oU, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const (v.const_le c.const)) r (On.compl c.on d.symm)
  have rU : rk (U ⊓ c.frame.K 0) = c.size := by
    have := rk_sup_add_inf c.K (U ⊓ c.frame.K 0)
    rw [← sup_inf_assoc_of_le _ c.le, ← inf_assoc, i.sup_eq_top, i.inf_eq_bot, top_inf_eq, bot_inf_eq, rk_bot] at this; linarith [c.corank l]
  obtain ⟨V, dV, cV, oV⟩ := On.exists_countable oU
  obtain ⟨W, cW, oW⟩ := exists_on S
  obtain ⟨x, mem, dx⟩ := v.rich.exists_cancel (Class.bot _) (v.const.inf u c.mem.2.K_zero) (bot_lt_iff_ne_bot.2 fun e => q.ne (by simpa [e, rk_bot] using rU))
    (cV.union c.frame.countable) (On _).bot (by sites [c.frame.on_K 0]) (cW.union r)
  have oK := c.frame.on_K (c.profile.about v.pt); have := c.on; have := x.disjoint
  have rK : rk ((c.frame.K (c.profile.about v.pt)).pow ι) = Nat.card ι * rk c.K := by simp [c.rk_eq, Frame.rk_K]
  have lK := pow_K_le (ι := ι) c.frame (c.profile.about v.pt)
  rw [Frame.mark] at near
  generalize c.frame.K (c.profile.about v.pt) = K at *
  have z' := (up.inf (.const s)).rk_le
  have UP : Z.Up (x.down (K.pow ι ⊔ S)) (x.down (c.K.pow ι ⊔ S)) :=
    .preimage (.inter fun _ => .comap (by simpa using up.sup (.const s) (by simp [z, rk_bot])) _) mem.along
  rw [z, rk_bot] at z'
  have a : rk (x.down (c.K.pow ι ⊔ S)) ≤ rk S / c.size := by
    rw [x.rk_down (by sites), rU, rk_bot, sub_zero]; gcongr
    have e : (c.K.pow ι ⊔ S) ⊓ (U ⊓ c.frame.K 0).pow ι ⊓ c.K.pow ι = ⊥ := bot_unique fun y h => funext fun n =>
      congrFun (mem_bot.1 (i.inf_eq_bot.le (show (fun _ => y n) ∈ c.K ⊓ U from ⟨mem_pow.1 h.2 n, (mem_pow.1 h.1.2 n).1⟩))) ()
    have := excess_mono₃ (inf_le_left (a := c.K.pow ι ⊔ S) (b := (U ⊓ c.frame.K 0).pow ι)) (le_refl (c.K.pow ι))
    grw [excess_eq_rank_sub_rank_inf₂, e, excess_sup_le₂, excess_self₃, excess_le_rk₂] at this; simpa [rk_bot] using this
  have a' : rk S / c.size ≤ rk (x.down (K.pow ι ⊔ S)) := by
    rw [x.rk_down (by sites), rU, rk_bot, sub_zero]; gcongr
    have h := rk_mono (sup_le (sup_le lK (sl.trans (v.Γ_le ..))) (show (U ⊓ c.frame.K 0).pow ι ≤ _ by gcongr; exact inf_le_right))
    have := rk_sup_add_inf (K.pow ι ⊔ S) ((U ⊓ c.frame.K 0).pow ι)
    rw [rk_pow] at h; rw [rk_pow, rU, ← c.corank l] at this; rw [show (⊥ : k.Sub Unit).pow ι = ⊥ by simp, excess_bot₂]
    linarith [rk_sup_add_inf (K.pow ι) S]
  refine ⟨_, _, UP, (a.trans a').antisymm UP.rk_le, mem.down (Class.bot _) (v.const.sup (v.const.pow c.const) s), ?_⟩
  have e : exc B (x.down (K.pow ι ⊔ S)) ≤ 2 * ε := by
    rw [x.excess_down_right_eq_div (by sites) (by sites), rU, rk_bot, sub_zero, div_le_iff₀ q]
    grw [← le_sup_left (a := K.pow ι ⊔ S), inf_le_right (a := U), le_sup_right (a := K.pow ι) (b := B ⊓ _), excess_triangle₄ _ (v.Γ c.frame B ⊔ K.pow ι), excess_le_dist₂,
      dist_comm, near, excess_of_ge₂ (sup_le le_sup_right (le_sup_of_le_left sl))]
    linarith [rk_sup_add_inf (K.pow ι) S, exc.eq_1 (v.Γ c.frame B) (K.pow ι)]
  linarith [dist_eq_two_mul_excess B (x.down (K.pow ι ⊔ S)), UP.rk_le, (div_le_iff₀' q).2 (rS.trans_le (j.1.trans j.2))]

theorem exists_point : ∃ p : Maass.PPoint v.field k, p.Fixes v.const ∧ (∀ (ι : Type) [Finite ι] (A : k.Sub ι), v.field A → v.const (p A)) ∧
    ∀ c ∈ Z.set, p (c.frame.K (c.profile.about v.pt)) = c.K := by
  have dense {ι : Type} [Finite ι] {A : k.Sub ι} (a : v.field A) (ε) (p : ε > 0) : ∃ B X, (Z.Up B X ∧ rk X = rk B ∧ v.const X) ∧ dist B A < ε := by
    obtain ⟨B, b, d⟩ := v.exists_subbundle_dist_lt₃ a (half_pos p)
    obtain ⟨A', X, u, r, c, e⟩ := Z.exists_near b (ε := ε / 8) (by positivity)
    exact ⟨A', X, ⟨u, r, c⟩, by linarith [dist_triangle A B A', dist_comm A A']⟩
  obtain ⟨p, h⟩ := exists_pPoint (F := v.field) (fun A X => Z.Up A X ∧ rk X = rk A ∧ v.const X) dense (·.2.1)
    (fun f _ _ _ _ a b => by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [(a.1.inf (b.1.comap f)).rk_le, a.2.1]) fun g _ _ a => ⟨a.1.copy g, by simpa using a.2⟩
  refine ⟨p, ⟨v.const_le, fun c => h (v.const_le c) ⟨.const c, rfl, c⟩⟩, fun _ _ A a => v.const.closed.of_dist fun ε e => ?_,
    fun c m => h (v.field_K c.mem _) ⟨.kernel m, by simp [c.rk_eq, Frame.rk_K], c.const⟩⟩
  obtain ⟨B, X, u, d⟩ := dense a ε e
  exact ⟨X, u.2.2, by grw [← h u.1.1.1 u, dist_comm, p.dist_le u.1.1.1 a]; exact d⟩

end Cells
end Grand.Line
