import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Vanishing

noncomputable section

namespace FormsAsCovers.Cover.Eqns
open GaussianFoundations GaussianFoundations.Galois Rules Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow FormsAsCovers.Powers.Bands
open Maass (GraphIso)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {χ ψ θ : Z → ℝ} {η ε d w w' : ℝ} {J J' : L.Place → ℝ} {M : L.Sub Unit}

def Sums (F : Rules.Factor c.square) : Prop :=
  ∀ J A ⦃B⦄, F.Off B → Bdl B → F.width * exc (F.Γ A ⊔ F.Γ B) (F.van J) ≤ c.square.len J A B + rk B * c.square.degree J

theorem frequently_sums : ∃ᶠ F in Cross.wide c.square, Sums F := by
  have ex (p : {S : Set Site // S.Countable} × ℝ) : ∃ F : Rules.Factor c.square, (p.2 ≤ F.width ∧ Disjoint p.1.1 F.sites) ∧ Sums F := by
    obtain ⟨f, e, -⟩ := exists_frame c ⌈p.2⌉₊.succ_pos Set.countable_empty
    obtain ⟨g, d⟩ := Site.exists_disjoint f.factor.countable p.1.2
    refine ⟨f.factor.copy g, ⟨(Nat.le_ceil _).trans (Nat.cast_le.2 (e ▸ Nat.le_succ _)), d⟩, fun J A B o b => ?_⟩
    have r : c.Regular J.1 := J.2
    have good : f.Good (perm g⁻¹ B) := ⟨⟨c.square.copious_reg.perm _ o.1, (on_image_perm (g := g)).1 (by rw [Set.image_compl_eq g.bijective, perm_perm_inv]; exact o.2)⟩, by simpa⟩
    obtain ⟨A', ⟨a, le⟩, eq⟩ := f.exists_Γ (perm g⁻¹ A)
    have s := Class.sup _ (f.dom_sheaf a) (f.dom_sheaf good)
    change f.k * exc (perm g (f.Γ _) ⊔ perm g (f.Γ _)) (perm g (f.van J.1)) ≤ excMod J.1 A B + rk B * ∫ v, J.1 v
    grw [← Hom.map_sup, Emb.excess_hom_eq, eq, f.Γ_eq good le_rfl rfl, sup_le (f.sec_mono (f.dom_sheaf a) s le_sup_left) (f.sec_mono (f.dom_sheaf good) s le_sup_right),
      Frame.van, ← f.place_left_eq_pack, Frame.sec, f.mul_exc_put_put (f.off_Γ s) (by have := f.off_van J.1; in_class), c.σ.vanLaws.excess_le_lenMod (f.dom s) r,
      ← excMod_perm r.integrable r.nonneg g⁻¹, ← excMod_mono r.integrable r.nonneg le le_rfl, excMod_eq r.integrable r.nonneg a.2 good.2]
    simp
  have : Nonempty {S : Set Site // S.Countable} := ⟨∅, Set.countable_empty⟩
  refine (hasBasis_iInf_principal (ι := {S : Set Site // S.Countable} × ℝ) ?_).frequently_iff.2 fun p _ => ex p
  exact fun p q => ⟨(⟨_, p.1.2.union q.1.2⟩, max p.2 q.2), fun _ h => ⟨le_sup_left.trans h.1, h.2.mono_left le_sup_left⟩,
    fun _ h => ⟨le_sup_right.trans h.1, h.2.mono_left le_sup_right⟩⟩

variable (c) in
structure Cell extends Rules.Factor c.square where
  sums : Sums toFactor
  α : Z → ℝ
  diagonal : c.square.Diagonal 1 α
  le : mass α ≤ width

variable (c) in
structure Cells where
  (a b : Cell c)
  apart : Disjoint a.sites b.sites
  m : ℕ
  card : m * (mass a.α * mass b.α) = a.width * b.width

namespace Cell
variable (a : Cell c)

variable (c) in
def fine : Filter (Cell c) := comap (fun a => (a.toFactor, a.α)) ((Cross.wide c.square).curry c.square.thin)

theorem eventually {p : Rules.Factor c.square → (Z → ℝ) → Prop} (h : ∀ᶠ F in Cross.wide c.square, ∀ᶠ α in c.square.thin, p F α) : ∀ᶠ a in fine c, p a.toFactor a.α :=
  Eventually.comap (p := fun x : _ × _ => p x.1 x.2) (eventually_curry_iff.2 h) _

theorem eventually_thin {p : (Z → ℝ) → Prop} (h : ∀ᶠ α in c.square.thin, p α) : ∀ᶠ a in fine c, p a.α := eventually (p := fun _ => p) (.of_forall fun _ => h)

theorem eventually_wide (w : ℝ) : ∀ᶠ a in fine c, w ≤ a.width := eventually (p := fun F _ => w ≤ F.width) ((Cross.wide_gt w).mono fun _ h => .of_forall fun _ => h.le)

abbrev jet (z : Z) : L.Sub Unit := a.K (Z.shift z a.α)

theorem bundle_jet (z) : Bdl (a.jet z) := a.bundle_kernel_of_finite (a.diagonal.fin.shift z).1

theorem tr_K' (z) : c.tr z (a.K a.α) = a.jet z := a.tr_K a.diagonal.fin.profile z

theorem rk_jet (z) : rk (a.jet z) = 1 - mass a.α / a.width := by
  have r := a.rk_K (a.diagonal.fin.profile.shift z); have := a.width_pos
  rw [mass_shift, max_eq_left (sub_nonneg.2 a.le)] at r; field_simp; linarith

open Classical in
def zeros (J : L.Place → ℝ) : L.Sub Unit := if h : c.Regular J then a.van ⟨J, h⟩ else ⊤

theorem zeros_eq (h : c.Regular J) : a.zeros J = a.van ⟨J, h⟩ := dite_eq_left h

@[simp] theorem zeros_zero : a.zeros 0 = ⊤ := (a.zeros_eq c.C.regularLaws.zero).trans a.van_zero

theorem const_zeros (J) : c.square.Const (a.zeros J) := by unfold zeros; split_ifs; exacts [a.const_van _, Class.top _]

end Cell

namespace Cells
variable (x : Cells c)

abbrev flip : Cells c := ⟨x.b, x.a, x.apart.symm, x.m, by linarith [x.card]⟩

variable (c) in
def fine : Filter (Cells c) := comap a (Cell.fine c) ⊓ comap b (Cell.fine c)

theorem both {p : Cell c → Prop} (h : ∀ᶠ a in Cell.fine c, p a) : ∀ᶠ x in fine c, p x.a ∧ p x.b := inter_mem_inf (h.comap a) (h.comap b)

theorem tendsto_flip : Tendsto flip (fine c) (fine c) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_right), tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left)⟩

instance : (fine c).NeBot := by
  have ex {s} (m : s ∈ Cell.fine c) {S : Set Site} (k : S.Countable) : ∃ a ∈ s, Disjoint S a.sites ∧ ∃ n : ℕ, n * mass a.α = a.width := by
    obtain ⟨t, m, sub⟩ := m
    obtain ⟨F, u, h, d⟩ := (frequently_sums.and_eventually ((eventually_curry_iff.1 m).and (Cross.wide_disjoint k))).exists
    obtain ⟨α, n, h, a, l⟩ := ((c.square.frequently_thin F.width_pos).and_eventually (h.and ((c.square.eventually_diagonal one_pos).and
      (c.square.eventually_mass_le F.width_pos)))).exists
    exact ⟨⟨F, u, α, a, l⟩, sub h, d, n⟩
  refine inf_neBot_iff.2 fun _ ⟨_, m, u⟩ _ ⟨_, n, v⟩ => ?_
  obtain ⟨a, p, -, i, e⟩ := ex m Set.countable_empty
  obtain ⟨b, q, d, j, e'⟩ := ex n a.countable
  exact ⟨⟨a, b, d, i * j, by rw [← e, ← e']; push_cast; ring⟩, u p, v q⟩

theorem one : x.m * (mass x.a.α / x.a.width * (mass x.b.α / x.b.width)) = 1 := by
  have := x.a.width_pos; have := x.b.width_pos; field_simp; linarith [x.card]

def vol : ℝ := x.a.width * x.b.width

theorem vol_pos : 0 < x.vol := mul_pos x.a.width_pos x.b.width_pos

abbrev ker (z : Z) (y : c.Point) : L.Sub (Fin x.m) := (x.a.jet z ⊔ y (x.b.jet z)).pow _

theorem eventually_ker (z) : ∀ᶠ y : c.Point in c.generic, rk (y (x.b.jet z)) = 1 - mass x.b.α / x.b.width ∧ rk (x.ker z y) = Nat.card (Fin x.m) - 1 ∧
    c.tr z ((x.a.K x.a.α).pow _) ⊔ y (c.tr z ((x.b.K x.b.α).pow _)) = x.ker z y := by
  filter_upwards [c.eventually_dom (x.b.alg_K (Z.shift z x.b.α))] with y d
  have r : rk (y (x.b.jet z)) = _ := (y.emb.rk_eq d).trans (x.b.rk_jet z)
  refine ⟨r, ?_, ?_⟩
  · rw [rk_pow, (On.indep (x.a.on_K _) (y.on (x.b.on_K _)) x.apart).rk_sup, r, x.a.rk_jet, Nat.card_fin]; linarith [x.one]
  · rw [PHom.map_pow (c.tr z).toPHom (x.a.alg_K _), PHom.map_pow (c.tr z).toPHom (x.b.alg_K _), x.a.tr_K', x.b.tr_K', PHom.map_pow y.emb.toPHom d, ← pow_sup]

def ideal (ψ : Z → ℝ) (V : (L.Place → ℝ) × (L.Place → ℝ)) (w w' : ℝ) : L.Sub Unit := polys x.a.toFactor x.b.toFactor ψ w w' ⊓ (x.a.zeros V.1 ⊓ x.b.zeros V.2)

theorem const_ideal (ψ V w w') : c.square.Const (x.ideal ψ V w w') := by
  have := x.a.const_zeros V.1; have := x.b.const_zeros V.2; unfold ideal polys; member

theorem ideal_anti {V} (p : IsOpenProfile χ) (q : IsOpenProfile ψ) (l : χ ≤ ψ) : x.ideal ψ V w w' ≤ x.ideal χ V w w' := by
  unfold ideal polys; grw [x.a.K_anti p.profile q.profile l]

theorem rk_ideal (o : IsOpenProfile ψ) (j : c.Regular J) (j' : c.Regular J') (l : w ≤ x.a.width) (l' : w' ≤ x.b.width) :
    x.vol * rk (x.ideal ψ (J, J') w w') = c.square.V ψ (w - ∫ v, J v) (w' - ∫ v, J' v) := by
  have := x.apart
  let i : c.square.Div := ⟨J, j⟩
  have h := x.b.rk_sections (A := x.a.van i ⊓ x.a.K ψ ⊓ x.a.T w) (by member) (by member) l' ⟨J', j'⟩
  refine .trans ?_ ((congrArg (x.a.width * ·) h).trans (x.a.h0_van_K i o l _))
  rw [x.b.Γ_inf, x.b.Γ_inf, x.b.Γ_eq (x.a.van i), x.b.Γ_eq (x.a.T w), vol, mul_assoc, ideal, polys, x.a.zeros_eq j, x.b.zeros_eq j']
  congr 3; ac_rfl

theorem eventually_share (k : Rules.Within χ ψ) (o : IsOpenProfile ψ) (j : c.Regular J) (j' : c.Regular J') (p : 0 ≤ d) (l : w ≤ mass χ + (∫ v, J v) + d)
    (l' : w' ≤ comass ψ + (∫ v, J' v) + d) : ∀ᶠ x in fine c, ∀ M ≤ x.ideal ψ (J, J') w w', c.C M → ∀ᶠ y : c.Point in c.generic,
      x.vol * rk M ≤ (d + mass x.a.α) * (d + mass x.b.α) * (x.m * exc M (x.a.K x.a.α ⊔ y (x.b.K x.b.α))) := by
  obtain ⟨δ, δ0, lead⟩ := Rules.Factor.leading c.square k.adj o.adj
  filter_upwards [both (Cell.eventually_wide w), both (Cell.eventually_wide w'), both (Cell.eventually_thin (c.square.eventually_diagonal δ0))] with x ⟨u, _⟩ ⟨_, u'⟩ ⟨_, thin⟩ M le cM
  have dis := x.apart; have a := x.a.diagonal; have b := x.b.diagonal; have zero := (IsOpenProfile.zero (Z := Z)).profile
  obtain ⟨i, i', di, di', le⟩ : ∃ i i' : c.square.Div, c.square.degree i = ∫ v, J v ∧ c.square.degree i' = ∫ v, J' v ∧
      M ≤ x.b.Γ (x.a.K ψ) ⊓ x.a.T w ⊓ x.b.T w' ⊓ (x.a.van i ⊓ x.b.van i') := ⟨⟨J, j⟩, ⟨J', j'⟩, rfl, rfl, by rwa [ideal, x.a.zeros_eq j, x.b.zeros_eq j'] at le⟩
  have second := mass_mul_excess_le (X := ⊥) x.b.toFactor b.fin.profile cM (Class.bot _) (Class.bot _) p fun A q m => by
    have z := (x.b.rk_sections_K (x.a.K ψ) i' q u').trans_le ((h0_bot_mono le_rfl (by linarith)).trans (x.a.h0_K_comass o).le)
    have := rk_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right z x.b.width_pos) (rk_nonneg _))
    rw [sup_bot_eq]; exact le_trans (by order) this.le
  have sub : M ≤ x.b.K x.b.α ⊔ x.a.K χ := le_trans (by order) (show x.b.Γ (x.a.K ψ) ≤ _ by simpa [Rules.Factor.symm dis o] using lead dis.symm thin.thin zero zero)
  filter_upwards [Curve.fine, c.eventually_dom (c.alg_of_const cM), eventually_comap.1 (x.a.val_K.and (x.b.val_K.and (x.a.van_add_graph i)))] with y f dom h
  let pt : c.square.Point := ⟨y, f⟩
  obtain ⟨va, vb, add⟩ := h pt rfl
  have da : y.Dom _ := (va χ k.1).1; have db : y.Dom _ := (vb _ b.fin.profile).1
  replace sub := y.emb.toPHom.mono dom (Class.sup _ db da) sub
  rw [PHom.map_sup _ db da, y.map_const cM, show y (x.a.K χ) = _ from (va χ k.1).2] at sub
  have oY : On x.a.sitesᶜ (y (x.b.K x.b.α)) := y.on (by member)
  have first := mass_mul_excess_le x.a.toFactor a.fin.profile cM (y.const (x.b.K x.b.α)) oY p fun A q m => by
    have z := x.a.rk_van_K (i + c.square.graph pt χ) q u
    rw [map_add, c.square.degree_graph _ k.1, max_eq_right (by linarith), mul_eq_zero_iff_left x.a.width_pos.ne', rk_eq_zero, add χ k.1] at z
    conv_rhs => rw [← bot_sup_eq (y _), ← z, inf_sup_indep x.a.indep x.a.indep, inf_sup_indep x.a.indep x.a.indep, inf_sup_indep x.a.indep x.a.indep]
    clear * - sub le; order
  have := a.mass_pos; have := b.mass_pos
  rw [excess_bot₂, sup_bot_eq] at second; rw [vol, ← x.card]
  rw [← y.emb.exc_apply_apply dom db, y.map_const cM] at second
  linarith [mul_le_mul_of_nonneg_left second (show 0 ≤ x.m * mass x.a.α by positivity), mul_le_mul_of_nonneg_left first (show 0 ≤ x.m * (d + mass x.b.α) by positivity)]

def Onto (N : L.Sub (Fin x.m)) (η : ℝ) : Prop := c.C N ∧ x.m - η ≤ joint c (N ⊔ (x.a.K x.a.α).pow _) ((x.b.K x.b.α).pow _)

variable {x} {N : L.Sub (Fin x.m)}

theorem Onto.mono (h : x.Onto N η) (l : η ≤ ε) : x.Onto N ε := ⟨h.1, by linarith [h.2]⟩

theorem Onto.flip (h : x.Onto N η) : x.flip.Onto N η := ⟨h.1, h.2.trans (joint_swap (Class.pow _ (x.a.alg_K _)) (Class.pow _ (x.b.alg_K _)) h.1).ge⟩

theorem Onto.eventually (h : x.Onto N η) (z) : ∀ᶠ y : c.Point in c.generic, 1 - η ≤ exc N (x.ker z y) := by
  have a : c.Alg ((x.a.K x.a.α).pow (Fin x.m)) := Class.pow _ (x.a.alg_K _); have b : c.Alg ((x.b.K x.b.α).pow (Fin x.m)) := Class.pow _ (x.b.alg_K _)
  have s := Class.sup _ (c.alg_of_const h.1) a
  filter_upwards [eventually_joint (c.alg_tr z s) (c.alg_tr z b), x.eventually_ker z] with y ⟨j, _⟩ ⟨_, r, e⟩
  rw [joint_tr s b, PHom.map_sup _ (c.alg_of_const h.1) a, sup_assoc, e, c.tr_const h.1] at j
  rw [exc, j, r, Nat.card_fin]; linarith [h.2]

theorem exists_onto (rich : (consts c).Rich) (k : c.C M) (big : 1 ≤ x.m * rk M) (h : ∀ᶠ y : c.Point in c.generic, 1 - η ≤ x.m * exc M (x.a.K x.a.α ⊔ y (x.b.K x.b.α))) :
    ∃ Φ : L.Sub (Fin x.m ⊕ Unit), c.C Φ ∧ GraphIso Φ ⊥ (Φ.map .fst) ⊥ ⊤ ∧ Φ.map .fst ≤ M.pow _ ∧ x.Onto (Φ.map .fst) η := by
  have a : c.Alg ((x.a.K x.a.α).pow (Fin x.m)) := Class.pow _ (x.a.alg_K _); have b : c.Alg ((x.b.K x.b.α).pow (Fin x.m)) := Class.pow _ (x.b.alg_K _)
  obtain ⟨y, l, f, d, -, r, e⟩ := (h.and (Curve.fine.and ((c.eventually_dom b).and (x.eventually_ker 1)))).exists
  simp only [c.tr_one] at e
  have cM : c.C (M.pow (Fin x.m)) := Class.pow _ k
  obtain ⟨C, le, cC, bot, rC⟩ := exists_compl rich (e ▸ Class.sup _ a (c.alg_of_const (y.const _))) cM
  obtain ⟨N, cN, ge, sub, one⟩ := rich.exists_between (t := 1) cC cM le (by rw [rC, exc, r]; linarith [rk_le_card (M.pow _ ⊔ x.ker 1 y)]) (by rwa [rk_pow, Nat.card_fin])
  obtain ⟨Φ, cΦ, iso⟩ := rich.exists_graphIso (Class.bot _) cN (Class.bot _) (Class.top (ι := Unit) _) bot_le bot_le (by simp [one])
  refine ⟨Φ, cΦ, ?_⟩
  rw [iso.source]
  refine ⟨iso, sub, cN, ?_⟩
  have aN := c.alg_of_const cN; have aY := c.alg_of_const (y.const ((x.b.K x.b.α).pow (Fin x.m)))
  obtain ⟨p, ⟨j, -⟩, dN, da, dY⟩ := ((eventually_joint (Class.sup _ aN b) a).and ((c.eventually_dom aN).and ((c.eventually_dom a).and (c.eventually_dom aY)))).exists
  have same := p.emb.rk_eq (Class.sup _ dN (Class.sup _ da dY))
  rw [PHom.map_sup _ dN (Class.sup _ da dY), PHom.map_sup _ da dY, p.map_const cN, p.map_const (y.const _), ← sup_assoc, e] at same
  grw [← joint_swap a b cN, ← j, sup_right_comm, ← rk_sup_le_generic f d (Class.sup _ cN (p.const _)), same, ← ge]
  have s := rk_sup_add_inf C (x.ker 1 y)
  rw [bot, rk_bot, r, rC, exc, ← pow_sup, rk_pow, rk_pow] at s
  simp only [Cell.jet, shift_one, Nat.card_fin] at s ⊢; rw [exc] at l; linarith

end Cells
end FormsAsCovers.Cover.Eqns
