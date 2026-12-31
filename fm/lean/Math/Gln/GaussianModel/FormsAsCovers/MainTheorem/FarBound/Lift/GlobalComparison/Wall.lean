import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Macaulay

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Filter Worlds
open Hall (act act_comp)
open FormsAsCovers.Bound.Flat (Values)
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {F F' : 𝔸.Mod R} {γ η η' w : ℝ}

variable (r) in
def gap : ℕ := (numbers r).b - (r + 1)

theorem b_eq : (numbers r).b = r + 1 + gap r ∧ r + 1 ≤ gap r := by have := (numbers r).wide; unfold gap; omega

theorem isIso_of_flat {𝒰 : Set (Chart A)} {y} (inv : Inv 𝒰 F) (flat : Flattens 𝒰 y ∨ y ∈ Submonoid.closure (Chart.u '' 𝒰)) (n : ℕ) : IsIso (sec (y ^ n).cen (y ^ n).g F) :=
  flat.elim (fun ⟨_, m, d, _⟩ => isIso_sec.2 ((divides_of (pow_dvd_pow_of_dvd d n)).inverts (isIso_sec.1 (inv.isIso (pow_mem m n))))) fun m => inv.isIso (pow_mem m n)

variable (A) in
structure Walled where
  h : G
  (charts walls : Set (Chart A))
  (y v e : Axes.Form 𝒜)
  far : Support A
  N : ℕ
  ample : IsAmple A h
  mem : y ∈ Submonoid.closure (Chart.u '' charts)
  flat : Flattens (charts ∪ walls) (y * v) ∨ y * v ∈ Submonoid.closure (Chart.u '' (charts ∪ walls))
  nef : y.g + v.g ∈ A.nef
  eq : far.h = h + (y.g + v.g)
  none : far.charts = ∅
  small : ∀ c ∈ charts ∪ walls, Dom A ((huge r)⁻¹ • h) c.u.g
  few : ∀ c ∈ charts, c.n ≤ huge r
  pos : 0 < N
  deg : e.g = (N : ℝ)⁻¹ • (h + y.g)
  dvd : v ^ gap r ∣ e
  den : FreeRing (Sym A)
  num : Frac A → FreeRing (Sym A)
  seen : Set (Chart A)
  seen_le : seen ⊆ charts

namespace Walled
variable (β : Walled A)

theorem exists_length : ∃ n, ∀ x : B, ∃ (ι : Type) (_ : Fintype ι) (i : ι → Arrows β.charts), (∀ k, (i k).1.2.length ≤ n) ∧
    ∀ (R : Type) [Ring R] [BigLength R] (X : 𝔸.Mod R), Inv β.charts X → (coh 0 X).act _ ((numbers r).b • β.h + (β.y ^ gap r).g) x =
      (∑ k, arrowOp ((r + 1) • β.h) ((numbers r).b • β.h) X (i k).1) ≫ (coh 0 X).act _ _ (β.y ^ gap r).x := by
  have nef := β.ample.nef
  obtain ⟨n, key⟩ := exists_arrows β.charts ((r + 1) • β.h) ((numbers r).b • β.h) (fun c m g k => by
    rw [add_comm c.u.g, ← add_assoc]
    have d := (((β.small c (.inl m)).smul c.n.cast_nonneg).congr (b := c.n • c.u.g)).of_le nef ((mul_inv_le_iff₀ huge_pos).2 ((β.few c m).trans (one_mul _).ge))
    exact fun _ => c.skoda (by convert add_mem (add_mem (nef_sub nef (show r + 2 ≤ (numbers r).b by have := (numbers r).wide; omega)) k) d.2 using 1; module))
    (pow_mem β.mem (gap r))
  refine ⟨n, fun x => ?_⟩
  simpa only [GrMod.act_decompose] using
    key (DirectSum.decompose 𝒜 x ((numbers r).b • β.h + (β.y ^ gap r).g - (r + 1) • β.h)) (by rw [sub_add_eq_add_sub]; exact Subtype.prop _)

def length : ℕ := β.exists_length.choose

def letters : Set (FreeRing (Sym A)) := insert β.den (β.num '' {f | f.1 ∈ β.charts})

def polys : Set (FreeRing (Sym A)) := insert (.of .row) {y | ∃ (ι : Type) (_ : Fintype ι) (x : ι → B) (l : ι → List _),
  (∀ k, (l k).length = β.length ∧ ∀ a ∈ l k, a ∈ β.letters) ∧ ∑ k, .of (.sec (x k)) * (l k).prod = y}

variable (F γ) in
structure IsThick : Prop where
  narrow : r * len ((coh 0 F).obj ((numbers r).b • β.h)) ≤ β.N * γ
  inj : len ((coh 0 F).obj ((numbers r).b • β.h)) ≤ rank ((coh 0 F).act ((numbers r).b • β.h) ((numbers r).b • β.h + β.e.g) β.e.x) + γ

theorem reach_le {𝒰 : Set (Chart A)} (inv : Inv (β.charts ∪ β.walls) F) (inv' : Inv (β.charts ∪ β.walls) F') (t : β.IsThick F γ) (t' : β.IsThick F' γ) {V}
    (u : V ⟶ (coh 0 F).obj ((r + 1) • β.h)) (u' : V ⟶ (coh 0 F').obj ((r + 1) • β.h)) :
    letI far (F : 𝔸.Mod R) (i : Arrows 𝒰) := (coh 0 F).act ((r + 1) • β.h) _ ((β.y * β.v) ^ (r + 1)).x ≫ arrowOp ((r + 1) • β.far.h) ((numbers r).b • β.far.h) F i.1
    letI near (F : 𝔸.Mod R) (i : Arrows 𝒰) := arrowOp ((r + 1) • β.h) ((numbers r).b • β.h + (β.y ^ gap r).g) F i.1
    (reach fun i => biprod.lift (u ≫ far F i) (u' ≫ far F' i)) ≤ (reach fun i => biprod.lift (u ≫ near F i) (u' ≫ near F' i)) + 4 * γ := by
  obtain ⟨q, fac⟩ := β.dvd
  let M := pair (coh 0 F) (coh 0 F')
  let f (i : Arrows 𝒰) : V ⟶ M.obj ((r + 1) • β.h) := biprod.lift (u ≫ (cohMap (fracs i.1.2 F)).app _) (u' ≫ (cohMap (fracs i.1.2 F')).app _)
  obtain ⟨c, ec⟩ : ∃ c, (numbers r).b • β.h + ((β.y * β.v) ^ gap r).g = c := ⟨_, rfl⟩
  have unit {F : 𝔸.Mod R} (inv : Inv (β.charts ∪ β.walls) F) {z} (m : Flattens (β.charts ∪ β.walls) z ∨ z ∈ Submonoid.closure (Chart.u '' (β.charts ∪ β.walls))) {a b}
      (e : a + (z ^ gap r).g = b) : IsIso ((coh 0 F).act a b (z ^ gap r).x) := have := isIso_of_flat inv m (gap r); e ▸ isIso_act (y := (z ^ gap r).cen) (g := (z ^ gap r).g) ..
  have my := Submonoid.closure_mono (Set.image_mono (Set.subset_union_left (t := β.walls))) β.mem
  have key {F : 𝔸.Mod R} (inv : Inv (β.charts ∪ β.walls) F) (t : β.IsThick F γ) : len ((coh 0 F).obj c) ≤ rank ((coh 0 F).act c (c + q.g) q.x) + γ ∧
      r * len ((coh 0 F).obj ((numbers r).b • β.h + (β.y ^ gap r).g)) ≤ β.N * γ := by
    have := unit inv β.flat ec; have := unit inv (.inr my) (a := (numbers r).b • β.h) rfl
    have := unit inv (.inr my) (a := (numbers r).b • β.h + β.e.g) (b := c + q.g) (by simp only [← ec, fac, Grand.GradedComplexes.pow_g, Grand.GradedComplexes.mul_g]; module)
    rw [← len_congr (asIso ((coh 0 F).act ((numbers r).b • β.h) c ((β.y * β.v) ^ gap r).x)), ← rank_epi_comp ((coh 0 F).act ((numbers r).b • β.h) c ((β.y * β.v) ^ gap r).x),
      ← len_congr (asIso ((coh 0 F).act ((numbers r).b • β.h) ((numbers r).b • β.h + (β.y ^ gap r).g) (β.y ^ gap r).x)),
      GrMod.act_comp _ (by simpa [← ec] using ((β.y * β.v) ^ gap r).mem), ← Grand.GradedComplexes.mul_x, show q * (β.y * β.v) ^ gap r = β.y ^ gap r * β.e by rw [fac, mul_pow, mul_comm, mul_assoc],
      Grand.GradedComplexes.mul_x, ← GrMod.act_comp _ (b := (numbers r).b • β.h + β.e.g) (by simpa using β.e.mem), rank_comp_mono]
    exact ⟨t.2, t.1⟩
  have grow := spanned_add_le f (β.ample.add (nef_of_mem β.mem)) b_eq.2 β.pos
  rw [← β.deg, show (r + 1) • β.h + gap r • (β.h + β.y.g) = (numbers r).b • β.h + (β.y ^ gap r).g by rw [b_eq.1, Grand.GradedComplexes.pow_g]; module,
    show (numbers r).b • β.h + (β.y ^ gap r).g + β.e.g = c + q.g by simp only [← ec, fac, Grand.GradedComplexes.pow_g, Grand.GradedComplexes.mul_g]; module] at grow
  grw [(div_le_iff₀ (c := (β.N : ℝ)) (a := 2 * γ) (mod_cast β.pos)).2 (by rw [len_biprod]; linarith only [(key inv t).2, (key inv' t').2])] at grow
  have up := spanned_le f q (b := c) rfl
  rw [len_biprod, show rank (M.act c (c + q.g) q.x) = _ from rank_biprod_map ..] at up
  calc _ ≤ spanned f c := le_trans (Among.le fun _ _ z i => by
        refine .trans (eq_whisker ?_ _) (z (i, i.1.1))
        have e (F : 𝔸.Mod R) := act_swap (coh 0 F) (a := (r + 1) • β.h) (b := c) (c := (r + 1) • β.far.h) (d := (numbers r).b • β.far.h) ((β.y * β.v) ^ (r + 1)) i.1.1
          (by simp [β.eq]) (by simp only [← ec, β.eq, b_eq.1, Grand.GradedComplexes.pow_g, Grand.GradedComplexes.mul_g]; module)
        apply biprod.hom_ext <;> simp [f, M, arrowOp, GrMod.Hom.comm_assoc, e]) (reach_comp_le _ (M.act c ((numbers r).b • β.far.h) ((β.y * β.v) ^ (r + 1)).x))
    _ ≤ spanned f ((numbers r).b • β.h + (β.y ^ gap r).g) + 4 * γ := by linarith only [grow, up, (key inv t).1, (key inv' t').1]
    _ ≤ _ := add_le_add (Among.le fun _ _ z i => .trans (eq_whisker (by apply biprod.hom_ext <;> simp [f, M, arrowOp]) _) (z ⟨(i.2, i.1.1.2), i.1.2⟩)) le_rfl

variable {V V' : Values} (P : Part A) (T : ∀ V : Values, 𝔸.Mod V.R → ℝ)

theorem small_all (eq : P.D.h = β.h) : ∀ c ∈ P.D.charts ∪ (β.charts ∪ β.walls), Dom A ((huge r)⁻¹ • P.D.h) c.u.g := fun c m =>
  m.elim (fun m => P.D.small _ (.inl ⟨c, m, rfl⟩)) fun m => eq ▸ β.small c m

structure Clears {D : Support A} {X : Ops (Sym A) (Spaces R)} (n : D.Near X.e F η) : Prop where
  frac (f : Frac A) : f.1 ∈ β.charts →
    act (poly X.e) (β.num f) ≫ n.fst ≫ (coh 0 F).act _ ((r + 1) • D.h + f.1.u.g) f.1.u.x = act (poly X.e) β.den ≫ n.fst ≫ (coh 0 F).act _ _ (f.1.s f.2).x
  comm (f : Frac A) : f.1 ∈ β.charts → act (poly X.e) (β.num f) ≫ act (poly X.e) β.den = act (poly X.e) β.den ≫ act (poly X.e) (β.num f)
  error : ∃ x : X ⟶ X, x.f ≫ n.fst = act (poly X.e) (β.den ^ β.length) ≫ n.fst ∧ isoError x.f ≤ η
  inv : Inv β.seen F
  seen (f : Frac A) : f.1 ∈ β.seen → X.e (.frac f) ≫ n.fst ≫ (coh 0 F).act _ ((r + 1) • D.h + f.1.u.g) f.1.u.x = n.fst ≫ (coh 0 F).act _ _ (f.1.s f.2).x

variable (η w) in
structure Holds (Z : Ops (Sym A) (Spaces V.R)) : Prop where
  eq : P.D.h = β.h
  inside (V : Values) {Y : 𝔸.Mod V.R} : Inv (P.D.charts ∪ β.seen) Y → β.far.Has Y → Inv (β.charts ∪ β.walls) Y
  close (V : Values) {Y} : P.D.Has Y → Inv (β.charts ∪ β.walls) Y → β.far.Has Y → |P.t V Y - T V Y| ≤ w * size P.D.h Y
  near : ∃ (F : _) (n : P.D.Near Z.e F η), β.Clears n ∧ β.far.Has F ∧ w * size P.D.h F ≤ η ∧ β.IsThick F η

variable {β P T} {P' : Part A} {Z : Ops (Sym A) (Spaces V.R)} {Z' : Ops (Sym A) (Spaces V'.R)}

abbrev Holds.localClassOfWall (h : β.Holds η w P T Z) (U : Values) : (Wider.Bridge.mk β.far).ApproximatingChartedClass (T U) w where
  D := P.D
  y := β.y * β.v
  eq := h.eq ▸ β.eq
  charts := P.D.charts ∪ (β.charts ∪ β.walls)
  own := P.D.charts ∪ β.seen
  sub := Set.subset_union_left
  sub' := β.none.trans_subset (Set.empty_subset _)
  small := β.small_all P h.eq
  small' c m := ((β.small_all P h.eq c (m.elim id (.imp_right fun m => .inl (β.seen_le m)))).add
    ((Dom.zero β.nef).smul (inv_pos.2 (huge_pos (r := r))).le)).congr (by simp [β.eq, h.eq])
  flat := have le := Submonoid.closure_mono (Set.image_mono (f := Chart.u) (Set.subset_union_right (s := P.D.charts) (t := β.charts ∪ β.walls)))
    β.flat.imp (.imp fun _ => .imp_left (@le _)) (@le _)
  t := P.t U
  test := P.test U
  inv_own_of_inv_charts k := k.mono fun _ => .imp_right fun m => .inl (β.seen_le m)
  inv_charts k far c m := m.elim (k c <| .inl ·) (h.inside U k far c)
  close x k := h.close U x (k.mono Set.subset_union_right)

theorem exists_list {l : List (Frac A)} (mem : ∀ f ∈ l, f.1 ∈ β.charts) {k} (le : l.length ≤ k) : ∃ p : List _, (p.length = k ∧ ∀ a ∈ p, a ∈ β.letters) ∧
    ∀ {D : Support A} {X : Ops (Sym A) (Spaces R)} {F e} {n : D.Near X.e F e}, β.Clears n → Inv β.charts F →
      act (poly X.e) p.prod ≫ n.fst = act (poly X.e) (β.den ^ k) ≫ n.fst ≫ (cohMap (fracs l F)).app _ := by
  induction l generalizing k with
  | nil => exact ⟨.replicate k β.den, by simp [letters], fun _ _ => by rw [List.prod_replicate]; simp [fracs]⟩
  | cons f l ih =>
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (l.length.succ_pos.trans_le le)
  obtain ⟨p, ⟨long, all⟩, e⟩ := ih (fun f i => mem f (.tail _ i)) (Nat.le_of_succ_le_succ le)
  replace mem := mem f (.head _)
  refine ⟨p ++ [β.num f], ⟨by simpa, List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2 (.inr ⟨f, mem, rfl⟩)⟩⟩, fun {D X F _ n} c inv => ?_⟩
  have step : act (poly X.e) (β.num f) ≫ n.fst = act (poly X.e) β.den ≫ n.fst ≫ (cohMap (frac f F)).app _ := by
    have := inv f.1 mem; have := isIso_act (X := F) (y := f.1.u.cen) (g := f.1.u.g) ((r + 1) • D.h) 0
    refine (cancel_mono ((coh 0 F).act _ ((r + 1) • D.h + f.1.u.g) f.1.u.cen)).1 ?_
    simp only [Category.assoc]; exact (c.frac f mem).trans (_ ≫= n.fst ≫= inv.frac_act mem _).symm
  have comm : Commute (poly X.e β.den) (poly X.e (β.num f)) := c.comm f mem
  rw [List.prod_append, List.prod_singleton, pow_succ', ← act_comp, ← act_comp, Category.assoc, e c inv, ← Category.assoc,
    show act (poly X.e) (β.num f) ≫ act (poly X.e) (β.den ^ k) = act (poly X.e) (β.den ^ k) ≫ act (poly X.e) (β.num f) from (map_pow (poly X.e) .. ▸ comm.pow_left k : Commute (poly X.e (β.den ^ k)) _),
    Category.assoc, reassoc_of% step]
  simp only [fracs, List.foldr_cons, cohMap_comp, GrMod.comp_app, Category.assoc]

theorem exists_poly (x : B) : ∃ a ∈ β.polys, ∀ {D : Support A} {X : Ops (Sym A) (Spaces R)} {F e} {n : D.Near X.e F e}, β.Clears n → Inv β.charts F → D.h = β.h →
    (act (poly X.e) (β.den ^ β.length) ≫ n.fst) ≫ (coh 0 F).act _ _ x = act (poly X.e) a ≫ n.snd ≫ (coh 0 F).act _ ((numbers r).b • D.h + (β.y ^ gap r).g) (β.y ^ gap r).x := by
  obtain ⟨ι, _, i, le, e⟩ := β.exists_length.choose_spec x
  choose p mem words using fun k => exists_list (β := β) (R := R) (k := β.length) (i k).2 (le k)
  refine ⟨_, .inr ⟨ι, ‹_›, (i · |>.1.1), p, mem, rfl⟩, fun {D X F _ n} c inv eq => ?_⟩
  replace e := e R F inv
  rw [← eq] at e
  rw [e, map_sum, Preadditive.sum_comp, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← act_comp, poly_of]
  simp only [Category.assoc, reassoc_of% n.sec, reassoc_of% words k c inv, arrowOp]

theorem Holds.eventually (h : β.Holds η w P T Z) {s : NNReal} (pos : 0 < s) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, β.Holds (s * η) w P T ((W.ops V s).obj Z) := by
  obtain ⟨F, n, clears, far, small, thick⟩ := h.near
  filter_upwards [eventually_copy F s] with W c
  refine ⟨h.1, h.2, h.3, _, c.near n, ⟨fun f m => ?_, fun f m => ?_, ?_, c.inv clears.inv, fun f m => ?_⟩, c.has far,
    by grw [c.size, mul_left_comm, small], by grw [c.len_eq, mul_left_comm, thick.1, mul_left_comm], ?_⟩
  · let i := (c.rows 0).some.hom
    have comm (a b x) : i.app a ≫ (coh 0 (W.cx s F)).act a b x = (W.J V s).map ((coh 0 F).act a b x) ≫ i.app b := (i.comm a b x).symm
    rw [show (c.near n).fst = (W.J V s).map n.fst ≫ i.app _ from rfl, act_map (W.J V s), act_map (W.J V s)]
    simpa [comm] using (W.J V s).congr_map (clears.frac f m) =≫ i.app _
  · rw [act_map (W.J V s), act_map (W.J V s)]; simpa only [Functor.map_comp] using (W.J V s).congr_map (clears.comm f m)
  · obtain ⟨x, same, error⟩ := clears.error
    refine ⟨(W.ops V s).map x, by rw [act_map (W.J V s)]; exact ((W.J V s).map_comp_assoc ..).symm.trans (((W.J V s).congr_map same =≫ _).trans ((W.J V s).map_comp_assoc ..)),
      show isoError ((W.J V s).map x.f) ≤ _ from ?_⟩
    grw [← error, isoError_eq, isoError_eq, Carry.rank_J, len_obj (W.J V s), c.unit]; exact le_of_eq (by ring)
  · let i := (c.rows 0).some.hom
    have comm (a b x) : i.app a ≫ (coh 0 (W.cx s F)).act a b x = (W.J V s).map ((coh 0 F).act a b x) ≫ i.app b := (i.comm a b x).symm
    rw [show (c.near n).fst = (W.J V s).map n.fst ≫ i.app _ from rfl]
    simpa [comm] using (W.J V s).congr_map (clears.seen f m) =≫ i.app _
  have e := c.error_eq 0 ((numbers r).b • β.h) ((numbers r).b • β.h + β.e.g) β.e.x
  simp only [isoError_eq, c.len_eq] at e ⊢; linarith [mul_le_mul_of_nonneg_left thick.2 s.coe_nonneg]

set_option maxHeartbeats 600000 in
theorem Holds.exists_good (h : β.Holds η w P T Z) (le : η ≤ γ) : ∃ g : (h.localClassOfWall V).Good (10 * γ) id Z, β.IsThick g.F γ ∧
    ∃ n : P.D.Near Z.e g.F η, β.Clears n ∧ g.near.fst = act (poly Z.e) (β.den ^ β.length) ≫ n.fst := by
  obtain ⟨F, n, c, far, small, thick⟩ := h.near
  have z := n.nonneg
  replace thick : β.IsThick F γ := ⟨by grw [thick.1, le], by linarith only [thick.2, le]⟩
  have own : Inv (P.D.charts ∪ β.seen) F := fun x m => m.elim (n.has.inv x) (c.inv x)
  have inv := h.inside V own far
  obtain ⟨pass, same, error⟩ := c.error
  obtain ⟨m, eq⟩ : ∃ m : P.D.Near Z.e F (10 * γ), m.fst = act (poly Z.e) (β.den ^ β.length) ≫ n.fst :=
    ⟨nearOf (X := Z) n pass (by rw [← isoError_f]; linarith only [error, le, z]), same⟩
  refine ⟨⟨F, m, (h.localClassOfWall V).inv_charts own far, far, small.trans (by linarith only [le, z]), fun {Y} x y => ?_⟩, thick, n, c, eq⟩
  have k := β.reach_le (𝒰 := P.D.charts ∪ β.seen) (V := Y.obj) inv inv thick thick
  rw [← h.eq] at k
  refine le_trans (by simpa only [Scene.width, Category.assoc] using! k (x.f ≫ m.fst) (y.f ≫ m.fst)) (add_le_add (reach_graph_le (o := .row)
    (s := n.snd ≫ (coh 0 _).act _ ((numbers r).b • P.D.h + (β.y ^ gap r).g) (β.y ^ gap r).x) ((reassoc_of% n.row) _) ?_ x y) (show 4 * γ ≤ _ by linarith only [le, z]))
  rintro ⟨⟨x, l⟩, mem⟩
  induction l with
  | nil => exact (exists_poly (β := β) (R := V.R) x).imp fun _ e => by simpa [arrowOp, fracs, eq] using e.2 c (inv.mono Set.subset_union_left) h.eq
  | cons f l ih =>
    obtain ⟨a, e⟩ := ih fun f i => mem f (.tail _ i)
    refine ⟨a * .of (.frac f), ?_⟩
    have comm : Z.e (.frac f) ≫ m.fst = m.fst ≫ (cohMap (frac f F)).app _ := by
      have i := mem f (.head _)
      have := own f.1 i; have := isIso_act (X := F) (y := f.1.u.cen) (g := f.1.u.g) ((r + 1) • P.D.h) 0
      rw [eq, ← same, pass.comm_assoc, Category.assoc]
      refine _ ≫= (cancel_mono ((coh 0 F).act _ ((r + 1) • P.D.h + f.1.u.g) f.1.u.cen)).1 ?_
      simp only [Category.assoc]; exact (i.elim (n.frac f) (c.seen f) :).trans (n.fst ≫= own.frac_act i _).symm
    rw [← act_comp, poly_of, Category.assoc, ← e, arrowOp_cons]; exact ((reassoc_of% comm) _).symm

set_option maxHeartbeats 600000 in
theorem joins {Z' : Ops (Sym A) (Spaces V.R)} {U} {p : U ⟶ _} {p'} (test : ∀ V, β.far.IsTest (T V)) (small : w ∈ Set.Icc 0 (huge r)⁻¹) (pos : 0 < γ) (h : β.Holds η w P T Z)
    (h' : β.Holds η' w P' T Z') (l : η ≤ γ) (l' : η' ≤ γ) (tie : IsBond β.polys γ p p' Z.e Z'.e) : Joins (P.family.c V) (P'.family.c V) Z Z' p p' γ (huge r * γ) := by
  obtain ⟨⟨g, t, n, c, e⟩, g', t', n', c', e'⟩ := And.intro (h.exists_good l) (h'.exists_good l')
  obtain ⟨K, k, big, le⟩ := exists_large (X := Z) (X' := Z') (o := .row) (𝓐 := β.polys) (p := p) (p' := p')
    (s := n.snd ≫ (coh 0 g.F).act _ _ (β.y ^ gap r).x) (s' := n'.snd ≫ (coh 0 g'.F).act _ _ (β.y ^ gap r).x)
    ((Preadditive.leftComp _ g.near.fst).comp ((coh 0 g.F).act _ ((numbers r).b • P.D.h + (β.y ^ gap r).g)))
    ((Preadditive.leftComp _ g'.near.fst).comp ((coh 0 g'.F).act _ ((numbers r).b • P'.D.h + (β.y ^ gap r).g))) pos tie (.inl rfl) ((reassoc_of% n.row) _) ((reassoc_of% n'.row) _)
    fun x => (exists_poly (β := β) (R := V.R) x).imp fun _ k => ⟨k.1, (e =≫ _).trans (k.2 c (g.inv.mono fun _ m => .inr (.inl m)) h.eq),
      (e' =≫ _).trans (k.2 c' (g'.inv.mono fun _ m => .inr (.inl m)) h'.eq)⟩
  refine Wider.Bridge.joins_lifts_of_related (test _) small pos g g' tie.1 tie.2 k (by linarith) (le_trans ?_ ((add_le_add le (le_refl (4 * γ))).trans (by dsimp; linarith)))
  have key {a a' : G} (x : a = β.h) (x' : a' = β.h) (u : K ⟶ (coh 0 g.F).obj ((r + 1) • a)) (u' : K ⟶ (coh 0 g'.F).obj ((r + 1) • a')) :
      (β.far.rule _).width ((u ≫ (coh 0 g.F).act _ _ ((β.y * β.v) ^ (r + 1)).x) ≫ β.far.act _ ·) (u' ≫ (coh 0 g'.F).act _ _ ((β.y * β.v) ^ (r + 1)).x) ≤ (reach fun x : B =>
        biprod.lift (u ≫ (coh 0 g.F).act _ ((numbers r).b • a + (β.y ^ gap r).g) x) (u' ≫ (coh 0 g'.F).act _ ((numbers r).b • a' + (β.y ^ gap r).g) x)) + 4 * γ := by
    subst x x'
    refine le_trans (by simpa only [Scene.width, Category.assoc] using! β.reach_le (𝒰 := β.far.charts) (g.inv.mono Set.subset_union_right) (g'.inv.mono Set.subset_union_right) t t' u u')
      (add_le_add (Among.le fun _ _ z => ?_) le_rfl)
    rintro ⟨⟨x, _ | ⟨f, l⟩⟩, mem⟩
    exacts [by simpa [arrowOp, fracs] using z x, (β.none ▸ mem f (by simp) : f.1 ∈ (∅ : Set _)).elim]
  simpa only [Bridge.ApproximatingChartedClass.Good.fst, Category.assoc] using! key h.eq h'.eq ((k ≫ p) ≫ g.near.fst) ((k ≫ p') ≫ g'.near.fst)

theorem bonds (test : ∀ V, β.far.IsTest (T V)) (small : w ∈ Set.Icc 0 (huge r)⁻¹) (h : β.Holds η w P T Z) (h' : β.Holds η' w P' T Z') :
    Bonds β.polys P.family P'.family η η' Z Z' := fun _ _ _ p p' pos l l' =>
  ((h.eventually p).and (h'.eventually p')).mono fun _ k _ _ _ => joins test small pos k.1 k.2 l l'

end Walled
end FormsAsCovers.Summit.Far.Lift.Wider
