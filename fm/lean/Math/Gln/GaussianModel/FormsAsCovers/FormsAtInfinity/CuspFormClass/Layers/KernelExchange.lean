import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.RoofSupport

noncomputable section

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of Thick isTriClass_thick)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z u w t x : Form 𝒜} {L N I C O : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {a b c d κ θ : ℝ} {Q : 𝔸.Mod R → Prop} {g : G}

theorem excess_between {K H : 𝔸.Mod R} {h : K ⟶ H} {q : H ⟶ O} {s : O ⟶ C} (l : b + π ≤ a) (epi : Onto σ b d h) (t : IsTri q s) (mono : σ.above (a + π / 8 - π) C)
    (low : σ.below a K) (zero : ∃ (P : 𝔸.Mod R) (u : P ⟶ K), u ≫ h ≫ q = 0 ∧ Onto σ b c u) : excess σ b H ≤ (2 * margin + 1) * c + d := by
  obtain ⟨P, u, z, o⟩ := zero
  have e : excess σ a P ≤ c := by
    have := excess_ext σ (a - π) (ext_cone u).rot.rot
    rw [excess_below σ (low.shift 1), excess_shift, sub_add_cancel, add_zero] at this
    exact this.trans ((excess_anti σ (by linarith) _).trans o)
  have m := (mass_hi_le_excess σ le_rfl P).trans (mul_le_mul_of_nonneg_left e margin_pos.le)
  have all := ((onto_iff (σ.isTri (a + π / 8) P)).2 (excess_le σ b _)).comp (o.comp epi)
  have z : σ.loι (a + π / 8) P ≫ u ≫ h = 0 := t.cancel_left ((σ.below_lo ..).perp (mono.shift (θ := a + π / 8) (-1))) (by simp [z])
  rw [z] at all
  obtain ⟨s, e⟩ := (tri_cone (0 : σ.lo (a + π / 8) P ⟶ H)).desc (𝟙 H) zero_comp
  exact (excess_retract σ b ⟨_, s, e⟩).trans (all.trans (by linarith))

theorem excess_quot (t : IsExt N L I) (l : σ.below (b + π) N) : excess σ b I ≤ excess σ b L := by
  simpa [excess_below σ (l.shift (θ := b) 1)] using excess_ext σ b t.rot

structure Kernel (σ : Stability (𝔸.Mod R)) (θ a : ℝ) (y : Form 𝒜) (L : 𝔸.Mod R) where
  (A I D : 𝔸.Mod R)
  (j : A ⟶ L) (p : L ⟶ I) (i : I ⟶ (tw y.g).obj L) (d : (tw y.g).obj L ⟶ D)
  tj : IsTri j p
  ti : IsTri i d
  eq : p ≫ i = mulBy y L
  sub : σ.Between θ a A
  image : σ.Between (θ - π / 8) (θ + π / 4) I
  quot : σ.above (a - π) D
  dead : IsKilledByForm y A
  rest {z : Form 𝒜} : σ.Lowers σ.toSlicing (tw z.g).obj (π / 8) → IsKilledByForm (y * z) L → IsKilledByForm z I
  mass : σ.mass A ≤ σ.mass (res y L)

theorem Kernel.nonempty (x : σ.Between θ (θ + π / 4) L) (s : σ.Lowers σ.toSlicing (tw y.g).obj (π / 8)) (a₀ : θ + π / 2 ≤ a := by angles)
    (a₁ : a ≤ θ + 5 * π / 8 := by angles) : Nonempty (Kernel σ θ a y L) := by
  have up := s x.above
  obtain ⟨I, p, i, e, -, ti, _, tp⟩ := Slicing.exists_image (θ := a - π) (tri_res y L) x.below.mono up.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo (a - π) (res y L)).shift (θ := a) (-1)
  have hi := σ.above_hi (a - π) (res y L)
  have ai : σ.above (θ - π / 8) I := ti.isExt.above₁ up hi
  have bi : σ.below (θ + π / 4) I := tk.isExt.below₃ lo x.below
  have e' : p.hom ≫ i.hom = L.obj.times y.cen y.g := congr(($e).hom)
  refine ⟨_, I, _, j, p, i, _, tk, ti, e, ⟨tk.isExt.above₁ x.above ai, lo⟩, ⟨ai, bi⟩, hi,
    kills_sub tk lo (s ai) (by rw [Kills, ← e', (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]), fun sz k => ?_, by simpa using σ.mass_lo_le ..⟩
  rw [IsKilledByForm, kills_mul, Category.id_comp, ← e'] at k
  exact kills_sub ti bi (sz hi) (kills_quot (V := (tw y.g).obj L) tk lo (sz up) k)

theorem Kernel.kept (k : Kernel σ θ a y L) (kept : Kept σ Q) (q : Q L) : Q k.A := kept_kernel kept k.tj k.ti k.eq k.sub.below k.quot q

theorem Kernel.lift (k : Kernel σ θ a y L) (h : Kernel σ θ b z L) (l : b ≤ a) (d : z ∣ y) : ∃ m, m ≫ k.j = h.j :=
  k.tj.lift _ (k.ti.cancel_left (h.sub.below.perp (k.quot.shift (θ := a) (-1)) l) (by rw [Category.assoc, k.eq, zero_comp]; exact kills_iff.1 (h.dead.mono d).src))

def nearCostConst₂ (κ : ℝ) : ℝ := margin * ((2 * margin + 1) * (2 * (κ + 1) * κ))

def liftSwapCostConst (κ : ℝ) : ℝ := nearCostConst₂ κ * (1 + 2 * margin * κ * (1 + κ))

variable [Module ℝ G] {A : Ample 𝔸} (U : Usual A σ κ) (narrow : σ.Between θ (θ + π / 4) L)

include U narrow

theorem Kernel.near (k : Kernel σ θ a y L) (l : Lifts σ (y * z) (θ + π / 4) c L) (a₀ : θ + π / 2 ≤ a) (a₁ : a ≤ θ + 5 * π / 8) (sg : Small A 2⁻¹ g) (sy : Small A 2⁻¹ y.g)
    (sz : Small A 2⁻¹ z.g) {f : I ⟶ (tw g).obj L} {q : _ ⟶ C} (t : IsTri f q) (lo : σ.below (a - π / 8) I) (hi : σ.above (θ - π / 2) C) (kf : Kills y f.hom) (kq : Kills z q.hom) :
    ∃ ι : I ⟶ (tw g).obj k.A, ι ≫ (tw g).map k.j = f ∧ σ.mass (cone ι) ≤ nearCostConst₂ κ * c + margin * excess σ (θ + 3 * π / 8) I := by
  have s := U.gentle sg.mono
  have ti := k.ti.map (tw g)
  obtain ⟨ι, rfl⟩ := (k.tj.map (tw g)).lift f (ti.cancel_left (lo.perp ((s.lowers k.quot).shift (θ := a - π / 8) (-1))) (by
    rw [Category.assoc, ← Functor.map_comp, k.eq, zero_comp]; exact ObjectProperty.hom_ext _ (kills_iff_map.1 kf)))
  have up : σ.above (θ - π / 8) ((tw g).obj k.I) := ti.isExt.above₁ (((U.gentle (sy.add sg)).lowers narrow.above).of_iso (twAdd L rfl).symm) (s.lowers k.quot)
  obtain ⟨v, _, o, eq, -⟩ := (tri_cone ι).exists_octahedron (k.tj.map (tw g)) t
  have top : θ + π / 4 + π / 8 = θ - 5 * π / 8 + π := by ring
  have low : σ.below (θ + 3 * π / 4) ((tw g).obj k.A) := (s.raises k.sub.below).mono
  have := excess_between (a := θ + 3 * π / 4) (b := θ - 5 * π / 8) (c := 2 * (κ + 1) * (κ * c)) (by angles) ((onto_iff' (σ := σ) (tri_cone ι)).2 le_rfl) o up.mono low (by
    rw [eq]
    exact (top ▸ l.twist s.nonneg s.raises s.mass).exact (U.gentle sz.mono) ((U.gentle (sy.mul sz)).lowers (s.lowers narrow.above)).mono low (by angles)
      (kills_iff.1 (k.dead.twist g).src) (kills_iff.1 kq))
  refine ⟨ι, rfl, (mass_le_excess σ (b := θ - 5 * π / 8) (o.isExt.above₁ hi up).mono).trans ((mul_le_mul_of_nonneg_left this margin_pos.le).trans_eq ?_)⟩
  rw [nearCostConst₂, show θ - 5 * π / 8 + π = θ + 3 * π / 8 by ring]; ring

theorem Kernel.split (k : Kernel σ θ a y L) (h : Kernel σ θ (θ + π / 2) z L) (l : Lifts σ (y * z) (θ + π / 4) c L) (dead : IsKilledByForm (y * z) L) (sy : Small A 2⁻¹ y.g)
    (sz : Small A 2⁻¹ z.g) (a₀ : θ + π / 2 ≤ a := by angles) (a₁ : a ≤ θ + 5 * π / 8 := by angles) : ∃ E, IsExt h.I ((tw z.g).obj k.A) E ∧ σ.mass E ≤ nearCostConst₂ κ * c := by
  obtain ⟨ι, -, m⟩ := k.near U narrow l a₀ a₁ sz sy sz h.ti h.image.below.mono h.quot.mono (h.rest (U.gentle sy.mono).lowers (mul_comm y z ▸ dead)).src
    (kills_iff.2 (kills_left.2 (by rw [← h.eq, Category.assoc, h.ti.zero, comp_zero])))
  exact ⟨_, ext_cone ι, by simpa [excess_below σ (b := θ + 3 * π / 8) h.image.below.mono] using m⟩

theorem Kernel.excess_le (k : Kernel σ θ a y L) (l : Lifts σ (y * z) (θ + π / 4) c L) (dead : IsKilledByForm (y * z) L) (sy : Small A 2⁻¹ y.g)
    (sz : Small A 2⁻¹ z.g) (a₀ : θ + π / 2 ≤ a := by angles) (a₁ : a ≤ θ + 5 * π / 8 := by angles) : excess σ (θ + 3 * π / 8) k.A ≤ 2 * (κ * (nearCostConst₂ κ * c)) := by
  obtain ⟨h⟩ := Kernel.nonempty (a := θ + π / 2) narrow (U.gentle sz.mono).lowers
  obtain ⟨E, t, m⟩ := k.split U narrow h l dead sy sz a₀ a₁
  have s := U.gentle sz.neg.mono
  have := s.nonneg
  grw [excess_ext σ _ ((t.map (tw (-z.g))).iso₂ (B' := k.A) ((negIso z.g).app k.A)), excess_below σ (s.raises h.image.below).mono, zero_add, ExcessMassBand.excess_le, s.mass, m]

variable (kept : Kept σ Q) (mem : Q L) (l : Lifts σ (x * t) (θ + π / 4) c L) (dead : IsKilledByForm (x * t) L) (st : Small A 4⁻¹ t.g) (e : x = u * w)
  (su : Small A 4⁻¹ u.g) (sw : Small A 4⁻¹ w.g) (ku : Kernel σ θ (θ + π / 2) u L) (kw : Kernel σ θ (θ + π / 2) w L)

include kept mem l dead st e su sw

theorem Kernel.close (kx : Kernel σ θ (θ + π / 2) x L) {mu : ku.A ⟶ kx.A} {mw : kw.A ⟶ kx.A} (eu : mu ≫ kx.j = ku.j) (ew : mw ≫ kx.j = kw.j) {p : kx.A ⟶ I}
    (tp : IsTri mu p) {o : I ⟶ O} (tO : IsTri (mw ≫ p) o) : Close O (res u kw.A) σ (liftSwapCostConst κ * c) Q := by
  have s := U.gentle su.mono
  have sw' := (U.gentle sw.mono).lowers
  have turn : x * t = w * (u * t) := by rw [e, mul_comm u, mul_assoc]
  obtain ⟨k⟩ := Kernel.nonempty (a := θ + 5 * π / 8) narrow sw'
  obtain ⟨f, _, tf, ef, -⟩ := tp.exists_octahedron kx.tj (s := ku.p) (by rw [eu]; exact ku.tj)
  obtain ⟨_, _, tc, -⟩ := tf.exists_octahedron ku.ti (tri_cone _)
  have pf : p ≫ f ≫ ku.i = kx.j ≫ mulBy u L := by rw [reassoc_of% ef, ku.eq]
  have kf : Kills w (f ≫ ku.i).hom := kills_quot (V := (tw u.g).obj L) tp ku.sub.below (sw' (s.lowers narrow.above))
    (show Kills w (p ≫ f ≫ ku.i).hom by rw [pf]; exact kills_mul.1 (kx.dead.mono e.dvd).src)
  have kq : Kills (u * t) (toCone (f ≫ ku.i)).hom := by
    obtain ⟨h, eh⟩ := kx.tj.desc (mulBy u L ≫ toCone (f ≫ ku.i)) (by rw [← Category.assoc, ← pf, Category.assoc, (tri_cone _).zero, comp_zero])
    have : (swap u.g u.g L).hom = 𝟙 _ := (addIso (rfl : u.g + u.g = _)).hom_inv_id_app L
    refine kills_mul.2 (show Kills t (toCone (f ≫ ku.i) ≫ mulBy u _).hom from ?_)
    rw [comp_mulBy, ← map_mulBy, this, Category.comp_id, ← Functor.map_comp, ← eh]
    exact kills_twist.2 (Kills.right (f := kx.p.hom) (kx.rest (U.gentle st.mono).lowers dead).tgt h.hom)
  obtain ⟨ι, eι, small⟩ := k.near U narrow (turn ▸ l) (by angles) le_rfl su.mono sw.mono (su.mul st) (tri_cone (f ≫ ku.i))
    (tp.isExt.below₃ ku.sub.below kx.sub.below).mono (tc.isExt.above₂ kx.image.above.mono ku.quot.mono) kf kq
  obtain ⟨m, em⟩ := k.lift kw (by angles) dvd_rfl
  have high : σ.above (θ + 3 * π / 8 + π / 8) (cone m) := by
    obtain ⟨_, b, tb, -, eb⟩ := (tri_cone m).exists_octahedron k.tj (s := kw.p) (by rw [em]; exact kw.tj)
    have : b ≫ k.i = kw.i := kw.tj.cancel_right ((kw.sub.below.shift (θ := θ - π / 2) 1).perp (sw' narrow.above)) (by rw [reassoc_of% eb, k.eq, kw.eq])
    obtain ⟨n, tn⟩ := kw.ti.inv
    obtain ⟨_, _, o, -⟩ := tb.octahedral_cocone k.ti.inv.choose_spec (s := n) (by rwa [this])
    exact (o.isExt.above₁ (kw.quot.shift (θ := θ + π / 2) (-1)) (k.quot.shift (θ := θ + 5 * π / 8) (-1))).mono
  have same : mulBy u kw.A ≫ (tw u.g).map m = (mw ≫ p) ≫ ι :=
    (k.tj.map (tw u.g)).cancel_left (kw.sub.below.perp ((s.lowers k.image.above).shift (θ := θ + 3 * π / 4) (-1))) (by
      simp only [Category.assoc]; rw [← Functor.map_comp, em, eι, pf, reassoc_of% ew, comp_mulBy])
  obtain ⟨_, _, t₁, -⟩ := tO.exists_octahedron (tri_cone ι) (tri_cone _)
  obtain ⟨_, _, t₂, -⟩ := (tri_res u kw.A).exists_octahedron ((tri_cone m).map (tw u.g)) (s := toCone ((mw ≫ p) ≫ ι)) (by rw [same]; exact tri_cone _)
  have qk := k.kept kept mem
  refine (Close.of kept t₁.isExt (kept.ext₃ (ext_cone ι) (kept.ext₃ tp.isExt (ku.kept kept mem) (kx.kept kept mem)) (kept.twist _ qk)) small).trans kept
    (Close.of kept t₂.isExt (kept.twist _ (kept.ext₃ (ext_cone m) (kw.kept kept mem) qk)) (s.mass _)).symm ?_
  have := margin_pos; have := s.nonneg
  grw [mass_le_excess σ high, excess_quot (ext_cone m) kw.sub.below.mono, excess_quot tp.isExt ku.sub.below.mono,
    kx.excess_le U narrow l dead (e ▸ su.mul sw) st.mono, k.excess_le U narrow (turn ▸ l) (turn ▸ dead) sw.mono (su.mul st), liftSwapCostConst]
  apply le_of_eq; ring

theorem Kernel.swap : Close (res w ku.A) (res u kw.A) σ (2 * liftSwapCostConst κ * c) Q := by
  obtain ⟨kx⟩ := Kernel.nonempty (a := θ + π / 2) (y := x) narrow (U.gentle (e ▸ su.mul sw)).lowers
  obtain ⟨mu, eu⟩ := kx.lift ku le_rfl ⟨w, e⟩
  obtain ⟨mw, ew⟩ := kx.lift kw le_rfl ⟨u, e.trans (mul_comm ..)⟩
  obtain ⟨O, _, _, t₁, t₂⟩ := exists_cross (tri_cone mu) (tri_cone mw)
  exact (Kernel.close U narrow kept mem l dead st (e.trans (mul_comm ..)) sw su kw ku kx ew eu (tri_cone mw) t₂).symm.trans kept
    (Kernel.close U narrow kept mem l dead st e su sw ku kw kx eu ew (tri_cone mu) t₁) (by linarith)

end FormsAsCovers.Infinity.True.Layers
