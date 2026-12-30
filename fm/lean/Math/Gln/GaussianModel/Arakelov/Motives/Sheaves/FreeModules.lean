import Gln.GaussianModel.Arakelov.Motives.Sheaves.FiniteHeightSubspaces
import Gln.GaussianModel.Arakelov.Motives.Sheaves.ProductSections
import Gln.GaussianModel.Arakelov.Digits.AdmissibleNumbers
import Gln.GaussianModel.Arakelov.Lattices.Main
import Gln.GaussianModel.Arakelov.MatrixModules.LegsAndSites
import Gln.GaussianModel.Arakelov.MatrixModules.SegreRegularity
import Gln.GaussianModel.Arakelov.MatrixModules.KoszulExactness

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Motive
open GaussianVarieties Ground GaussianFoundations.Laurent Matrix Function Filter RamanujanBound
open GaussianVarieties.Jets (Idx)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)

section
variable {Λ : Type} [Countable Λ] {l : Λ ↪ Site} {S : Set Site} {γ : Type*} [MulAction Sym γ] {z : γ}

theorem lies_legs : Lies S l ↔ ∀ j, l j ∈ S := by
  simp only [← lies_site, ← lies_pi]; exact ⟨(·.of fun _ e => congr(⇑$e)), (·.of fun _ e => DFunLike.coe_injective e)⟩

instance instNominalEmbeddingSite : Nominal (Λ ↪ Site) := ⟨fun _ => lies_legs.2 fun _ => trivial⟩

theorem legs_apart : l ⫫ z ↔ Lies (Set.range l)ᶜ z :=
  ⟨fun ⟨_, a, b⟩ => b.mono (Set.compl_subset_compl.2 (Set.range_subset_iff.2 (lies_legs.1 a))), fun h => ⟨_, lies_legs.2 Set.mem_range_self, h⟩⟩

theorem legs_ne {Λ' : Type} [Countable Λ'] {l' : Λ' ↪ Site} (h : l ⫫ l') (j j') : l j ≠ l' j' := fun e => lies_legs.1 (legs_apart.1 h) j' ⟨j, e⟩

abbrev fresh : Filter (Set Site) := cocountable.smallSets

theorem eventually_lies (h : Lies S z) : ∀ᶠ T in fresh, Lies Tᶜ z :=
  have ⟨T, _, c, h⟩ := h.exists_countable
  eventually_smallSets.2 ⟨Tᶜ, by simpa, fun _ l => h.mono (Set.subset_compl_comm.1 l)⟩

theorem of_fresh {τ : Maass.Scale} {A : Type} [CommRing A] {C : (τ → A) → Prop} [SumClosed C] {p : Legs τ A → Prop} (h : ∀ᶠ T in fresh, ∀ x ∈ Legs.sized C T, p x)
    (o : Lies Sᶜ z) (k : ∀ g : Sym, g • z = z → ∀ x, p (.shift g.toEmbedding x) → p x) {x} (m : x ∈ Legs.sized C S) : p x := by
  obtain ⟨T, c, h⟩ := eventually_smallSets.1 h
  obtain ⟨s, l, m⟩ := Legs.exists_finset m
  obtain ⟨Z, le, d, o⟩ := o
  obtain ⟨g, e, n⟩ := Lies.exists_copy (x := ((↑) : Z → Site)) (T := Tᶜ \ Z) (y := ((↑) : s → Site))
    (have := d.to_subtype; lies_pi.2 (by simp +contextual)) ((mem_cocountable.1 c).mono Set.sdiff_subset) (Nominal.lies _)
  refine k g (o g fun s m => congrFun e ⟨s, m⟩) x (h T .rfl _ (Legs.shift_mem m _ fun t i => by_contra fun q => ?_))
  have z : g t ∈ Z := not_not.1 fun z => lies_site.1 (n.apply ⟨t, i⟩) ⟨q, z⟩
  exact le (g.injective (congrFun e ⟨_, z⟩) ▸ z) (l i)
end

variable [Ground]

structure Based where
  X : Variety Qbar
  [projective : X.Projective]
  G : Type
  [group : AddCommGroup G]
  [countable : Countable G]
  D : Degrees τ G X.G
  {d r : ℕ}
  frame : Digit.Frame X d
  Λ : Idx
  place (a) : Place Λ fun i => frame.V (D.val a i)
  axes : (Digit.forms X D).Axes r

attribute [instance] Based.projective Based.group Based.countable

namespace Based
variable (𝓧 𝓨 : Based)

abbrev C := Digit.forms 𝓧.X 𝓧.D
abbrev κ (a) := (𝓧.place a).κ
abbrev forms (a) (S : Set Site := .univ) := Legs.sized (𝓧.C.deg a) S
abbrev unit := 𝓧.axes.unit

variable {𝓧 𝓨} in
theorem box_mem {a b x y} (h : 𝓧.C.deg a x) (k : 𝓨.C.deg b y) :
    (Digit.forms (𝓧.X.prod 𝓨.X) (𝓧.D.prod 𝓨.D)).deg (a, b) fun i => (𝓧.X.snd 𝓨.X).ring (y i) * (𝓧.X.fst 𝓨.X).ring (x i) :=
  ⟨RingClosed.mul (k.1.map _) (h.1.map _), (h.2.and k.2).mono fun _ h =>
    (𝓧.X.prod 𝓨.X).mul_mem ((𝓧.X.snd 𝓨.X).map_mem h.2) ((𝓧.X.fst 𝓨.X).map_mem h.1) (Prod.ext (zero_add _) (add_zero _))⟩

abbrev prod : Based where
  X := 𝓧.X.prod 𝓨.X
  G := 𝓧.G × 𝓨.G
  D := 𝓧.D.prod 𝓨.D
  frame := frameProd 𝓧.frame 𝓨.frame
  Λ := .of (𝓧.Λ ⊕ 𝓨.Λ)
  place a := (𝓧.place a.1).prod (𝓨.place a.2)
  axes := ⟨𝓧.axes.cone.prod 𝓨.axes.cone, (𝓧.unit, 𝓨.unit), ⟨𝓧.axes.unit_mem, 𝓨.axes.unit_mem⟩, _, fun j =>
    box_mem (𝓧.axes.mem (Graded.Axes.pairs j).1) (𝓨.axes.mem (Graded.Axes.pairs j).2)⟩

end Based

variable [Plain]

theorem admissibleSiteAction_tame {x} (h : x ∈ Legs.sized Adm) : admissibleSiteAction.op x ∈ Arakelov.Lattice.tame := by
  obtain ⟨_, 𝔉, a, k, p⟩ := exists_frame_admissibleSiteAction_op_eq_rows h
  obtain ⟨_, -, y, q, -⟩ := Arakelov.Lattice.exists_within 𝔉 k
  exact Set.mem_of_eq_of_mem (p.trans q.symm) y.2

def legs : Action Tame (Adm (τ := τ)) := admissibleSiteAction.hom.codRestrict Arakelov.Lattice.tame fun x => admissibleSiteAction.op_eq x.2 ▸ admissibleSiteAction_tame x.2

@[simp] theorem val_legs (x) : Tame.val (legs.op x) = admissibleSiteAction.op x := by unfold Action.op; split_ifs <;> rfl

attribute [irreducible] legs

theorem smul_legs (g : Sym) (x) : g • legs.op x = legs.op (.shift g.toEmbedding x) := by
  by_cases h : x ∈ Legs.sized Adm
  · exact Tame.ext (by simp [← copyAlong_admissibleSiteAction h, copyAlong_eq (g := g) (e := g.toEmbedding) (Nominal.lies _)])
  have : Legs.shift g.toEmbedding x ∉ Legs.sized Adm := fun k => h (by simpa [Legs.shift_shift] using Legs.shift_mem (T := .univ) k g.symm.toEmbedding)
  simp [Action.op, h, this]

theorem lies_op {x S} (h : x ∈ Legs.sized Adm S) : Lies S (legs.op x) := Tame.lies_val.1 (by simpa using lies_admissibleSiteAction h)

namespace Based
variable (𝓧 : Based) {l : 𝓧.Λ ↪ Site} {a b c : 𝓧.G} {x y : Legs τ 𝓧.X.A} {S T : Set Site}

def act (l : 𝓧.Λ ↪ Site) (a b : 𝓧.G) (x : Legs τ 𝓧.X.A) : Matrix (𝓧.κ a) (𝓧.κ b) Tame :=
  (Place.expand l _ _ (fun _ => 𝓧.frame.mat _ _) x).map legs.op

theorem smul_act (g : Sym) (k n) : g • 𝓧.act l a b x k n = 𝓧.act (g • l) a b (.shift g.toEmbedding x) k n :=
  (smul_legs ..).trans (congrArg _ (shift_expand ..))

variable {𝓧}

theorem expand_mem {e} (h : x ∈ 𝓧.forms e S) (k n) (m : ∀ j, l j ∈ S := by simp) :
    Place.expand l (𝓧.place a) (𝓧.place b) (fun _ => 𝓧.frame.mat _ _) x k n ∈ Legs.sized Adm S :=
  Place.expand_mem _ _ h (fun ⟨⟨y, h, e⟩, _⟩ => Digit.entries_of (f := fun i => 𝓧.frame.mat _ _ (y i)) (digits₂_iff.2
    (𝓧.frame.mat_digits _ _ ((𝓧.D.short a).comp _) ((𝓧.D.short b).comp _) (h.comp _))) (e.mono fun _ => congrArg _) fun _ _ => admissible_iff_adm.1) k n m

theorem lies_act {e} (h : x ∈ 𝓧.forms e S) (m : Lies S l) (k n) : Lies S (𝓧.act l a b x k n) := lies_op (expand_mem h k n (lies_legs.1 m))

theorem act_add {e} (h : x ∈ 𝓧.forms e S) (k : y ∈ 𝓧.forms e T) : 𝓧.act l a b (x + y) = 𝓧.act l a b x + 𝓧.act l a b y := by
  ext : 1; simp [act, legs.op_add (expand_mem (Legs.sized_mono (T := .univ) h) ..) (expand_mem (Legs.sized_mono (T := .univ) k) ..)]

theorem act_mul {e} (h : x ∈ 𝓧.forms (b - a) S) (k : y ∈ 𝓧.forms e T) (o : Lies Sᶜ l) : 𝓧.act l a b x * 𝓧.act l b c y = 𝓧.act l a c (x * y) := by
  refine (legs.map_mul (expand_mem (Legs.sized_mono (T := .univ) h) · ·) (expand_mem (Legs.sized_mono (T := .univ) k) · ·)).symm.trans
    (congrArg (Matrix.map · _) (Place.expand_mul _ _ _ (Legs.sized_mono h fun _ m ⟨j, e⟩ => lies_legs.1 o j (e ▸ m)) k fun h _ => ?_))
  filter_upwards [h.2, 𝓧.D.sub a b] with i h e using 𝓧.frame.mat_mul (e ▸ h) _

end Based

structure Port (𝓧 : Based) (I : 𝓧.G → Type) where
  {ι : Idx}
  legs : 𝓧.Λ ↪ Site
  deg : 𝓧.G → 𝓧.G
  deg_sub (a b) : deg b - deg a = b - a
  index (a) : I a ≃ ι × 𝓧.κ (deg a)

namespace Port
variable {𝓧 𝓨 : Based} {I : 𝓧.G → Type} {J : 𝓨.G → Type} (P : Port 𝓧 I) (Q : Port 𝓨 J) {a b c e : 𝓧.G} {x y : Legs τ 𝓧.X.A} {S T : Set Site}

def mat (a b : 𝓧.G) (x : Legs τ 𝓧.X.A) : Matrix (I a) (I b) Tame := .of fun i j =>
  if (P.index a i).1 = (P.index b j).1 then 𝓧.act P.legs _ _ x (P.index a i).2 (P.index b j).2 else 0

theorem smul_mat (g : Sym) : g • P.mat a b x = { P with legs := g • P.legs }.mat a b (.shift g.toEmbedding x) := by
  ext : 1; simp [mat, 𝓧.smul_act]

theorem smul_mat_of {g : Sym} (h : g • P.legs = P.legs) : g • P.mat a b x = P.mat a b (.shift g.toEmbedding x) := by rw [smul_mat, h]

theorem lies_mat (h : x ∈ 𝓧.forms e S) (m : Lies S P.legs) (i j) : Lies S (P.mat a b x i j) := by
  simp only [mat, of_apply]; split_ifs; exacts [Based.lies_act h m .., .of_fixed smul_zero]

theorem mat_add (h : x ∈ 𝓧.forms e S) (k : y ∈ 𝓧.forms e T) : P.mat a b (x + y) = P.mat a b x + P.mat a b y := by
  ext : 1; simp [mat, Based.act_add h k, ite_add_zero]

@[simp] theorem mat_zero : P.mat a b 0 = 0 := by ext : 1; simp [mat, Based.act]

theorem mat_mul [Fintype (I b)] (h : x ∈ 𝓧.forms (b - a) S) (k : y ∈ 𝓧.forms e T) (o : Lies Sᶜ P.legs) : P.mat a b x * P.mat b c y = P.mat a c (x * y) := by
  ext i j : 1
  rw [← P.deg_sub] at h
  rw [mul_apply, ← (P.index b).symm.sum_comp]
  simp [mat, Fintype.sum_prod_type, ← Based.act_mul h k o, mul_apply]

def prod (h : P.legs ⫫ Q.legs) : Port (𝓧.prod 𝓨) fun a => I a.1 × J a.2 where
  ι := .of (P.ι × Q.ι)
  legs := ⟨_, P.legs.injective.sumElim Q.legs.injective (legs_ne h)⟩
  deg a := (P.deg a.1, Q.deg a.2)
  deg_sub _ _ := Prod.ext (P.deg_sub ..) (Q.deg_sub ..)
  index _ := ((P.index _).prodCongr (Q.index _)).trans (.prodProdProdComm ..)

variable {P Q} (h : P.legs ⫫ Q.legs) {a b : 𝓧.G × 𝓨.G} {x : Legs τ (𝓧.X.prod 𝓨.X).A}

theorem act_left (k n) : (𝓧.prod 𝓨).act (P.prod Q h).legs a b x k n = 𝓧.act P.legs a.1 b.1
    (Place.expand Q.legs (𝓨.place a.2) (𝓨.place b.2) ((𝓨.frame.second 𝓨.D 𝓧.D).mat a b) x k.2 n.2) k.1 n.1 :=
  congrArg Motive.legs.op (expand_prod _ _ _ _ _ (fun _ _ _ _ => frameProd_flip ..) ..)

theorem act_right (k n) : (𝓧.prod 𝓨).act (P.prod Q h).legs a b x k n = 𝓨.act Q.legs a.2 b.2
    (Place.expand P.legs (𝓧.place a.1) (𝓧.place b.1) ((𝓧.frame.first 𝓧.D 𝓨.D).mat a b) x k.1 n.1) k.2 n.2 :=
  (act_left h k n).trans <| congrArg Motive.legs.op <| expand_comm _ _ _ _ (legs_ne h)
    (fun i f v w v' w' => (frameProd_flip _ _ (_, _) (_, _) f (v, v') (w, w')).symm.trans (frameProd_push ..)) ..

variable (Q) in
theorem exists_left (m : x ∈ (𝓧.prod 𝓨).forms (b - a) S) (o : Lies S Q.legs) (k n) :
    ∃ y ∈ 𝓧.forms (b.1 - a.1) S, ∀ {I} (P : Port 𝓧 I) h i j, (P.prod Q h).mat a b x (i, k) (j, n) = P.mat a.1 b.1 y i j := by
  by_cases e : (Q.index _ k).1 = (Q.index _ n).1
  swap; exact ⟨0, zero_mem _, fun P _ _ _ => (ite_eq_right fun h => e (Prod.ext_iff.1 h).2).trans (by simp)⟩
  replace m : x ∈ (𝓧.prod 𝓨).forms ((b.1, Q.deg b.2) - (a.1, Q.deg a.2)) S := by rwa [Prod.mk_sub_mk, Q.deg_sub]
  exact ⟨_, Place.expand_mem (𝓨.place _) (𝓨.place _) m (𝓨.frame.second 𝓨.D 𝓧.D).entries (Q.index _ k).2 (Q.index _ n).2 (lies_legs.1 o),
    fun P h i j => if_congr (Prod.ext_iff.trans (and_iff_left e)) (act_left h ..) rfl⟩

variable (P) in
theorem exists_right (m : x ∈ (𝓧.prod 𝓨).forms (b - a) S) (o : Lies S P.legs) (i j) :
    ∃ y ∈ 𝓨.forms (b.2 - a.2) S, ∀ {J} (Q : Port 𝓨 J) h k n, (P.prod Q h).mat a b x (i, k) (j, n) = Q.mat a.2 b.2 y k n := by
  by_cases e : (P.index _ i).1 = (P.index _ j).1
  swap; exact ⟨0, zero_mem _, fun Q _ _ _ => (ite_eq_right fun h => e (Prod.ext_iff.1 h).1).trans (by simp)⟩
  replace m : x ∈ (𝓧.prod 𝓨).forms ((P.deg b.1, b.2) - (P.deg a.1, a.2)) S := by rwa [Prod.mk_sub_mk, P.deg_sub]
  exact ⟨_, Place.expand_mem (𝓧.place _) (𝓧.place _) m (𝓧.frame.first 𝓧.D 𝓨.D).entries (P.index _ i).2 (P.index _ j).2 (lies_legs.1 o),
    fun Q h i j => if_congr (Prod.ext_iff.trans (and_iff_right e)) (act_right h ..) rfl⟩

theorem act_box {u v x y} (p : 𝓧.C.deg u x) (q : 𝓨.C.deg v y) (l k n) :
    (𝓧.prod 𝓨).act l a b (.const fun i => (𝓧.X.snd 𝓨.X).ring (y i) * (𝓧.X.fst 𝓨.X).ring (x i)) k n =
      𝓧.act (.trans .inl l) a.1 b.1 (.const x) k.1 n.1 * 𝓨.act (.trans .inr l) a.2 b.2 (.const y) k.2 n.2 := by
  simp only [Based.act, map_apply]
  rw [← Motive.legs.op_mul (Based.expand_mem (Legs.const_mem p) ..) (Based.expand_mem (Legs.const_mem q) ..), Place.expand_const, Place.expand_const, Place.expand_const]
  exact congrArg _ (mat_frameProd (F := 𝓧.frame) (F' := 𝓨.frame) (𝓧.place a.1) (𝓧.place b.1) (𝓨.place a.2) (𝓨.place b.2) l x y k n)

theorem mat_box {u v x y} (p : 𝓧.C.deg u x) (q : 𝓨.C.deg v y) (i j) :
    (P.prod Q h).mat a b (.const fun i => (𝓧.X.snd 𝓨.X).ring (y i) * (𝓧.X.fst 𝓨.X).ring (x i)) i j =
      P.mat _ _ (.const x) i.1 j.1 * Q.mat _ _ (.const y) i.2 j.2 := by
  simp only [mat, of_apply, ite_zero_mul_ite_zero]
  rw [act_box p q]; exact if_congr Prod.ext_iff rfl rfl

end Port

attribute [irreducible] Based.act Port.mat

end Arakelov.Motive
