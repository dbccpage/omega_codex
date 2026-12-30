import Gln.GaussianModel.QuaternionForms.Length.GaugeConstruction

noncomputable section
namespace Arakelov
open scoped ENNReal
variable {α β : Type} [Lattice α] [OrderBot α] [Lattice β] [OrderBot β]

variable (α) in
structure Height where
  Coherent : α → Prop
  toFun : α → ℝ
  bot : Coherent ⊥
  sup {X Y} : Coherent X → Coherent Y → Coherent (X ⊔ Y)
  inf {X Y} : Coherent X → Coherent Y → Coherent (X ⊓ Y)
  nonneg {X} : Coherent X → 0 ≤ toFun X
  submodular {X Y} : Coherent X → Coherent Y → toFun (X ⊓ Y) + toFun (X ⊔ Y) ≤ toFun X + toFun Y

namespace Height
instance : CoeFun (Height α) fun _ => α → ℝ := ⟨toFun⟩

section
variable (η : Height α) (U' U X : α)

structure Part : Prop where
  coherent : η.Coherent X
  le : X ≤ U

def least : ℝ := ⨅ Y : {Y // η.Part U Y ∧ X ≤ Y}, η Y

def h0 : ℝ≥0∞ := ⨆ (X) (_ : η.Part U' X), .ofReal (η.least U' X - η.least U X)

def h1 : ℝ≥0∞ := ⨆ (X) (_ : η.Part U X), ⨅ (Y) (_ : η.Part U' Y), .ofReal (η.least U (X ⊔ Y) - η.least U Y)

def mass : ℝ≥0∞ := η.h0 U' U + η.h1 U' U

def deg : ℝ := (η.h0 U' U).toReal - (η.h1 U' U).toReal
end

variable {η η' : Height α} {θ : Height β} {U U' U'' X X' Y Y' : α} {V V' Z : β} {c ε : ℝ} {f : α → β} {g : β → α}

theorem Part.bot : η.Part U ⊥ := ⟨η.bot, bot_le⟩
theorem Part.sup (h : η.Part U X) (k : η.Part U Y) : η.Part U (X ⊔ Y) := ⟨η.sup h.1 k.1, sup_le h.2 k.2⟩
theorem Part.inf (h : η.Part U X) (k : η.Coherent Y) : η.Part U (X ⊓ Y) := ⟨η.inf h.1 k, inf_le_of_left_le h.2⟩
theorem Part.mono (h : η.Part U' X) (l : U' ≤ U) : η.Part U X := ⟨h.1, h.2.trans l⟩

theorem Part.least_le (h : η.Part U Y) (l : X ≤ Y) : η.least U X ≤ η Y :=
  ciInf_le (f := fun Y : {Y // η.Part U Y ∧ X ≤ Y} => η Y) ⟨0, Set.forall_mem_range.2 fun Y => η.nonneg Y.2.1.1⟩ ⟨Y, h, l⟩

theorem Part.le_least (h : η.Part U X) (k : ∀ Y, η.Part U Y → X ≤ Y → c ≤ η Y) : c ≤ η.least U X :=
  have : Nonempty {Y // η.Part U Y ∧ X ≤ Y} := ⟨X, h, le_rfl⟩
  le_ciInf fun Y => k _ Y.2.1 Y.2.2

theorem Part.exists_near (h : η.Part U X) (p : 0 < ε) : ∃ Y, η.Part U Y ∧ X ≤ Y ∧ η Y < η.least U X + ε := by
  by_contra! k; linarith [h.le_least k]

theorem Part.least_mono (h : η.Part U' Y) (l : X ≤ Y) (u : U' ≤ U) : η.least U X ≤ η.least U' Y :=
  h.le_least fun _ k m => (k.mono u).least_le (l.trans m)

theorem least_self (h : η.Coherent X) : η.least X X = η X :=
  have p : η.Part X X := ⟨h, le_rfl⟩
  (p.least_le le_rfl).antisymm (p.le_least fun _ k l => by rw [l.antisymm k.2])

theorem Part.le_h0 (h : η.Part U' X) : .ofReal (η.least U' X - η.least U X) ≤ η.h0 U' U := le_iSup₂_of_le X h le_rfl

theorem Part.le_h0_real (h : η.Part U' X) (fin : η.h0 U' U ≠ ∞) : η.least U' X - η.least U X ≤ (η.h0 U' U).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal fin).1 h.le_h0

variable (η θ f g) in
structure IsMap : Prop where
  gc : GaloisConnection f g
  map {X : α} : η.Coherent X → θ.Coherent (f X)
  comap {X : α} {Z : β} : η.Coherent X → θ.Coherent Z → η.Coherent (X ⊓ g Z)
  fibre {X : α} {Z : β} : η.Coherent X → θ.Coherent Z → η (X ⊓ g Z) + θ (f X ⊔ Z) ≤ η X + θ Z

theorem isMap_id (η : Height α) : IsMap η η id id := ⟨.id, id, η.inf, η.submodular⟩

theorem IsMap.least_le (m : IsMap η θ f g) (x : η.Part U X) (z : θ.Part V' Z) {A B} (a : A ≤ X) (a' : f A ≤ Z) (b : B ≤ f X ⊔ Z)
    (u : U ⊓ g V' ≤ U') (v : f U ⊔ V' ≤ V) : η.least U' A + θ.least V B ≤ η.least U X + θ.least V' Z := by
  refine sub_le_iff_le_add.1 (x.le_least fun P p l => sub_le_comm.1 (z.le_least fun Q q k => ?_))
  have s := Part.least_le (U := U') ⟨m.comap p.1 q.1, (inf_le_inf p.2 (m.gc.monotone_u q.2)).trans u⟩ (le_inf (a.trans l) (m.gc.le_u (a'.trans k)))
  have t := Part.least_le (U := V) ⟨θ.sup (m.map p.1) q.1, (sup_le_sup (m.gc.monotone_l p.2) q.2).trans v⟩ (b.trans (sup_le_sup (m.gc.monotone_l l) k))
  linarith [m.fibre p.1 q.1]

theorem IsMap.h0_le (m : IsMap η θ f g) (l : U' ≤ U) (h : f U' ≤ V') (u : U ⊓ g V' ≤ U') (v : f U ⊔ V' ≤ V) : η.h0 U' U ≤ θ.h0 V' V :=
  iSup₂_le fun X x =>
    have z : θ.Part V' (f X) := ⟨m.map x.1, (m.gc.monotone_l x.2).trans h⟩
    le_trans (ENNReal.ofReal_le_ofReal (by linarith [m.least_le (x.mono l) z le_rfl le_rfl le_sup_right u v])) z.le_h0

theorem IsMap.h1_le (m : IsMap η θ f g) (l : U' ≤ U) (l' : V' ≤ V) (h' : f U' ≤ V') (h : f U ≤ V)
    (onto : ∀ B, θ.Part V B → ∃ X Z, η.Part U X ∧ θ.Part V' Z ∧ B ≤ f X ⊔ Z) : θ.h1 V' V ≤ η.h1 U' U := iSup₂_le fun B b => by
  obtain ⟨X, Z, x, z, e⟩ := onto B b
  refine le_iSup₂_of_le X x (le_iInf₂ fun Y y => ?_)
  have w := z.sup ⟨m.map y.1, (m.gc.monotone_l y.2).trans h'⟩
  refine iInf₂_le_of_le _ w (ENNReal.ofReal_le_ofReal ?_)
  have := m.least_le (B := B ⊔ (Z ⊔ f Y)) (x.sup (y.mono l)) (w.mono l') le_sup_right le_sup_right
    (sup_le (e.trans (sup_le_sup (m.gc.monotone_l le_sup_left) le_sup_left)) le_sup_right) inf_le_left (sup_le h le_rfl)
  linarith

theorem Part.gap_mono (x : η.Part U' X) (y : η.Part U' Y) (l : X ≤ Y) (u : U' ≤ U) : η.least U' X - η.least U X ≤ η.least U' Y - η.least U Y := by
  linarith [η.isMap_id.least_le (x.mono u) y le_rfl l le_sup_right inf_le_right (sup_le le_rfl u) (U' := U') (V := U)]

theorem Part.step_anti (x : η.Part U' (X ⊔ Y)) (y : η.Part U Y') (l : Y ≤ Y') (u : U' ≤ U) :
    η.least U (X ⊔ Y') - η.least U Y' ≤ η.least U' (X ⊔ Y) - η.least U' Y := by
  linarith [η.isMap_id.least_le (B := X ⊔ Y') x y le_sup_right l (sup_le_sup_right le_sup_left _) inf_le_left (sup_le u le_rfl)]

@[simp] theorem h0_self : η.h0 U U = 0 := by simp [h0]
@[simp] theorem h1_self : η.h1 U U = 0 := le_zero_iff.1 (iSup₂_le fun X x => iInf₂_le_of_le X x (by simp))
@[simp] theorem mass_self : η.mass U U = 0 := by simp [mass]

theorem Part.le_h1_add (x : η.Part U X) {a b : ℝ≥0∞} (h : ∀ Y, η.Part U' Y → a ≤ .ofReal (η.least U (X ⊔ Y) - η.least U Y) + b) : a ≤ η.h1 U' U + b :=
  tsub_le_iff_right.1 (le_iSup₂_of_le X x (le_iInf₂ fun Y y => tsub_le_iff_right.2 (h Y y)))

theorem ofReal_le_add {a b c : ℝ} (h : a ≤ b + c) : ENNReal.ofReal a ≤ .ofReal b + .ofReal c := (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

section
variable (l' : U'' ≤ U') (l : U' ≤ U)
include l' l

theorem h0_sub_le : η.h0 U'' U' ≤ η.h0 U'' U := η.isMap_id.h0_le l' le_rfl inf_le_right (sup_le l (l'.trans l))

theorem h1_quot_le : η.h1 U' U ≤ η.h1 U'' U := iSup₂_mono fun _ _ => le_iInf₂ fun Y y => iInf₂_le Y (y.mono l')

theorem h0_le_add : η.h0 U'' U ≤ η.h0 U'' U' + η.h0 U' U :=
  iSup₂_le fun _ x => (ofReal_le_add (by simp)).trans (add_le_add x.le_h0 (x.mono l').le_h0)

theorem h1_le_add : η.h1 U'' U ≤ η.h1 U' U + η.h1 U'' U' := iSup₂_le fun X x => x.le_h1_add fun Y y => by
  rw [add_comm]
  refine y.le_h1_add fun Z z => iInf₂_le_of_le Z z (ofReal_le_add ?_)
  have w := y.sup (z.mono l')
  linarith [w.step_anti (z.mono (l'.trans l)) le_rfl l, (x.sup (y.mono l)).step_anti (w.mono l) le_sup_left le_rfl,
    (x.sup (w.mono l)).least_mono (sup_le_sup_left le_sup_right _) le_rfl]

theorem h1_sub_le : η.h1 U'' U' ≤ η.h1 U'' U + η.h0 U' U := iSup₂_le fun X x => (x.mono l).le_h1_add fun Y y => by
  refine iInf₂_le_of_le Y y ((ofReal_le_add ?_).trans (add_le_add le_rfl (x.sup (y.mono l')).le_h0))
  linarith [(y.mono l').least_mono le_rfl l]

theorem h0_quot_le : η.h0 U' U ≤ η.h1 U'' U' + η.h0 U'' U := iSup₂_le fun X x => x.le_h1_add fun Y y => by
  refine (ofReal_le_add ?_).trans (add_le_add le_rfl y.le_h0)
  have w := x.sup (y.mono l')
  linarith [x.gap_mono w le_sup_left l, (w.mono l).least_mono le_sup_right le_rfl, y.least_mono le_rfl l']

theorem mass_le_add : η.mass U'' U ≤ η.mass U'' U' + η.mass U' U := by unfold mass; grw [h0_le_add l' l, h1_le_add l' l]; exact le_of_eq (by ring)

theorem mass_sub_le : η.mass U'' U' ≤ η.mass U'' U + η.mass U' U := by
  unfold mass; grw [h0_sub_le l' l, h1_sub_le l' l]; simp only [← add_assoc, le_self_add]

theorem mass_quot_le : η.mass U' U ≤ η.mass U'' U + η.mass U'' U' := by
  unfold mass; grw [h0_quot_le l' l, h1_quot_le l' l]; exact le_iff_exists_add.2 ⟨η.h0 U'' U', by ring⟩
end

theorem Part.exists_step (x : η.Part U X) (l : U' ≤ U) (fin : η.h1 U' U ≠ ∞) (p : 0 < ε) :
    ∃ A, η.Part U' A ∧ ∀ Y, η.Part U Y → A ≤ Y → η.least U (X ⊔ Y) - η.least U Y < (η.h1 U' U).toReal + ε := by
  have : ⨅ (Y) (_ : η.Part U' Y), ENNReal.ofReal (η.least U (X ⊔ Y) - η.least U Y) < .ofReal ((η.h1 U' U).toReal + ε) :=
    lt_of_le_of_lt (b := η.h1 U' U) (le_iSup₂_of_le X x le_rfl) ((ENNReal.lt_ofReal_iff_toReal_lt fin).2 (by simpa))
  simp only [iInf_lt_iff] at this
  obtain ⟨A, a, h⟩ := this
  exact ⟨A, a, fun Y y k => ((x.sup (a.mono l)).step_anti y k le_rfl).trans_lt (ENNReal.ofReal_lt_ofReal_iff'.1 h).1⟩

theorem exists_part {F : α → ℝ≥0∞} (fin : ⨆ (X) (_ : η.Part U X), F X ≠ ∞) (p : 0 < ε) : ∃ X, η.Part U X ∧ (⨆ (X) (_ : η.Part U X), F X).toReal < (F X).toReal + ε := by
  by_contra! h
  have := ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (le_sub_iff_add_le.2 (h ⊥ .bot))) <| iSup₂_le fun X x =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (le_iSup₂_of_le X x le_rfl))).ge.trans (ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.2 (h X x)))
  linarith

theorem exists_deg (l : U' ≤ U) (fin : η.mass U' U ≠ ∞) (p : 0 < ε) : ∃ A, η.Part U A ∧ ∀ X, η.Part U X → A ≤ X →
    ∃ B, η.Part U' B ∧ ∀ Y, η.Part U' Y → B ≤ Y → |η.least U' Y - η.least U (X ⊔ Y) - η.deg U' U| ≤ 2 * ε := by
  obtain ⟨f0, f1⟩ := ENNReal.add_ne_top.1 fin
  obtain ⟨A, a, ea⟩ := exists_part f1 p
  obtain ⟨B, b, eb⟩ := exists_part f0 p
  refine ⟨A, a, fun X x k => ?_⟩
  obtain ⟨C, c, ec⟩ := x.exists_step l f1 p
  refine ⟨_, b.sup c, fun Y y m => ?_⟩
  have s := ec Y (y.mono l) (le_sup_right.trans m)
  have w := x.sup (y.mono l)
  have t : (⨅ (Y) (_ : η.Part U' Y), ENNReal.ofReal (η.least U (A ⊔ Y) - η.least U Y)).toReal ≤ η.least U (X ⊔ Y) - η.least U Y :=
    ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (w.least_mono le_sup_right le_rfl))
      (iInf₂_le_of_le Y y (by gcongr; exact w.least_mono (sup_le_sup_right k _) le_rfl))
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 (b.least_mono le_rfl l)), ← h0] at eb
  rw [← h1] at ea
  have := b.gap_mono y (le_sup_left.trans m) l
  have := y.le_h0_real f0
  rw [deg, abs_le]; constructor <;> linarith

theorem deg_add (l' : U'' ≤ U') (l : U' ≤ U) (f' : η.mass U'' U' ≠ ∞) (f : η.mass U' U ≠ ∞) : η.deg U'' U = η.deg U'' U' + η.deg U' U := by
  refine eq_of_forall_dist_le fun ε p => ?_
  have p : 0 < ε / 6 := by positivity
  obtain ⟨A, a, ea⟩ := exists_deg (l'.trans l) (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨f', f⟩) (mass_le_add l' l)) p
  obtain ⟨B, b, eb⟩ := exists_deg l f p
  obtain ⟨C, c, ec⟩ := exists_deg l' f' p
  obtain ⟨D, d, ed⟩ := eb _ (a.sup b) le_sup_right
  obtain ⟨E, e, ee⟩ := ec _ (c.sup d) le_sup_left
  obtain ⟨F, g, eg⟩ := ea _ ((a.sup b).sup ((c.sup d).mono l)) (le_sup_of_le_left le_sup_left)
  have r := ed _ ((c.sup d).sup ((e.sup g).mono l')) (le_sup_of_le_left le_sup_right)
  have s := ee _ (e.sup g) le_sup_left
  have t := eg _ (e.sup g) le_sup_right
  rw [sup_assoc (A ⊔ B)] at t
  rw [Real.dist_eq]; rw [abs_le] at *; constructor <;> linarith [r.1, r.2, s.1, s.2, t.1, t.2]

theorem abs_deg_le (fin : η.mass U' U ≠ ∞) : |η.deg U' U| ≤ (η.mass U' U).toReal := by
  obtain ⟨a, b⟩ := ENNReal.add_ne_top.1 fin
  simpa [mass, deg, ENNReal.toReal_add a b] using abs_sub (η.h0 U' U).toReal (η.h1 U' U).toReal

theorem h0_coherent (h : η.Coherent U') (l : U' ≤ U) : η.h0 U' U = .ofReal (η U' - η.least U U') := by
  rw [← least_self h]
  exact le_antisymm (iSup₂_le fun _ x => ENNReal.ofReal_le_ofReal (x.gap_mono ⟨h, le_rfl⟩ x.2 l)) (Part.le_h0 ⟨h, le_rfl⟩)

theorem h1_coherent (h : η.Coherent U') (k : η.Coherent U) (l : U' ≤ U) : η.h1 U' U = .ofReal (η U - η.least U U') := by
  refine le_antisymm (iSup₂_le fun _ x => iInf₂_le_of_le U' ⟨h, le_rfl⟩ ?_) (le_iSup₂_of_le U ⟨k, le_rfl⟩ (le_iInf₂ fun Y y => ?_))
  · gcongr; exact Part.least_le ⟨k, le_rfl⟩ (sup_le x.2 l)
  · rw [sup_eq_left.2 (y.2.trans l), least_self k]; gcongr; exact Part.least_mono ⟨h, l⟩ y.2 le_rfl

theorem mass_ne_top (h : η.Coherent U') (k : η.Coherent U) (l : U' ≤ U) : η.mass U' U ≠ ∞ := by simp [mass, h0_coherent h l, h1_coherent h k l]

theorem deg_coherent (h : η.Coherent U') (k : η.Coherent U) (l : U' ≤ U) : η.deg U' U = η U' - η U := by
  simp [deg, h0_coherent h l, h1_coherent h k l, Part.least_le ⟨h, l⟩ le_rfl, Part.least_le ⟨k, le_rfl⟩ l]

theorem mass_le_of_cofinal {m : ℝ≥0∞} (l : U' ≤ U)
    (h : ∀ X' X, η.Part U' X' → η.Part U X → ∃ Y' Y, X' ≤ Y' ∧ Y' ≤ U' ∧ X ≤ Y ∧ Y ≤ U ∧ Y' ≤ Y ∧ η.mass Y' Y ≤ m) : η.mass U' U ≤ m := by
  refine ENNReal.biSup_add_biSup_le' ⟨_, Part.bot⟩ ⟨_, Part.bot⟩ fun A a B b => ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_
  obtain ⟨Z, z, az, e⟩ := (a.mono l).exists_near (ε := ε) p
  obtain ⟨Y', Y, ay, y', zy, y, k, w⟩ := h _ _ a (z.sup b)
  have a' : η.Part Y' A := ⟨a.1, ay⟩
  have b' : η.Part Y B := ⟨b.1, le_sup_right.trans zy⟩
  grw [← w, mass, add_right_comm, ← a'.le_h0, ← ENNReal.ofReal_coe_nnreal]
  refine add_le_add (ofReal_le_add ?_) (le_iSup₂_of_le B b' (le_iInf₂ fun C c => iInf₂_le_of_le C (c.mono y') (ENNReal.ofReal_le_ofReal ?_)))
  · linarith [a'.least_mono le_rfl y', Part.least_le ⟨z.1, le_sup_left.trans zy⟩ az]
  · exact (b'.sup (c.mono k)).step_anti (c.mono (k.trans y)) le_rfl y

theorem Part.exists_coherent (x : η.Part U X) (l : U' ≤ U) (fin : η.mass U' U ≠ ∞) (p : 0 < ε) :
    ∃ Y, η.Part U Y ∧ X ≤ Y ∧ ∀ X', η.Part U' X' → ∃ Y', η.Part U' Y' ∧ X' ≤ Y' ∧ η.mass Y' (Y ⊔ Y') ≤ η.mass U' U + .ofReal ε := by
  obtain ⟨f0, f1⟩ := ENNReal.add_ne_top.1 fin
  have q : 0 < ε / 3 := by positivity
  obtain ⟨A, a, ea⟩ := x.exists_step l f1 q
  obtain ⟨Y, y, xy, ey⟩ := (x.sup (a.mono l)).exists_near q
  refine ⟨Y, y, le_sup_left.trans xy, fun X' x' => ?_⟩
  obtain ⟨Y', y', xy', e⟩ := (x'.sup a).exists_near q
  refine ⟨Y', y', le_sup_left.trans xy', ?_⟩
  have w := y.sup (y'.mono l)
  have w' : η.Part (Y ⊔ Y') Y' := ⟨y'.1, le_sup_right⟩
  have s : η Y' - η.least (Y ⊔ Y') Y' ≤ (η.h0 U' U).toReal + ε / 3 := by linarith [(x'.sup a).le_h0_real f0, w'.least_mono xy' w.2]
  have t : η (Y ⊔ Y') - η.least (Y ⊔ Y') Y' ≤ (η.h1 U' U).toReal + 2 * (ε / 3) := sub_le_comm.1 <| w'.le_least fun Z z k => by
    have := η.submodular y.1 z.1
    rw [le_antisymm (sup_le le_sup_left z.2) (sup_le_sup_left k _)] at this
    linarith [ea A (a.mono l) le_rfl, (y.inf z.1).least_le (le_inf (le_sup_right.trans xy) (le_sup_right.trans (xy'.trans k)))]
  grw [mass, h0_coherent y'.1 le_sup_right, h1_coherent y'.1 w.1 le_sup_right, s, t, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_toReal fin, mass, ENNReal.toReal_add f0 f1]
  exact ofReal_le_add (by linarith)

structure Matches (η : Height α) (θ : Height β) (f : α → β) (U : α) (V : β) : Prop where
  part {X : α} : η.Part U X → θ.Part V (f X) ∧ θ (f X) ≤ η X
  mono {X Y : α} : η.Coherent X → η.Coherent Y → X ≤ Y → f X ≤ f Y
  cofinal {Z : β} : θ.Part V Z → ∃ X, η.Part U X ∧ Z ≤ f X
  lift {X Y : α} {Z : β} : η.Part U X → η.Part U Y → θ.Part V Z → f X ≤ Z → f Y ≤ Z → ∃ A, η.Part U A ∧ X ⊔ Y ≤ A ∧ η A ≤ θ Z

theorem Matches.least_sup (m : Matches η θ f U V) (x : η.Part U X) (y : η.Part U Y) : θ.least V (f X ⊔ f Y) = η.least U (X ⊔ Y) :=
  le_antisymm ((x.sup y).le_least fun _ a l =>
      ((m.part a).1.least_le (sup_le (m.mono x.1 a.1 (le_sup_left.trans l)) (m.mono y.1 a.1 (le_sup_right.trans l)))).trans (m.part a).2)
    (((m.part x).1.sup (m.part y).1).le_least fun _ z l =>
      have ⟨_, a, k, e⟩ := m.lift x y z (le_sup_left.trans l) (le_sup_right.trans l); (a.least_le k).trans e)

theorem Matches.least (m : Matches η θ f U V) (x : η.Part U X) : θ.least V (f X) = η.least U X := by simpa using m.least_sup x x

theorem Matches.h0 (m' : Matches η θ f U' V') (m : Matches η θ f U V) (u : U' ≤ U) (v : V' ≤ V) : θ.h0 V' V = η.h0 U' U := by
  refine le_antisymm (iSup₂_le fun Z z => ?_) (iSup₂_le fun X x => m'.least x ▸ m.least (x.mono u) ▸ (m'.part x).1.le_h0)
  obtain ⟨X, x, l⟩ := m'.cofinal z
  grw [z.gap_mono (m'.part x).1 l v, m'.least x, m.least (x.mono u), x.le_h0]

theorem Matches.h1 (m' : Matches η θ f U' V') (m : Matches η θ f U V) (u : U' ≤ U) (v : V' ≤ V) : θ.h1 V' V = η.h1 U' U := by
  refine le_antisymm (iSup₂_le fun Z z => ?_) (iSup₂_le fun X x => le_iSup₂_of_le _ (m.part x).1 (le_iInf₂ fun Z z => ?_))
  · obtain ⟨X, x, l⟩ := m.cofinal z
    refine le_iSup₂_of_le X x (le_iInf₂ fun Y y => iInf₂_le_of_le _ (m'.part y).1 ?_)
    rw [← m.least_sup x (y.mono u), m.least (y.mono u)]; gcongr
    exact ((m.part x).1.sup (m.part (y.mono u)).1).least_mono (sup_le_sup_right l _) le_rfl
  · obtain ⟨Y, y, l⟩ := m'.cofinal z
    refine iInf₂_le_of_le Y y (ENNReal.ofReal_le_ofReal ?_)
    rw [← m.least_sup x (y.mono u), ← m.least (y.mono u)]
    exact ((m.part x).1.sup (z.mono v)).step_anti (m.part (y.mono u)).1 l le_rfl

theorem Matches.mass (m' : Matches η θ f U' V') (m : Matches η θ f U V) (u : U' ≤ U) (v : V' ≤ V) : θ.mass V' V = η.mass U' U :=
  congr($(m'.h0 m u v) + $(m'.h1 m u v))

structure IsTwist (η η' : Height α) (U' U : α) (c : ℝ) : Prop where
  coherent : η'.Coherent = η.Coherent
  mono {X Y : α} : η.Coherent X → η.Coherent Y → X ≤ Y → η' X - η X ≤ η' Y - η Y
  near {Y : α} : η.Part U Y → ∃ X, η.Part U' X ∧ X ≤ Y ∧ η' Y - η Y ≤ η' X - η X + c

theorem IsTwist.part (t : IsTwist η η' U' U c) : η'.Part Y X ↔ η.Part Y X := ⟨fun h => ⟨t.1 ▸ h.1, h.2⟩, fun h => ⟨t.1 ▸ h.1, h.2⟩⟩

theorem IsTwist.h0_le (t : IsTwist η η' U' U c) (l : U' ≤ U) : η.h0 U' U ≤ η'.h0 U' U + .ofReal c := by
  by_cases fin : η'.h0 U' U = ∞
  · simp [fin]
  rw [← ENNReal.ofReal_toReal fin]
  refine iSup₂_le fun X x => ofReal_le_add (sub_le_comm.1 ((x.mono l).le_least fun Y y k => ?_))
  obtain ⟨Z, z, m, e⟩ := t.near y
  have w := x.sup z
  have : η.least U' X + (η' Z - η Z) ≤ η'.least U' (X ⊔ Z) := (t.part.2 w).le_least fun A a n => by
    linarith [(t.part.1 a).least_le (le_sup_left.trans n), t.mono z.1 (t.part.1 a).1 (le_sup_right.trans n)]
  linarith [(t.part.2 w).le_h0_real fin, (t.part.2 y).least_le (sup_le k m)]

theorem IsTwist.h1_le (t : IsTwist η η' U' U c) (l : U' ≤ U) : η'.h1 U' U ≤ η.h1 U' U + .ofReal c := by
  refine iSup₂_le fun X x => (t.part.1 x).le_h1_add fun A a => ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_
  obtain ⟨Y, y, k, ey⟩ := ((t.part.1 x).sup (a.mono l)).exists_near (ε := ε) p
  obtain ⟨Z, z, m, e⟩ := t.near y
  have w := t.part.2 (a.sup z)
  grw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add_le]
  refine iInf₂_le_of_le _ w (ofReal_le_add (sub_le_comm.1 ((w.mono l).le_least fun B b n => ?_)))
  have i := y.inf (t.part.1 b).1
  linarith [((t.part.2 y).sup b).least_le (sup_le_sup (le_sup_left.trans k) n), η'.submodular (t.part.2 y).1 b.1,
    i.least_le (le_inf (le_sup_right.trans k) (le_sup_left.trans n)), t.mono z.1 i.1 (le_inf m (le_sup_right.trans n))]

end Height
end Arakelov
