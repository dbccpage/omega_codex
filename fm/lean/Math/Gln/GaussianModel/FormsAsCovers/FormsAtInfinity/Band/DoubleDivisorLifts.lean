import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Band.ExcessMass
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth

noncomputable section

namespace FormsAsCovers.Infinity.ExcessMassBand

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y z : Form 𝒜} {X Y L : 𝔸.Mod R} {g g' k : G} {σ : Stability (𝔸.Mod R)} {a b c K θ : ℝ}

def mulBy (y : Form 𝒜) (X : 𝔸.Mod R) : X ⟶ (tw y.g).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)

@[reassoc] theorem comp_mulBy (f : X ⟶ Y) : f ≫ mulBy y Y = mulBy y X ≫ (tw y.g).map f := ObjectProperty.hom_ext _ (comp_times f.hom)

theorem kills_iff {f : X ⟶ Y} : Kills y f.hom ↔ f ≫ mulBy y Y = 0 := ⟨fun h => ObjectProperty.hom_ext _ h, fun h => congr(($h).hom)⟩

theorem mulBy_eq_zero (h : Kills y (𝟙 X.obj)) : mulBy y X = 0 := ObjectProperty.hom_ext _ (kills_id.1 h)

theorem tri_res (y : Form 𝒜) (X : 𝔸.Mod R) : IsTri (C := res y X) (mulBy y X) (ObjectProperty.homMk (toCone _)) := FinPart.isTri_iff.2 (tri_cone _)

def addIso (h : g + g' = k) : tw (𝔸 := 𝔸) (R := R) g ⋙ tw g' ≅ tw k :=
  NatIso.ofComponents (twAdd · h) fun f => ObjectProperty.hom_ext _ ((𝔸.twistAdd R g g' k h).hom.naturality f.hom)

def negIso (g : G) : tw (𝔸 := 𝔸) (R := R) g ⋙ tw (-g) ≅ 𝟭 _ := addIso (add_neg_cancel g) ≪≫
  NatIso.ofComponents (fun X => ObjectProperty.isoMk _ ((𝔸.twistZero R).app X.obj)) fun f => ObjectProperty.hom_ext _ ((𝔸.twistZero R).hom.naturality f.hom)

def swap (g k : G) (X : 𝔸.Mod R) : (tw k).obj ((tw g).obj X) ≅ (tw g).obj ((tw k).obj X) := (addIso rfl ≪≫ (addIso (add_comm k g)).symm).app X

@[reassoc] theorem map_swap (f : X ⟶ Y) : (tw k).map ((tw g).map f) ≫ (swap g k Y).hom = (swap g k X).hom ≫ (tw g).map ((tw k).map f) :=
  (addIso rfl ≪≫ (addIso (add_comm k g)).symm).hom.naturality f

@[reassoc] theorem map_mulBy (y : Form 𝒜) (k : G) (X : 𝔸.Mod R) : (tw k).map (mulBy y X) ≫ (swap y.g k X).hom = mulBy y _ :=
  ObjectProperty.hom_ext _ (Descent.map_times ..)

def mulIso (y z : Form 𝒜) (X : 𝔸.Mod R) : (tw z.g).obj ((tw y.g).obj X) ≅ (tw (y * z).g).obj X :=
  (swap z.g y.g X).symm ≪≫ (addIso (k := (y * z).g) (add_comm z.g y.g)).app X

@[reassoc] theorem map_mulIso (f : X ⟶ Y) : (tw z.g).map ((tw y.g).map f) ≫ (mulIso y z Y).hom = (mulIso y z X).hom ≫ (tw (y * z).g).map f :=
  ((addIso rfl ≪≫ (addIso (add_comm y.g z.g)).symm).symm ≪≫ addIso (k := (y * z).g) (add_comm z.g y.g)).hom.naturality f

theorem mulBy_mul (y z : Form 𝒜) (X : 𝔸.Mod R) : mulBy (y * z) X = mulBy y X ≫ mulBy z _ ≫ (mulIso y z X).hom := by
  rw [← map_mulBy z, mulIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  exact ObjectProperty.hom_ext _ (Descent.times_mul (x := y.cen) y.mem z.cen (add_comm ..) X.obj)

theorem map_eq_zero {f : X ⟶ Y} : (tw k).map f = 0 ↔ f = 0 := by
  refine ⟨fun h => ObjectProperty.hom_ext _ ((𝔸.twist R k).map_eq_zero_iff.1 congr(($h).hom)), fun h => by rw [h, Functor.map_zero]⟩

theorem kills_left {f : (tw y.g).obj X ⟶ Y} : f ≫ mulBy y Y = 0 ↔ mulBy y X ≫ f = 0 := by
  have : (swap y.g y.g X).hom = 𝟙 _ := (addIso (rfl : y.g + y.g = _)).hom_inv_id_app X
  rw [comp_mulBy, ← map_mulBy, this, Category.comp_id, ← Functor.map_comp, map_eq_zero]

variable (σ) in
structure Gentle (K : ℝ) (g : G) : Prop where
  nonneg : 0 ≤ K
  raises : σ.Raises σ.toSlicing (tw g).obj (π / 8)
  lowers : σ.Lowers σ.toSlicing (tw g).obj (π / 8)
  mass (X : 𝔸.Mod R) : σ.mass ((tw g).obj X) ≤ K * σ.mass X
  mass' (X : 𝔸.Mod R) : σ.mass ((tw (-g)).obj X) ≤ K * σ.mass X

variable (σ) in
def Lifts (v : Form 𝒜) (a c : ℝ) (L : 𝔸.Mod R) : Prop := ∃ (L' X C : 𝔸.Mod R) (i : L' ⟶ X) (p : X ⟶ L) (w : L ⟶ (tw v.g).obj L') (q : _ ⟶ C),
  IsTri i p ∧ IsTri w q ∧ p ≫ w ≫ (tw v.g).map i = mulBy v X ∧ σ.below a L' ∧ σ.mass C ≤ c

theorem Lifts.twist {ε} (h : Lifts σ y a c L) (p : 0 ≤ K) (r : σ.Raises σ.toSlicing (tw g).obj ε) (m : ∀ X, σ.mass ((tw g).obj X) ≤ K * σ.mass X) :
    Lifts σ y (a + ε) (K * c) ((tw g).obj L) := by
  obtain ⟨L', X, C, i, p, w, q, t, t', e, b, l⟩ := h
  refine ⟨_, _, _, _, _, (tw g).map w ≫ (swap y.g g L').hom, (swap y.g g L').inv ≫ (tw g).map q, t.map (tw g),
    (t'.map (tw g)).of_iso (.refl _) (swap y.g g L') (.refl _), ?_, r b, (m C).trans (by gcongr)⟩
  rw [Category.assoc, ← map_swap, ← map_mulBy, ← e]
  simp only [Functor.map_comp, Category.assoc]

theorem Lifts.of_iso (h : Lifts σ y a c L) (e : L ≅ Y) : Lifts σ y a c Y :=
  let ⟨L', X, C, i, p, w, q, t, t', k, r⟩ := h; ⟨L', X, C, i, p ≫ e.hom, e.inv ≫ w, q, t.comp_iso _, t'.iso_comp _, by simpa using k, r⟩

theorem exists_pullback {L' N : 𝔸.Mod R} {i : L' ⟶ X} {p : X ⟶ L} (t : IsTri i p) (f : N ⟶ L) :
    ∃ (P : 𝔸.Mod R) (j : L' ⟶ P) (u : P ⟶ N) (x : P ⟶ X), IsTri j u ∧ j ≫ x = i ∧ u ≫ f = x ≫ p := by
  obtain ⟨d, t⟩ := t
  obtain ⟨P, j, u, s⟩ := Pretriangulated.distinguished_cocone_triangle₂ (f ≫ d)
  obtain ⟨x, a, b⟩ := Pretriangulated.complete_distinguished_triangle_morphism₂ _ _ s t (𝟙 L') f (by simp)
  exact ⟨P, j, u, x, ⟨_, s⟩, a.trans (Category.id_comp i), b⟩

theorem exists_through {m : X ⟶ Y} {u : _ ⟶ L} {v : L ⟶ _} (h : (tw g).map m = u ≫ v) : ∃ (α : X ⟶ (tw (-g)).obj L) (β : _), α ≫ β = m := by
  obtain ⟨i, j, e⟩ : ∃ (i : X ⟶ _) (j : _ ⟶ Y), i ≫ (tw (-g)).map ((tw g).map m) ≫ j = m := ⟨_, _, NatIso.naturality_1 (negIso g) m⟩
  exact ⟨i ≫ (tw (-g)).map u, (tw (-g)).map v ≫ j, by simpa only [h, Functor.map_comp, Category.assoc] using e⟩

theorem Lifts.exact (h : Lifts σ (y * z) (b + π) c L) (s : Gentle σ K z.g) (top : σ.above (a - π) ((tw (y * z).g).obj L)) {N Q : 𝔸.Mod R} {f : N ⟶ L} {g : L ⟶ Q}
    (n : σ.below a N) (l : b + π ≤ a) (kf : f ≫ mulBy y L = 0) (kg : g ≫ mulBy z Q = 0) :
    ∃ (P : 𝔸.Mod R) (u : P ⟶ N), u ≫ f ≫ g = 0 ∧ Onto σ b (2 * (K + 1) * c) u := by
  obtain ⟨L', X, C, i, p, w, q, t, t', e, low, m⟩ := h
  obtain ⟨P, j, u, x, tu, -, ux⟩ := exists_pullback t f
  obtain ⟨v, hv⟩ := (t.map (tw y.g)).lift (x ≫ mulBy y X) (by rw [Category.assoc, ← comp_mulBy, ← reassoc_of% ux, kf, comp_zero])
  have key : u ≫ f ≫ w = v ≫ mulBy z _ ≫ (mulIso y z L').hom := by
    refine (t.map (tw (y * z).g)).cancel_left ((tu.isExt.below₂ (low.mono l) n).perp (top.shift (θ := a) (-1))) ?_
    simp only [Category.assoc]
    rw [reassoc_of% ux, e, mulBy_mul, ← reassoc_of% hv, comp_mulBy_assoc, map_mulIso]
  obtain ⟨d, td⟩ := t'.inv
  obtain ⟨g', hg⟩ := td.desc (g ≫ toCone (d ≫ g)) (by rw [← Category.assoc, (tri_cone _).zero])
  obtain ⟨o, ho⟩ := t'.desc (g' ≫ mulBy z _) (by rw [reassoc_of% hg, comp_mulBy, reassoc_of% kg, zero_comp])
  obtain ⟨α, β, fac⟩ : ∃ (α : _ ⟶ (tw (-z.g)).obj C) (β : _), α ≫ β = mulBy z _ ≫ (mulIso y z L').hom ≫ g' := by
    have : (tw z.g).map (mulBy z _ ≫ (mulIso y z L').hom ≫ g') = ((mulIso y z L').hom ≫ q) ≫ o := by
      have : (swap z.g z.g ((tw y.g).obj L')).hom = 𝟙 _ := (addIso (rfl : z.g + z.g = _)).hom_inv_id_app _
      rw [Category.assoc, ho, ← Category.assoc (mulIso y z L').hom, comp_mulBy, Functor.map_comp, ← map_mulBy z z.g, this, Category.comp_id]
    exact exists_through this
  obtain ⟨P₁, u₁, t₁⟩ := IsTri.cocone (v ≫ α)
  obtain ⟨γ, hγ⟩ := (tri_cone (d ≫ g)).lift (u₁ ≫ u ≫ f ≫ g) (by
    simp only [Category.assoc]
    rw [← hg, reassoc_of% key, ← fac, ← Category.assoc v, t₁.zero_assoc, zero_comp])
  obtain ⟨P₂, u₂, t₂⟩ := IsTri.cocone γ
  refine ⟨P₂, u₂ ≫ u₁ ≫ u, by simp only [Category.assoc]; rw [← hγ, t₂.zero_assoc, zero_comp], ?_⟩
  refine (((onto_iff t₂).2 (excess_le σ b _)).comp (((onto_iff t₁).2 (excess_le σ b _)).comp (onto_of_below tu low))).trans ?_
  rw [σ.mass_shift]
  linarith [s.mass' C, mul_le_mul_of_nonneg_left m s.nonneg]

variable (σ) in
def LowersOn (u : Form 𝒜) (g : G) (ε : ℝ) : Prop := ∀ ⦃θ : ℝ⦄ ⦃N : 𝔸.Mod R⦄, Nil u N.obj → σ.above θ N → σ.above (θ - ε) ((tw g).obj N)

theorem nil_tw (h : Nil y X.obj) (g : G) : Nil y ((tw g).obj X).obj := nil_iff.2 ((nil_iff.1 h).imp fun _ => kills_twist_obj.2)

theorem exists_kernel {u : Form 𝒜} {ε : ℝ} (x : σ.Between θ (θ + π / 4) X) (n : Nil u X.obj) (dv : y ∣ u) (s : σ.Lowers σ.toSlicing (tw y.g).obj (π / 8))
    (sy : LowersOn σ u y.g ε) (sz : LowersOn σ u z.g ε) (k : Kills (y * z) (𝟙 X.obj)) (e₀ : 0 ≤ ε) (e₁ : ε ≤ π / 8) (c₀ : θ + π / 4 + ε ≤ c) (c₁ : c ≤ θ + π / 2) :
    ∃ (A I D : 𝔸.Mod R) (j : A ⟶ X) (p : X ⟶ I) (i : I ⟶ _) (d : _ ⟶ D), IsTri j p ∧ IsTri i d ∧ p ≫ i = mulBy y X ∧
      σ.Between θ c A ∧ σ.above (θ - ε) I ∧ σ.above (c - π) D ∧ Kills y (𝟙 A.obj) ∧ Kills z (𝟙 I.obj) ∧ σ.mass A ≤ σ.mass (res y X) := by
  have a := sy n x.above
  obtain ⟨I, p, i, e, -, ti, _, tp⟩ := Slicing.exists_image (θ := c - π) (tri_res y X) x.below.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo (c - π) (res y X)).shift (θ := c) (-1)
  have hi := σ.above_hi (c - π) (res y X)
  have ai : σ.above (θ - ε) I := ti.isExt.above₁ a hi
  have e' : p.hom ≫ i.hom = X.obj.times y.cen y.g := congr(($e).hom)
  have kA := kills_sub tk lo (s ai) (by rw [Kills, ← e', (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp])
  have T := (nilClass (𝔸 := 𝔸) (R := R) u).fin
  have nD := T.ext₃ ti.isExt (T.ext₃ tk.isExt (nil_of_dvd (nil_of_kills kA) dv) n) (nil_tw n _)
  rw [kills_mul, Category.id_comp, ← e'] at k
  exact ⟨_, I, _, j, p, i, _, tk, ti, e, ⟨tk.isExt.above₁ x.above ai, lo⟩, ai, hi, kA,
    kills_sub ti (tk.isExt.below₃ lo x.below) (sz nD hi) (kills_quot (V := (tw y.g).obj X) tk lo (sz (nil_tw n _) a) k), by simpa using σ.mass_lo_le ..⟩

end FormsAsCovers.Infinity.ExcessMassBand
