import Gln.GaussianModel.ArthurParameters.Trace.Diagonal

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node} {j j' : ℕ}

abbrev cutAt (f g : Mor Y (G.B u k)) (j : ℕ) := gysin (diagonal u j) (f.pair g)

def meetTo (f g : Mor Y (G.B u k)) : ℕ → Module.End ℂ (Chow.Cycle Y)
  | 0 => 1
  | j + 1 => cutAt f g j * meetTo f g j

abbrev meet (f g : Mor Y (G.B u k)) := meetTo f g u.length

abbrev Along (p : Y.Point → Prop) (f g : Mor Y (G.B u k)) (j : ℕ) (y : Y.Point) : Prop := p y ∧ Upto j (f y) (g y)

@[simp] theorem upto_zero (x y : (G.B u k).Point) : Upto 0 x y := by simp [Upto]

variable {p : Y.Point → Prop} {p' : Y'.Point → Prop} {f g : Mor Y (G.B u k)} {z z' : Chow.Cycle Y}

theorem maps_dom (l : j < u.length) (h : ∀ y, p y → Upto j (f y) (g y)) : MapsTo (f.pair g) (hull p) (diagonal u j).dom :=
  maps (Mor.isMap ..) (by simp +contextual [l, h])

theorem zeros_subset (l : j < u.length) {p' : Y.Point → Prop} (h : ∀ y, p y → Upto (j + 1) (f y) (g y) → p' y) :
    hull p ∩ f.pair g ⁻¹' (diagonal u j).zeros ⊆ hull p' := fun _ ⟨a, b⟩ y le c =>
  h y (a y le c) (by simpa [c] using diagonal_zeros l b _ ((Mor.isMap ..).le a le) (Mor.isMax _ c))

theorem cutAt_on (l : j < u.length) (o : z ∈ OnHull (Along p f g j)) : cutAt f g j z ∈ OnHull (Along p f g (j + 1)) :=
  Finsupp.supported_mono (zeros_subset l fun _ a b => ⟨a.1, b⟩) ((Mor.isMap _ (Along p f g j)).gysin_on (maps_dom l fun _ => And.right) o)

theorem cutAt_rat (l : j < u.length) (r : z ≡ z' [SMOD Rat (Along p f g j)]) : cutAt f g j z ≡ cutAt f g j z' [SMOD Rat (Along p f g (j + 1))] :=
  weaken ((Mor.isMap _ (Along p f g j)).gysin_rat (maps_dom l fun _ => And.right) r) (zeros_subset l fun _ a b => ⟨a.1, b⟩)

variable (f g) in
theorem meet_on (o : z ∈ OnHull p) (l : j ≤ u.length := by omega) : meetTo f g j z ∈ OnHull (Along p f g j) := by
  induction j with
  | zero => exact on_mono o (by simp [Along])
  | succ j h => exact cutAt_on l (h (by omega))

variable (f g) in
theorem meet_rat (r : z ≡ z' [SMOD Rat p]) (l : j ≤ u.length := by omega) : meetTo f g j z ≡ meetTo f g j z' [SMOD Rat (Along p f g j)] := by
  induction j with
  | zero => exact weaken r (hull_mono (by simp [Along]))
  | succ j h => exact cutAt_rat l (h (by omega))

theorem intertwine (A : Chow.Cycle Y →ₗ[ℂ] Chow.Cycle Y') (c : ℂ) {f' g' : Mor Y' (G.B u k)} (o : z ∈ OnHull p)
    (h : ∀ j < u.length, ∀ z ∈ OnHull (Along p f g j), A (cutAt f g j z) ≡ c • cutAt f' g' j (A z) [SMOD Rat (Along p' f' g' (j + 1))]) :
    A (meet f g z) ≡ c ^ u.length • meet f' g' (A z) [SMOD Rat (Along p' f' g' u.length)] := by
  suffices ∀ j ≤ u.length, A (meetTo f g j z) ≡ c ^ j • meetTo f' g' j (A z) [SMOD Rat (Along p' f' g' j)] from this _ le_rfl
  intro j l
  induction j with
  | zero => simp [meetTo]
  | succ j ih => exact (h j l _ (meet_on f g o)).trans (by simpa [pow_succ', mul_smul, meetTo] using (cutAt_rat l (ih (by omega))).smul c)

theorem push_cutAt {h : Y.Point → Y'.Point} (m : IsMap (hull p) h) {f' g' : Mor Y' (G.B u k)}
    (e : ∀ y, IsMax y → p y → p' (h y) ∧ f' (h y) = f y ∧ g' (h y) = g y) (l : j < u.length) (o : z ∈ OnHull (Along p f g j)) :
    push h (cutAt f g j z) ≡ cutAt f' g' j (push h z) [SMOD Rat (Along p' f' g' (j + 1))] :=
  have m := m.mono (upper_hull (Along p f g j)) (hull_mono fun _ _ => And.left)
  weaken ((Mor.isMap _ (Along p' f' g' j)).push_gysin (maps_dom l fun _ => And.right) m (maps m fun y c a => by simp [Along, e y c a.1, a.2])
    (Mor.isMap ..) (fun y a c => by simp [c, m.isMax a c, e y c ((mem_hull c).1 a).1]) o) (zeros_subset l fun _ a b => ⟨a.1, b⟩)

theorem push_meet {h : Y.Point → Y'.Point} (m : IsMap (hull p) h) {f' g' : Mor Y' (G.B u k)}
    (e : ∀ y, IsMax y → p y → p' (h y) ∧ f' (h y) = f y ∧ g' (h y) = g y) (o : z ∈ OnHull p) :
    push h (meet f g z) ≡ meet f' g' (push h z) [SMOD Rat (Along p' f' g' u.length)] := by
  simpa using intertwine (push h) 1 o fun j l z o => by simpa only [one_smul] using push_cutAt m e l o

variable (f g) in
theorem meet_comm (f' g' : Mor Y (G.B w k)) (o : z ∈ OnHull p) :
    meet f' g' (meet f g z) ≡ meet f g (meet f' g' z) [SMOD Rat (Along (Along p f' g' w.length) f g u.length)] := by
  refine (intertwine (meet f' g') 1 o fun j l z o => .symm ?_).trans (by simp)
  rw [one_smul]
  refine (weaken (intertwine (p' := Along p f g (j + 1)) (f' := f') (g' := g') (cutAt f g j) 1 o fun i l' z o => ?_) (hull_mono (by grind))).trans (by simp)
  rw [one_smul]
  exact weaken ((Mor.isMap ..).gysin_comm (maps_dom l' fun _ => And.right) (Mor.isMap ..) (maps_dom l fun _ a => a.1.2) o)
    ((inter_subset_inter_left _ (zeros_subset l' fun _ => And.intro)).trans (zeros_subset l (by grind)))

theorem cutAt_comp (h : Mor (G.B u k) (G.B w k)) (N : ℕ) (l : j < u.length) (l' : j' < w.length) {F : Gal k → Gal k} (cone : ∀ m, h.cone (co G u m) = co G w (F m))
    (deg : h.deg (unit j') = N • unit j ∧ h.deg (rest w j') = N • rest u j) 
    (gap : ∃ c ≠ 0, ∀ {m m' r}, Gap G u j m m' r → Gap G w j' (F m) (F m') (c * r ^ N))
    (o : z ∈ OnHull (Along p f g j)) :
    cutAt (h.comp f) (h.comp g) j' z ≡ (N : ℂ) • cutAt f g j z [SMOD Rat (Along p (h.comp f) (h.comp g) (j' + 1))] := by
  obtain ⟨_, ne, gap⟩ := gap
  have up {x y} (a : IsMax x) (b : IsMax y) (e : Upto j x y) : Upto j' (h x) (h y) := by
    obtain ⟨⟨m, rfl⟩, m', rfl⟩ := And.intro (exists_pt a) (exists_pt b)
    rw [Mor.apply_pt (cone m), Mor.apply_pt (cone m'), upto_pt l'.le, sameChambers_iff l'.le]
    exact (gap (exists_gap l.le ((upto_pt l.le).1 e)).choose_spec).imp fun _ => And.left
  have L := (h.prod h).lift (diagonal u j).upper
  have t := maps_dom (p := Along p f g j) l fun _ => And.right
  have s : MapsTo (h.prod h) (diagonal u j).dom (diagonal w j').dom := maps L.1 fun y c a => ⟨l', by simpa [c] using up (by simp [c]) (by simp [c]) a.2⟩
  have m := L.1.comp (Mor.isMap ..) t
  have e := ((h.comp f).pair (h.comp g) |>.isMap _).eqOn m fun y _ c => by simp [c, Point.isMax_prod]
  refine weaken ((gysin_congr m (Mor.isMap ..) (fun y c a => e ((mem_hull c).2 a)) (s.comp t) o).trans ?_)
    (fun y a => zeros_subset (p := Along p f g j) l' (fun _ a b => ⟨a.1, b⟩) ⟨a.1, by rw [mem_preimage, e a.1]; exact a.2⟩)
  refine ((Mor.isMap ..).gysin_prod t L s (fun _ : Fin N => diagonal u j) (fun _ => subset_rfl) ?_ ne (fun v d => ?_) o).trans
    (by simp [Nat.cast_smul_eq_nsmul])
  · rw [Finset.sum_const, Finset.card_fin]
    exact Prod.ext ((add_zero _).trans deg.1) ((zero_add _).trans deg.2)
  have d := ((mem_hull v.isMax_pt).1 d).2
  obtain ⟨m, a⟩ := (G.model u k).coords_surjective (Mor.fst.cone v)
  obtain ⟨m', b⟩ := (G.model u k).coords_surjective (Mor.snd.cone v)
  rw [Mor.pt_eq a, Mor.pt_eq b, upto_pt l.le] at d
  obtain ⟨r, g⟩ := exists_gap l.le d
  rw [diagonal_val, gap_eq l' (by simp [← cone, ← a]) (by simp [← cone, ← b]) (gap g)]
  simp [gap_eq l a b g]

variable (f g) in
theorem meet_frob (F : Frob k) (o : z ∈ OnHull p) : meet f g z ≡ (F.q : ℂ)⁻¹ ^ u.length • meet ((F.mor u).comp f) ((F.mor u).comp g) z
    [SMOD Rat (Along p ((F.mor u).comp f) ((F.mor u).comp g) u.length)] := intertwine .id _ o fun j l z o => by
  simpa [F.one_lt.ne_bot, (F.one_lt.trans' one_pos).ne'] using
    ((cutAt_comp (F.mor u) F.q l l F.mor_cone ⟨F.mor_deg _, F.mor_deg _⟩ ⟨1, one_ne_zero, fun h => (one_mul (M := k) _).symm ▸ h.map F.σ⟩ o).smul (F.q : ℂ)⁻¹).symm

theorem bundle_cons (s : C.Node) (b) (ε : Satake.Sub w) (g) :
    bundle (Sub.cons (s := s) (b, ε)) g = g 0 • (if b then root s.aff else 0) + step s.aff b • bundle ε (reindex (· + 1) g) := by
  refine (Fin.sum_univ_succ _).trans ?_
  simp [bundle, comb, line, Finset.smul_sum, Fin.succ]

theorem tangent_cons (s : C.Node) (b) (ε : Satake.Sub w) :
    tangent (Sub.cons (s := s) (b, ε)) = (if b then root s.aff else -root s.aff) * step s.aff b • tangent ε := by
  cases b <;> simp [tangent, Satake.euler, walls, Satake.sign, pow_succ] <;> ring

@[elab_as_elim] theorem sub_induction {P : ∀ w : List C.Node, Satake.Sub w → Prop} (nil : P [] ⟨[], rfl⟩)
    (cons : ∀ s w b ε, P w ε → P (s :: w) (Sub.cons (b, ε))) : ∀ w ε, P w ε
  | [], ε => Subsingleton.elim _ ε ▸ nil
  | s :: w, ε => by obtain ⟨⟨b, ε⟩, rfl⟩ := Sub.cons.surjective ε; exact cons s w b ε (sub_induction nil cons w ε)

@[simp] theorem tangent_nil (ε : Satake.Sub ([] : List C.Node)) : tangent ε = 1 := by
  simp [tangent, Satake.euler, walls, Satake.sign, List.eq_nil_of_length_eq_zero ε.2]

@[simp] theorem tangent_ne_zero (ε : Satake.Sub w) : tangent ε ≠ 0 := by
  induction w, ε using sub_induction with
  | nil => simp
  | cons s w b ε h => cases b <;> simp [tangent_cons, h, smul_eq_zero_iff_eq]

theorem prod_diagonal (a b : Satake.Sub w) :
    ∏ j ∈ .range w.length, (bundle a (unit j) + bundle b (rest w j) - w[j]?.elim 0 (root ·.aff)) = if a = b then tangent a else 0 := by
  induction w, a using sub_induction with
  | nil => simp [Subsingleton.elim _ b]
  | cons s w x a h =>
    obtain ⟨⟨y, b⟩, rfl⟩ := Sub.cons.surjective b
    have e (j : ℕ) : reindex (d := (s :: w).length) (d' := w.length) (· + 1) (unit (j + 1)) = unit j ∧ reindex (· + 1) (rest (s :: w) (j + 1)) = rest w j ∧
        reindex (d := (s :: w).length) (d' := w.length) (· + 1) (unit 0) = 0 ∧ rest (s :: w) 0 = unit 0 := by
      simp [funext_iff, rest, degrees_apply, unit]
    refine (Finset.prod_range_succ' ..).trans ?_
    rw [Finset.prod_congr rfl (g := fun j => step s.aff x • bundle a (unit j) + step s.aff y • (bundle b (rest w j) - w[j]?.elim 0 (root ·.aff)))]
    · simp only [bundle_cons, (e 0).2.2, tangent_cons]
      obtain rfl | ne := eq_or_ne x y
      · simp only [← smul_add, ← add_sub_assoc, ← Finset.smul_prod', h]
        cases x <;> by_cases a = b <;> simp [unit, *, mul_comm]
      · cases x <;> cases y <;> simp [unit] at ne ⊢
    intro j _
    simp only [bundle_cons, (e j).1, (e j).2.1]
    rw [rest, degrees_apply]
    cases y <;> simp [unit, smul_sub]
    · ring
    obtain _ | t := w[j]?
    · simp
    have : s.aff.refl • root t.aff = root t.aff - (t.aff.root.wt ⬝ᵥ s.aff.root.co : ℤ) * root s.aff := by
      rw [Satake.root, smul_add, refl_wt]; simp; ring
    simp only [Option.elim, this]; ring

theorem hasValue_root (a : C.AffRoot) : HasValue (MvPolynomial.aeval (0 : Option ι → ℂ)) (root a) 0 := by
  simpa [frac_affineRootPolynomial, affineRootPolynomial, aeval_wtP, -MvPolynomial.aeval_zero, -MvPolynomial.aeval_eq_eval] using
    (frac_affineRootPolynomial a ▸ hasValue_frac (MvPolynomial.aeval (0 : Option ι → ℂ)) (affineRootPolynomial a) :)

namespace Localises
variable {I : Type} [Fintype I] {ev : I → Y.G →+ Frac ι} {μ : I → Frac ι}

theorem gysin (a : Localises z ev μ) (f : Mor Y X) {D : Divisor X} (t : MapsTo f (hull p) D.dom) (o : z ∈ OnHull p) {r}
    (h : HasValue (MvPolynomial.aeval (0 : Option ι → ℂ)) r 0) : Localises (gysin D f z) ev fun i => μ i * (ev i (f.deg D.deg) - r) := fun P => by
  rw [degree_rat ((f.isMap p).gysin_of_deg (D₂ := .zero D.deg) t (mapsTo_univ ..) rfl o), (f.lift (upper_hull p)).pulls _ z o]
  convert (a (c₁ (f.deg D.deg) * P)).sub (h.mul (a P)) using 1
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, map_mul, Sym.lift_c₁]; congr! 1; ring
  · simp

theorem meet (h : Localises z ev μ) (f g : Mor Y (G.B u k)) (a b : I → Satake.Sub u) (ha : ∀ i, ∀ d, ev i (f.deg d) = bundle (a i) d)
    (hb : ∀ i, ∀ d, ev i (g.deg d) = bundle (b i) d) : Localises (meet f g z) ev fun i => μ i * if a i = b i then tangent (a i) else 0 := by
  simp only [← prod_diagonal, ← ha, ← hb]
  suffices ∀ d ≤ u.length, Localises (meetTo f g d z) ev fun i =>
    μ i * ∏ j ∈ .range d, (ev i (f.deg (unit j)) + ev i (g.deg (rest u j)) - u[j]?.elim 0 (root ·.aff)) from this _ le_rfl
  intro j l
  induction j with
  | zero => simpa [meetTo]
  | succ j ih =>
    refine ((ih (by omega)).gysin (r := u[j]?.elim 0 (root ·.aff)) (f.pair g) (maps_dom l fun _ => And.right)
      (meet_on (p := fun _ => True) f g fun _ _ _ _ _ => trivial) ?_).congr fun F => ?_
    · cases u[j]?; exacts [.zero, hasValue_root _]
    · simp only [Finset.prod_range_succ, ← map_add, mul_assoc]; rfl

end Localises
end ArthurParameters.Trace
