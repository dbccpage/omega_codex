import Gln.GaussianModel.ArthurParameters.Trace.GalleryMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node}

def Adj (s : C.Node) (a b : GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k)) : Prop :=
  ∃ (g : GL n (LaurentSeries k)) (h : _), a = g ∧ b = ↑(g * G.affineRootSL2 (Chevalley.loop k) s.aff h)

theorem Adj.symm {s} {a b : GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k)} : Adj s a b → Adj s b a := fun ⟨_, h, p, q⟩ => ⟨_, h⁻¹, q, by simpa⟩

theorem adj_consecutive_chambers {j} (l : j < w.length) (x : (G.B w k).Point) : Adj w[j] (ch j x) (ch (j + 1) x) := by
  rw [ch, ch, G.chamber_succ _ _ l, Chevalley.loopSL, MonoidHom.comp_apply]
  exact ⟨_, _, rfl, rfl⟩

theorem exists_point_with_chambers (c : ℕ → GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k)) (zero : c 0 = ↑(1 : GL n k⸨X⸩)) (adj : ∀ j (_ : j < w.length), Adj w[j] (c j) (c (j + 1))) :
    ∃ x : (G.B w k).Point, IsMax x ∧ ∀ j ≤ w.length, ch j x = c j := by
  choose t e using fun j => QuotientGroup.mk_surjective (c j)
  simp only [← e] at *
  refine (G.exists_gallery (w := w) t (by simpa using QuotientGroup.eq.1 zero.symm) fun j l => ?_).elim
    fun m h => ⟨pt G w m, isMax_pt m, fun j l => by rw [chamber_point l, QuotientGroup.eq]; exact h j l⟩
  obtain ⟨g, h, p, q⟩ := adj j l
  obtain ⟨h', i, m, e⟩ := G.exists_affineRootSL2_mul_iwahori _ w[j] (QuotientGroup.eq.1 p) h
  exact ⟨h', i * _, mul_mem m (QuotientGroup.eq.1 q.symm), by rw [mul_assoc, ← mul_assoc _ i, ← e]; group⟩

theorem isClosed_hull_chamber_eq {i j} (a : i ≤ u.length) (b : j ≤ w.length) (f : Mor Y (G.B u k)) (g : Mor Y (G.B w k)) : IsClosed (hull fun y => ch i (f y) = ch j (g y)) := by
  obtain ⟨σ, _, S, T, -, -, h⟩ := (exists_systems k G).choose_spec.2 u w i a j b
  exact isClosed_hull (((Mor.of S.map).comp f).isClosed ((Mor.of T.map).comp g)) fun y c => (mem_hull c).trans (h _ _ (f.isMax c) (g.isMax c))

theorem isClosed_and {p p' : Y.Point → Prop} (a : IsClosed (hull p)) (b : IsClosed (hull p')) : IsClosed (hull fun y => p y ∧ p' y) :=
  isClosed_hull (a.inter b) fun _ c => and_congr (mem_hull c) (mem_hull c)

def IsStep (p : Y.Point → Prop) (s : C.Node) (a b : Y.Point → GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k)) (L : Y.G) : Prop :=
  ∃ (v : List C.Node) (f : Mor Y (G.B v k)) (i : ℕ) (r : Bool) (_ : i < v.length), v[i] = s ∧ L = f.deg (if r then -unit i else unit i) ∧
    ∀ y, IsMax y → p y → a y = ch (if r then i + 1 else i) (f y) ∧ b y = ch (if r then i else i + 1) (f y)

variable (w) in
theorem exists_splice {p : Y.Point → Prop} (cl : IsClosed (hull p)) (c : ℕ → Y.Point → GL n k⸨X⸩ ⧸ G.I (Chevalley.loop k)) (L : ℕ → Y.G)
    (zero : ∀ y, IsMax y → p y → c 0 y = ↑(1 : GL n k⸨X⸩))
    (h : ∀ j (_ : j < w.length), IsStep (G := G) p w[j] (c j) (c (j + 1)) (L j)) :
    ∃ f : _ → (G.B w k).Point, IsMap (hull p) f ∧ (∀ y, IsMax y → p y → ∀ j ≤ w.length, ch j (f y) = c j y) ∧ ∀ g, Pulls (hull p) f g (c₁ (comb L g)) := by
  choose v g i r lt node deg eq using h
  have le (j l) : (if r j l then i j l + 1 else i j l) ≤ (v j l).length ∧ (if r j l then i j l else i j l + 1) ≤ (v j l).length := by
    have := lt j l; split_ifs <;> omega
  obtain ⟨Γ, cΓ, mem⟩ : ∃ Γ, IsClosed Γ ∧ ∀ y, IsMax y → p y → ∀ x : (G.B w k).Point, IsMax x → (y.prod x ∈ Γ ↔ ∀ j ≤ w.length, ch j x = c j y) := by
    refine ⟨_, (cl.preimage (Y.fst _).continuous_pt).inter (isClosed_iInter fun j => isClosed_iInter fun l =>
      isClosed_hull_chamber_eq (i := j + 1) l (le j l).2 .snd ((g j l).comp .fst)), fun y cy py x cx => ?_⟩
    simp only [mem_inter_iff, mem_preimage, Point.fst_prod, mem_hull cy, py, true_and, mem_iInter, mem_hull (Point.isMax_prod.2 ⟨cy, cx⟩),
      Mor.snd_prod, Mor.comp_toFun, Mor.fst_prod, ← fun j l => (eq j l y cy py).2]
    exact ⟨fun h j => j.casesOn (fun _ => (zero y cy py).symm) h, fun h j => h (j + 1)⟩
  obtain ⟨f, m, h⟩ := exists_isMap (upper_hull p) cΓ fun y a cy => by
    have py := (mem_hull cy).1 a
    obtain ⟨x, cx, h⟩ := exists_point_with_chambers (w := w) (c · y) (zero y cy py) fun j l => by
      rw [← node j l, (eq j l y cy py).1, (eq j l y cy py).2]
      split_ifs
      exacts [(adj_consecutive_chambers ..).symm, adj_consecutive_chambers ..]
    exact ⟨x, ⟨cx, (mem y cy py x cx).2 h⟩, fun x' a => chamber_ext a.1 cx fun j l => by rw [h j l, (mem y cy py x' a.1).1 a.2 j l]⟩
  have h (y cy py) := (mem y cy py _ (m.isMax ((mem_hull cy).2 py) cy)).1 (h y ((mem_hull cy).2 py) cy)
  refine ⟨f, m, h, fun d z o P => ?_⟩
  let D {v} {f : _ → (G.B v k).Point} (m : IsMap (hull p) f) : (Fin v.length → ℤ) →+ ℂ :=
    .mk' (fun d => degree (gysin (.zero d) f z) P) fun _ _ => congr($(m.degree_gysin_add o ..) P)
  refine DFunLike.congr_fun (unit_ext (e := D m) (f := .mk' (fun d => degree z (c₁ (comb L d) * P)) (by simp [add_mul])) fun j l => ?_) d
  obtain ⟨a, ne, H⟩ := exists_systems k G
  let A (v : List C.Node) (i : ℕ) (l : Fin v.length) := if l < i then a v[l] else 0
  have succ {v i} (l : i < v.length) : a v[i] • unit i = A v (i + 1) - A v i := by ext j; simp [A, unit]; grind
  have key {j' i'} (l₁ : j' ≤ w.length) (l₂ : i' ≤ (v j l).length) (e : ∀ y, IsMax y → p y → c j' y = ch i' (g j l y)) :
      D m (A w j') = D ((g j l).isMap p) (A _ i') := by
    obtain ⟨σ, _, S, T, s, t, H⟩ := H w _ j' l₁ i' l₂
    have := degree_rat (gysin_congr (D := .zero (1 : ℤ)) ((Mor.of T.map).isLift.1.comp ((g j l).isMap p) (mapsTo_univ ..))
      ((Mor.of S.map).isLift.1.comp m (mapsTo_univ ..)) (fun y cy py =>
        (H _ _ (m.isMax ((mem_hull cy).2 py) cy) ((g j l).isMax cy)).2 ((h y cy py _ l₁).trans (e y cy py))) (mapsTo_univ ..) o)
    rw [degree_gysin_comp m _ o, degree_gysin_comp ((g j l).isMap p) _ o, show (Mor.of S.map).deg (1 : ℤ) = _ from (one_zsmul _).trans s,
      show (Mor.of T.map).deg (1 : ℤ) = _ from (one_zsmul _).trans t] at this
    exact congr($this P)
  change D m _ = degree z (c₁ (comb L (unit j)) * P)
  rw [comb_unit _ l, deg j l, ← ((g j l).lift (upper_hull p)).pulls _ z o P]
  apply smul_right_injective ℂ (ne w[j])
  change _ • _ = _ • D ((g j l).isMap p) _
  rw [← map_zsmul, ← map_zsmul, succ, map_sub, key l.le (le j l).1 fun y a b => (eq j l y a b).1, key l (le j l).2 fun y a b => (eq j l y a b).2,
    ← map_sub, ← node j l]
  split_ifs
  · rw [smul_neg, succ, neg_sub]
  · rw [succ]

end ArthurParameters.Trace
