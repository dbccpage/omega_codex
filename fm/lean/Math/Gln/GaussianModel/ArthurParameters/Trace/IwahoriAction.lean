import Gln.GaussianModel.ArthurParameters.Trace.FrobeniusCyclicity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node} {R : Type} [CommRing R]
open Chevalley (loop)

variable (G w) in
def Acts (i : GL n k⸨X⸩) : Prop := ∃ (f : Mor (G.B w k) (G.B w k)) (F : Gal k → Gal k), f.deg = .id _ ∧ (∀ m, f.cone (co G w m) = co G w (F m)) ∧
  (∀ x, IsMax x → ∀ j ≤ w.length, ch j (f x) = i • ch j x) ∧ ∀ j < w.length, ∃ c ≠ 0, ∀ {m m' r}, Gap G w j m m' r → Gap G w j (F m) (F m') (c * r)

variable (G w) in
def Shears (i : GL n R⸨X⸩) (m m' : Gal R) : Prop := ∀ j ≤ w.length, (G.chamber w m' j)⁻¹ * i * G.chamber w m j ∈ G.ProUnipotentIwahori (loop R)

theorem shear_succ {i : GL n R⸨X⸩} {m m' : Gal R} {j} (l : j < w.length) (h : (G.chamber w m' j)⁻¹ * i * G.chamber w m j ∈ G.ProUnipotentIwahori (loop R)) :
    (G.chamber w m' (j + 1))⁻¹ * i * G.chamber w m (j + 1) ∈ G.ProUnipotentIwahori (loop R) ↔
      m' j 1 0 = m j 1 0 ∧ m' j 0 0 = m j 0 0 + G.loopCoord w[j].aff ((G.chamber w m' j)⁻¹ * i * G.chamber w m j) * m j 1 0 :=
  .trans (by simp [G.chamber_succ _ _ l, mul_assoc]) ((G.step_mem w[j] h (m' j) (m j)).2.trans (Chevalley.step_iff ..))

theorem exists_shears {i : GL n R⸨X⸩} (h : i ∈ G.ProUnipotentIwahori (loop R)) (m : Gal R) : ∃ m', Shears G w i m m' := by
  induction w generalizing i m with
  | nil => exact ⟨m, by simpa [Shears]⟩
  | cons s w ih =>
    obtain ⟨c, m, rfl⟩ : ∃ c t, m = cons c t := ⟨m 0, (m <| · + 1), funext (Nat.rec rfl fun _ _ => rfl)⟩
    obtain ⟨m', e⟩ := ih ((G.step_mem s h (SL2.upper (G.loopCoord s.aff i) * c) c).2.2 (by simp only [mul_assoc _ _ c, inv_mul_cancel]; simp)) m
    refine ⟨cons (SL2.upper (G.loopCoord s.aff i) * c) m', ?_⟩
    rintro (_ | j) l
    exacts [by simpa, by simpa only [chamber_cons, mul_assoc, mul_inv_rev] using e j (by simpa using l)]

theorem exists_chamber_sc (χ : AddChar _ R) (j) : ∃ t ∈ G.I (loop R), ∀ m, G.chamber w (sc w χ m) j = G.chamber w m j * t := by
  refine ⟨_, G.loopTorus_mem (Chevalley.shiftAt w (χ.compAddMonoidHom (plain _ _)) j), fun m => ?_⟩
  have e (g : _) : plain ((ι → ℤ) × ℤ) w.length (0, g) = 0 := rfl
  rw [sc_eq (G := G), Tower.γ, Chevalley.tower, G.chamber_scale, show Chevalley.shiftAt w _ 0 = 1 by ext; simp [Chevalley.shiftAt, Chevalley.charDeg, ← Pi.zero_def, e]]
  simp only [map_one, inv_one, one_mul, mul_left_inj]
  ext; simp [e]

namespace Shears
variable {i : GL n R⸨X⸩} {m m' a a' : Gal R}

theorem sc (h : Shears G w i m m') (χ) : Shears G w i (sc w χ m) (sc w χ m') := fun j l => by
  obtain ⟨t, mem, e⟩ := exists_chamber_sc (G := G) χ j
  simpa [e, mul_assoc] using G.conj_mem_proUnipotentIwahori _ (inv_mem mem) (h j l)

theorem same (p : Shears G w i m m') (q : Shears G w i a a') {j} (l : j ≤ w.length) (h : (G.tower w ℤ).Same j m a) : (G.tower w ℤ).Same j m' a' :=
  (G.same_iff l).2 fun j le => by simpa [mul_assoc] using mul_mem (mul_mem (p j (le.trans l)) ((G.same_iff l).1 h j le)) (inv_mem (q j (le.trans l)))

theorem gap (p : Shears G w i m m') (q : Shears G w i a a') {j r} (l : j < w.length) : Gap G w j m a r → Gap G w j m' a' r := .imp fun χ ⟨h, e⟩ => by
  replace p := p.sc χ
  refine ⟨p.same q l.le h, .trans ?_ e⟩
  generalize Trace.sc w χ m = m, Trace.sc w χ m' = m' at *
  have x := G.loopCoord_mul w[j] (p j l.le) ((G.same_iff l.le).1 h j le_rfl)
  have y := G.loopCoord_mul w[j] ((G.same_iff l.le).1 (p.same q l.le h) j le_rfl) (q j l.le)
  simp only [cross, (shear_succ l (p j l.le)).1 (p _ l), (shear_succ l (q j l.le)).1 (q _ l), Chevalley.tower, Chevalley.coef, List.getElem?_eq_getElem l,
    Option.elim, mul_assoc, mul_inv_cancel_left] at x y ⊢
  linear_combination m j 1 0 * a j 1 0 * (y - x)

end Shears

theorem acts_of_mem {i : GL n k⸨X⸩} (h : i ∈ G.ProUnipotentIwahori (loop k)) : Acts G w i := by
  choose F s using exists_shears (w := w) h
  have hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {i} (h : i ∈ G.ProUnipotentIwahori (loop R)) : .map (Chevalley.Loop.map φ) i ∈ G.ProUnipotentIwahori (loop S) :=
    (Chevalley.Loop.maps φ).mem_group G h
  obtain ⟨f, d, e⟩ := exists_mor G w w F (.id _) (fun m m' h => (s m).same (s m') le_rfl h) (fun χ m => ((s m).sc χ).same (s _) le_rfl (.of_eq fun _ _ => rfl))
    fun R _ _ _ m => (exists_shears (w := w) (hom (algebraMap k R) h) m).imp fun m' t φ => (s _).same (fun j l => by
      convert hom (φ : R →+* k) (t j l)
      simp only [map_mul, map_inv, G.map_chamber, mul_left_inj, mul_right_inj]
      ext; simp) le_rfl (.of_eq fun _ _ => rfl)
  refine ⟨f, F, d, e, fun x c j l => ?_, fun j l => ⟨1, one_ne_zero, fun g => by simpa using (s _).gap (s _) l g⟩⟩
  obtain ⟨m, rfl⟩ := exists_pt c
  rw [Mor.apply_pt (e m), chamber_point l, chamber_point l]
  exact QuotientGroup.eq.2 (by simpa [mul_assoc] using G.proUnipotentIwahori_le _ (s m j l))

theorem acts_torus (z : ι → kˣ) : Acts G w (G.loopTorus z) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : AddChar (Chevalley.Degree ι) k, ∀ d, χ d = Chevalley.char d.2.1 z :=
    ⟨⟨fun d => (Chevalley.char d.2.1 z).1, by simp [Chevalley.char], by simp [Chevalley.char, zpow_add, Finset.prod_mul_distrib]⟩, fun _ => rfl⟩
  let F := Word.scale (G.tower w ℤ).γ χ
  have comm (ψ m) : sc w ψ (F m) = F (sc w ψ m) := funext fun _ => by apply SL2.ext <;> simp [F, Word.scale] <;> ring
  obtain ⟨f, d, e⟩ := exists_mor G w w F (.id _) (fun _ _ h => h.scale χ) (fun ψ m => .of_eq fun j _ => congrFun (comm ψ m) j) fun R _ _ _ m =>
    ⟨Word.scale (G.tower w ℤ).γ ((algebraMap k R).toMonoidHom.compAddChar χ) m, fun φ => .of_eq fun _ _ => by apply SL2.ext <;> simp [F, Word.scale]⟩
  refine ⟨f, F, d, e, fun x c j l => ?_, fun j _ => ⟨χ ((G.tower w ℤ).γ j 0) * χ ((G.tower w ℤ).γ j 1), ((χ.val_isUnit _).mul (χ.val_isUnit _)).ne_zero,
    .imp fun ψ ⟨h, q⟩ => ?_⟩⟩
  · obtain ⟨m, rfl⟩ := exists_pt c
    rw [Mor.apply_pt (e m), chamber_point l, chamber_point l, show G.chamber w (F m) j = _ from G.chamber_scale .., QuotientGroup.mk_mul_of_mem _ (G.loopTorus_mem _), ← map_inv]
    refine congrArg _ (congrArg₂ (G.loopTorus · * ·) ?_ ?_)
    · ext; simp [Chevalley.shiftAt, Chevalley.charDeg, hχ, Chevalley.char, Pi.single_apply]
    · ext; simp [hχ, Chevalley.char]
  rw [comm]
  refine ⟨h.scale χ, ?_⟩
  have f : χ ((G.tower w ℤ).γ j 0) = χ ((G.tower w ℤ).γ j 1) * χ (-(G.tower w ℤ).slope j) := by rw [← χ.map_add_eq_mul]; simp [degrees]
  rw [mul_left_comm, ← q]
  generalize sc w ψ _ = m
  simp only [cross, F, Tower.coef_scale, Word.scale_apply, f]; ring

theorem acts {i : GL n k⸨X⸩} (h : i ∈ G.I (loop k)) : Acts G w i := by
  obtain ⟨u, m, z, rfl⟩ := (G.mem_I _).1 h
  let y (i) := Units.map PowerSeries.constantCoeff.toMonoidHom (z i)
  obtain ⟨f, F, d, e, c, g⟩ := acts_of_mem (w := w) (MulMemClass.mul_mem m (b := G.affTorus _ z * (G.loopTorus y)⁻¹) (by
    rw [← map_inv, Chevalley.loopTorus, MonoidHom.comp_apply, ← map_mul, G.affTorus_mem_proUnipotentIwahori]
    exact fun i => Chevalley.Loop.t_dvd.2 (by rw [map_sub, map_one, sub_eq_zero]; exact (map_mul ..).trans ((congrArg _ (PowerSeries.constantCoeff_C _)).trans (y i).mul_inv))))
  obtain ⟨f', F', d', e', c', g'⟩ := acts_torus (G := G) (w := w) y
  refine ⟨f.comp f', F ∘ F', by simp [d, d'], by simp [e, e'], by simp +contextual [c, c', mul_smul], fun j l => ?_⟩
  obtain ⟨⟨a, ne, g⟩, b, ne', g'⟩ := And.intro (g j l) (g' j l)
  exact ⟨a * b, mul_ne_zero ne ne', fun h => mul_assoc a b _ ▸ g (g' h)⟩

theorem slice_on (F : Frob k) {z} (o : z ∈ OnHull (Ends (G := G))) : F.slice u w z ∈ OnHull (F.Over u w) := push_on (Mor.snd.isMap _) (meet_on _ _ o le_rfl) fun _ => F.over

theorem slice_invariant (F : Frob k) {i : GL n k⸨X⸩} (h : i ∈ G.I (loop k)) (fix : ∀ x : (G.B u k).Point, ∀ j ≤ u.length, F.act (i • ch j x) = i • F.act (ch j x)) :
    ∃ f : Mor (G.B (u ++ w) k) (G.B (u ++ w) k), (∀ x, IsMax x → ∀ j ≤ (u ++ w).length, ch j (f x) = i • ch j x) ∧
      ∀ z ∈ OnHull Ends, push f (F.slice u w z) ≡ F.slice u w z [SMOD Rat (F.Over u w)] := by
  obtain ⟨f, -, d, -, c, -⟩ := acts (w := u ++ w) h
  obtain ⟨g, _, d', cone, c', gap⟩ := acts (w := u) h
  refine ⟨f, c, fun z o => ?_⟩
  have key (y) (cy : IsMax y) (a : Ends y) : Ends (g.prod f y) ∧ ((F.mor u).comp .fst).toFun (g.prod f y) = (g.comp ((F.mor u).comp .fst)).toFun y ∧
      ((start u w).comp .snd).toFun (g.prod f y) = (g.comp ((start u w).comp .snd)).toFun y := by
    refine ⟨by simpa [meets_iff, cy, c, c'] using a, ?_⟩
    constructor <;> refine chamber_ext (Mor.isMax _ (Mor.isMax _ cy)) (Mor.isMax _ cy) fun j l => ?_ <;>
      simp (maxDischargeDepth := 5) [cy, c, c', l, le_add_right, F.chamber_mor_eq_act, chamber_prefix_map, fix]
  have r : push (g.prod f) z ≡ z [SMOD Rat Ends] := SModEq.sub_mem.2 <| mem_rat_ends (sub_mem (push_on (Mor.isMap ..) o fun y c a => (key y c a).1) o) <| by
    have : (g.prod f).deg = .id _ := by simp only [Mor.pair_deg, Mor.comp_deg, d, d']; exact AddMonoidHom.coprod_inl_inr
    ext; simp only [map_sub, LinearMap.sub_apply, Mor.degree_push, this]; simp
  have e := intertwine (p' := Ends) (f := (F.mor u).comp .fst) (g := (start u w).comp .snd) (f' := (F.mor u).comp .fst) (g' := (start u w).comp .snd)
    (push (g.prod f)) 1 o fun j l z o => by
      have := cutAt_comp g 1 l l cone (by rw [d', one_smul, one_smul]; exact ⟨rfl, rfl⟩) (by simpa using gap j l) o
      rw [Nat.cast_one, one_smul] at *
      exact (push_rat ((g.prod f).isMap _) this.symm fun y cy a => by simp only [Along, key y cy a.1, a.2, and_self]).trans
        (push_cutAt (p := Ends) (Mor.isMap ..) key l (on_mono o fun y cy a => ⟨a.1, fun i b =>
          (c' _ (Mor.isMax _ cy) i (by omega)).trans ((congrArg _ (a.2 i b)).trans (c' _ (Mor.isMax _ cy) i (by omega)).symm)⟩))
  rw [one_pow, one_smul] at e
  convert! push_rat (Mor.snd.isMap _) (e.trans (meet_rat _ _ r le_rfl)) fun _ => F.over using 1
  exact (Mor.push_comp ..).symm.trans ((Mor.push_congr _ (by simp +contextual) _).trans (Mor.snd.push_comp (g.prod f) _))

end ArthurParameters.Trace
