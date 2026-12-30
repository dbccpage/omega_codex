import Gln.GaussianModel.ArthurParameters.Trace.GalleryMaps

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Trace
open RamanujanBound Variety Chow Satake Word Cartan Set
open scoped MatrixGroups LaurentSeries
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {X X' Y Y' : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [Y'.Projective] {u w : List C.Node} {R S : Type} [CommRing R] [CommRing S]
  {j : ℕ} {m m' : Gal R} {r r' : R}

variable (w j) in
def rest : Fin w.length → ℤ := plain _ _ (degrees (Chevalley.slope w) j 1)

theorem plain_zero {d} : plain _ d (degrees (Chevalley.slope w) j 0) = unit j := by ext; simp [degrees_apply, unit]
theorem rest_eq : rest w j = unit j + plain _ _ (Chevalley.slope w j) := by rw [← plain_zero (w := w), ← map_add]; rfl

theorem sc_eq (χ) : sc w χ m = Word.scale (G.tower w ℤ).γ (χ.compAddMonoidHom (plain _ _)) m := by
  funext j; simp only [sc, Word.scale, AddChar.compAddMonoidHom_apply, map_neg]; rfl

theorem sc_sc (χ ψ) : sc w χ (sc w ψ m) = sc w (χ * ψ) m := funext fun _ => by apply SL2.ext <;> simp [Word.scale, mul_assoc]
theorem sc_one : sc w 1 m = m := funext fun _ => by apply SL2.ext <;> simp [Word.scale]

theorem same_sc (h : (G.tower w ℤ).Same j m m') (χ) : (G.tower w ℤ).Same j (sc w χ m) (sc w χ m') := by
  rw [sc_eq (G := G), sc_eq (G := G)]; exact h.scale _

variable (G w j m m') in
def cross : R := m j 0 0 * m' j 1 0 - m j 1 0 * (m' j 0 0 + (G.tower w ℤ).coef j m m' * m' j 1 0)

theorem cross_sc (χ) : cross G w j (sc w χ m) (sc w χ m') = χ (unit j) * χ (rest w j) * cross G w j m m' := by
  have e : (G.tower w ℤ).coef j (sc w χ m) (sc w χ m') = χ (-plain _ _ (Chevalley.slope w j)) * (G.tower w ℤ).coef j m m' := by
    rw [sc_eq (G := G), sc_eq (G := G), Tower.coef_scale]; rfl
  have f : χ (unit j) = χ (rest w j) * χ (-plain _ _ (Chevalley.slope w j)) := by simp [← χ.map_add_eq_mul, rest_eq]
  simp only [cross, e, Word.scale_apply, plain_zero, f, rest]; ring

theorem cross_left {χ} (p : (G.tower w ℤ).Same j m m') (q : (G.tower w ℤ).Same j (sc w χ m) m') :
    cross G w j (sc w χ m) m' = χ (unit j) * cross G w j m m' := by
  have h := q.trans p.symm
  have low {j} (h : ∀ i < j, χ (unit i) = 1) : χ (rest w j) = χ (unit j) := by
    rw [rest_eq, ← Finset.univ_sum_single (plain _ _ _)]
    refine Finset.sum_induction _ (fun g => ∀ a, χ (a + g) = χ a) (by simp +contextual [← add_assoc]) (by simp) (fun i _ a => ?_) _
    obtain l | l := lt_or_ge i.1 j
    · rw [← mul_one (plain _ _ _ i), ← smul_eq_mul, Pi.single_smul', ← unit_eq, χ.map_add_eq_mul, ← Chevalley.unit_zpow]; simp [h _ l]
    · rw [show plain _ _ (Chevalley.slope w j) i = 0 from (G.tower w ℤ).slope_eq_zero l]; simp
  have eq {j} (h : ∀ i < j, χ (unit i) = 1) : (G.tower w ℤ).coef j (sc w χ m) m = 0 := Tower.coef_eq_zero _ fun i l => by
    have a := (low fun i' l' => h i' (l'.trans l)).trans (h i l)
    have neg {g} (e : χ g = 1) : χ (-g) = 1 := by simpa [e] using (χ.map_add_eq_mul (-g) g).symm
    rw [rest] at a
    apply SL2.ext <;> simp [Word.scale, plain_zero, neg, a, h i l]
  have one (i) : i < j → χ (unit i) = 1 := Nat.strong_induction_on i fun i ih l => by
    have ih (i' l') := ih i' l' (l'.trans l)
    obtain ⟨a, b⟩ := h i l
    simp only [Word.scale_apply, eq ih, plain_zero] at a b
    rw [← rest, low ih] at a
    linear_combination m i 1 1 * b - m i 0 1 * a - (χ (unit i) - 1) * SL2.det_eq (m i)
  simp only [cross, (G.tower w ℤ).cocycle h p, eq one, Word.scale_apply, plain_zero]
  rw [← rest, low one]; ring

variable (G w j m m' r) in
def Gap : Prop := ∃ χ, (G.tower w ℤ).Same j (sc w χ m) m' ∧ cross G w j (sc w χ m) m' = χ (unit j) * r

theorem sameChambers_iff (l : j ≤ w.length) : G.SameChambers w m m' j ↔ ∃ χ, (G.tower w ℤ).Same j (sc w χ m) m' := by
  refine ⟨fun h => ?_, fun ⟨χ, h⟩ i a => ?_⟩
  · obtain ⟨χ, h⟩ := (G.sameChambers_iff (k := ℤ) l).1 h
    have (g : Chevalley.Degree ι) : reindex id (plain _ w.length g) = plain _ j g := funext fun i => by simp [plain, i.2.trans_le l]
    refine ⟨χ.compAddMonoidHom (reindex id), .trans (.of_eq fun i _ => ?_) h⟩
    simp only [sc, Word.scale, AddChar.compAddMonoidHom_apply, map_neg, this]; rfl
  simpa [mul_assoc] using mul_mem ((G.sameChambers_iff (k := ℤ) (m := m) (m' := sc w χ m) le_rfl).2 ⟨χ, .of_eq fun _ _ => rfl⟩ i (a.trans l))
    (G.proUnipotentIwahori_le _ ((G.same_iff l).1 h i a))

theorem exists_gap (l : j ≤ w.length) (h : G.SameChambers w m m' j) : ∃ r, Gap G w j m m' r :=
  have ⟨χ, h⟩ := (sameChambers_iff l).1 h; (χ.val_isUnit (unit j)).dvd.imp fun _ e => ⟨χ, h, e⟩

namespace Gap

theorem unique : Gap G w j m m' r → Gap G w j m m' r' → r = r' := by
  rintro ⟨χ, p, a⟩ ⟨ψ, q, b⟩
  obtain ⟨ψ, rfl⟩ := mul_right_surjective χ ψ
  rw [← sc_sc] at q b
  rw [cross_left p q, a, ← mul_assoc] at b
  exact ((ψ * χ).val_isUnit _).mul_left_cancel b

theorem congr {a b} (p : (G.tower w ℤ).Same (j + 1) a m) (q : (G.tower w ℤ).Same (j + 1) m' b) : Gap G w j m m' r → Gap G w j a b r :=
  .imp fun χ ⟨h, e⟩ => by
    have p := same_sc p χ
    have p' := p.mono j.le_succ
    have q' := q.mono j.le_succ
    refine ⟨(p'.trans h).trans q', .trans ?_ e⟩
    simp only [cross, Tower.cocycle _ (p'.trans h) q', Tower.cocycle _ p' h, p j j.lt_succ_self, q j j.lt_succ_self]; ring

theorem scale (α β) : Gap G w j m m' r → Gap G w j (sc w α m) (sc w β m') (α (unit j) * β (rest w j) * r) := fun ⟨χ, h, e⟩ => by
  obtain ⟨χ, rfl⟩ := mul_right_surjective α χ
  refine ⟨β * χ, ?_⟩
  rw [sc_sc, mul_assoc, ← sc_sc, cross_sc, e]
  exact ⟨same_sc h β, by simp only [AddChar.mul_apply]; ring⟩

theorem map (f : R →+* S) : Gap G w j m m' r → Gap G w j (m.map f) (m'.map f) (f r) := fun ⟨χ, h, e⟩ => by
  refine ⟨f.toMonoidHom.compAddChar χ, ?_⟩
  rw [show sc w _ _ = (sc w χ m).map f from funext fun _ => by apply SL2.ext <;> simp [Word.scale]]
  exact ⟨fun j l => ⟨congr(f $((h j l).1)), by simpa [Chevalley.tower, G.map_coef] using congr(f $((h j l).2))⟩,
    by simpa [cross, Chevalley.tower, G.map_coef] using congr(f $e)⟩

theorem eq_zero_iff (l : j < w.length) : Gap G w j m m' r → (r = 0 ↔ G.SameChambers w m m' (j + 1)) := fun ⟨χ, h, e⟩ => by
  have a := (sameChambers_iff l.le).2 ⟨χ, h⟩
  have b := (sameChambers_iff (G := G) (m := m) (j := j + 1) l).2 ⟨χ, .of_eq fun _ _ => rfl⟩ _ le_rfl
  convert (G.step_mem w[j] ((G.same_iff l.le).1 h j le_rfl) (sc w χ m j) (m' j)).1.symm using 1
  · rw [← (χ.val_isUnit (unit j)).mul_right_eq_zero, ← e]
    generalize sc w χ m = m
    simp only [SL2.mul_apply]
    convert Iff.rfl using 2
    simp [cross, Matrix.adjugate_fin_two, Chevalley.tower, Chevalley.coef, l]; ring
  rw [← mul_mem_cancel_left b]
  refine Iff.trans ⟨fun h => h (j + 1) le_rfl, fun h i l => l.lt_or_eq.elim (fun l => a i (by omega)) (· ▸ h)⟩ ?_
  simp [G.chamber_succ _ _ l, mul_assoc]

theorem zero : Gap G w 0 m m' (m 0 0 0 * m' 0 1 0 - m 0 1 0 * m' 0 0 0) :=
  ⟨1, nofun, by simp only [sc_one, cross, Tower.coef_eq_zero (j := 0) _ nofun]; simp⟩

protected theorem cons (s c) (l : j < w.length) : Gap G w j m m' r → Gap G (s :: w) (j + 1) (cons c m) (cons c m') r := fun ⟨χ, h, e⟩ => by
  have coef (i) (m : Gal R) : (G.tower (s :: w) ℤ).coef (i + 1) (cons c m) (cons c m') = (G.tower w ℤ).coef i m m' := by
    simp [Chevalley.tower, Chevalley.coef, chamber_cons, mul_assoc]
  have : Gap G (s :: w) (j + 1) (cons c (sc w χ m)) (cons c m') (χ (unit j) * r) := by
    refine ⟨1, ?_⟩
    rw [sc_one, ← e, cross, coef]
    refine ⟨?_, (one_mul _).symm⟩
    rintro (_ | i) l
    · simp [Tower.coef_eq_zero (j := 0) _ nofun, cons]
    · rw [coef]; exact h i (by omega)
  obtain ⟨ψ, h, e⟩ := this.congr (.of_eq fun i _ => sc_cons s c χ m i (by omega)) (.of_eq fun _ _ => rfl)
  rw [sc_sc] at h e
  refine ⟨_, h, e.trans ?_⟩
  rw [AddChar.mul_apply, mul_assoc, AddChar.compAddMonoidHom_apply]
  congr; ext; simp [unit]

end Gap

def Upto (j : ℕ) (x y : (G.B w k).Point) : Prop := ∀ i ≤ j, ch i x = ch i y

theorem upto_pt {m m' : Gal k} (l : j ≤ w.length) : Upto j (pt G w m) (pt G w m') ↔ G.SameChambers w m m' j :=
  forall₂_congr fun _ a => by rw [chamber_point (a.trans l), chamber_point (a.trans l), QuotientGroup.eq]

theorem Mor.pt_eq {f : Mor Y (G.B w k)} {m v} (e : co G w m = f.cone v) : f v.pt = pt G w m := by rw [← f.pt_cone, ← e]; rfl

variable (j) in
def gap (v : ((G.B w k).prod (G.B w k)).Coords k) : k :=
  Classical.epsilon fun r => ∃ m m', co G w m = Mor.fst.cone v ∧ co G w m' = Mor.snd.cone v ∧ Gap G w j m m' r

theorem gap_eq {m m' : Gal k} {r} {v : ((G.B w k).prod (G.B w k)).Coords k} (l : j < w.length) (a : co G w m = Mor.fst.cone v)
    (b : co G w m' = Mor.snd.cone v) (h : Gap G w j m m' r) : gap j v = r :=
  have ⟨_, _, c, d, g⟩ := Classical.epsilon_spec (p := fun r => ∃ m m', co G w m = Mor.fst.cone v ∧ co G w m' = Mor.snd.cone v ∧ Gap G w j m m' r) ⟨r, m, m', a, b, h⟩
  (g.congr ((co_eq_iff.1 (a.trans c.symm)).mono l :) ((co_eq_iff.1 (d.trans b.symm)).mono l :)).unique h

theorem eq_zero_of_points [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (h : ∀ φ : R →ₐ[k] k, φ r = 0) : r = 0 := by
  have := isJacobsonRing_of_finiteType (A := k) (B := R)
  refine (this.out Ideal.isPrime_bot.isRadical).le (Ideal.mem_sInf.2 fun M ⟨_, _⟩ => ?_)
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h ((IsAlgClosed.lift (R := k)).comp (Ideal.Quotient.mkₐ k M)))

theorem exists_family [Algebra k R] (f : Map Y (G.B w k)) [f.Linear] {l : Y.A →ₐ[k] R} (top : Y.irr.map l = ⊤) :
    ∃ m : Gal R, ∀ (φ : R →ₐ[k] k) (v : Y.Coords k), v.eval = φ.comp l → co G w (m.map φ) = (Mor.of f).cone v := by
  refine ((G.model w k).lift (l.comp f.alg) ?_).imp fun m a φ v e => co_map (l := l.comp f.alg) a (congrArg (·.comp f.alg) e)
  have := (top ▸ Ideal.map_mono (f := l) f.irr_le).trans (Ideal.map_radical_le _)
  exact (Ideal.map_map f.ring l.toRingHom).symm.trans (Ideal.radical_eq_top.1 (top_le_iff.1 this))

variable (w j) in
@[simps] def diagonal : Divisor ((G.B w k).prod (G.B w k)) where
  dom := hull fun y => j < w.length ∧ Upto j (Mor.fst.toFun y) (Mor.snd.toFun y)
  upper := upper_hull _
  deg := (unit j, rest w j)
  val := gap j
  isSection := by
    refine ⟨fun {v v'} χ d h => ?_, fun R _ _ _ _ u top ⟨x, d, z⟩ => ?_⟩
    · obtain ⟨l, d⟩ := (mem_hull v.isMax_pt).1 d
      obtain ⟨m, a⟩ := (G.model w k).coords_surjective (Mor.fst.cone v)
      obtain ⟨m', b⟩ := (G.model w k).coords_surjective (Mor.snd.cone v)
      rw [Mor.pt_eq a, Mor.pt_eq b, upto_pt l.le] at d
      obtain ⟨r, g⟩ := exists_gap l.le d
      rw [gap_eq l a b g, gap_eq l (co_sc.2 ?_) (co_sc.2 ?_) (g.scale (χ.compAddMonoidHom (.inl ..)) (χ.compAddMonoidHom (.inr ..)))]
      · exact congr($((χ.map_add_eq_mul _ _).symm.trans (congrArg χ (Prod.fst_add_snd (unit j, rest w j)))) * r)
      exacts [fun _ _ t => by rw [co, a]; exact h _ _ ((Variety.fst _ _).map_mem t), fun _ _ t => by rw [co, b]; exact h _ _ ((Variety.snd _ _).map_mem t)]
    have l : j < w.length := x.exists_isMax.elim fun y h => (d y h.1 h.2).1
    obtain ⟨m, a⟩ := exists_family (Variety.fst _ _) top
    obtain ⟨m', b⟩ := exists_family (Variety.snd _ _) top
    have same (φ : R →ₐ[k] k) : G.SameChambers w (m.map (φ : R →+* k)) (m'.map φ) j := by
      let v : Coords _ k := ⟨φ.comp u, fun h => RingHom.ker_ne_top φ (top_le_iff.1 (top ▸ Ideal.map_le_iff_le_comap.2 h))⟩
      rw [← upto_pt l.le, ← Mor.pt_eq (a φ v rfl), ← Mor.pt_eq (b φ v rfl)]
      exact (d v.pt (v.mem_zeros.2 fun c h => by simp [v, z c h]) v.isMax_pt).2
    have (i : ℕ) : i ≤ j → G.SameChambers w m m' i := by
      induction i with intro le
      | zero => simp [Chevalley.SameChambers]
      | succ i h =>
        obtain ⟨r, g⟩ := exists_gap (by omega) (h (by omega))
        exact (g.eq_zero_iff (by omega)).1 (eq_zero_of_points (k := k) fun φ =>
          ((g.map (φ : R →+* k)).eq_zero_iff (by omega)).2 fun i l => same φ i (l.trans le))
    exact (exists_gap l.le (this j le_rfl)).imp fun r g φ v e => gap_eq l (a φ v e) (b φ v e) (g.map _)

theorem diagonal_zeros (l : j < w.length) : (diagonal (G := G) (k := k) w j).zeros ⊆ hull fun y => Upto (j + 1) (Mor.fst.toFun y) (Mor.snd.toFun y) := by
  intro x ⟨d, z⟩ y le c
  have d := (d y le c).2
  obtain ⟨v, rfl⟩ := Point.exists_coords c
  obtain ⟨m, a⟩ := (G.model w k).coords_surjective (Mor.fst.cone v)
  obtain ⟨m', b⟩ := (G.model w k).coords_surjective (Mor.snd.cone v)
  simp only [Mor.pt_eq a, Mor.pt_eq b, upto_pt l.le, upto_pt l] at d ⊢
  obtain ⟨r, g⟩ := exists_gap l.le d
  exact (g.eq_zero_iff l).1 (gap_eq l a b g ▸ z v le)

end ArthurParameters.Trace
