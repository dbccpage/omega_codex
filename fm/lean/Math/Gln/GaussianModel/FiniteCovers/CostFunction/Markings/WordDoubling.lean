import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.MarkingBox

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω Ω' S I : Type} {a n t k : ℕ} {ζ : ℂ} {ε : ℝ}

def Pair.lens (l : Lens Ω' Ω) (R : Pair Ω I a n t) : Pair Ω' I a n t :=
  ⟨l.trans R.top, l.perm.compAddChar R.low, fun m v x => by simp [R.avoids m v]⟩

def marks (t : ℕ) (ζ : ℂ) (v : I → DigitLevel a n) (i : I) : ZMod (2 ^ t) := word t (form ζ (value (v i)))

def spliced (ζ : ℂ) (v : I × Bool → DigitLevel a t) (i : I) : ℝ := splice t (form ζ (value (v (i, false)))) (form ζ (value (v (i, true))))

def goal (ζ : ℂ) (v : (I × Bool → DigitLevel a t) × (I → DigitLevel a n)) (i : I) : ZMod (2 ^ (2 * t)) := word _ (form ζ (value (v.2 i)) + spliced ζ v.1 i)

theorem gap_sum [Fintype Ω] [Fintype S] [Fintype I] {t' : ℕ} (X X' : Ω → I → ℝ) (r : S → I → ℝ) (l : t ≤ t') (h : ∀ x i, Below (2 - t) (X x i - X' x i)) :
    gap (fun x : S × Ω => (fun i => word t (X x.2 i + r x.1 i), x.1)) (fun x => (fun i => word t' (X' x.2 i), x.1)) ≤ Fintype.card I * (16 + t' - t) := by
  have pair {α β : Type} {k : S × Ω → α} {k' : S × Ω → β} {b} (h : given k (fun x => (k' x, x.1)) ≤ b) :
      given (fun x => (k x, x.1)) (fun x => (k' x, x.1)) ≤ b := by
    refine le_trans (given_mono ?_ fun _ _ => id) h; simp +contextual
  refine (add_le_add (pair (given_pi fun i => given_word_le' _ 5 fun x y e => ?_))
    (pair (given_pi fun i => given_word_le' _ (5 + (t' - t)) fun x y e => ?_))).trans_eq (by push_cast [l]; ring) <;> rw [Prod.mk.injEq] at e
  · exact ((close_of_word (congrFun e.1 i)).add ((h x.2 i).sub (h y.2 i)).close).congr (by rw [e.2]; ring)
  · exact ((close_of_word (congrFun e.1 i)).sub ((h x.2 i).sub (h y.2 i)).close).congr (by rw [e.2]; ring)

variable (l : Lens Ω (I × Bool → DigitLevel a t))

variable (n) in
def doubled : Pair (Ω × (I → DigitLevel a n)) I a n t where
  top := .snd
  low := (adds (.trans .fst l)).compAddMonoidHom (.mk' (fun q j => 2 ^ (bif j.2 then t else 0) • q j.1) fun _ _ => funext fun _ => nsmul_add ..)
  avoids _ _ _ := rfl

theorem low_link (q x j) : l.get ((doubled n l).link q x).1 j = l.get x.1 j + Vec.of (2 ^ (bif j.2 then t else 0) • -q j.1) := by
  rw [Pair.link_apply, ← AddChar.map_neg_eq_inv]; exact get_adds l ..

variable [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]

theorem rare_link {q : I → Move a} {i} (h : Below (69 * t) (amount t (q i))) (le : dim a + 6 ≤ t ∧ t ≤ n) :
    Rare (-90 * t) fun x => form ζ (value (((doubled n l).link q x).2 i)) + spliced ζ (l.get ((doubled n l).link q x).1) i ≠
      form ζ (value (x.2 i)) + spliced ζ (l.get x.1) i := by
  have top := rare_overflow (n := n) (m := lift n t (q i)) (h.congr (amount_lift le.2 _))
  have low (b : Bool) := rare_overflow (n := t) (m := 2 ^ (bif b then t else 0) • -q i)
    (((Below.pow (bif b then t else 0)).smul h.neg).congr (by rw [amount_pow, map_neg]) (by cases b <;> simp <;> omega))
  have low (b) := (congrArg (Below _) (((Lens.fst (B := I → DigitLevel a n)).trans (l.trans (.apply (i, b)))).uniform.prob_comp_eq _)).mpr (low b)
  rw [Rare, ← ((Lens.snd (A := Ω)).trans (.apply (A := fun _ => DigitLevel a n) i)).uniform.prob_comp_eq] at top
  refine (top.or ((low false).or (low true))).imp fun x => not_imp_comm.1 fun e => ?_
  simp only [not_or, not_not, Lens.trans_get, Lens.apply_get, Lens.fst_get, Lens.snd_get] at e
  rw [show ((doubled n l).link q x).2 i = x.2 i + _ from (doubled n l).get_link q x i, spliced, low_link, low_link, e.1, e.2.1, e.2.2]
  simp only [amount_pow]
  simp only [map_add, amount_lift le.2, map_smul, cond, pow_zero, smul_eq_mul, one_mul]
  rw [splice_add, spliced, map_neg, map_neg]; ring

theorem d2_link (M : Model G ((Ω × (I → DigitLevel a n)) × (I → Frac a (2 * t)))) (tame : Tame a k ζ) (le : dim a + 6 ≤ t ∧ 2 * t ≤ n) (p : 0 ≤ ε)
    (long : 49 * loss a k ≤ ε ^ 2 * t) {c : ℝ} (e : c = (√(Fintype.card I * (2 * t : ℕ)))⁻¹) :
    d2 ((c • M.flag fun x => marks t ζ (l.get x.1.1)) + c • boxFlag M (.trans .fst .snd) (2 * t) ζ +
      c • M.neg fun x => (doubled n l).link (frac t ∘ x.2) x.1) (c • M.flag fun x => goal ζ (l.get x.1.1, x.1.2)) ≤ 2 * ε := by
  have six : 6 ≤ loss a k := (le_loss a k).trans' (by linarith [k.cast_nonneg (α := ℝ)])
  have pc : 0 ≤ c := by rw [e]; positivity
  have u := d2_gap (u := Fintype.card I * (2 * t : ℕ)) M (gap_splice (t := t) fun x j => form ζ (value (l.get x.1.1 j))) p (by
    push_cast; linear_combination (Fintype.card I : ℝ) * (by linarith : 52 ≤ 2 * (ε ^ 2 * t)))
  have m := modular_link (l := .snd) (t := 2 * t) (n₀ := t) (γ := fun f => (doubled n l).link (frac t ∘ f)) (r := fun x => spliced ζ (l.get x.1)) tame
    (by omega) (by omega) (fun _ => (doubled n l).get_link _) (fun _ _ => rfl) fun f i =>
      (rare_link (ζ := ζ) (n := n) (q := frac t ∘ f) (i := i) l (below_frac (by omega) (f i)).mono (by omega)).mono
  have v := d2_unit (u := Fintype.card I * (2 * t : ℕ)) (M.d2_flag_add_neg m) (by norm_num) p (by
    push_cast; linear_combination (Fintype.card I : ℝ) * (by linarith : 49 * loss a k ≤ 2 * (ε ^ 2 * t)))
  have indep := ((uniform_fst (Ω' := I → Frac a (2 * t))).info_eq _ _).trans
    (info_fst_snd (fun x i => word (2 * t) (spliced ζ (l.get x) i)) fun (v : I → DigitLevel a n) i => box (2 * t) ζ (v i))
  rw [← e] at u v
  simp only [Lens.snd_get] at v
  rw [M.neg_of_injective Function.injective_id, add_zero, ← M.flag_add_of_info indep, GaussianFoundations.Flag.smul_add (h := pc), GaussianFoundations.Flag.smul_add (h := pc)] at v
  exact (d2_triangle ..).trans ((add_le_add ((d2_add_le ..).trans ((d2_add_le ..).trans u)) v).trans_eq (two_mul _).symm)

theorem d2_goal [Fintype S] [Nonempty S] [Fintype Ω'] [Nonempty Ω'] (N : Model G (((Ω × (I → DigitLevel a n)) × Ω') × S)) {q : S → I → Move a}
    (h : ∀ s i, Below (69 * t) (amount t (q s i))) (le : dim a + 6 ≤ t ∧ t ≤ n) {y : L.SubspaceFlag}
    (e : y = (√(Fintype.card I * (2 * t : ℕ)))⁻¹ • (N.restrict .fst).flag fun x => goal ζ (l.get x.1.1, x.1.2)) :
    d2 (N.gate (controlledGate fun s => ((doubled n l).lens .fst).link (q s)) • y) y ≤ 2 ^ (-t : ℤ) := by
  rw [e]
  refine (d2_rare (e := 2 * t) N (by positivity) (unit_le (mod_cast (by omega : 1 ≤ 2 * t)))
    (le_trans (by simp [logb_pow]) ((le_two_pow (2 * t)).trans two_le_two)) fun i =>
      (rare_prod (e := -90 * t) (f := -90 * t) (Q := fun _ => False) (by simp [Rare]) fun s _ => ?_).mono).trans two_le_two
  have := rare_link (ζ := ζ) l (h s i) le
  rw [Rare, ← (uniform_fst (Ω' := Ω')).prob_comp_eq] at this
  exact this.imp fun x => mt (congrArg (word (2 * t)))

theorem d2_removed_goal [Fact (G.sites ⊆ P.sitesᶜ)] (M : Model G ((I × Bool → DigitLevel a t) × (I → DigitLevel a n))) {ζ' : ℂ}
    (near : ∀ x : DigitLevel a n, Below (-n) (form ζ (value x) - form ζ' (value x))) (le : 2 * t ≤ n) (p : 0 ≤ ε) (long : 392 ≤ ε ^ 2 * t) {c : ℝ}
    (e : c = (√(Fintype.card I * (2 * t : ℕ)))⁻¹) : d2 (removed c M (c • M.flag (goal ζ))) (c • M.flag (marks (2 * t) ζ' ·.2)) ≤ ε := by
  rw [e]
  refine d2_removed (η := Fintype.card I * 16) M ?_ ?_ p (by push_cast; linear_combination (2 * Fintype.card I : ℝ) * long)
  · refine (gap_sum (t := 2 * t) (t' := 2 * t) (fun (v : I → DigitLevel a n) i => form ζ (value (v i))) (fun v i => form ζ' (value (v i))) (spliced ζ) le_rfl
      fun _ _ => (near _).mono).trans (by simp)
  · have := ent_goal (l := .id) (I := I) (a := a) (t := 2 * t) (n := n) (by omega) ζ' (r := 0) fun _ _ => rfl
    simp only [Pi.zero_apply, add_zero] at this
    exact le_add_of_le_of_nonneg ((ent_pi' fun _ => ent_word_le _).trans this.ge) (by positivity)

end FiniteCoverTheory.Cost.Marks
