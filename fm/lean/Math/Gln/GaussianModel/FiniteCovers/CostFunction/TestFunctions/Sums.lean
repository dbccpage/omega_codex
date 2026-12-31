import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.WordDoubling
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.DeterminedVariables

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω A X α β : Type}

theorem neg_add_neg [Fintype Ω] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] (M : Model G Ω) (e : Ω ≃ A × X) (k : A → α) (k' : X → β) :
    M.neg (fun s => (k (e s).1, (e s).2)) + M.neg (fun s => ((e s).1, k' (e s).2)) = M.neg fun s => (k (e s).1, k' (e s).2) := by
  have sum {α β : Type} (k : A → α) (k' : X → β) : ent (fun s => (k (e s).1, k' (e s).2)) = ent k + ent k' := by
    have := info_fst_snd k k'
    rw [info_eq, uniform_fst.ent_eq, uniform_snd.ent_eq] at this
    rw [(uniform_equiv e).ent_eq fun s => (k s.1, k' s.2)]; linarith
  have : Modular (fun s => (k (e s).1, (e s).2)) (fun s => ((e s).1, k' (e s).2)) (fun s => (k (e s).1, k' (e s).2)) (fun s => ((e s).1, (e s).2)) 0 := by
    refine ⟨?_, ?_, ?_, ?_, by linarith [sum k k', sum k (·), sum (·) k', sum (·) (·)]⟩ <;>
      refine ((given_eq_zero ..).2 fun s s' h => ?_).le <;> simp_all only [Prod.mk.injEq, and_self]
  have := M.d2_neg_add_neg this
  rw [M.neg_of_injective (k := fun s => ((e s).1, (e s).2)) e.injective] at this
  exact d2_eq_zero.1 (le_antisymm (by simpa using this) (d2_nonneg ..))

theorem neg_add_neg' {U V : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype X] [Nonempty U] [Nonempty V] [Nonempty A] [Nonempty X]
    (M : Model G (((U × A) × X) × V)) (k : U × V → α) (k' : A × X → β) : (M.restrict (.prod (.trans .fst .fst) .id)).neg k +
      (M.restrict (.trans .fst (.prod .snd .id))).neg k' = M.neg fun s => (k (s.1.1.1, s.2), k' (s.1.1.2, s.1.2)) := by
  rw [M.neg_restrict, M.neg_restrict]
  refine .trans (congrArg₂ (· + ·) (M.neg_congr ?_) (M.neg_congr ?_))
    (neg_add_neg M ⟨fun s => ((s.1.1.1, s.2), s.1.1.2, s.1.2), fun s => (((s.1.1, s.2.1), s.2.2), s.1.2), fun _ => rfl, fun _ => rfl⟩ k k') <;>
    intro s s' <;> simp [Lens.rest_eq_iff, Prod.ext_iff]
  tauto

theorem neg_remove [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] (M : Model G (A × X)) (k : A → α) {f : A × X → X} (h : ∀ a, Injective (f ⟨a, ·⟩)) :
    M.neg (fun s => (f s, k s.1)) + M.neg Prod.fst + M.flag Prod.snd = (M.restrict .fst).neg k := by
  have a : Modular (fun s => (f s, k s.1)) Prod.fst (k ·.1) id 0 := by
    refine ⟨((given_eq_zero (k' := fun s => (f s, k s.1))).2 fun _ _ => congrArg Prod.snd).le, ((given_eq_zero ..).2 fun _ _ => congrArg k).le, ((given_eq_zero ..).2 ?_).le,
      ((given_eq_zero ..).2 fun _ _ => congrArg _).le, ?_⟩
    · rintro ⟨a, x⟩ ⟨b, y⟩ e; obtain rfl : a = b := congr($e.2); exact congrArg (a, ·) (h a congr($e.1.1))
    · rw [ent_id, uniform_fst.ent_self, Fintype.card_prod, Nat.cast_mul, Real.logb_mul (by simp) (by simp)]
      linarith [ent_pair_le f (k ·.1), Nat.card_eq_fintype_card (α := X) ▸ ent_le_card f]
  have b : Modular Prod.snd (fun s : A × X => k s.1) (fun _ => ()) (fun s => (s.2, k s.1)) 0 :=
    ⟨((given_eq_zero ..).2 fun _ _ _ => rfl).le, ((given_eq_zero ..).2 fun _ _ _ => rfl).le, by simp, by simp, by
      have := info_fst_snd k fun x : X => x
      rw [info_comm, info_eq] at this; simpa using this.le⟩
  have a := M.d2_neg_add_neg a; have b := M.d2_flag_add_neg b
  rw [M.neg_of_injective injective_id] at a
  simp only [add_zero, M.flag_const, zero_add, Real.sqrt_zero, mul_zero] at a b
  rw [d2_eq_zero.1 (a.antisymm (d2_nonneg ..)), add_comm, d2_eq_zero.1 (b.antisymm (d2_nonneg ..)), M.neg_restrict]
  exact M.neg_congr (by simp [and_comm])

variable {U I : Type} {a E E₀ W : ℕ} [NeZero E] [NeZero E₀] [Fintype U] [Nonempty U] [Fintype I] [DecidableEq I] in
theorem Linked.d2_le [Fintype X] [Nonempty X] {ζ B} {u : U → I → ℕ} {d₀ d} {A : Arr a} (h : Linked ζ B W E E₀ u d₀ d) (hi : X → α) (r : Rounds E A ζ)
    (n : 16 * ‖A‖ + 12 ≤ B) (M : Model G (Core U I X a E E₀)) :
    d2 ((M.restrict (.prod (.trans .fst .fst) .id)).neg (goal d₀) +
      (M.restrict (.trans .fst (.prod .snd .id))).neg (fun s => (box A (W ^ 2) E s.1.vec, hi s.2)) + M.flag (linkWord W)) (M.neg (bothGoals d₀ d)) ≤
        7 * √(10 * carry I (Coord a) B + given id hi) := by
  have B0 := h.mild.ge
  have c0 := carry_nonneg (I := I) (J := Coord a) (B := B) (by linarith)
  have g0 := given_nonneg id hi
  have := NeZero.of_pos h.pos
  have m : Modular (linkWord W) (goalBox d₀ A W hi) (fun _ : Core U I X a E E₀ => ()) (bothGoals d₀ d) (10 * carry I (Coord a) B + given id hi) := by
    refine ⟨((given_eq_zero ..).2 fun _ _ _ => rfl).trans_le (by positivity), ((given_eq_zero ..).2 fun _ _ _ => rfl).trans_le (by positivity), ?_,
      by linarith [h.join_le hi r], ?_⟩
    · have : given (fun s : Core U I X a E E₀ => s.1.2) (hi ·.1.2) = _ := (Lens.fst.trans .snd).uniform.given_eq id hi
      linarith [h.le_join hi r]
    have l := ent_le_card (linkWord (U := U) (I := I) (X := X) (a := a) (E := E) (E₀ := E₀) W)
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.logb_pow, Real.logb_pow, Nat.cast_pow] at l
    have b := (abs_le.1 (abs_forgets_sub (I := I) (W := W ^ 2) h.mild.ne r (by exact_mod_cast NeZero.pos (W ^ 2)) (by linarith [h.big])
      (by exact_mod_cast h.up) n (by linarith [h.mild.inv]))).1
    rw [given_id] at b
    have v : ent (goalBox (E := E) (E₀ := E₀) d₀ A W hi) ≤ Real.logb 2 (Nat.card (DigitLevelRegister (I × Bool) a E₀)) +
        (ent (fun s : DigitLevelRegister I a E => box A (W ^ 2) E s.vec) + ent hi) := (ent_pair_le ..).trans (add_le_add (ent_le_card _) ((ent_pair_le ..).trans
      (add_le_add (((Lens.fst.trans .fst).trans .snd).uniform.ent_eq fun s : DigitLevelRegister I a E => box A (W ^ 2) E s.vec).le ((Lens.fst.trans .snd).uniform.ent_eq hi).le)))
    have g := (ent_pair_le (fun s : Core U I X a E E₀ => s.1.1.1) (bothGoals d₀ d)).trans (add_le_add (ent_le_card _) le_rfl)
    rw [ent_of_injective (by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩; simp +contextual [bothGoals, goal])] at g
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul] at v g
    rw [Real.logb_mul, Real.logb_mul, Real.logb_mul] at g <;> try positivity
    rw [ent_const]; linarith [given_id hi]
  have e : (M.restrict (.prod (.trans .fst .fst) .id)).neg (goal d₀) +
      (M.restrict (.trans .fst (.prod .snd .id))).neg (fun s => (box A (W ^ 2) E s.1.vec, hi s.2)) = M.neg (goalBox d₀ A W hi) := neg_add_neg' M _ _
  have := M.d2_flag_add_neg m
  rwa [M.flag_const, zero_add, add_comm, ← e] at this

variable [Fact (G.sites ⊆ P.sitesᶜ)] {B : P.Band} {c : ℝ} {y y' : Z → L.SubspaceFlag}

theorem constW_add {y z : L.SubspaceFlag} (h : y.In P.ConstW) (k : z.In P.ConstW) : (y + z).In P.ConstW :=
  h.add k ((isLat_class _).and (isLat_class _)) ((P.c.closed_const _).inter (factors_on (disjoint_compl_left (a := P.sites))).closed_left)

theorem cellIn_add (h : CellIn P.ConstW y) (k : CellIn P.ConstW y') : CellIn P.ConstW fun z => y z + y' z :=
  ⟨h.1.map₂ k.1 _, fun z => constW_add (h.2 z) (k.2 z)⟩

theorem _root_.FiniteCoverTheory.CellIn.toW (h : CellIn P.ConstW y) : CellIn P.IsSubspaceOfW y := h.mono fun _ => And.right

theorem cells_add (h : CellIn P.ConstW y) (k : CellIn P.ConstW y') : B.cells y + B.cells y' = B.cells fun z => y z + y' z :=
  (B.fibred.cellFlag_add h.toW k.toW (cellIn_add h k).toW.2).symm

theorem constIn_neg (M : Model G Ω) (c : ℝ) {v : Z → Ω → α} (h : Stepwise v) : CellIn P.ConstW fun z => c • M.neg (v z) :=
  ⟨h.comp (c • M.neg ·), fun _ => M.constW_neg _ c⟩

def remove (M : Model G (A × X)) (c : ℝ) (Y : B.BandFlag) : B.BandFlag := Y + B.cells (fun _ => c • M.neg Prod.fst) + B.cells fun _ => c • M.flag Prod.snd

theorem d2_remove_le (M : Model G (A × X)) (c : ℝ) (Y Y' : B.BandFlag) : d2 (remove M c Y) (remove M c Y') ≤ d2 Y Y' :=
  (GaussianFoundations.Flag.d2_add_le ..).trans (GaussianFoundations.Flag.d2_add_le ..)

theorem remove_cellwiseNegFlag (M : Model G (A × X)) {v : Z → A × X → α} (h : Stepwise v) (p : 0 ≤ c) :
    remove M c (cellwiseNegFlag B M c v) = B.cells fun z => c • (M.neg (v z) + M.neg Prod.fst + M.flag Prod.snd) := by
  have a := constIn_neg M c h; have b := constIn_neg M c (Z := Z) (.const Prod.fst)
  rw [remove, cellwiseNegFlag, cells_add a b, cells_add (cellIn_add a b) (.const (M.constW_flag _ c))]; simp only [GaussianFoundations.Flag.smul_add (h := p)]

theorem size_cells {y : L.SubspaceFlag} {v m : ℝ} (w : (c • y).In P.ConstW) (h : y.law = ProbabilityTheory.gaussianReal 0 v.toNNReal) (p : 0 ≤ c) (l : c * √v ≤ m) :
    Size (3 * m) (B.cells fun _ => c • y) :=
  .const (((Size.of_gaussian h).smul p).mono (by rw [show √(v.toNNReal : ℝ) = √v by simp only [Real.sqrt, Real.toNNReal_coe]]; linarith)) (w · |>.2)

end FiniteCoverTheory.Cost.Tests
