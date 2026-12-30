import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.LevelCells

noncomputable section
namespace FiniteCoverTheory.Cost.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Function Plane.Band Entropy

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} {G : Gauss P.c.C} [Fact (G.sites ⊆ P.sitesᶜ)] {T : Target P}
  {Ω A U I X α : Type} {a E : ℕ}

def KnowsErrors (N : ℕ) (M : Model G Ω) (Y : T.B.BandFlag) (f : Ω → A) (ω : A → I → Arr a) (e η : ℝ) : Prop :=
  ∃ v : Z → A → I → Coord a → ℤ, Stepwise v ∧ Knows N M Y (fun z s => v z (f s)) η ∧
    ∀ z, T.B.ψ z ≠ 0 → ∀ s s', v z s = v z s' → ∀ i, ‖err (monom (T.χ z)) (ω s i - ω s' i)‖ ≤ e

structure Ladder (N : ℕ) (u : U → I → ℕ) (M : Model G Ω) (l : Lens Ω (U × DigitLevelRegister I a E)) (ν c s ε η : ℝ) (Y : T.B.BandFlag) : Prop where
  uses : M.Uses Y
  stepFlagCondition : T.FunctionalBoundedBy c Y
  size : Size s Y
  near : ∃ d, Stepwise d ∧ (∀ z, T.B.ψ z ≠ 0 → IsShift (T.χ z) E u (d z)) ∧ d2 Y (cellwiseNegFlag T.B (M.restrict l) ν fun z => goal (d z)) ≤ ε
  knows : KnowsErrors N M Y l.get (·.2.vec) (3 / E) η

theorem Ladder.mono {N} {u : U → I → ℕ} {M : Model G Ω} {l : Lens Ω (U × DigitLevelRegister I a E)} {ν c s ε η c' s' ε' η'} {Y : T.B.BandFlag} (h : Ladder N u M l ν c s ε η Y)
    (a : c ≤ c') (b : s ≤ s') (d : ε ≤ ε') (e : η ≤ η') : Ladder N u M l ν c' s' ε' η' Y :=
  ⟨h.uses, h.stepFlagCondition.mono a, h.size.mono b, h.near.imp fun _ x => ⟨x.1, x.2.1, x.2.2.trans d⟩, h.knows.imp fun _ x => ⟨x.1, x.2.1.mono e, x.2.2⟩⟩

structure IsBox [Fintype A] [Fintype X] {β κ : Type} (N : ℕ) (k : Z → A → β) (r : Nat.Primes → Z → A → κ) (hi : X → α) (M : Model G (A × X))
    (ν x c s ε : ℝ) (Y : T.B.BandFlag) : Prop where
  uses : M.Uses Y
  boxFlagCondition : T.FunctionalBoundedBy c Y
  size : Size s Y
  near : d2 Y (cellwiseNegFlag T.B M ν fun z s => (k z s.1, hi s.2)) ≤ ε
  leaks : Leaks N M Y x (fun p z s => r p z s.1) c
  forgets : Forgets M hi Y (x ^ 4)

theorem d2_add_add_le {B : P.Band} (X Y X' Y' : B.BandFlag) : d2 (X + Y) (X' + Y') ≤ d2 X X' + d2 Y Y' :=
  (d2_triangle _ (X' + Y) _).trans (add_le_add (GaussianFoundations.Flag.d2_add_le ..) (by rw [add_comm, add_comm X']; exact GaussianFoundations.Flag.d2_add_le ..))

theorem moves_flag {B : P.Band} {M : Model G Ω} {g : Perms Z Ω} {k : Ω → α} (c : ℝ) (h : ∀ z s s', k (g.1 z s) = k (g.1 z s') ↔ k s = k s') :
    moves (M.gates g) (B.cells fun _ => c • M.flag k) = 0 ∧ moves (M.gates g) (B.cells fun _ => c • M.neg k) = 0 := by
  have h (z s s') : k ((g.1 z).symm s) = k ((g.1 z).symm s') ↔ k s = k s' := by rw [← h z]; simp
  exact ⟨moves_const (M.constW_flag k c) fun z => (aut_smul ..).trans (congrArg _ ((M.gate_smul_flag_eq_flag_comp_symm ..).trans (M.flag_congr (h z)))),
    moves_const (M.constW_neg k c) fun z => (aut_smul ..).trans (congrArg _ ((M.gate_smul_neg ..).trans (M.neg_congr (h z))))⟩

theorem Knows.remove [Nonempty Ω] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] {N} {M : Model G Ω} (l : Lens Ω (A × X)) (v : Z → A → α) {Y : T.B.BandFlag} {η ν : ℝ}
    (h : Knows N M Y (fun z s => v z (l.get s).1) η) (p : 0 ≤ ν) : Knows N M (remove (M.restrict l) ν Y) (fun z s => v z (l.get s).1) η :=
  ((h.add (knows_neg (M := M.restrict l) (v := fun z s => v z s.1) (k := Prod.fst) p fun z _ _ => congrArg (v z)).lift).add
    (knows_flag (M := M.restrict l) (v := fun z s => v z s.1) Prod.snd ν).lift).mono (by simp)

theorem size_remove [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] (M : Model G (A × X)) {Y : T.B.BandFlag} {s m ν : ℝ} (h : Size s Y) (p : 0 ≤ ν)
    (l : ν * √(Real.logb 2 (Fintype.card X)) ≤ m) : Size (s + 3 * m + 3 * m) (remove M ν Y) := by
  refine (h.add (size_cells (M.constW_neg _ ν) (M.law_neg _) p ?_)).add (size_cells (M.constW_flag _ ν) (M.law_flag _) p (by rwa [uniform_snd.ent_self]))
  rwa [given_id, uniform_fst.ent_self, Fintype.card_prod, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity), add_sub_cancel_left]

theorem moves_remove (M : Model G (A × X)) (g : Perms Z A) (ν : ℝ) (Y : T.B.BandFlag) :
    moves ((M.restrict .fst).gates g) (remove M ν Y) ≤ moves ((M.restrict .fst).gates g) Y := by
  grw [M.gates_restrict, remove, moves_add, moves_add, (moves_flag (g := Lens.fst.perms g) (k := Prod.fst) ν fun z _ _ => (g.1 z).injective.eq_iff).2,
    (moves_flag (g := Lens.fst.perms g) (k := Prod.snd) ν fun _ _ _ => .rfl).1, add_zero, add_zero]

theorem Mixed.d2_cellwiseNegFlag {Ω' β : Type} [Finite Ω'] [Nonempty Ω'] [Fintype Ω] [Nonempty Ω] [Fintype A] {M : Model G Ω'} {l : Lens Ω' Ω} (m : Lens Ω A) (v : Z → A → α)
    {w : Z → A → β} {X Y : T.B.BandFlag} {ν δ : ℝ} (h : Mixed M l (fun z s => v z (m.get s)) X Y) (st : Stepwise w) (p : 0 ≤ ν)
    (e : ∀ z, T.B.ψ z ≠ 0 → given (v z) (w z) ≤ δ) :
    d2 Y (cellwiseNegFlag T.B ((M.restrict l).restrict m) ν w) ≤ d2 X (cellwiseNegFlag T.B ((M.restrict l).restrict m) ν w) + ν * (2 * √δ) := by
  rw [show cellwiseNegFlag T.B ((M.restrict l).restrict m) ν w = cellwiseNegFlag T.B (M.restrict l) ν fun z s => (w z (m.get s), m.rest s) by
    simp only [cellwiseNegFlag, (M.restrict l).neg_restrict]]
  refine h.d2_le fun k con => d2_cellwiseNegFlag_le M (st.comp fun k s => (k (m.get s), m.rest s)) p (fun z _ => con z) fun z n => ?_
  refine le_trans ?_ ((m.uniform.given_eq _ _).trans_le (e z n))
  exact given_mono (fun _ _ _ e => e) fun _ _ => congrArg Prod.fst

theorem remove_both {E₀ : ℕ} [NeZero E] [NeZero E₀] [Fintype U] [Nonempty U] [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] (M : Model G (Core U I X a E E₀))
    {ν : ℝ} {d₀ : Z → _} {d : Z → _} (h : Stepwise d₀) (k : Stepwise d) (p : 0 ≤ ν) :
    remove M ν (cellwiseNegFlag T.B M ν fun z => bothGoals (d₀ z) (d z)) = cellwiseNegFlag T.B ((M.restrict .fst).restrict .fst) ν fun z => goal (d z) := by
  rw [remove_cellwiseNegFlag M (h.map₂ k bothGoals) p, cellwiseNegFlag]
  congr! 3 with z
  rw [(M.restrict .fst).neg_restrict]
  refine (neg_remove M (fun s => (goal (d z) s.1, s.2)) (f := fun s => goal (d₀ z) (s.1.1.1, s.2)) fun _ _ _ e => ?_).trans (Model.neg_congr _ ?_)
  exacts [by simpa [goal] using e, by simp]

theorem d2_three {β κ μ : Type} {M : Model G Ω} {M₀ : Model G A} {M₁ : Model G X} {k₀ : Z → A → α} {k₁ : Z → X → β} {w : Z → Ω → κ} (k : Ω → μ) {Y₀ Y₁ : T.B.BandFlag}
    {ν δ ε η : ℝ} (a : d2 Y₀ (cellwiseNegFlag T.B M₀ ν k₀) ≤ δ) (b : d2 Y₁ (cellwiseNegFlag T.B M₁ ν k₁) ≤ ε) (s₀ : Stepwise k₀) (s₁ : Stepwise k₁) (s : Stepwise w) (p : 0 ≤ ν) (q : 0 ≤ η)
    (h : ∀ z, T.B.ψ z ≠ 0 → d2 (M₀.neg (k₀ z) + M₁.neg (k₁ z) + M.flag k) (M.neg (w z)) ≤ η) :
    d2 (Y₀ + Y₁ + T.B.cells fun _ => ν • M.flag k) (cellwiseNegFlag T.B M ν w) ≤ δ + ε + ν * η := by
  have i₀ := constIn_neg M₀ ν s₀; have i₁ := constIn_neg M₁ ν s₁
  have i₂ : CellIn P.ConstW fun _ : Z => _ := .const (M.constW_flag k ν)
  grw [d2_triangle _ (cellwiseNegFlag T.B M₀ ν k₀ + cellwiseNegFlag T.B M₁ ν k₁ + T.B.cells fun _ => ν • M.flag k), GaussianFoundations.Flag.d2_add_le, d2_add_add_le, a, b]
  rw [add_le_add_iff_left, cellwiseNegFlag, cellwiseNegFlag, cells_add i₀ i₁, cells_add (cellIn_add i₀ i₁) i₂]
  refine T.B.fibred.d2_cellFlag_le (cellIn_add (cellIn_add i₀ i₁) i₂).toW (cellIn_neg M ν s) (mul_nonneg p q) (.of_forall fun z n => ?_)
  grw [← GaussianFoundations.Flag.smul_add (h := p), ← GaussianFoundations.Flag.smul_add (h := p), d2_smul _ _ p, h z n]

variable (T G) in
set_option maxHeartbeats 600000 in
theorem step [P.HasInfinity] : ∀ᶠ b : ℝ in atTop, ∀ x ≥ b ^ 18, T.Scale x → ∀ η > 0, ∀ {a N E E₀ Q W : ℕ} [NeZero N] [NeZero E] [NeZero E₀] [NeZero W]
    {U I X α Ω : Type} [Fintype U] [Nonempty U] [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] [Fintype Ω] [Nonempty Ω] {R ν c s m δ ε : ℝ}
    (g : Grid T a E Q R b) {u : U → I → ℕ} {hi : X → α} {l₀ : Lens Ω (U × DigitLevelRegister (I × Bool) a E₀)} {d v r},
    Stepwise d → (∀ z, T.B.ψ z ≠ 0 → IsShift (a := a) (T.χ z) E u (d z)) → Fine R b v → Fine R b r →
    (∀ z ∈ T.zone R, IsError (E := E) Q (DigitLevelRegister.vec (I := I) (a := a) (E := E)) (T.χ z) (v z) (r z)) → (∀ p ∈ T.primes x, p ≤ Real.exp R) →
    (∀ s i, u s i < W ^ 2) → W ^ 2 ≤ E₀ → W ^ 2 ≤ E → 4 * Q ^ 2 ≤ W → c + 1 ≤ b → s + 4 * m ≤ b → ν ≥ 0 → ν * √(10 * carry I (Coord a) Q + given id hi) ≤ ε →
    ν * √(Real.logb 2 (Fintype.card (I → Coord a → ZMod (W ^ 2)))) ≤ m → ν * √(Real.logb 2 (Fintype.card (DigitLevelRegister (I × Bool) a E₀))) ≤ m →
    (∀ M : Model G Ω, ∃ Y : T.B.BandFlag, Ladder N (halves W u) M l₀ ν c s δ (x⁻¹ ^ 111) Y) →
    (∀ M : Model G (DigitLevelRegister I a E × X), ∃ Y : T.B.BandFlag,
      IsBox N (fun z s => box (g.A z) (W ^ 2) E s.vec) (fun p z => r z (p.1 ^ (2 * a))) hi M ν x (b⁻¹ ^ 18) m ε Y) →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (l : Lens Ω ((U × DigitLevelRegister I a E) × X)), ∀ M : Model G Ω, ∃ Y : T.B.BandFlag,
      Ladder N u M (l.trans .fst) ν (c + 2 * b⁻¹) (s + 10 * m) (δ + 10 * ε) η Y ∧ KnowsErrors N M Y (l.get · |>.1.2) DigitLevelRegister.vec (3 / E) η ∧
        Forgets (M.restrict (l.trans (.prod .snd .id))) hi Y (x ^ 4) := by
  filter_upwards [learn (G := G) T, eventually_ge_atTop 5] with b learn b5 x bx sc η ηp a N E E₀ Q W _ _ _ _ U I X α Ω _ _ _ _ _ _ _ _ R ν c s m δ ε g u hi l₀ d v r
    sd shift fv fr er pr lt low up QW cb sb ν0 small m1 m2 lower boxes
  have b1 : 1 ≤ b := by linarith
  have lx : b ≤ x := (le_self_pow₀ b1 (by simp)).trans bx
  have bi : b⁻¹ ^ 18 ≤ b⁻¹ := pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ b1) (by simp)
  have bi' := inv_le_one_of_one_le₀ b1
  obtain ⟨Ω', _, _, l, learn⟩ := learn x ((pow_le_pow_right₀ b1 (by simp)).trans bx) sc η ηp N (Ω × DigitLevelRegister I a E × X)
  let core : Lens (Ω × DigitLevelRegister I a E × X) (Core U I X a E E₀) :=
    ⟨fun s => ((((l₀.get s.1).1, s.2.1), s.2.2), (l₀.get s.1).2), fun t s => (l₀.set (t.1.1.1, t.2) s.1, t.1.1.2, t.1.2), by simp, by simp, by simp⟩
  refine ⟨Ω', ‹_›, ‹_›, (l.trans core).trans .fst, fun M => ?_⟩
  let M₁ := M.restrict l
  let C := M₁.restrict core
  have e₀ : (M₁.restrict .fst).restrict l₀ = C.restrict (.prod (.trans .fst .fst) .id) := by simp [C, core, Model.restrict, Lens.trans, funext_iff]
  have e₁ : M₁.restrict .snd = C.restrict (.trans .fst (.prod .snd .id)) := by simp [C, core, Model.restrict, Lens.trans, funext_iff]
  obtain ⟨Y₀, u₀, c₀, s₀, ⟨d₀, sd₀, shift₀, near⟩, w, sw, kw, hw⟩ := lower (M₁.restrict .fst)
  obtain ⟨B, hB⟩ := boxes (M₁.restrict .snd)
  have linked (z) (n : T.B.ψ z ≠ 0) : Linked (T.χ z) Q W E E₀ u (d₀ z) (d z) :=
    ⟨g.mild (g.mem n), NeZero.pos W, lt, (Nat.le_self_pow (by simp) _).trans low, up, by linarith [g.big], shift₀ z n, shift z n⟩
  let K := T.B.cells fun _ => ν • C.flag (linkWord W)
  have cK : T.FunctionalBoundedBy 0 K := .const (C.constW_flag _ ν)
  have sK : Size (3 * m) K := size_cells (C.constW_flag _ ν) (C.law_flag _) ν0 (by grw [ent_le_card, Nat.card_eq_fintype_card, m1])
  have kK {β : Type} (v : Z → _ → β) : Knows N M₁ K v 0 := by simp only [K, C, M₁.flag_restrict]; exact knows_flag _ _
  have m0 := hB.size.nonneg; have s0 := s₀.nonneg
  have uX : M₁.Uses (Y₀ + B + K) := (u₀.of_restrict.add hB.uses.of_restrict).add (Model.Uses.flag (M := C) _ _).of_restrict
  have sX := (s₀.add hB.size).add sK
  obtain ⟨Y, mix, ch, kv⟩ := learn M (fun s => linkVar W (core.get s)) uX ((c₀.add hB.boxFlagCondition).add cK) (by linarith) (sX.mono (by linarith))
    ((fv.comp fun v (s : Ω × DigitLevelRegister I a E × X) => v s.2.1).mono g.two_le le_rfl) (sw.comp fun w (s : Ω × DigitLevelRegister I a E × X) => w (l₀.get s.1))
    (fun p => (fr.comp fun r (s : Ω × DigitLevelRegister I a E × X) => r (p.1 ^ (2 * a)) s.2.1).mono g.two_le lx)
    (((kw.lift.add (knows_rest hB.uses fun _ _ _ => rfl)).add (kK _)).mono (by simp)) (by
      have l₀ := Knows.leaks (N := N) (r := fun p z (s : Ω × DigitLevelRegister I a E × X) => r z (p.1 ^ (2 * a)) s.2.1) sc (fun _ => knows_rest u₀ fun _ _ _ => rfl)
        (c₀.mono (by linarith)) (s₀.mono (by linarith))
      refine ((l₀.add hB.leaks.lift sc (c₀.mono ?_) (hB.boxFlagCondition.mono ?_) (s₀.norm_le.trans ?_) (hB.size.norm_le.trans ?_)).add
        (Knows.leaks sc (fun _ => kK _) (cK.mono ?_) (sK.mono ?_)) sc ((c₀.add hB.boxFlagCondition).mono ?_) (cK.mono ?_) ((s₀.add hB.size).norm_le.trans ?_)
        (sK.norm_le.trans ?_)).mono ?_
      any_goals linarith
      rw [show b⁻¹ ^ 17 = b * b⁻¹ ^ 18 by field_simp]
      linarith [(by rw [inv_pow]; gcongr : x⁻¹ ≤ b⁻¹ ^ 18), mul_le_mul_of_nonneg_right b5 (by positivity : 0 ≤ b⁻¹ ^ 18)])
    fun p h z n s s' x y k => (er z (g.mem n)).determined (g.pow_mem (pr p h)) k fun i =>
      ((g.mild (g.mem n)).err_le (NeZero.pos W) low y (hw z n _ _ x) i).trans (by
        have : (0 : ℝ) < Q := by linarith [g.big]
        grw [← (by exact_mod_cast QW : (4 * Q ^ 2 : ℝ) ≤ W)]; exact le_of_eq (by field_simp))
  have kn := Knows.remove (l.trans core) (fun z s => v z s.1.2) kv ν0
  have sg := sd₀.map₂ sd (bothGoals (X := X) (E := E) (E₀ := E₀))
  refine ⟨remove C ν Y, ⟨?_, ((ch.add (.const (C.constW_neg Prod.fst ν))).add (.const (C.constW_flag Prod.snd ν))).mono (by linarith),
    (size_remove C (mix.size sX) ν0 m2).mono (by linarith), ⟨d, sd, shift, ?_⟩, fun z s => v z s.2, fv.1.comp fun v (s : U × DigitLevelRegister I a E) => v s.2, kn,
    fun z n _ _ => (er z (g.mem n)).le⟩, ⟨v, fv.1, kn, fun z n _ _ => (er z (g.mem n)).le⟩, fun h e θ p k => ?_⟩
  · exact ((mix.uses uX.of_restrict).add (Model.Uses.neg (M := C) _ _).of_restrict.of_restrict).add (Model.Uses.flag (M := C) _ _).of_restrict.of_restrict
  · have c0 := carry_nonneg (I := I) (J := Coord a) Q.cast_nonneg
    have a₁ := Mixed.d2_cellwiseNegFlag core (fun z s => (linkVar W s, v z s.1.1.2)) (δ := 10 * carry I (Coord a) Q + given id hi) mix sg ν0 fun z n =>
      ((linked z n).given_forced (er z (g.mem n))).trans (by linarith only [c0, given_nonneg id hi])
    have a₂ := d2_three (M := C) (linkWord W) (η := 7 * √(10 * carry I (Coord a) Q + given id hi)) near hB.near (sd₀.comp goal)
      (g.fine.1.comp fun A (s : DigitLevelRegister I a E × X) => (box A (W ^ 2) E s.1.vec, hi s.2)) sg ν0 (by positivity) fun z n => by
        rw [e₀, e₁]; exact (linked z n).d2_le hi (g.rounds z (g.mem n)) (g.norm_le (g.mem n)) C
    have := (d2_remove_le C ν _ _).trans (a₁.trans (add_le_add a₂ le_rfl))
    rw [remove_both C sd₀ sd ν0] at this
    exact this.trans (by linarith only [small])
  · have a₀ : moves ((M₁.restrict .snd).gates h) Y₀ = 0 := dist_eq_zero.2 (by rw [M₁.gates_restrict]; exact u₀.fixed fun _ _ _ => rfl)
    have a₁ := hB.forgets h e θ p k
    have a₂ := mix.moves_le (g := Lens.snd.perms h) fun z s => by simp [core, funext_iff, linkVar, link, e]
    rw [← M₁.gates_restrict] at a₂
    have a₃ : moves ((M₁.restrict .snd).gates h) K = 0 := by
      rw [e₁, C.gates_restrict]; refine (moves_flag ν fun z s s' => ?_).1; simp [funext_iff, linkWord, link, e]
    grw [moves_add, moves_add, a₀, a₁, a₃, e₁, zero_add, add_zero] at a₂
    have := moves_remove C ((Lens.prod .snd .id).perms h) ν Y
    rw [← (C.restrict .fst).gates_restrict] at this
    exact this.trans a₂

end FiniteCoverTheory.Cost.Tests
