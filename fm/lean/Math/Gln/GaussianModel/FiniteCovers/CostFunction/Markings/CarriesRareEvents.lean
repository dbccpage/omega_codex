import Gln.GaussianModel.FiniteCovers.CostFunction.Markings.InductionInvariants

noncomputable section
namespace FiniteCoverTheory.Cost.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Set Plane.Band Entropy Equiv Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C} {Ω A S I W κ κ' : Type} {u c η δ K b : ℝ} {y z : L.SubspaceFlag}

theorem d2_unit (h : d2 y z ≤ K * √η) (k : 0 ≤ K) (p : 0 ≤ δ) (l : K ^ 2 * η ≤ δ ^ 2 * u) : d2 ((√u)⁻¹ • y) ((√u)⁻¹ • z) ≤ δ := by
  have := sqrt_le_sqrt l
  rw [sqrt_mul (sq_nonneg _), sqrt_mul (sq_nonneg _), sqrt_sq k, sqrt_sq p] at this
  rw [d2_smul (h := by positivity), inv_mul_eq_div]; exact div_le_of_le_mul₀ (sqrt_nonneg _) p (h.trans this)

theorem d2_gap [Fintype Ω] (M : Model G Ω) {k : Ω → κ} {k' : Ω → κ'} (h : gap k k' ≤ η) (p : 0 ≤ δ) (l : 2 * η ≤ δ ^ 2 * u) :
    d2 ((√u)⁻¹ • M.flag k) ((√u)⁻¹ • M.flag k') ≤ δ := d2_unit ((M.d2_flag_le_gap k k').trans_eq (one_mul _).symm) zero_le_one p (by linarith)

theorem d2_rare [Fintype Ω] [Fintype S] [Fintype I] [Finite W] (N : Model G (Ω × S)) {γ : S → Perm Ω} {k : Ω → I → W} {e : ℕ} (p : 0 ≤ c)
    (unit : c ^ 2 * Fintype.card I ≤ 1) (short : logb 2 (Nat.card W) ≤ 2 ^ (2 * e : ℤ))
    (h : ∀ i, Rare (-4 * e) fun x : Ω × S => k (γ x.2 x.1) i ≠ k x.1 i) :
    d2 (N.gate (controlledGate γ) • c • (N.restrict .fst).flag k) (c • (N.restrict .fst).flag k) ≤ 2 ^ (2 - e : ℤ) := by
  have sq (e : ℤ) : √(2 ^ (2 * e)) = 2 ^ e := by rw [two_mul, two_add, sqrt_mul_self (by positivity)]
  have one {k k' : Ω × S → W} (h : Rare (-4 * e) fun x => k x ≠ k' x) : given k k' ≤ 4 * 2 ^ (-2 * e : ℤ) := by
    grw [condEntropy_le_of_prob_ne (h.mono (f := 2 * (-2 * e))).le', sq, short, ← two_add, two_le_two (e := _ + _) (f := -2 * e)]; linarith
  rw [← d2_aut (N.gate (controlledGate γ)⁻¹), ← mul_smul, ← map_mul, inv_mul_cancel, map_one, _root_.one_smul, aut_smul, d2_smul (h := p), Model.flag_restrict,
    Model.gate_smul_flag_eq_flag_comp_symm, ← sq]
  grw [N.d2_flag_le_gap, gap_pi_le, Finset.sum_le_card_nsmul _ _ (4 * 2 ^ (-2 * e : ℤ) + 4 * 2 ^ (-2 * e : ℤ) : ℝ)]
  swap; · exact fun i _ => add_le_add (one ((h i).imp fun _ => Ne.symm)) (one (h i))
  rw [← sqrt_sq p, ← sqrt_mul (sq_nonneg _), show (2 * (2 - e) : ℤ) = 4 + -2 * e by ring, two_add, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < 2 ^ (-2 * e : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-2 * e : ℤ) = r at *
  apply sqrt_le_sqrt; norm_num; nlinarith only [this, unit]

theorem exists_conj [Fact (G.sites ⊆ P.sitesᶜ)] [Finite Ω] [Nonempty Ω] (M M' : Model G Ω) :
    ∃ τ ∈ P.Gate, ∀ {κ : Type} (k : Ω → κ), τ • M.flag k = M'.flag k := by
  classical
  obtain ⟨T, d, h⟩ := M.finitary; obtain ⟨T', d', h'⟩ := M'.finitary
  let U := T ∪ T'
  let N : Model G (∀ r : U, Fin r.1.1) := ⟨⟨fun s r => s r, fun a s r => if m : r ∈ U then a ⟨r, m⟩ else s r, by simp, by simp,
    fun _ _ _ => funext fun r => by by_cases m : r ∈ U <;> simp [m]⟩, U, fun s s' e => funext fun r => e r r.2,
    fun a => ⟨fun s r m => dite_eq_right m, fun _ r (m : r ∈ U) => by simp [m]⟩⟩
  have inside (M : Model G Ω) (d : DependsOn M.lens.get U) (h : ∀ a, ActsOn U (M.lens.set a)) : ∃ l, N.restrict l = M := by
    have on (s) : ∀ r ∈ (U : Set Reg), N.lens.set (N.lens.get s) 0 r = s r := fun r m => dite_eq_left m
    have get (s) := d (on s)
    have set (a s) : N.lens.get (M.lens.set a (N.lens.set (N.lens.get s) 0)) = N.lens.get (M.lens.set a s) := funext fun r => (h a).reads (on s) r r.2
    refine ⟨⟨fun x => M.lens.get (N.lens.set x 0), fun a x => N.lens.get (M.lens.set a (N.lens.set x 0)), fun _ _ => by rw [get, Lens.get_set],
      fun _ => by rw [Lens.set_get, Lens.get_set], fun _ _ _ => by rw [set, Lens.set_set]⟩, Model.ext (lens_ext get fun a s => ?_)⟩
    refine (congrArg (N.lens.set · s) (set a s)).trans (funext fun r => ?_)
    by_cases m : r ∈ U
    exacts [dite_eq_left m, (dite_eq_right m).trans ((h a).writes s r m).symm]
  obtain ⟨l, e⟩ := inside M (d.mono (by simp [U])) fun a => (h a).mono (by simp [U])
  obtain ⟨l', e'⟩ := inside M' (d'.mono (by simp [U])) fun a => (h' a).mono (by simp [U])
  obtain ⟨N', q⟩ := N.exists_extend (.fst : Lens (_ × Ω) _)
  let swap (l : Lens (∀ r : U, Fin r.1.1) Ω) : Perm (_ × Ω) := Function.Involutive.toPerm (fun x => (l.set x.2 x.1, l.get x.1)) fun _ => by simp
  refine ⟨N'.gate (swap l * swap l').symm, N'.model_gate_mem_gate _, fun k => ?_⟩
  rw [← e, ← e', ← q]; simp [Model.flag_restrict, Model.gate_smul_flag_eq_flag_comp_symm, swap, Function.Involutive.toPerm]

variable {B : P.Band} {F F' : Z → L.SubspaceFlag} {Y : B.BandFlag}

theorem toW (h : CellIn P.ConstW F) : CellIn P.IsSubspaceOfW F := h.mono fun _ => And.right

theorem constW_add {y z : L.SubspaceFlag} (h : y.In P.ConstW) (k : z.In P.ConstW) : (y + z).In P.ConstW :=
  h.add k ((isLat_class _).and (isLat_class _)) ((P.c.closed_const _).inter (factors_on (disjoint_compl_left (a := P.sites))).closed_left)

theorem cellIn_add (h : CellIn P.ConstW F) (k : CellIn P.ConstW F') : CellIn P.ConstW fun z => F z + F' z :=
  ⟨h.1.map₂ k.1 (· + ·), fun z => constW_add (h.2 z) (k.2 z)⟩

theorem cells_add (h : CellIn P.ConstW F) (k : CellIn P.ConstW F') : B.cells (fun z => F z + F' z) = B.cells F + B.cells F' :=
  B.fibred.cellFlag_add (toW h) (toW k) (toW (cellIn_add h k)).2

theorem d2_cells (h : CellIn P.IsSubspaceOfW F) (k : CellIn P.IsSubspaceOfW F') (p : 0 ≤ δ) (l : ∀ z, B.ψ z ≠ 0 → d2 (F z) (F' z) ≤ δ) : d2 (B.cells F) (B.cells F') ≤ δ :=
  B.fibred.d2_cellFlag_le h k p (.of_forall l)

theorem near_trans (d : d2 Y (B.cells F) ≤ η) (h : CellIn P.ConstW F) (k : CellIn P.ConstW F') (p : 0 ≤ δ) (l : ∀ z, B.ψ z ≠ 0 → d2 (F z) (F' z) ≤ δ) :
    d2 Y (B.cells F') ≤ η + δ := (d2_triangle ..).trans (add_le_add d (d2_cells (toW h) (toW k) p l))

variable [Fact (G.sites ⊆ P.sitesᶜ)]

theorem cellIn_flag {ζ : Z → κ} (h : Stepwise ζ) (M : Model G Ω) (c : ℝ) (k : κ → Ω → κ') : CellIn P.ConstW fun z => c • M.flag (k (ζ z)) :=
  ⟨h.comp fun x => c • M.flag (k x), fun _ => M.constW_flag _ c⟩

variable (M : Model G (A × Ω)) (c)

def removed (y : L.SubspaceFlag) : L.SubspaceFlag := y + c • M.flag Prod.fst + c • M.neg Prod.snd

def remove (Y : B.BandFlag) : B.BandFlag := Y + B.cells (fun _ => c • M.flag Prod.fst) + B.cells fun _ => c • M.neg Prod.snd

theorem cellIn_removed (h : CellIn P.ConstW F) : CellIn P.ConstW fun z => removed c M (F z) :=
  cellIn_add (cellIn_add h (.const (M.constW_flag _ c))) (.const (M.constW_neg _ c))

theorem d2_remove_remove (Y Y' : B.BandFlag) : d2 (remove c M Y) (remove c M Y') ≤ d2 Y Y' := (d2_add_le ..).trans (d2_add_le ..)

theorem remove_cells (h : CellIn P.ConstW F) : remove c M (B.cells F) = B.cells fun z => removed c M (F z) := by
  rw [remove, ← cells_add h (.const (M.constW_flag _ c)), ← cells_add (cellIn_add h (.const (M.constW_flag _ c))) (.const (M.constW_neg _ c))]; rfl

theorem d2_remove (h : CellIn P.ConstW F) (Y : B.BandFlag) : d2 (remove c M Y) (B.cells fun z => removed c M (F z)) ≤ d2 Y (B.cells F) :=
  remove_cells c M h ▸ d2_remove_remove c M ..

variable {c}

theorem bounded_remove_register [Linear Z] {T : Target P} {Y : T.B.BandFlag} (h : T.FunctionalBoundedBy b Y) : T.FunctionalBoundedBy b (remove c M Y) := by
  simpa only [add_zero, remove] using (h.add (.const (M.constW_flag Prod.fst c))).add (.const (M.constW_neg Prod.snd c))

theorem uses_remove {M : Model G S} (l : Lens S (A × Ω)) (h : M.Uses Y) : M.Uses (remove c (M.restrict l) Y) :=
  (h.add (Model.Uses.flag _ _).of_restrict).add (Model.Uses.neg _ _).of_restrict

theorem NearlyFixedByThinTranslations.remove [Linear Z] {T : Target P} {Y : T.B.BandFlag} {a n : ℕ} {M : Model G S} {l : Lens S (A × (I → DigitLevel a n))} (h : NearlyFixedByThinTranslations T M (l.trans .snd) Y) :
    NearlyFixedByThinTranslations T M (l.trans .snd) (remove c (M.restrict l) Y) :=
  ((Steady.add h (Steady.lens (l := l) (α := adds .snd) (.const Prod.fst c le_rfl (.inl ⟨rfl, fun _ _ => rfl⟩)))).add
    (Steady.lens (l := l) (α := adds .snd) (.const Prod.snd c le_rfl (.inr ⟨rfl, fun _ _ _ => add_left_inj _⟩)))).mono le_rfl (by simp)

variable [Fintype A] [Fintype Ω] [Nonempty A] [Nonempty Ω]

theorem add_neg_snd (v : Ω → κ) : (M.flag fun x => (v x.2, x.1)) + M.neg Prod.snd = M.flag (v ·.2) := by
  have i : info (Prod.fst : A × Ω → A) (v ·.2) = 0 := info_fst_snd (id : A → A) v
  have j : info (Prod.fst : A × Ω → A) Prod.snd = 0 := info_fst_snd (id : A → A) (id : Ω → Ω)
  rw [info_comm, info_eq] at i; rw [info_eq, ent_congr (k := fun x : A × Ω => (x.1, x.2)) (k' := id) (by simp)] at j
  have : Modular (fun x : A × Ω => (v x.2, x.1)) Prod.snd (v ·.2) id 0 := by
    refine ⟨?_, ?_, ?_, ?_, by linarith⟩ <;> refine le_of_eq (given_eq_zero.2 ?_) <;> simp +contextual [Function.FactorsThrough]
  have := M.d2_flag_add_neg this
  rw [M.neg_of_injective Function.injective_id, add_zero, sqrt_zero, mul_zero] at this
  exact d2_eq_zero.1 (this.antisymm (d2_nonneg ..))

theorem d2_removed {k : A × Ω → κ'} {v : Ω → κ} (near : gap (fun x => (k x, x.1)) (fun x => (v x.2, x.1)) ≤ η) (full : ent k ≤ ent v + η) (p : 0 ≤ δ)
    (l : 49 * η ≤ δ ^ 2 * u) : d2 (removed (√u)⁻¹ M ((√u)⁻¹ • M.flag k)) ((√u)⁻¹ • M.flag (v ·.2)) ≤ δ := by
  have i := info_fst_snd (id : A → A) v
  rw [info_comm, info_eq, uniform_snd.ent_eq] at i
  have pos := (gap_nonneg ..).trans near
  have := M.d2_flag_add_flag (k := k) (k' := Prod.fst) (k₀ := fun _ => ()) (k₁ := fun x => (v x.2, x.1)) (η := η)
    ⟨(given_eq_zero.2 fun _ _ _ => rfl).trans_le pos, (given_eq_zero.2 fun _ _ _ => rfl).trans_le pos,
      (given_le_gap ..).trans ((gap_comm ..).trans_le near), (given_le_gap ..).trans near, by rw [ent_const]; unfold id at i; linarith⟩
  rw [M.flag_const, zero_add] at this
  rw [removed, ← GaussianFoundations.Flag.smul_add (h := by positivity), ← GaussianFoundations.Flag.smul_add (h := by positivity), ← add_neg_snd M v]
  exact d2_unit ((d2_add_le ..).trans this) (by norm_num) p (by linarith)

theorem norm_remove (p : 0 ≤ c) (Y : B.BandFlag) : ‖remove c M Y‖ ≤ ‖Y‖ := by
  have zero : B.cells (fun _ => 0) = 0 := by simp [Plane.Band.cells, B.fibred.cellFlag_const]
  have := d2_remove c M (.const (y := 0) (by simpa using M.constW_flag id 0)) Y
  rwa [removed, zero_add, ← GaussianFoundations.Flag.smul_add (h := p), M.flag_congr (k' := fun x => ((), x.1)) (by simp), add_neg_snd M fun _ => (), M.flag_const,
    GaussianFoundations.Flag.smul_zero, zero, d2_zero, d2_zero] at this

theorem size_remove (p : 0 ≤ c) (h : Size b Y) : Size (b + 6 * c * √(logb 2 (Nat.card A))) (remove c M Y) := by
  have u := ent_le_card (Prod.fst : A × Ω → A)
  have v := (given_le_of_carry (k := id) (k' := Prod.snd) (Prod.fst : A × Ω → A) fun _ _ e f => Prod.ext f e).trans u
  refine ((h.add (.const ((Size.of_gaussian (M.law_flag Prod.fst)).smul p) fun t => (M.constW_flag _ c t).2)).add
    (.const ((Size.of_gaussian (M.law_neg Prod.snd)).smul p) fun t => (M.constW_neg _ c t).2)).mono ?_
  grw [coe_toNNReal _ (ent_nonneg _), coe_toNNReal _ (given_nonneg ..), u, v]; linarith

end FiniteCoverTheory.Cost.Marks
