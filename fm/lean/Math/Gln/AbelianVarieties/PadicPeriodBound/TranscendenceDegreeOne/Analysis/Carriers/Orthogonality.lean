import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.FrameSizes

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {ν : ExponentialSizeIndexSets c.b} {j : ℕ} {R R' : Type} [CommRing R] [CommRing R']
open MumfordTateTateForms.LU (JGr)
variable {e e' : BoxSides c.b c.V} {s s' M M' : ℕ → ℕ} {x x' : Finset ℕ} {w w' : c.S.X (P v)} {y : CarrierSpace v e}
theorem le_tr {f f' f'' : ℕ → ℝ} {a b d : ℕ} (p : ∀ j, 0 ≤ f j) (h : Le' (c := c) a f f') (h' : Le' (c := c) b f' f'') (q : d ≤ a + b) : Le' (c := c) d f f'' := by
  filter_upwards [h, h', c.τ_pos] with j h h' t
  have t : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 t
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t q) (p j)).trans (by rw [pow_add, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right h (by positivity)).trans h')
theorem wt_et (t : Thin v e s) (α : At (c := c) s M) {d} (q : d ≤ c.C + 7) : Le' (c := c) d (c.wt (Rc.pw v 1) ·) α.et :=
  le_tr (fun _ => Nat.cast_nonneg _) (le_tr (fun _ => Nat.cast_nonneg _) t.2.1 α.ok.2.2.1 le_rfl) α.ok.2.2.2.1 q
theorem H_et (i : c.WindowInRange v) (hC : 2 * c.h ≤ c.C) (t : Thin v e s) (α : At (c := c) s M) : Le' (c := c) 1 (c.b.H₀ · ^ 2) α.et := by
  filter_upwards [wt_et t α (d := 2 * c.h + 1) (by omega), c.H₀_sq, i.wt, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0] with j a b d f
  have : (1 : ℝ) ≤ c.wt (Rc.pw v 1) j := by rw [d.1]; exact Nat.one_le_cast.2 (mul_pos (pow_pos (v j).p.2.pos _) f)
  rw [b, Nat.cast_pow, ← pow_add]; exact (le_mul_of_one_le_left (by positivity) this).trans a
theorem wt_N (t : Thin v e s) : ∀ᶠ j in c.UU, 1 + c.wt (Rc.pw v 1) j * c.τ j ≤ l ^ (2 * c.ν j) := by
  filter_upwards [le_tr (d := 2) (fun _ => Nat.cast_nonneg _) t.2.1 t.2.2 (by have := c.C_pos; omega), c.ν_eq, c.τ_top.eventually_ge_atTop 2,
    c.Q_top.eventually_gt_atTop 0] with j a b d f
  have a : c.wt (Rc.pw v 1) j * c.τ j ^ 2 ≤ c.Q j ^ (2 * k) := by exact_mod_cast a
  have := a.trans ((Nat.pow_le_pow_right f (by have := c.lam_ge; omega)).trans b.1)
  have := Nat.one_le_pow (2 * c.ν j) _ c.std.1.pos
  have := Nat.mul_le_mul_left (c.wt (Rc.pw v 1) j * c.τ j) d
  rw [mul_assoc _ (c.τ j) (c.τ j), ← sq] at this; omega
abbrev θa (c : Cx A Φ K l k δ Ax) (j : ℕ) (σ : c.Gx.ι j) : LevelMatrix₂ c j (c.Zn j) := (θ (c := c) j σ).a
variable (v) in
structure Fr (α : At (c := c) s M) (b : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j)) (a : ∀ j, LevelMatrix₂ c j (PS n ℂ)) (B : ℝ) : Prop where
  b : ∀ j σ, θa c j σ * b j σ = 1
  a : ∀ j, aΩ c α.z j * a j = 1 ∧ ∀ W r r', JGr B W (aΩ c α.z j r r') ∧ JGr B W (a j r r')
  B : 1 ≤ B
  tw : ∀ h {B : ℝ}, 1 ≤ B → ∀ {t t' : ∀ j, LevelMatrix₂ c j (PS n ℂ)}, (∀ j, t j * t' j = 1 ∧ ∀ W r r', JGr B W (t j r r') ∧ JGr B W (t' j r r')) → Tame α.et (ρ v α.o h t)
  S : IsInvertibleWithSmallEntries α.et (S₁ (FrameProductIndex v) α.z α.o)
variable (J : c.Jets) (X : Ext v) (Mo : More v) (i : c.WindowInRange v) (hC : 2 * c.h ≤ c.C) (t : Thin v e s) (hM : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (T : SideOperationFacts v e s M)
include J X i t hM in
theorem ex_fr (α : At (c := c) s M) : ∃ b a B, Fr v α b a B ∧ ∀ (y : CarrierSpace v e) x, c.bk.Val α.Ψ y x →
    α.see y = α.E.act (ρ v α.o (θa c) (aΩ c α.z)) (α.E.act (S₁ (FrameProductIndex v) α.z α.o) (α.E.red x)) := by
  obtain ⟨-, O, -, q, -⟩ := J.at' v i e s M t hM α
  obtain ⟨B, p, a⟩ := X.Ω α.z
  choose a ha using a
  have m := J.tame v i _ α.mem _ _ _ O α.ok.2.2.2.1 (wt_et t α (by omega)) α.ok.2.2.2.2.2.2.1
  refine ⟨fun j σ => (X.θ j σ).unit⁻¹.1.a, a, B, ⟨fun j σ => congrArg Aff.a (X.θ j σ).mul_val_inv, ha, p, fun h _ p _ _ u =>
    (X.tw O α.ok.2.2.2.1 (wt_et t α (by omega)) α.ok.2.2.2.2.2.2.1 h p (.of_forall u)).1, m.1 _⟩, fun y x V => ?_⟩
  rw [q y x V, funext (J.rd_eq v α.z α.o)]
  exact (α.E.act_mul _ _ m.2.1.1 (m.1 _).1).2 _
include J X Mo i hC t hM T in
theorem carrier_fixed_by_integral_maps_of_other_copies (α : At (c := c) s M) (C : Car s M w y) (o : DependsOnlyOnCopies v x w) {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) (p : ∀ j t, Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Set.univ (h t j)) : Tm v e h y = y := by
  obtain ⟨b, a, B, F, q⟩ := ex_fr J X i t hM α
  obtain ⟨-, I, -, V⟩ := T.see α
  obtain ⟨z, V⟩ := (V y y C.1.1 C.1.1).1
  obtain ⟨Q, m, -⟩ := J.both v i h u
  have m := m _ _ α.E (c.Gx.mul α.o.ix) (wt_et t α (by omega)) (H_et i hC t α)
  have r := (α.E.act_red (θ := fun j => both v K h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ K)) m (off_eq (.of_forall fun j => by
    rw [← both_map, ← Matrix.map_one (ιc (K := K)) (map_zero _) (map_one _)]; ext; exact (map_mul ιc _ _).symm))).2 z
  have ta := F.tw (θa c) F.B F.a
  have tb := F.tw b F.B fun j => ⟨mul_eq_one_comm.1 (F.a j).1, fun W r r' => ((F.a j).2 W r r').symm⟩
  have ua := fun j σ => IsUnit.of_mul_eq_one _ (F.b j σ)
  have ub := fun j σ => IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 (F.b j σ))
  let hn : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j) := fun j _ => (h true j).map (↑)
  let ht : ∀ j, LevelMatrix₂ c j (PS n ℂ) := fun j => (h false j).map (↑)
  have pn := fun j σ => pattern_compl_univ_conj (block_tensor_matrix _ _) (F.b j σ) ((p j true).map (Int.castRingHom (c.Zn j)))
  have uh : ∀ j σ, IsUnit (hn j σ) := fun j _ => ((p j true).map (Int.castRingHom (c.Zn j))).1
  have tc : Tame α.et (ρ v α.o (b * hn * θa c) (a * ht * aΩ c α.z)) := (ta.mul (m.mul tb)).congr (.of_forall fun j => by
    rw [ρ_mul J (fun σ => (ub j σ).mul (uh j σ)) (ua j), ρ_mul J (ub j) (uh j), ρ_int])
  refine dist_eq_zero.1 ((I.2 _ (X.lo e s h y t u C.1) _ C.1).1.symm.trans (dist_eq_zero.2 ?_))
  refine (q _ _ ((J.cst e α.Ψ _ y C.1.1.1 Q).2 z V)).trans ((congrArg (fun y => α.E.act _ (α.E.act _ y)) r.symm).trans ?_)
  rw [act_act_eq_of_mul_eq α.E F.S.1 m m F.S.1 (.of_forall fun j => by rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]),
    act_act_eq_of_mul_eq α.E ta m tc ta (.of_forall fun j => ?_), ← q y z V, C.2 α]
  · exact (fixed_copy_of_fixed_by_shears (z := α.z) α.E (fixed_by_shears_of_on Mo o)).1 tc (.of_forall fun j => ⟨pn j, pattern_compl_univ_conj (block_tensor_matrix _ _) (F.a j).1 ((p j false).map (Int.castRingHom (PS n ℂ)))⟩)
  · rw [← ρ_int, ← ρ_mul J (uh j) (ua j), ← ρ_mul J (ua j) fun σ => (pn j σ).1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      show θa c * b = 1 from funext₂ F.b, show aΩ c α.z * a = 1 from funext fun j => (F.a j).1, one_mul, one_mul]
variable (v) in
def Gdx (α : At (c := c) s M) (z : α.E.Y ((FrameProductIndex v).mul (c.Gx.mul α.o.ix))) (h : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j)) (t : ∀ j, LevelMatrix₂ c j (PS n ℂ)) : Prop :=
  Tame α.et (ρ v α.o h t) ∧ (∀ j, (∀ σ, IsUnit (h j σ)) ∧ IsUnit (t j)) ∧ α.E.act (ρ v α.o h t) z = z
include J in
theorem Gdx.mul {α : At (c := c) s M} {z h t h' t'} (p : Gdx v α z h t) (q : Gdx v α z h' t') : Gdx v α z (h * h') (t * t') := by
  have : ρ v α.o (h * h') (t * t') = fun j => ρ v α.o h' t' j * ρ v α.o h t j := funext fun j => ρ_mul J (p.2.1 j).1 (q.2.1 j).1
  exact ⟨this ▸ q.1.mul p.1, fun j => ⟨fun σ => ((p.2.1 j).1 σ).mul ((q.2.1 j).1 σ), (p.2.1 j).2.mul (q.2.1 j).2⟩, by rw [this, (α.E.act_mul _ _ q.1 p.1).2, p.2.2, q.2.2]⟩
include J in
theorem Gdx.ρ_eq {α : At (c := c) s M} {z h t h'} (p : Gdx v α z h t) (u : ∀ j σ, IsUnit (h' j σ)) (t' j) :
    ρ v α.o h' t' j * ρ v α.o h t j = ρ v α.o (h * h') (t * t') j := (ρ_mul J (p.2.1 j).1 (u j)).symm
include J t in
theorem shear_mem_good {α : At (c := c) s M} {b a B} (F : Fr v α b a B) {z} (V : c.bk.Val α.Ψ y z) (f : ∀ h, IntegralMapPairCondition h → (∀ j t, Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Set.univ (h t j)) → Tm v e h y = y)
    {L} (u : RelationUniquenessCondition L) {Z Z' : Set ℕ} {I : ℕ} (d : Disjoint Z Z') (lt : ∀ i ∈ Z ∪ Z', i < I) (sub : Z ⊆ (x : Set ℕ)ᶜ) (m : ∀ i i', L i i' → i ∈ Z ∧ i' ∈ Z')
    {h : ∀ j, c.Gx.ι j → LevelMatrix₂ c j (c.Zn j)} {r : ∀ j, LevelMatrix₂ c j (PS n ℂ)} (p : ∀ j σ, IsBlockMatrix (h j σ)) (q : ∀ j, IsBlockMatrix (r j) ∧ ∀ W y y', JGr B W (r j y y')) :
    Gdx v α (α.E.act (S₁ (FrameProductIndex v) α.z α.o) (α.E.red z)) (fun j σ => 1 + h j σ * er c j (c.Zn j) L) fun j => 1 + r j * er c j (PS n ℂ) L := by
  have d' : ∀ j, Disjoint (CopyIndexSet c Z j) (CopyIndexSet c Z' j) := fun j => d.preimage _
  have P := fun j => And.intro (fun σ => pattern_one_add_mul_of_commute (d' j) (p j σ L) fun _ _ z => m _ _ (rel_of_entry_ne_zero z)) (pattern_one_add_mul_of_commute (d' j) ((q j).1 L) fun _ _ z => m _ _ (rel_of_entry_ne_zero z))
  have w := F.tw (fun j σ => 1 + h j σ * er c j (c.Zn j) L) (show 1 ≤ 2 * B by linarith [F.B]) (t := fun j => 1 + r j * er c j (PS n ℂ) L) (t' := fun j => 1 + -r j * er c j (PS n ℂ) L) fun j =>
    ⟨?_, fun W y y' => ⟨gr_sh F.B u ((q j).2 W) y y', gr_sh F.B u (fun _ _ => gr_neg ((q j).2 W _ _)) y y'⟩⟩
  · refine ⟨w, fun j => ⟨fun σ => ((P j).1 σ).1, (P j).2.1⟩, fix_val α.E J α.mem α.ok.2.1 V (fixed_by_shears_of_integral_shears d' (fun h u p => ?_) (fun j r => lt _) (wt_N t)) F.S w P⟩
    have := (J.cst e α.Ψ _ y (c.bk.into _ _ _ V).1.1 (q_both u)).2 z V
    rw [show o₂ c.S e _ y = y from f h u fun j t => ⟨(p j t).1, fun _ _ z => ⟨sub ((p j t).2 _ _ z).1, trivial⟩⟩] at this
    exact dist_le_zero.1 ((c.bk.lip _ _ _ _ _ this V).1.trans_eq (dist_self _))
  · have : er c j (PS n ℂ) L * er c j (PS n ℂ) L = 0 := relationMatrix_mul_self_eq_zero fun _ _ _ a b => Set.disjoint_left.1 d (m _ _ b).1 (m _ _ a).2
    rw [neg_mul, add_mul, one_mul, mul_add, mul_one, mul_neg, mul_assoc, ← mul_assoc (er c j (PS n ℂ) L), ← ((q j).1 L).eq, mul_assoc, this]; simp
include T in
theorem inner_under_reading (α : At (c := c) s M) {y' : CarrierSpace v e} (a : y ∈ Lo s e) (b : y' ∈ Lo s e) : ip (α.see y) (α.see y') = ip y y' := by
  obtain ⟨-, I, -, V⟩ := T.see α
  have := dist_sq_eq (α.see y) (α.see y')
  rw [(I.2 _ a _ b).1, dist_sq_eq, (V _ _ a.1 b.1).2.1, (V _ _ b.1 a.1).2.1] at this; linarith
include J X Mo i t hM T in
theorem key (α : At (c := c) s M) (m : y ∈ Lo s e) (f : ∀ h, IntegralMapPairCondition h → (∀ j t, Pat (CopyIndexSet c (x : Set ℕ)ᶜ j) Set.univ (h t j)) → Tm v e h y = y) (m' : w' ∈ K₁ v) (o : DependsOnlyOnCopies v x' w')
    (d : Disjoint x x') : ip (α.see y) (α.pl w') = ip y (cn c.S e w') := by
  obtain ⟨b, a, B, F, q⟩ := ex_fr J X i t hM α
  obtain ⟨z, V⟩ := ((T.see α).2.2.2 y y m.1 m.1).1
  obtain ⟨I, lt⟩ : ∃ I, ∀ i ∈ x ∪ x', i < I := ⟨(x ∪ x').sup id + 1, fun i p => Nat.lt_succ_of_le (Finset.le_sup (f := id) p)⟩
  have l₁ := fun i p => lt i (Finset.mem_union_left x' p)
  have l₂ := fun i p => lt i (Finset.mem_union_right x p)
  have d₁ : Disjoint (x' : Set ℕ) (Set.Ico I (2 * I)) := Set.disjoint_left.2 fun i p r => (l₂ i p).not_ge r.1
  have r₁ : ∀ i ∈ (x' : Set ℕ) ∪ Set.Ico I (2 * I), i < 2 * I := fun i p => p.elim (fun p => by have := l₂ i p; omega) (·.2)
  have m₁ : ∀ i i', CopyShiftRelation x' I i i' → i ∈ (x' : Set ℕ) ∧ i' ∈ Set.Ico I (2 * I) := fun i i' p => ⟨p.1, by have := l₂ i p.1; have := p.2; constructor <;> omega⟩
  have g₁ := @shear_mem_good (J := J) (t := t) (F := F) (V := V) (f := f) (u := lu₁) (d := d₁) (lt := r₁) (sub := fun _ p r => Finset.disjoint_left.1 d r p) (m := m₁)
  have g₂ := @shear_mem_good (J := J) (t := t) (F := F) (V := V) (f := f) (u := lu₂) (d := d₁.symm) (lt := fun i p => r₁ i p.symm) (sub := fun i p r => (l₁ i r).not_ge p.1)
    (m := fun _ _ p => (m₁ _ _ p).symm)
  have G := (((g₁ (h := b) (r := a) (fun j σ => (block_tensor_matrix _ _).inv (F.b j σ)) fun j => ⟨(block_tensor_matrix _ _).inv (F.a j).1, fun W y y' => ((F.a j).2 W y y').2⟩).mul J
    (g₂ (h := -θa c) (r := -aΩ c α.z) (fun j σ L => (block_tensor_matrix _ _ L).neg_left) fun j => ⟨fun L => (block_tensor_matrix _ _ L).neg_left, fun W y y' => gr_neg ((F.a j).2 W y y').1⟩)).mul J
    (g₂ (h := 1) (r := 1) (fun _ _ _ => .one_left _) fun _ => ⟨fun _ => .one_left _, gr_one F.B⟩)).mul J
    (g₁ (h := -1) (r := -1) (fun _ _ _ => .neg_one_left _) fun _ => ⟨fun _ => .neg_one_left _, fun W y y' => gr_neg (gr_one F.B W y y')⟩)
  have ta := F.tw (θa c) F.B F.a
  have ua := fun j σ => IsUnit.of_mul_eq_one _ (F.b j σ)
  have E := G.ρ_eq J ua (aΩ c α.z)
  have tc := ta.mul G.1
  obtain ⟨p₁, p₂⟩ := fixed_copy_of_fixed_by_shears (z := α.z) α.E (fixed_by_shears_of_on (Y := fun _ => Set.univ) Mo o)
  replace p₁ := p₁ (tc.congr (.of_forall E)) ((c.J_top.eventually_ge_atTop (2 * I)).mono fun j p =>
    ⟨fun σ => pattern_compl_univ_iff.2 ⟨((G.2.1 j).1 σ).mul (ua j σ), relationMatrix_mul_four_shears_sub_one_eq_zero l₂ p (block_tensor_matrix _ _) (F.b j σ) rfl rfl⟩,
      pattern_compl_univ_iff.2 ⟨(G.2.1 j).2.mul (.of_mul_eq_one _ (F.a j).1), relationMatrix_mul_four_shears_sub_one_eq_zero l₂ p (block_tensor_matrix _ _) (F.a j).1 rfl rfl⟩⟩)
  rw [← addCommGroup₂ α.E tc (.of_forall E), (α.E.act_mul _ _ ta G.1).2] at p₁
  have V' : c.bk.Val α.Ψ (cn c.S e w') _ := c.bk.const α.Ψ _ m.1.1
  have k' : cn c.S e w' ∈ Lo s e := ⟨(c.bk.into _ _ _ V').1, c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _ (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _ (Rc.boundedElements_mono 1 (by
    filter_upwards [le_tr (d := 2) (b := 3) (f'' := fun j => s j * c.τ j ^ 3) (fun _ => Nat.cast_nonneg _) t.2.1 (.of_forall fun _ => le_rfl) (by omega)] with j p
    rw [one_mul]; exact_mod_cast p) _ (Mo.ind.2 _ m')))⟩
  rw [← inner_under_reading T α m k', q _ _ V, q _ _ V', p₂ F.S.1, (α.E.act_iso _ ta).1.cone_inner_map_map, ← (α.E.act_iso _ G.1).1.cone_inner_map_map _ (α.E.red _), G.2.2,
    ← (α.E.act_iso _ ta).1.cone_inner_map_map _ (α.E.act _ (α.E.red _)), p₁]; rfl
include J X Mo i hC in
theorem carrier_orthogonality_aux (T : ∀ e s M, Thin v e s → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → SideOperationFacts v e s M) : Ort v := by
  intro e s M e' s' M' x x' w m w' m' y₀ y y' t t' l₁ l₂ l₃ q q' C U C' o o' d
  obtain ⟨z, Z⟩ := c.Z_finite_nonempty_le.2.1
  obtain ⟨α, -⟩ := (T e s M t q).ex l₂ z Z
  obtain ⟨β, -⟩ := (T e' s' M' t' q').ex l₃ z Z
  have f := fun h => carrier_fixed_by_integral_maps_of_other_copies (h := h) J X Mo i hC t q (T e s M t q) α C o
  let γ : At (c := c) s M' := { β with ok := ⟨β.ok.1, β.ok.2.1, le_tr (fun _ => Nat.cast_nonneg _) l₁ β.ok.2.2.1 (by omega), β.ok.2.2.2⟩ }
  have k := (key J X Mo i t q' (T e s M' t q') γ C.1 f m' o' d).trans (key J X Mo i t q (T e s M t q) α C.1 f m' o' d).symm
  have Y := (((T e s M t q).up e' s' w y₀ y t' (le_tr (b := 0) (fun _ => Nat.cast_nonneg _) l₁ (.of_forall fun _ => by simp) (by omega)) U).1 C).1
  obtain ⟨u, V⟩ := (((T e s M' t q').see γ).2.2.2 y₀ y₀ C.1.1 C.1.1).1
  obtain ⟨-, r, Q, rfl⟩ := U
  rw [C.2 α, ((T e s M t q).see α).2.2.1.cone_inner_map_map_of_mem (c.isCone_boundCone _ _) m m', (J.at' v i e s M' t q' γ).2.2.2.1 _ _ V] at k
  rw [← inner_under_reading (T e' s' M' t' q') β Y C'.1, C'.2 β, (J.at' v i e' s' M' t' q' β).2.2.2.1 _ _ ((c.bk.up β.Ψ _ _ C.1.1.1 Y.1.1 Q).1 V)]
  exact k
def ExtStmt : Prop := All fun c => ∀ v, c.WindowInRange v → Ext (c := c) v
theorem carrierOrthogonality_of_statements (X : ExtStmt) (J : JetProperty) (T : BasicLawsStatement) (Mo : CarrierOrthogonalityProperty) : CarrierOrthogonality := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [X k A dg 𝒮 𝒮₁, J k A dg 𝒮 𝒮₁, T k A dg 𝒮 𝒮₁, Mo k A dg 𝒮 𝒮₁] with C X J T Mo K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ v i
  exact carrier_orthogonality_aux (J _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅) (X _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v i) (Mo _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v i) i (e₄ ▸ e₅)
    (T _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v i)

end TranscendenceDegreeOne.E.Ca
