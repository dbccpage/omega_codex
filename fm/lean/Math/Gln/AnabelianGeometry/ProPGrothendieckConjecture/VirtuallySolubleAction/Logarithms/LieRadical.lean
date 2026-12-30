import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

namespace ProPGrothendieck.VirtuallySolubleAction
open LieAlgebra LieModule
variable {C L : Type} [Field C] [LieRing L] [LieAlgebra C L]
def sl_q (I : LieIdeal C L) : L →ₗ⁅C⁆ L ⧸ I := ⟨I.toSubmodule.mkQ, rfl⟩
theorem sl_q0 (I : LieIdeal C L) (x : L) : sl_q I x = 0 ↔ x ∈ I := Submodule.Quotient.mk_eq_zero I.toSubmodule
theorem lieIdeal_quotient_map_surjective (I : LieIdeal C L) : Function.Surjective (sl_q I) := I.toSubmodule.mkQ_surjective
theorem sl_so (I : LieIdeal C L) : IsSolvable I ↔ ∃ k, derivedSeriesOfIdeal C L k I = ⊥ := by
  simp only [isSolvable_iff C, LieIdeal.derivedSeries_eq_bot_iff]
theorem sl_nil (S : Module.End C L) (K : L → Prop) (st : ∀ x, K x → K (S x)) (h : ∀ x, K x → S x = 0 → x = 0) (n : ℕ) : ∀ x, K x → (S ^ n) x = 0 → x = 0 := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih => exact fun x m e => h x m (ih _ (st x m) (by rwa [pow_succ] at e))
variable [FiniteDimensional C L]
instance sl_fd (I : LieIdeal C L) : FiniteDimensional C (L ⧸ I) := Module.Finite.of_surjective I.toSubmodule.mkQ (lieIdeal_quotient_map_surjective I)
theorem sl_gen (A : LieIdeal C L) (h e : L) (c : C) (m : ⁅h, e⁆ - c • e ∈ A) : ∃ e' ∈ (toEnd C L L h).maxGenEigenspace c, e' - e ∈ A := by
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := C) (M := L) ⟨fun n => OrderDual.toDual (A.toSubmodule.map ((toEnd C L L h - c • 1) ^ n)), monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, A.sub_mem (A.lie_mem (x := h) hx) (A.smul_mem c hx), by rw [pow_succ]; rfl⟩⟩
  obtain ⟨w, hw, q⟩ := (hn (n + 1) n.le_succ).ge ⟨_, m, rfl⟩
  refine ⟨e - w, (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n + 1, ?_⟩, by simpa using hw⟩
  rw [map_sub, q, pow_succ]
  exact sub_self _
variable [CharZero C]
theorem sl_x (A : LieIdeal C L) {e f h x : L} (he : ∀ x ∈ A, ⁅h, ⁅e, x⁆⁆ = ⁅e, ⁅h, x⁆⁆ + (2 : C) • ⁅e, x⁆) (hf : ∀ x ∈ A, ⁅e, ⁅f, x⁆⁆ = ⁅f, ⁅e, x⁆⁆ + ⁅h, x⁆) (m : x ∈ A)
    (a : ⁅h, x⁆ = (2 : C) • x) (b : ⁅f, ⁅e, x⁆⁆ = -(2 : C) • x) : x = 0 := by
  by_contra x0
  let v : ℕ → L := Nat.rec x fun _ y => ⁅e, y⁆
  have k (n : ℕ) : v n ∈ A ∧ v n ≠ 0 ∧ ⁅h, v n⁆ = (2 * n + 2 : C) • v n ∧ ⁅f, ⁅e, v n⁆⁆ = -((n + 1) * (n + 1 + 1) : C) • v n := by
    induction n with
    | zero => exact ⟨m, x0, by rw [Nat.cast_zero, mul_zero, zero_add]; exact a, by rw [Nat.cast_zero, zero_add, one_mul, one_add_one_eq_two]; exact b⟩
    | succ n ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      rw [show v (n + 1) = ⁅e, v n⁆ from rfl]
      have j1 := he _ i1
      have j2 := hf _ (A.lie_mem (x := e) i1)
      rw [i3, lie_smul] at j1
      rw [i4, lie_smul] at j2
      refine ⟨A.lie_mem i1, fun o => ?_, ?_, ?_⟩
      · rw [o, lie_zero] at i4
        exact smul_ne_zero (neg_ne_zero.2 (by norm_cast)) i2 i4.symm
      · push_cast; linear_combination (norm := module) j1
      · push_cast; linear_combination (norm := module) -j1 - j2
  exact Module.Finite.not_linearIndependent_of_infinite v (Module.End.eigenvectors_linearIndependent' (toEnd C L L h) (fun n : ℕ => (2 * n + 2 : C)) (fun a b e => by simpa using e) v
    fun n => ⟨Module.End.mem_eigenspace_iff.2 (k n).2.2.1, (k n).2.1⟩)
theorem sl_ab (A : LieIdeal C L) (ab : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ = 0) {h e f : L} (we : e ∈ (toEnd C L L h).maxGenEigenspace 2) (wf : f ∈ (toEnd C L L h).maxGenEigenspace (-2))
    (m1 : ⁅e, f⁆ - h ∈ A) (m2 : ⁅h, e⁆ - (2 : C) • e ∈ A) (m3 : ⁅h, f⁆ - (-2 : C) • f ∈ A) : ∃ x ∈ A, ⁅⁅e + x, f⁆, e + x⁆ = 2 • (e + x) ∧ ⁅⁅e + x, f⁆, f⁆ = -(2 • f) := by
  have W : ∀ {a b c : C} {x y : L}, x ∈ (toEnd C L L h).maxGenEigenspace a → y ∈ (toEnd C L L h).maxGenEigenspace b → a + b = c → ⁅x, y⁆ ∈ (toEnd C L L h).maxGenEigenspace c :=
    fun p q r => r ▸ lie_mem_maxGenEigenspace_toEnd p q
  have wh : h ∈ (toEnd C L L h).maxGenEigenspace 0 := (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
  have r0 : ∀ x ∈ A, ⁅⁅e, f⁆, x⁆ = ⁅h, x⁆ := fun x m => by have := ab _ m1 x m; rwa [sub_lie, sub_eq_zero] at this
  have r1 : ∀ x ∈ A, ⁅h, ⁅e, x⁆⁆ = ⁅e, ⁅h, x⁆⁆ + (2 : C) • ⁅e, x⁆ := fun x m => by
    have := ab _ m2 x m; rw [sub_lie, smul_lie, sub_eq_zero] at this; rw [leibniz_lie, this, add_comm]
  have r2 : ∀ x ∈ A, ⁅h, ⁅f, x⁆⁆ = ⁅f, ⁅h, x⁆⁆ + (-2 : C) • ⁅f, x⁆ := fun x m => by
    have := ab _ m3 x m; rw [sub_lie, smul_lie, sub_eq_zero] at this; rw [leibniz_lie, this, add_comm]
  have r3 : ∀ x ∈ A, ⁅e, ⁅f, x⁆⁆ = ⁅f, ⁅e, x⁆⁆ + ⁅h, x⁆ := fun x m => by rw [leibniz_lie, r0 x m, add_comm]
  let G : Module.End C L := toEnd C L L e * toEnd C L L f + toEnd C L L h - (2 : C) • 1
  have hG : ∀ x, G x = ⁅e, ⁅f, x⁆⁆ + ⁅h, x⁆ - (2 : C) • x := fun _ => rfl
  let V := A.toSubmodule ⊓ (toEnd C L L h).maxGenEigenspace 2
  have GV : ∀ x ∈ V, G x ∈ V := fun x m => V.sub_mem (V.add_mem ⟨A.lie_mem (A.lie_mem m.1), W we (W wf m.2 rfl) (by ring)⟩ ⟨A.lie_mem m.1, W wh m.2 (by ring)⟩) (V.smul_mem _ m)
  have inj : Function.Injective (G.restrict GV) := (injective_iff_map_eq_zero _).2 fun x o => by
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 x.2.2
    refine Subtype.ext (sl_nil _ (fun x => x ∈ A ∧ G x = 0) (fun x m => ?_) (fun x m o => ?_) n _ ⟨x.2.1, congrArg Subtype.val o⟩ hn)
    · change ⁅h, x⁆ - (2 : C) • x ∈ A ∧ G (⁅h, x⁆ - (2 : C) • x) = 0
      refine ⟨A.sub_mem (A.lie_mem m.1) (A.smul_mem _ m.1), ?_⟩
      have j1 := congrArg (⁅h, ·⁆) ((hG x).symm.trans m.2)
      simp only [lie_sub, lie_add, lie_smul, lie_zero, r1 _ (A.lie_mem (x := f) m.1), r2 _ m.1] at j1
      rw [map_sub, map_smul, m.2, hG]
      linear_combination (norm := module) j1
    · replace o : ⁅h, x⁆ - (2 : C) • x = 0 := o
      exact sl_x A r1 r3 m.1 (sub_eq_zero.1 o) (by linear_combination (norm := module) (hG x).symm.trans m.2 - r3 x m.1 - o - o)
  have u1 : ∀ y, ⁅⁅e, f⁆, y⁆ - ⁅h, y⁆ ∈ A := fun y => by rw [← sub_lie]; exact lie_mem_left C L A _ _ m1
  obtain ⟨⟨x, xA, xW⟩, hx⟩ := LinearMap.surjective_of_injective inj ⟨-(⁅⁅e, f⁆, e⁆ - (2 : C) • e), V.neg_mem ⟨by simpa using A.add_mem (u1 e) m2,
    Submodule.sub_mem _ (W (W we wf rfl) we (by ring)) (Submodule.smul_mem _ _ we)⟩⟩
  replace hx : ⁅e, ⁅f, x⁆⁆ + ⁅h, x⁆ - (2 : C) • x = -(⁅⁅e, f⁆, e⁆ - (2 : C) • e) := congrArg Subtype.val hx
  have q : ⁅⁅e + x, f⁆, e + x⁆ = (2 : C) • (e + x) := by
    rw [add_lie, ← lie_skew x f, add_lie, lie_add, lie_add, r0 x xA, ab _ (A.neg_mem (A.lie_mem xA)) x xA, neg_lie, lie_skew]
    linear_combination (norm := module) hx
  refine ⟨x, xA, by rw [q, two_smul, two_smul], ?_⟩
  have yA : ⁅⁅e + x, f⁆, f⁆ - (-2 : C) • f ∈ A := by
    have := A.add_mem (A.add_mem (u1 f) m3) (lie_mem_left C L A _ f (lie_mem_left C L A _ f xA))
    rwa [sub_add_sub_cancel, ← add_sub_right_comm, ← add_lie, ← add_lie] at this
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (Submodule.sub_mem _ (W (W (Submodule.add_mem _ we xW) wf rfl) wf (by ring)) (Submodule.smul_mem _ (-2 : C) wf))
  have := sl_nil _ (fun y => y ∈ A ∧ ⁅e, y⁆ = 0) (fun y m => ?_) (fun y m o => ?_) n _ ⟨yA, ?_⟩ hn
  · rw [sub_eq_zero.1 this, neg_smul, two_smul, two_smul]
  · change ⁅h, y⁆ - (-2 : C) • y ∈ A ∧ ⁅e, ⁅h, y⁆ - (-2 : C) • y⁆ = 0
    exact ⟨A.sub_mem (A.lie_mem m.1) (A.smul_mem _ m.1), by simpa [m.2] using (r1 y m.1).symm⟩
  · replace o : ⁅h, y⁆ - (-2 : C) • y = 0 := o
    refine sl_x A (e := f) (f := e) (h := -h) (fun x m => ?_) (fun x m => ?_) m.1 ?_ ?_
    · rw [neg_lie, neg_lie, lie_neg]; linear_combination (norm := module) -r2 x m
    · rw [neg_lie]; linear_combination (norm := module) -r3 x m
    · rw [neg_lie]; linear_combination (norm := module) -o
    · rw [r3 y m.1, m.2, lie_zero, zero_add, sub_eq_zero.1 o]
  · refine ((add_zero _).symm.trans (congrArg _ (ab x xA _ yA).symm)).trans ?_
    rw [← add_lie, lie_sub, leibniz_lie, lie_self, ← lie_skew (e + x) ⁅e + x, f⁆, q, lie_smul, neg_lie, smul_lie]
    module
theorem sl_ab' (A : LieIdeal C L) (ab : ∀ x ∈ A, ∀ y ∈ A, ⁅x, y⁆ = 0) (e f : L) (m : ⁅⁅e, f⁆, e⁆ - 2 • e ∈ A) (m' : ⁅⁅e, f⁆, f⁆ + 2 • f ∈ A) :
    ∃ e' f', e' - e ∈ A ∧ f' - f ∈ A ∧ ⁅⁅e', f'⁆, e'⁆ = 2 • e' ∧ ⁅⁅e', f'⁆, f'⁆ = -(2 • f') := by
  replace m : ⁅⁅e, f⁆, e⁆ - (2 : C) • e ∈ A := by rwa [two_smul] at m ⊢
  replace m' : ⁅⁅e, f⁆, f⁆ - (-2 : C) • f ∈ A := by rw [neg_smul, sub_neg_eq_add]; rwa [two_smul] at m' ⊢
  obtain ⟨e', we, me⟩ := sl_gen A _ _ _ m
  obtain ⟨f', wf, mf⟩ := sl_gen A _ _ _ m'
  have k : ∀ (h x x' : L) (c : C), x' - x ∈ A → ⁅h, x⁆ - c • x ∈ A → ⁅h, x'⁆ - c • x' ∈ A := fun h x x' c o o' => 
    Set.mem_of_eq_of_mem (by rw [lie_sub]; module) (A.add_mem o' (A.sub_mem (A.lie_mem (x := h) o) (A.smul_mem c o)))
  obtain ⟨x, xA, q⟩ := sl_ab A ab we wf (by simpa using A.add_mem (lie_mem_left C L A _ f' me) (A.lie_mem (x := e) mf)) (k _ _ _ _ me m) (k _ _ _ _ mf m')
  exact ⟨_, _, by rw [add_sub_right_comm]; exact A.add_mem me xA, mf, q⟩
theorem sl_two (n : ℕ) : ∀ (A : LieIdeal C L), derivedSeriesOfIdeal C L n A = ⊥ → ∀ e f : L, ⁅⁅e, f⁆, e⁆ - 2 • e ∈ A → ⁅⁅e, f⁆, f⁆ + 2 • f ∈ A →
    ∃ e' f', e' - e ∈ A ∧ f' - f ∈ A ∧ ⁅⁅e', f'⁆, e'⁆ = 2 • e' ∧ ⁅⁅e', f'⁆, f'⁆ = -(2 • f') := by
  induction n with
  | zero =>
    rintro A (rfl : A = ⊥) e f m m'
    exact ⟨e, f, by simp, by simp, sub_eq_zero.1 m, add_eq_zero_iff_eq_neg.1 m'⟩
  | succ n ih =>
    intro A o e f m m'
    have s := fun y => LieIdeal.mem_map_of_surjective (I := A) (y := y) (lieIdeal_quotient_map_surjective ⁅A, A⁆)
    obtain ⟨e1, f1, a1, a2, a3, a4⟩ := sl_ab' (A.map (sl_q ⁅A, A⁆)) (fun x p y q => by
      obtain ⟨x, rfl⟩ := s x p
      obtain ⟨y, rfl⟩ := s y q
      rw [← LieHom.map_lie, sl_q0]
      exact LieSubmodule.lie_mem_lie x.2 y.2) (sl_q _ e) (sl_q _ f) (by simpa using LieIdeal.mem_map (f := sl_q ⁅A, A⁆) m) (by simpa only [map_add, map_nsmul, LieHom.map_lie] using LieIdeal.mem_map (f := sl_q ⁅A, A⁆) m')
    obtain ⟨x, hx⟩ := s _ a1
    obtain ⟨y, hy⟩ := s _ a2
    rw [eq_sub_iff_add_eq, ← map_add] at hx hy
    obtain ⟨e', f', b1, b2, b⟩ := ih ⁅A, A⁆ o (x + e) (y + f) (by rw [← sl_q0, map_sub, map_nsmul, LieHom.map_lie, LieHom.map_lie, hx, hy, a3, sub_self])
      (by rw [← sl_q0, map_add _ ⁅_, _⁆, map_nsmul, LieHom.map_lie, LieHom.map_lie, hx, hy, a4, neg_add_cancel])
    refine ⟨e', f', ?_, ?_, b⟩
    · exact Set.mem_of_eq_of_mem (by abel) (A.add_mem (LieSubmodule.lie_le_right A A b1) x.2)
    · exact Set.mem_of_eq_of_mem (by abel) (A.add_mem (LieSubmodule.lie_le_right A A b2) y.2)
theorem sl_tr [IsAlgClosed C] [IsSimple C L] : ∃ h e f : L, IsSl2Triple h e f := by
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel C L
  generalize LieSubalgebra.engel C x = H at hx
  by_contra! o
  have t : ∀ y, y ∈ H := fun y => by
    have : ⊤ ≤ H.toLieSubmodule := by
      rw [← iSup_genWeightSpace_eq_top' C H L, ← rootSpace_zero_eq]
      refine iSup_le fun α => ?_
      have z : α.IsZero := by
        by_contra n
        obtain ⟨h, e, f, q, -⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero (α := α) n
        exact o h e f q
      rw [z.eq]
    exact this (LieSubmodule.mem_top y)
  exact IsSimple.non_abelian C (L := L) ⟨fun a b => congrArg Subtype.val (trivial_lie_zero H H ⟨a, t a⟩ ⟨b, t b⟩)⟩
omit [CharZero C] in
theorem sl_rad : HasTrivialRadical C (L ⧸ radical C L) := (hasTrivialRadical_iff_no_abelian_ideals _ _).2 fun I h => by
  obtain ⟨k, hk⟩ := (sl_so _).1 (radicalIsSolvable C L)
  have : I.comap (sl_q _) ≤ radical C L := (LieIdeal.solvable_iff_le_radical C L _).1 ((sl_so _).2 ⟨k + 1, le_bot_iff.1 (hk ▸ derivedSeriesOfIdeal_mono (I := ⁅_, _⁆) (fun x m => by
    have := LieIdeal.comap_bracket_le _ m
    rwa [show ⁅I, I⁆ = ⊥ from (abelian_iff_derived_one_eq_bot I).1 h, LieIdeal.mem_comap, LieSubmodule.mem_bot, sl_q0] at this) k)⟩)
  refine (LieSubmodule.eq_bot_iff _).2 fun y m => ?_
  obtain ⟨y, rfl⟩ := lieIdeal_quotient_map_surjective _ y
  exact (sl_q0 _ _).2 (this m)
theorem sl_holds : SL := by
  intro C L _ _ _ _ _ _ a b
  refine ⟨fun h => ?_, fun e f s => ((sl_so a).1 s).elim fun n o => sl_two n a o e f⟩
  have := sl_rad (C := C) (L := L)
  obtain ⟨k, hk⟩ := (sl_so _).1 (radicalIsSolvable C L)
  have s := fun I y => LieIdeal.mem_map_of_surjective (I := I) (y := y) (lieIdeal_quotient_map_surjective (radical C L))
  have r : (radical C L).map (sl_q b) ≤ radical C _ := (LieIdeal.solvable_iff_le_radical _ _ _).1 ((sl_so _).2 ⟨k, by
    have : ∀ k, derivedSeriesOfIdeal C _ k ((radical C L).map (sl_q b)) = (derivedSeriesOfIdeal C L k (radical C L)).map (sl_q b) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq _ (lieIdeal_quotient_map_surjective b), ih]
    rw [this, hk, LieIdeal.map_eq_bot_iff]; exact bot_le⟩)
  obtain ⟨T, hT, e⟩ := (IsSemisimple.booleanGenerators C (L ⧸ radical C L)).atomistic (a.map (sl_q _)) (le_top.trans IsSemisimple.sSup_atoms_eq_top.ge)
  obtain ⟨I, m, n⟩ : ∃ I ∈ T, ¬ I ≤ b.map (sl_q _) := by
    by_contra! o
    refine h fun x m => ?_
    obtain ⟨y, hy⟩ := s b _ ((e.trans_le (sSup_le o)) (LieIdeal.mem_map m))
    have := r (LieIdeal.mem_map ((sl_q0 _ (x - y)).1 (by rw [map_sub, hy, sub_self])))
    rwa [map_sub, (sl_q0 b y).2 y.2, sub_zero] at this
  have := IsSemisimple.isSimple_of_isAtom I (hT m)
  obtain ⟨_, e0, f0, ne, rfl, t1, t2⟩ := sl_tr (C := C) (L := I)
  obtain ⟨x, hx⟩ := s a _ ((le_sSup m).trans_eq e.symm e0.2)
  obtain ⟨y, hy⟩ := s a _ ((le_sSup m).trans_eq e.symm f0.2)
  obtain ⟨e', f', b1, b2, b3, b4⟩ := sl_two k (a ⊓ radical C L) (le_bot_iff.1 (hk ▸ derivedSeriesOfIdeal_mono inf_le_right k)) x y
    ⟨a.sub_mem (a.lie_mem x.2) (nsmul_mem x.2 _), (sl_q0 _ _).1 (by rw [map_sub, map_nsmul, LieHom.map_lie, LieHom.map_lie, hx, hy]; exact sub_eq_zero.2 (congrArg Subtype.val t1))⟩
    ⟨a.add_mem (a.lie_mem y.2) (nsmul_mem y.2 _), (sl_q0 _ _).1 (by rw [map_add, map_nsmul, LieHom.map_lie, LieHom.map_lie, hx, hy]; exact add_eq_zero_iff_eq_neg.2 (congrArg Subtype.val t2))⟩
  have q : sl_q _ e' = e0.1 := by rw [← hx, ← sub_eq_zero, ← map_sub]; exact (sl_q0 _ _).2 b1.2
  have q' : sl_q _ f' = f0.1 := by rw [← hy, ← sub_eq_zero, ← map_sub]; exact (sl_q0 _ _).2 b2.2
  refine ⟨e', by simpa using a.add_mem b1.1 x.2, f', by simpa using a.add_mem b2.1 y.2, fun o => ne ?_, fun o => ne (Subtype.ext ?_), rfl, b3, b4⟩
  · have : e0.1 ∈ I ⊓ b.map (sl_q _) := ⟨e0.2, q ▸ LieIdeal.mem_map o⟩
    rw [(IsAtom.not_le_iff_disjoint (hT m)).1 n |>.eq_bot, LieSubmodule.mem_bot] at this
    rw [show e0 = 0 from Subtype.ext this, zero_lie]
  · change ⁅e0.1, f0.1⁆ = 0
    rw [← q, ← q', ← LieHom.map_lie, o, map_zero]
end ProPGrothendieck.VirtuallySolubleAction
