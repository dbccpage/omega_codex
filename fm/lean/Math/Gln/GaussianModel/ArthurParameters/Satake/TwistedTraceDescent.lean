import Gln.GaussianModel.ArthurParameters.Satake.DividedDifferences

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker Topology
variable {ι I J K : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {q : ℕ} {l : Level C} {u u' w : List C.Node} {i j d : ℤ} {r : Frac ι} {M : Mod C I} {N : Mod C J} {W : Mod C K}

theorem exists_linear {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (S : Submodule ℂ X) (f : X → Y)
    (h : ∀ (c : ℂ) a b, a ∈ S → b ∈ S → f (c • a + b) = c • f a + f b) : ∃ g : X →ₗ[ℂ] Y, ∀ a ∈ S, g a = f a := by
  have z : f 0 = 0 := by simpa using h 1 0 0
  obtain ⟨g, e⟩ := LinearMap.exists_extend (p := S) ⟨⟨(f ·), fun a b => by simpa using h 1 a b⟩, fun c a => by simpa [z] using h c a 0⟩
  exact ⟨g, fun a m => congr($e ⟨a, m⟩)⟩

theorem eq_zero_of_zpow {X : Type} [AddCommGroup X] [Module ℂ X] {x : X} (big : 1 < q) (ne : i ≠ 0) (h : x = (q : ℂ) ^ i • x) : x = 0 := by
  by_contra z
  have := congr(‖$(smul_left_injective ℂ z ((one_smul ℂ _).trans h))‖).symm
  simp [zpow_eq_one_iff_right₀ q.cast_nonneg (Nat.cast_ne_one (R := ℝ).2 big.ne'), ne] at this

def Obj.ins (M : Obj C I) (v : K → Frac ι) : Matrix (I × K) I (Frac ι) := of fun y x => if y.1 = x then M.ep x • v y.2 else 0

structure IsVec (W : Mod C K) (d : ℤ) (v : K → Frac ι) : Prop where
  mem : v ∈ W.L d
  ep (x) : v x ≠ 0 → W.ep x = 1
  op : W.op *ᵥ v = 0

theorem Keeps.ins {M : Obj C I} {N : Obj C J} {A} (h : Keeps M N A) (v : K → Frac ι) : A ⊗ₖ (1 : Matrix K K (Frac ι)) * M.ins v = N.ins v * A := by
  ext y x; simpa [Obj.ins, mul_apply, Fintype.sum_prod_type, one_apply, mul_comm] using (h.swap (· • v y.2) y.1 x).symm

theorem IsVec.ins {v} (h : IsVec W d v) (M : Mod C I) : IsMap M (M.tensor W) d (M.ins v) := by
  refine ⟨⟨fun y x ne => ?_, fun m => Obj.congr (Obj.pair_mem m h.mem rfl) (by simp [Obj.pair, Obj.ins, mulVec, dotProduct, mul_comm])⟩, ?_⟩
  · obtain ⟨e, ne⟩ := ite_ne_right_iff.1 ne; simp [e, h.ep _ (right_ne_zero_of_smul ne)]
  rw [Mod.tensor_op, Matrix.add_mul, Obj.kron_one, M.keeps.ins, add_eq_left]; ext y x
  simp [Obj.ins, mul_apply, Fintype.sum_prod_type, one_apply]
  exact fun _ => by simpa [mulVec, dotProduct, Finset.smul_sum] using congr(M.ep x • $(h.op) y.2)

variable (q w) in
structure Full where
  tr (u : List C.Node) (d : ℤ) : Loop u w →ₗ[ℂ] ℂ
  cyclic {u u' i j d ψ φ} : IsHom (H u) (H u') i ψ → IsHom (H u') ((H u).tensor (H w)) j φ → i + j = d →
    tr u' d (ψ ⊗ₖ (1 : Mat w w) * φ) = (q : ℂ) ^ i * tr u d (φ * ψ)

theorem Full.exists_tr (τ : Full q w) (big : 1 < q) (l : Level C) : ∃ T : l.Tr q (l.word w),
    ∀ u d A B, IsLoop d A → IsMap (l.word u) ((l.word u).tensor (l.word w)) d B → Close A B → T.tr (l.word u) d B = τ.tr u d A := by
  have lift {u u' d B} (h : IsMap (l.word u') ((l.word u).tensor (l.word w)) d B) : ∃ A, IsHom (H u') ((H u).tensor (H w)) d A ∧ Close A B := by
    have h := l.isMap_word.1 (h.submatrix (.refl _) (l.iso_append ..).symm)
    obtain ⟨A, p, c⟩ := h.1.exists_lift h.2
    exact ⟨_, p.submatrix (.refl _) (.append ..), fun y x => by simpa using c (.append y) x⟩
  have same {u d} {A B : Loop u w} (a : IsLoop d A) (b : IsLoop d B) (c : Close A B) : τ.tr u d A = τ.tr u d B := by
    obtain ⟨E, h, e⟩ := (a.submatrix (.refl _) (Same.append ..).symm).div_δ (b.submatrix (.refl _) (Same.append ..).symm) fun _ _ => c ..
    have := τ.cyclic (d := d) (IsHom.one.left (d := 1) δ_mem) (h.submatrix (.refl _) (.append ..)) (by omega)
    rw [← sub_eq_zero, ← map_sub, show A - B = (δ : Frac ι) • E.submatrix Sub.append (Equiv.refl _) by ext y x; simpa [sub_eq_iff_eq_add'] using congr($e (.append y) x)]
    exact eq_zero_of_zpow big one_ne_zero (by simpa [smul_kronecker] using this)
  have ex (u d) : ∃ t : Loop u w →ₗ[ℂ] ℂ, ∀ A B, IsLoop d A → IsMap (l.word u) ((l.word u).tensor (l.word w)) d B → Close A B → t B = τ.tr u d A := by
    choose! L p c using @lift u u d
    obtain ⟨t, e⟩ := exists_linear (maps (l.word u) ((l.word u).tensor (l.word w)) d) (τ.tr u d <| @L ·) fun z A B a b => by
      rw [← map_smul, ← map_add]
      exact same (p ((IsMap.smul z a).add b)) (((p a).smul z).add (p b)) ((c ((IsMap.smul z a).add b)).trans fun y x => (((c a y x).smul z).add (c b y x)).symm)
    exact ⟨t, fun A B a b k => (e B b).trans (same (p b) a ((c b).trans k.symm))⟩
  choose t e using ex
  obtain ⟨T, k⟩ := l.exists_extend (q := q) (by omega) (l.word w) t fun {u u' i j d ψ φ} p h z => by
    obtain ⟨ψ', p', a⟩ := p.1.exists_lift (l.isMap_word.1 p).2
    obtain ⟨φ', h', b⟩ := lift h
    rw [e _ _ _ _ ((p'.kron_one _).mul h' z) ((p.kron_one _).mul h z) (.mul (fun _ _ => (a ..).mul (Close.one ..)) b), e u d _ _ (h'.mul p') (h.mul p) (b.mul a), τ.cyclic p' h' z]
  exact ⟨T, fun u d A B a b c => (k u d B b).trans (e u d A B a b c)⟩

variable (l q) in
structure Cyc where
  tr {I : Type} [Fintype I] [DecidableEq I] (M : Mod C I) : Matrix I I (Frac ι) →ₗ[ℂ] ℂ
  cyclic {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {M : Mod C I} {N : Mod C J} {i j a b} : l.Soergel M → l.Soergel N →
    IsMap M N i a → IsMap N M j b → i + j = 0 → tr N (a * b) = (q : ℂ) ^ i * tr M (b * a)

def Level.Tr.cyc (T : l.Tr q W) {v} (h : IsVec W d v) : Cyc q l where
  tr M := T.tr M d ∘ₗ ⟨⟨(M.ins v * ·), Matrix.mul_add _⟩, fun _ _ => Matrix.mul_smul ..⟩
  cyclic {_ _ _ _ _ _ M _ _ _ _ _} m n a b e := by
    have := T.cyclic (d := d) m n a ((h.ins M).mul b rfl) (by omega)
    rwa [← Matrix.mul_assoc, a.1.keeps.ins, Matrix.mul_assoc, Matrix.mul_assoc] at this

structure OnCore (w : List C.Node) (d : ℤ) (v : Sub w → Frac ι) : Prop where
  mem : v ∈ (H w).L d
  ep (x) : v x ≠ 0 → walk w x.1 = 1

theorem OnCore.ins {v} (h : OnCore w d v) (u) : IsLoop d ((H u).ins v) :=
  ⟨fun y x ne => by obtain ⟨e, ne⟩ := ite_ne_right_iff.1 ne; simpa [e, wordOf_endpoint] using h.ep _ (right_ne_zero_of_smul ne),
    fun m => Obj.congr (Obj.pair_mem m h.mem rfl) (by simp [Obj.pair, Obj.ins, mulVec, dotProduct, mul_comm])⟩

theorem close_ins_of_near {v z : K → Frac ι} (h : ∀ x, Near (v x) (z x)) (u) : Close ((H u).ins v) ((l.word u).ins z) :=
  fun _ _ => .ite _ ((h _).act (by simp [wordOf_endpoint, walk_flat]))

theorem IsCyclic.exists_cyc {t} (h : IsCyclic (M := ℂ) q t) (big : 1 < q) (l : Level C) :
    ∃ T : Cyc q l, ∀ u A B, IsHom (H u) (H u) 0 A → IsMap (l.word u) (l.word u) 0 B → Close A B → T.tr (l.word u) B = t u 0 A := by
  choose f e using fun u d => exists_linear (homs (H u) (H u) d) (t u d) fun c _ _ => h.linear c
  have s (u : List C.Node) : Same (H u) ((H u).tensor (H [])) (Equiv.prodUnique ..).symm := ⟨by simp [wordOf], by simp [wordOf, Obj.mem_tensor_free, Unique.forall_iff]⟩
  obtain ⟨T, k⟩ := Full.exists_tr (w := []) (q := q) ⟨fun u d => f u d ∘ₗ (reindexLinearEquiv ℂ _ (.prodUnique ..) (.refl _)).toLinearMap, fun {u u' i j d ψ φ} a b z => by
    have b := b.submatrix (.refl _) (s u)
    subst z
    refine .trans (congrArg (f u' _) ?_) ((e _ _ _ (a.mul b rfl)).trans ((h.cyclic a b).trans (congrArg _ (e u (i + j) _ (b.mul a)).symm)))
    ext; simp [mul_apply, Fintype.sum_prod_type]⟩ big l
  have v : IsVec (l.word []) 0 1 := ⟨const_mem_word one_mem_forms _, fun _ _ => rfl, by simp [Level.word]⟩
  refine ⟨T.cyc v, fun u A B a b c => (k u 0 _ _ ((OnCore.ins (w := []) ⟨const_mem_word one_mem_forms _, by simp⟩ u).mul a) ((v.ins _).mul b)
    ((close_ins_of_near (fun _ => .one) u).mul c)).trans (.trans (congrArg (f u 0) ?_) (e u 0 A a))⟩
  ext; simp [mul_apply, Obj.ins]

theorem Cyc.exists_isCyclic (T : Cyc q l) (big : 1 < q) :
    ∃ t, IsCyclic q t ∧ ∀ u A B, IsHom (H u) (H u) 0 A → IsMap (l.word u) (l.word u) 0 B → Close A B → t u 0 A = T.tr (l.word u) B := by
  have flat {u u' : List C.Node} {d A} (a : IsHom (H u) (H u') d A) : ∃ B, IsMap (l.word u) (l.word u') d B ∧ Close A B :=
    let ⟨B, p, k, c⟩ := a.exists_flat; ⟨B, l.isMap_word.2 ⟨p, k⟩, c⟩
  choose! L p c using fun u A => @flat u u 0 A
  have e (u A B) (a : IsHom (H u) (H u) 0 A) (b : IsMap (l.word u) (l.word u) 0 B) (k : Close A B) : T.tr (l.word u) (L u A) = T.tr (l.word u) B := by
    obtain ⟨E, h, e⟩ := (p u A a).1.div_δ b.1 ((c u A a).symm.trans k)
    have := T.cyclic (l.soergel_word u) (l.soergel_word u) (IsMap.one.left (d := 1) δ_mem) ⟨h, by simpa [e, δ_ne_zero] using ((p u A a).sub b).2⟩ rfl
    rw [e, map_add, add_eq_left]; exact eq_zero_of_zpow big one_ne_zero (by simpa using this)
  refine ⟨fun u d A => if d = 0 then T.tr (l.word u) (L u A) else 0, ⟨fun {u d A B} z a b => ?_, fun {u u' i j A B} a b => ?_⟩, by simpa using e⟩ <;> split_ifs with h
  · subst h; rw [e u _ _ ((a.smul z).add b) (((p u A a).smul z).add (p u B b)) fun y x => ((c u A a y x).smul z).add (c u B b y x), map_add, map_smul]
  · simp
  · obtain ⟨⟨A', a', c⟩, B', b', c'⟩ := And.intro (flat a) (flat b)
    rw [e _ _ _ (a.mul b) (a'.mul b') (c.mul c'), e _ _ _ (b.mul a) (b'.mul a') (c'.mul c)]; exact T.cyclic (l.soergel_word _) (l.soergel_word _) a' b' h
  · simp

variable (l q M) in
def Counts (a : Matrix I I (Frac ι)) (c : List C.Node →₀ ℂ) : Prop := ∀ T : Cyc q l, T.tr M a = c.linearCombination ℂ fun u => T.tr (l.word u) 1

theorem Level.Through.counts {a} (h : l.Through M M 0 a) (S : l.Soergel M) (big : 1 < q) : ∃ c, Counts q l M a c := by
  induction h with
  | add _ _ p r => obtain ⟨⟨c, p⟩, c', r⟩ := And.intro p r; exact ⟨c + c', fun T => by simp [p T, r T]⟩
  | @mk u i _ _ _ a b e =>
    have h : IsMap _ _ 0 _ := b.mul a
    obtain ⟨A, p, k⟩ := h.1.exists_lift (l.isMap_word.1 h).2
    obtain ⟨c, hc⟩ := exists_combination big p
    refine ⟨(q : ℂ) ^ i • c, fun T => ?_⟩
    obtain ⟨t, cyc, eq⟩ := T.exists_isCyclic big
    rw [T.cyclic (l.soergel_word u) S a b e, ← eq u A _ p h k, hc ℂ t cyc, map_smul]
    simp [Finsupp.linearCombination_apply, eq _ 1 1 .one .one .one]

variable (l q M) in
def Acts (a : Matrix I I (Frac ι)) (z : (ι → ℂˣ) → ℂ) : Prop := ∃ c, Counts q l M a c ∧
  ∀ (F : Type) [AddCommGroup F] [Module ℂ F] (B g) (f : F), IsForm q g B f → (c.linearCombination ℂ fun u => (u.reverse.map B).prod f) = z g • f

theorem Acts.hasCharacter {A B z} (h : Acts q l (l.word u) B z) (big : 1 < q) (a : IsHom (H u) (H u) 0 A) (b : IsMap (l.word u) (l.word u) 0 B) (k : Close A B) :
    HasCharacter q A z := h.imp fun c h => ⟨fun X _ _ t p => Module.eval_apply_injective ℂ (LinearMap.ext fun f => by
  obtain ⟨T, e⟩ := IsCyclic.exists_cyc (t := fun u d a => f (t u d a)) ⟨fun c a b => by simp [p.linear c a b], fun a b => by simp [p.cyclic a b]⟩ big l
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, e u A B a b k, e _ 1 1 .one .one .one] using h.1 T), h.2⟩

theorem OnCore.bounded {v} (h : OnCore w d v) {c : List C.Node →₀ ℂ} (z : ∀ τ : Full q w, (c.linearCombination ℂ fun u => τ.tr u d ((H u).ins v)) = 0) :
    ∃ N, ∀ (F X : Type) [AddCommGroup F] [Module ℂ F] [AddCommGroup X] [Module ℂ X] (T : Trace F X q N w) (f),
      T.tr [] d (.of fun y _ => v y.2) (c.linearCombination ℂ fun u => (u.reverse.map T.B).prod f) = 0 := by
  classical
  let x (u d) : Loop u w →ₗ[ℂ] Π₀ p : List C.Node × ℤ, Loop p.1 w := DFinsupp.lsingle (M := fun p : List C.Node × ℤ => Loop p.1 w) (u, d)
  let S (N : ℕ) := Submodule.span ℂ {r | ∃ u u' i j ψ φ, (u.length ≤ N ∧ u'.length ≤ N) ∧ IsHom (H u) (H u') i ψ ∧ IsHom (H u') ((H u).tensor (H w)) j φ ∧
    r = x u' (i + j) (ψ ⊗ₖ (1 : Mat w w) * φ) - (q : ℂ) ^ i • x u (i + j) (φ * ψ)}
  have mono : Monotone S := fun _ _ _ => Submodule.span_mono fun _ ⟨u, u', i, j, ψ, φ, _, r⟩ => ⟨u, u', i, j, ψ, φ, by omega, r⟩
  obtain ⟨N, m⟩ := (Submodule.mem_iSup_of_directed S mono.directed_le (x := c.linearCombination ℂ fun u => x u d ((H u).ins v))).1 <| by_contra fun no => by
    obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_notMem no
    refine ne ((Finsupp.apply_linearCombination ..).trans (z ⟨fun u d => f ∘ₗ x u d, fun {u u' i j _ ψ φ} a b e => ?_⟩))
    simpa [sub_eq_zero, e] using le (Submodule.mem_iSup_of_mem (u.length + u'.length) (Submodule.subset_span ⟨u, u', i, j, ψ, φ, by omega, a, b, rfl⟩))
  refine ⟨N + c.support.sup List.length, fun F X _ _ _ _ T f => ?_⟩
  choose! t e using fun (u : List C.Node) d (le : u.length ≤ _) => exists_linear (homs (H u) ((H u).tensor (H w)) d) (T.tr u d) fun z _ _ => T.linear z le
  let φ := DFinsupp.lsum ℂ fun p : List C.Node × ℤ => t p.1 p.2
  have hφ (u d A) : φ (x u d A) = t u d A := DFinsupp.lsum_single ..
  clear_value φ
  have ker : S N ≤ φ.ker := Submodule.span_le.2 fun _ ⟨u, u', i, j, ψ, φ, _, a, b, r⟩ => by
    simp [r, hφ, e u' (i + j) (by omega) _ ((a.kron_one _).mul b), e u (i + j) (by omega) _ (b.mul a), T.cyclic (by omega) (by omega) a b]
  have walk (u : List C.Node) (le : u.length ≤ N + c.support.sup List.length) (f) : T.tr u d ((H u).ins v) f = T.tr [] d (.of fun y _ => v y.2) ((u.reverse.map T.B).prod f) := by
    induction u generalizing f with
    | nil => simp [Obj.ins, wordOf, eq_iff_true_of_subsingleton]
    | cons s u ih =>
      rw [show (H (s :: u)).ins v = Loop.cons s ((H u).ins v) from ?_, T.cons s le (h.ins u)]; · simp [ih (Nat.le_of_lt le)]
      ext ⟨y, z⟩ x; obtain ⟨y, rfl⟩ := Sub.cons.surjective y; obtain ⟨x, rfl⟩ := Sub.cons.surjective x
      simp [Obj.ins, Loop.cons, wordOf_endpoint, Prod.ext_iff, ite_and, mul_smul]
  refine .trans ?_ congr($(show φ _ = 0 from ker m) f)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hφ, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun u m => by have le := le_add_left (b := N) (Finset.le_sup (f := List.length) m); rw [e u d le _ (h.ins u), ← walk u le]; rfl

theorem Acts.kills {a z g v v'} (h : Acts q l M a z) (big : 1 < q) (cont : Continuous z) (ne : z g ≠ 0) (p : OnCore w d v) (p' : IsVec (l.word w) d v')
    (near : ∀ x, Near (v x) (v' x)) (zero : ∀ T : l.Tr q (l.word w), T.tr M d (M.ins v' * a) = 0) : Kills q g w d v := by
  obtain ⟨c, count, eig⟩ := h
  obtain ⟨N, k⟩ := p.bounded (q := q) (c := c) fun τ => by
    obtain ⟨T, e⟩ := τ.exists_tr big l
    simpa [Level.Tr.cyc, e _ _ _ _ (p.ins _) (p'.ins _) (close_ins_of_near near _), -Level.word_toObj] using (count (T.cyc p')).symm.trans (zero T)
  exact ⟨N, (cont.continuousAt.eventually_ne ne).mono fun g ne F X _ _ _ _ T f form => by simpa only [eig F _ g f form, map_smul, smul_eq_zero, ne, false_or] using k F X T f⟩

variable (q w d) in
def killed (g : ι → ℂˣ) : AddSubmonoid (Sub w → Frac ι) where
  carrier := {v | OnCore w d v ∧ Kills q g w d v}
  zero_mem' := ⟨⟨zero_mem _, by simp⟩, 0, .of_forall fun _ _ _ _ _ _ _ T f _ => show T.tr [] d 0 f = 0 by simpa using congr($(T.linear (u := []) (d := d) 1 le_rfl .zero .zero) f)⟩
  add_mem' {v z} := fun ⟨a, N, p⟩ ⟨b, N', r⟩ => ⟨⟨add_mem a.mem b.mem, fun x ne => by by_cases e : v x = 0; exacts [b.ep x (by simpa [e] using ne), a.ep x e]⟩, N + N',
    (p.and r).mono fun g h F X _ _ _ _ T f form => by
      let T' (n) (le : n ≤ N + N') : Trace F X q n w := ⟨T.B, T.tr, fun c _ => T.linear c (by omega), fun _ _ => T.cyclic (by omega) (by omega), fun s _ => T.cons s (by omega)⟩
      have := congr($(T.linear 1 (by simp) (a.ins []) (b.ins [])) f)
      simp [Obj.ins, wordOf, eq_iff_true_of_subsingleton] at this
      exact this.trans (congr($(h.1 F X (T' _ (by omega)) f form) + $(h.2 F X (T' _ (by omega)) f form)).trans (add_zero 0))⟩

theorem OnCore.smul_mem {v} (h : OnCore w j v) (big : 1 < q) (g) (m : r ∈ forms ι i) (ne : i ≠ 0) (e : i + j = d) : r • v ∈ killed q w d g :=
  ⟨⟨Obj.left _ m h.mem, fun x ne => h.ep x (right_ne_zero_of_mul ne)⟩, 0, .of_forall fun _ _ _ _ _ _ _ T f _ => eq_zero_of_zpow big ne <| by
    have := congr($(T.cyclic (u := []) (u' := []) le_rfl le_rfl (IsHom.one.left (d := i) m) (h.ins [])) f)
    simp [Obj.ins, wordOf, eq_iff_true_of_subsingleton, smul_kronecker, e] at this; exact this⟩

end ArthurParameters.Satake
