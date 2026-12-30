import Gln.GaussianModel.Arakelov.Digits.ArrowCounts

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open scoped Kronecker
variable {k I J : Type} [CommRing k] {d : ℕ} {X : Variety k} {n : I → ℕ+} {U V W Z : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (Z i)]

section
variable {h : X.G} {𝒜 : Atlas X h} {f : ∀ i, Matrix (U i) (V i) X.A} {g : ∀ i, Matrix (V i) (W i) X.A}

theorem Splits.left (s : Splits n 𝒜 g) (inj : ∀ i, 𝒜.ker (g i) = ⊥) (α) : ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i v, s i (𝒜.lin α (g i) v) = v :=
  (s α).imp fun _ p => ⟨p.1, fun i v => sub_eq_zero.1 ((congrFun (inj i) α).le ((map_sub (𝒜.lin α (g i)) ..).trans (sub_eq_zero.2 (p.2 i v))))⟩

variable [X.Projective]

theorem Splits.mul (s : Splits n 𝒜 f) (h : ∀ α, ∃ s : ∀ i, _ →ₗ[𝒜.R α] _, Tidy (n ·) (s ·) ∧ ∀ i, ∀ v ∈ 𝒜.range (f i) α,
    s i (𝒜.lin α (g i) v) ∈ 𝒜.range (f i) α ∧ 𝒜.lin α (g i) (s i (𝒜.lin α (g i) v)) = 𝒜.lin α (g i) v) : Splits n 𝒜 fun i => f i * g i := fun α =>
  have ⟨s, a, p⟩ := s α; have ⟨t, b, q⟩ := h α
  ⟨fun i => s i ∘ₗ t i, a.comp b, fun i v => have ⟨⟨_, x⟩, y⟩ := q i _ ⟨v, rfl⟩; by rw [Atlas.lin_mul, Atlas.lin_mul, LinearMap.comp_apply, ← x, p, x, y]⟩

theorem Splits.embed (s : Splits n 𝒜 f) (t : Splits n 𝒜 g) (inj : ∀ i, 𝒜.ker (g i) = ⊥) : Splits n 𝒜 fun i => f i * g i :=
  s.mul fun α => (t.left inj α).imp fun _ p => ⟨p.1, fun i v m => by rw [p.2]; exact ⟨m, rfl⟩⟩

variable {U V W : Type} [Fintype U] [Fintype V] (f : Matrix U V X.A) (g : Matrix V W X.A)

theorem Atlas.ker_mul : 𝒜.ker (f * g) = 𝒜.comap f (𝒜.ker g) := by ext; simp only [Submodule.mem_comap, lin_mul]
theorem Atlas.range_mul : 𝒜.range (f * g) = fun α => (𝒜.range f α).map (𝒜.lin α g) := by ext; simp [Matrix.map_mul]
end

namespace Setup
variable [e : Standard X] [base : Base X d] {S : Setup d X} [CardHasFewDigits (n ·) U] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] [CardHasFewDigits (n ·) Z] {a b c : X.G}

theorem Split.range {f : ∀ i, Matrix (U i) (W i) X.A} {g : ∀ i, Matrix (V i) (W i) X.A} (h : S.Split n a c f) (k : S.Split n b c g) (eq : ∀ i, S.𝒜.range (f i) = S.𝒜.range (g i)) :
    ∀ᶠ w in S.windows, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)], w.at a c r p f = w.at b c r p g := by
  classical
  obtain ⟨_, _, s, e⟩ := k.next
  filter_upwards [k.exact s e, h.exact s fun i => (eq i).trans (e i)] with w x y r p path _ _ _
  linarith [x r p path, y r p path]

theorem Split.ker {f : ∀ i, Matrix (U i) (V i) X.A} {g : ∀ i, Matrix (U i) (W i) X.A} (h : S.Split n a b f) (k : S.Split n a c g) (eq : ∀ i, S.𝒜.ker (f i) = S.𝒜.ker (g i)) :
    ∀ᶠ w in S.windows, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)], w.at a b r p f = w.at a c r p g := by
  classical
  obtain ⟨m, o, mo, so, e⟩ := ((h.2.ker h.1).eventually_range (.const 0)).exists
  have s : S.Split n (a - m • S.x.deg) a o := ⟨mo.cast, so⟩
  filter_upwards [s.exact h e, s.exact k fun i => (e i).trans (eq i)] with w x y r p path _ _ _
  linarith [x r p path, y r p path]

variable (n U W) in
structure Presentation (O : I → S.Obj) where
  (a b : X.G)
  f (i) : Matrix (U i) (O i).V X.A
  g (i) : Matrix (O i).V (W i) X.A
  mf : Maps X n (fun i => (O i).a - (n i : ℕ) • a) f
  mg : Maps X n (fun i => (n i : ℕ) • b - (O i).a) g
  sf : Splits n S.𝒜.1 f
  sg : Splits n S.𝒜.1 g
  range (i) : S.𝒜.range (f i) = (O i).K
  ker (i) : S.𝒜.ker (g i) = ⊥
  [slim : CardHasFewDigits (n ·) (O · |>.V)]

variable {K : ∀ i, S.𝒜.Sub (V i)} {t : I → X.G} {O : I → S.Obj}

theorem eventually_presentation (h : IsBundle n K) (s : ShortDeg (n ·) t) :
    ∀ᶠ m : ℕ in atTop, ∃ P : Presentation n (S.𝒜.ι × V ·) (S.𝒜.ι × V ·) fun i => (⟨K i, t i⟩ : S.Obj), P.b = m • S.x.deg :=
  have ⟨c, f, mf, sf, range⟩ := (h.eventually_range s).exists
  ((IsBundle.bot (V := V)).eventually_ker s.neg).mono fun m ⟨g, mg, sg, ker⟩ => ⟨⟨-(c • S.x.deg), m • S.x.deg, f, g, mf.cast, mg.cast, sf, sg, range, ker⟩, rfl⟩

namespace Presentation
variable {U' W' : I → Type} [∀ i, Fintype (U' i)] [∀ i, Fintype (W' i)] [CardHasFewDigits (n ·) U'] [CardHasFewDigits (n ·) W'] (P : Presentation n U W O) (Q : Presentation n U' W' O)

abbrev value (w : S.Window) (r p) := w.at P.a P.b r p fun i => P.f i * P.g i

theorem split : S.Split n P.a Q.b fun i => P.f i * Q.g i := have := P.slim; ⟨P.mf.mul Q.mg, P.sf.embed Q.sg Q.ker⟩

def comp (φ : J → I) : Presentation (n <| φ ·) (U <| φ ·) (W <| φ ·) (O <| φ ·) :=
  have := P.slim.comp φ
  ⟨P.a, P.b, (P.f <| φ ·), (P.g <| φ ·), ⟨P.mf.1.comp φ, fun _ => P.mf.2 _⟩, ⟨P.mg.1.comp φ, fun _ => P.mg.2 _⟩, fun α => have ⟨_, t, e⟩ := P.sf α; ⟨_, t.family φ, fun _ => e _⟩,
    fun α => have ⟨_, t, e⟩ := P.sg α; ⟨_, t.family φ, fun _ => e _⟩, fun _ => P.range _, fun _ => P.ker _⟩

theorem unique {n' O'} (Q : Presentation n' U' W' O') (hn : n = n') (hO : O = O') : ∀ᶠ w in S.windows, ∀ r p, Path w.l n p →
    Small w.l r (U <| p ·) ∧ Small w.l r (W <| p ·) → Small w.l r (U' <| p ·) ∧ Small w.l r (W' <| p ·) → P.value w r p = Q.value w r p := by
  subst hn hO
  filter_upwards [(P.split P).ker (P.split Q) (by simp only [Atlas.ker_mul, P.ker, Q.ker, implies_true]),
    (P.split Q).range (Q.split Q) fun i => by rw [Atlas.range_mul, Atlas.range_mul, P.range, Q.range]] with w x y r p path ⟨_, _⟩ ⟨_, _⟩ using (x r p path).trans (y r p path)
end Presentation

omit [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
theorem Window.congr (w : S.Window) {r} {p q : ℕ+ → I} (f : ∀ i, Matrix (V i) (W i) X.A) (h : p =ᶠ[w.l] q) : w.at a b r p f = w.at a b r q f := by
  have key {p q : ℕ+ → I} (h : ∀ᶠ m in w.l, p m = q m) {y} (has : w.Has a b r p f y) : w.Has a b r q f y :=
    (has.and_eventually (eventually_smallSets_forall.2 h)).mono fun G ⟨⟨mem, A, B, sA, sB, eq⟩, e⟩ =>
      ⟨mem, ⟨A.T, A.good, fun g => (A.equiv g).trans (.cast (congrArg V (e _ g)))⟩, ⟨B.T, B.good, fun g => (B.equiv g).trans (.cast (congrArg W (e _ g)))⟩, sA, sB, by
        have (i j) (e : i = j) (v w) : f j (cast (congrArg V e) v) (cast (congrArg W e) w) = f i v w := by subst e; rfl
        exact .trans (congrArg (w.ν r ⟨a, b, ·⟩) (funext₃ fun m v _ => this _ _ (e m (A.good v)) ..)) eq⟩
  exact congrArg Classical.epsilon (funext fun _ => propext ⟨key h, key h.symm⟩)

variable (S) in
structure Family where
  {I : Type}
  {n : I → ℕ+}
  {U W : I → Type}
  [finU (i) : Fintype (U i)]
  [finW (i) : Fintype (W i)]
  [hasFewDigits_U : CardHasFewDigits (n ·) U]
  [hasFewDigits_W : CardHasFewDigits (n ·) W]
  {O : I → S.Obj}
  P : Presentation n U W O

attribute [instance] Family.finU Family.finW Family.hasFewDigits_U Family.hasFewDigits_W

def Family.Valid (F : S.Family) (l : Ultrafilter ℕ+) (r : ℕ) (p : ℕ+ → F.I) : Prop := Path l F.n p ∧ Small l r (F.U <| p ·) ∧ Small l r (F.W <| p ·)

variable (S) in
structure Joint extends S.Window where
  val : ℕ → (ℕ+ → S.Obj) → ℝ
  germ {r O O'} : (∀ᶠ n in l, O n = O' n) → val r O = val r O'

abbrev Joint.count (w : S.Joint) : S.Count := ⟨w.l, w.is.dvd, w.val, w.germ⟩

variable (S) in
def joint : Filter S.Joint := S.windows.comap (·.1) ⊓ ⨅ F : S.Family, 𝓟 {w | ∀ r p, F.Valid w.l r p → w.val r (F.O <| p ·) = F.P.value w.1 r p}

theorem Family.unique (F G : S.Family) : ∀ᶠ w in S.windows, ∀ r p q, F.Valid w.l r p → G.Valid w.l r q → (∀ᶠ m in w.l, F.O (p m) = G.O (q m)) → F.P.value w r p = G.P.value w r q := by
  let J := {i : F.I × G.I // F.n i.1 = G.n i.2 ∧ F.O i.1 = G.O i.2}
  have hn : (fun i : J => F.n i.1.1) = fun i => G.n i.1.2 := funext (·.2.1)
  have := F.hasFewDigits_U.comp fun i : J => i.1.1; have := F.hasFewDigits_W.comp fun i : J => i.1.1
  have move {V : G.I → Type} [∀ i, Fintype (V i)] (h : CardHasFewDigits (G.n ·) V) : CardHasFewDigits (fun i : J => F.n i.1.1) (V ·.1.2) := by simpa only [congrFun hn] using h.comp fun i : J => i.1.2
  have := move G.hasFewDigits_U; have := move G.hasFewDigits_W
  refine ((F.P.comp fun i : J => i.1.1).unique (G.P.comp (·.1.2)) hn (funext (·.2.2))).mono fun w h r p q x y e => ?_
  obtain ⟨s, eq⟩ := Eventually.choice (l := w.l.1) (r := fun m (i : J) => i.1.1 = p m ∧ i.1.2 = q m)
    (by filter_upwards [x.1, y.1, e] with m a b e using ⟨⟨(p m, q m), a.trans b.symm, e⟩, rfl, rfl⟩)
  obtain ⟨a, b⟩ := eventually_and.1 eq
  have small {I : Type} (V : I → Type) [∀ i, Fintype (V i)] {p q : ℕ+ → I} (e : p =ᶠ[w.l] q) (h : Small w.l r (V <| q ·)) : Small w.l r (V <| p ·) :=
    ⟨h.1.imp fun _ h => h.mp (e.mono fun _ e => e ▸ id)⟩
  exact (w.congr _ a).symm.trans ((h r s (x.1.mp (a.mono fun _ e => e ▸ id)) (x.2.imp (small _ a) (small _ a)) (y.2.imp (small _ b) (small _ b))).trans (w.congr (fun i => G.P.f i * G.P.g i) b))

theorem of_joint {P : S.Window → Prop} (h : ∀ᶠ w in S.joint, P w.1) : ∀ᶠ w in S.windows, P w := by
  obtain ⟨A, a, B, b, sub⟩ := mem_inf_iff_superset.1 h
  obtain ⟨s, fin, le⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 b
  filter_upwards [eventually_comap.1 a, fin.eventually_all.2 fun F _ => fin.eventually_all.2 fun G _ => F.unique G] with w x unique
  let R (r) (O : Germ w.l.1 S.Obj) (y) := ∃ F ∈ s, ∃ p, F.Valid w.l r p ∧ .ofFun (F.O <| p ·) = O ∧ y = F.P.value w r p
  refine @sub ⟨w, fun r O => Classical.epsilon (R r O), fun e => by rw [Germ.coe_eq.2 e]⟩ ⟨x _ rfl, le (Set.mem_iInter₂.2 fun F m r p valid => ?_)⟩
  obtain ⟨G, m', q, v, e, eq⟩ := Classical.epsilon_spec (p := R r (.ofFun (F.O <| p ·))) ⟨_, F, m, p, valid, rfl, rfl⟩
  exact eq.trans (unique G m' F m r q p v valid (Germ.coe_eq.1 e))

theorem to_joint {P : S.Window → Prop} (h : ∀ᶠ w in S.windows, P w) : ∀ᶠ w in S.joint, P w.1 := (h.comap _).filter_mono inf_le_left

theorem Presentation.agrees (P : Presentation n U W O) :
    ∀ᶠ w in S.joint, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (W <| p ·)], w.val r (O <| p ·) = P.value w.1 r p :=
  mem_inf_of_right (mem_iInf_of_mem ⟨P⟩ fun _ h r p a b c => h r p ⟨a, b, c⟩)

theorem Presentation.add (P : Presentation n U W fun i => (⟨K i, t i⟩ : S.Obj)) (short : ShortDeg (n ·) t) {m : ∀ i, Matrix (V i) (Z i) X.A}
    (mm : Maps X n (fun i => (n i : ℕ) • P.b - t i) m) (sm : Splits n S.𝒜.1 fun i => P.f i * m i) (hK : IsBundle n fun i => K i ⊓ S.𝒜.ker (m i)) :
    ∀ᶠ w in S.joint, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)] [Small w.l r (Z <| p ·)],
      w.count.at r p K t - w.count.at r p (fun i => K i ⊓ S.𝒜.ker (m i)) t = w.1.at P.a P.b r p fun i => P.f i * m i := by
  classical
  obtain ⟨c, f, mf, sf, range⟩ := (hK.eventually_range short).exists
  let Q : Presentation n _ W fun i => (⟨K i ⊓ S.𝒜.ker (m i), t i⟩ : S.Obj) := ⟨-(c • S.x.deg), P.b, f, P.g, mf.cast, P.mg, sf, P.sg, range, P.ker⟩
  have cols (i α v) : S.𝒜.lin α ((m i).fromCols (P.g i)) v = Sum.elim (S.𝒜.lin α (m i) v) (S.𝒜.lin α (P.g i) v) := by ext (_ | _) <;> rfl
  let R : Presentation n U (fun i => Z i ⊕ W i) fun i => (⟨K i, t i⟩ : S.Obj) := ⟨P.a, P.b, P.f, fun i => (m i).fromCols (P.g i), P.mf,
    ⟨mm.1.fromCols P.mg.1, fun i v => Sum.rec (mm.2 i v) (P.mg.2 i v)⟩, P.sf,
    fun α => have ⟨s, t, e⟩ := P.sg.left P.ker α; ⟨fun i => s i ∘ₗ .funLeft _ _ .inr, t.comp (Tidy.index (V := fun i => Z i ⊕ W i) fun _ => Sum.inr), fun i v => congrArg _ (e i v)⟩, P.range,
    fun i => eq_bot_mono (fun α v (z : _ = _) => funext fun w => congrFun z (.inr w)) (P.ker i)⟩
  obtain ⟨b, G, sG, ker⟩ := (R.split R).next
  have rows (i α v) : S.𝒜.lin α (G i).toRows₂ v = S.𝒜.lin α (G i) (Sum.elim 0 v) := by ext; simp [vecMul, dotProduct]
  have zero (i α v) : S.𝒜.lin α (G i) v = 0 ↔ ∃ u, Sum.elim (S.𝒜.lin α (P.f i * m i) u) (S.𝒜.lin α (P.f i * P.g i) u) = v := by
    simp only [Atlas.lin_mul, ← cols]; simp only [← Atlas.lin_mul]; exact (SetLike.ext_iff.1 (congrFun (ker i) α) v).symm
  have two : S.Split n P.b b (G · |>.toRows₂) := ⟨sG.1.submatrix (fun _ => .inr) fun _ => id, fun α => by
    obtain ⟨s, ts, es⟩ := sG.2 α; obtain ⟨r, tr, er⟩ := sm α
    refine ⟨fun i => (.funLeft _ _ .inr - S.𝒜.lin α (P.f i * P.g i) ∘ₗ r i ∘ₗ .funLeft _ _ .inl) ∘ₗ s i,
      ((Tidy.index fun _ => .inr).sub (((P.split P).1.tidy α).comp (tr.comp (.index fun _ => .inl)))).comp ts, fun i v => ?_⟩
    obtain ⟨u, e⟩ := (zero i α _).1 ((map_sub ..).trans (sub_eq_zero.2 (es i (Sum.elim 0 v))))
    rw [rows, rows, LinearMap.comp_apply]
    refine .trans (.symm (sub_eq_zero.1 ?_)) (es i _)
    generalize s i _ = y at e
    have first : S.𝒜.lin α (P.f i * m i) u = y ∘ .inl := funext fun z => (congrFun e (.inl z)).trans (sub_zero _)
    exact (map_sub ..).symm.trans ((zero ..).2 ⟨r i (y ∘ .inl), funext (Sum.rec (fun z => (congrFun (first ▸ er i u :) z).trans (sub_zero _).symm) fun _ => (sub_sub_cancel ..).symm)⟩)⟩
  filter_upwards [Q.agrees, R.agrees, to_joint ((R.split R).extend sG ker ⟨P.mf.mul mm, sm⟩ two), to_joint ((Q.split Q).exact two fun i => by
    ext α v
    rw [Atlas.range_mul, Q.range]
    simp only [Q, Submodule.mem_comap, rows, Pi.bot_apply, Submodule.mem_bot, zero, Sum.elim_eq_iff, Atlas.lin_mul, ← show _ = K i from P.range i]
    exact ⟨fun ⟨_, ⟨⟨u, e⟩, z⟩, h⟩ => ⟨u, e ▸ ⟨z, h⟩⟩, fun ⟨u, z, h⟩ => ⟨_, ⟨⟨u, rfl⟩, z⟩, h⟩⟩)] with w x y z z' r p path _ _ _ _
  refine .trans (b := w.1.at P.a P.b r p fun i => (R.f i * R.g i).toCols₁) ?_ rfl
  linear_combination y r p path - x r p path + z r p path - z' r p path

theorem Split.kronecker [∀ i, DecidableEq (Z i)] {f : ∀ i, Matrix (V i) (W i) X.A} (m : Maps X n t f) (s : Splits n S.𝒜.1 f) :
    letI g := fun i => f i ⊗ₖ (1 : Matrix (Z i) (Z i) X.A)
    Maps X n t g ∧ Splits n S.𝒜.1 g ∧ ∀ i, S.𝒜.range (g i) = copies (S.𝒜.range (f i)) (Z i) ∧ S.𝒜.ker (g i) = copies (S.𝒜.ker (f i)) (Z i) := by
  have eq (i α v) : S.𝒜.lin α (f i ⊗ₖ (1 : Matrix (Z i) (Z i) X.A)) v = fun q => S.𝒜.lin α (f i) (v ⟨·, q.2⟩) q.1 := by
    ext; simp [vecMul, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, apply_ite (S.π α)]
  refine ⟨⟨m.1.kronecker .one, fun i _ _ => X.mul_mem (m.2 i _ _) ((Maps.one (n := n)).2 i _ _)⟩, fun α => ?_, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨s, t, e⟩ := s α
    exact ⟨fun i => .funLeft _ _ Prod.swap ∘ₗ each (Z i) (s i) ∘ₗ .funLeft _ _ Prod.swap, (Tidy.index fun _ => Prod.swap).comp ((t.each Z).comp (.index fun _ => Prod.swap)),
      fun i v => by simp only [eq]; exact funext fun q => congrFun (e i (v ⟨·, q.2⟩)) q.1⟩
  · ext α v; simp only [mem_copies, LinearMap.mem_range, eq, Classical.skolem]
    exact ⟨fun ⟨y, e⟩ => ⟨fun z p => y (p, z), fun _ => e ▸ rfl⟩, fun ⟨y, e⟩ => ⟨fun q => y q.2 q.1, funext fun q => congrFun (e q.2) q.1⟩⟩
  · ext α v; simp only [mem_copies, Submodule.mem_comap, eq]
    exact ⟨fun h z => funext fun w => congrFun h (w, z), fun h => funext fun q => congrFun (h q.2) q.1⟩

theorem tendsto_joint : Tendsto Joint.count S.joint (S.counts b) := le_generate_iff.2 fun _ h => mem_map.2 <| by
  cases h with
  | @add _ n _ _ _ _ _ _ K N L a c f o m hK hN hL ha hc =>
    obtain ⟨j, ⟨P, eP⟩, ⟨Q, eQ⟩, g, mg, sg, ker⟩ := ((eventually_presentation hK ha.1).and ((eventually_presentation hL hc.1).and (hN.eventually_ker hc.1.neg))).exists
    have same {i α u v} : u - v ∈ N i α ↔ S.𝒜.lin α (g i) u = S.𝒜.lin α (g i) v := ker i ▸ LinearMap.sub_mem_ker_iff
    choose s ts es using sg
    have into {i α v} (m : v ∈ L i α) := ((L i α).sub_mem_iff_left m).1 (o.le i α (same.2 (es α i v)))
    have one := P.sf.mul (g := fun i => f i * g i) fun α => have ⟨r, t, e⟩ := o.out α; ⟨fun i => r i ∘ₗ s α i, t.comp (ts α), fun i v h => by
      rw [P.range] at h ⊢
      simp only [Atlas.lin_mul]
      exact (e i _ (into (o.mem i α h))).imp_right fun h => (same.1 h).trans (es ..)⟩
    have two := Q.sf.mul fun α => ⟨_, ts α, fun i v h => ⟨Q.range i ▸ into (Q.range i ▸ h :), es α i v⟩⟩
    have mP : Maps X n (fun i => (n i : ℕ) • P.b - a i) fun i => f i * g i := eP ▸ m.mul mg
    have mQ : Maps X n (fun i => (n i : ℕ) • Q.b - c i) g := eQ ▸ mg.cast
    have x := P.add ha.1 mP one; have y := Q.add hc.1 mQ two
    simp only [Atlas.ker_mul, ker, inf_eq_right.2 (o.le _)] at x y
    filter_upwards [x (o.bundle m hK hN), y hN, to_joint (Split.range (a := P.a) (b := Q.a) (c := Q.b) ⟨eP.trans eQ.symm ▸ P.mf.mul mP, one⟩ ⟨Q.mf.mul mQ, two⟩ fun i => by
      ext α v
      rw [Atlas.range_mul, Atlas.range_mul, P.range, Q.range]
      simp only [Submodule.mem_map, Atlas.lin_mul]
      exact ⟨fun ⟨_, h, e⟩ => ⟨_, o.mem i α h, e⟩, fun ⟨y, h, e⟩ => have ⟨_, _, p⟩ := o.out α; ⟨_, (p i y h).1, (same.1 (p i y h).2).trans e⟩⟩)] with w x y z r p path _ _
    exact (x r p path).trans (.trans (by rw [eP, eQ]) ((z r p path).trans (y r p path).symm))
  | @bot _ n V _ _ _ ha =>
    classical
    obtain ⟨-, P, -⟩ := (eventually_presentation (S := S) (V := V) .bot ha.1).exists
    filter_upwards [P.agrees, to_joint ((P.split P).exact .one fun i => by rw [Atlas.range_mul, P.range]; ext; simp)] with w x y r p path _
    exact (x r p path).trans (add_eq_right.1 (y r p path))
  | @times _ n V W _ _ _ _ K a hK ha =>
    classical
    obtain ⟨-, P, -⟩ := (eventually_presentation hK ha.1).exists
    obtain ⟨mf, sf, ef⟩ := Split.kronecker (Z := W) P.mf P.sf; obtain ⟨mg, sg, eg⟩ := Split.kronecker (Z := W) P.mg P.sg
    let Q : Presentation n _ _ fun i => (⟨copies (K i) (W i), a i⟩ : S.Obj) := ⟨P.a, P.b, _, _, mf, mg, sf, sg, fun i => (ef i).1.trans (by rw [P.range]),
      fun i => (eg i).2.trans (P.ker i ▸ eq_bot_iff.2 fun _ _ m => funext fun p => congrFun (mem_copies.1 m p.2) p.1)⟩
    have s := Q.split Q; have agrees := Q.agrees
    simp only [Presentation.value, Q, ← mul_kronecker_mul, mul_one] at s agrees
    filter_upwards [P.agrees, agrees, to_joint ((P.split P).times s)] with w x y z r s p t path _ lim
    have := Small.prod (l := w.l) (r := r) (V := fun m => S.𝒜.ι × V (p m)) inferInstance (.of_tendsto lim)
    exact (y _ p path).trans ((z r s p t path lim).trans (congrArg _ (x r p path).symm))
  | @bounded _ _ V _ _ _ _ hK ha =>
    obtain ⟨-, P, -⟩ := (eventually_presentation hK ha.1).exists
    filter_upwards [P.agrees, to_joint (P.split P).bounded] with w x ⟨C, y⟩
    refine ⟨C * (2 * card S.𝒜.ι), fun r p t path le => ?_⟩
    have : Small w.l r (V <| p ·) := ⟨⌈t⌉₊, le.mono fun m l => mod_cast l.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))⟩
    rw [mul_assoc]
    exact (congrArg _ (x r p path)).trans_le (y r p _ path (le.mono fun m l => by simp; nlinarith [(card S.𝒜.ι).cast_nonneg (α := ℝ)]))

theorem Split.count {V W : ℕ+ → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] [CardHasFewDigits (fun n : ℕ+ => n) V] [CardHasFewDigits (fun n : ℕ+ => n) W] {f : ∀ n, Matrix (V n) (W n) X.A} {r}
    (h : S.Split (fun n => n) a b f) (hV : ∃ C, ∀ n : ℕ+, card (V n) ≤ C * n ^ r) (hW : ∃ C, ∀ n : ℕ+, card (W n) ≤ C * n ^ r) :
    ∀ᶠ w in S.joint, Arrow.Fits ⟨a, b, f⟩ S.x w.T w.c r ∧ w.ν r ⟨a, b, f⟩ = w.val r fun n => ⟨S.𝒜.range (f n), (n : ℕ) • b⟩ := by
  classical
  let P : Presentation (fun n => n) V W fun n => (⟨S.𝒜.range (f n), (n : ℕ) • b⟩ : S.Obj) :=
    ⟨a, b, f, fun _ => 1, h.1.cast, Maps.one.cast, h.2, (Split.one (a := a)).2, fun _ => rfl, fun _ => by ext; simp⟩
  let A (V : ℕ+ → Type) [∀ n, Fintype (V n)] : Copy .univ V := ⟨(.of <| V ·), by simp, fun _ => .refl _⟩
  filter_upwards [P.agrees, to_joint h.fits, to_joint h.value] with w x y z
  refine ⟨y (p := id) (A := A V) (B := A W) (by simp) hV hW, (z (p := id) (A := A V) (B := A W) univ_mem (by simp) hV hW).symm.trans ?_⟩
  simpa [P, Presentation.value] using (@x r id (.of_forall fun _ => rfl) ⟨hV.imp fun _ => .of_forall⟩ ⟨hW.imp fun _ => .of_forall⟩).symm

end Setup
end Arakelov.Digit
