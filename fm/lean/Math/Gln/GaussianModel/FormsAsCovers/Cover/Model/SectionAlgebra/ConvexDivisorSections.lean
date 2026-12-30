import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Towers

namespace FormsAsCovers.Cover.Model
open Grand Grand.Variety GaussianFoundations.Laurent Filter FormsAsCovers.Tests Sec FormsAsCovers.Graph Grand.Limit Finset
open Tower hiding X
open Stage hiding X
noncomputable section
variable {K Λ E P : Type} [OpField K] [_root_.Ring Λ] [AddCommGroup E] [Module ℚ E] {d : ℕ}

instance instIsDirectedOrderForall {ι α : Type*} [Preorder α] [IsDirectedOrder α] : IsDirectedOrder (ι → α) := ⟨fun a b => by choose c p q using fun i => exists_ge_ge (a i) (b i); exact ⟨c, p, q⟩⟩

theorem exists_above {α ι : Type*} [Preorder α] [IsDirectedOrder α] [Nonempty α] [Countable ι] (f : ι → ℕ → α) : ∃ X : ℕ → α, ∀ i, ∀ᶠ n in late, f i n ≤ X n := by
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat ι
  choose X le using fun n => (((Set.finite_Iic n).preimage inj.injOn).image (f · n)).bddAbove
  exact ⟨X, fun i => Nat.hyperfilter_le_atTop ((eventually_ge_atTop (e i)).mono fun n l => le n ⟨i, l, rfl⟩)⟩

section
variable {Y : Numbers E d}

variable (K Λ Y) in
structure Piece where
  V : Submodule ℚ E
  X : Variety K V d
  numbers : X.numbers = Y.comap V.subtype.toAddMonoidHom
  iso : Λ ≃+* X.Lim

def Piece.Maps (γ : Λ → Λ) (f : E → E) (A B : Piece K Λ Y) : Prop := ∃ j : Inclusion A.X B.X, (∀ s, j.ring (A.iso s) = B.iso (γ s)) ∧ ∀ φ, (j.exp φ).1 = f φ

theorem Piece.Maps.trans {γ e} {A B C : Piece K Λ Y} : Piece.Maps γ e A B → Piece.Maps id id B C → Piece.Maps γ e A C
  | ⟨f, a, b⟩, ⟨g, c, d⟩ => ⟨g.comp f, fun s => (congrArg g.ring (a s)).trans (c _), fun φ => (d _).trans (b φ)⟩

instance : Preorder (Piece K Λ Y) where
  le := Piece.Maps id id
  le_refl _ := ⟨⟨.id _, .id _, fun _ => rfl, fun _ => rfl, id⟩, fun _ => rfl, fun _ => rfl⟩
  le_trans _ _ _ := Piece.Maps.trans

variable (K Λ Y) in
structure Atlas where
  pieces : Set (Piece K Λ Y)
  directed : DirectedOn (· ≤ ·) pieces
  mem (φ) : ∃ A : pieces, φ ∈ A.1.V

instance (𝒜 : Atlas K Λ Y) : IsDirectedOrder 𝒜.pieces := 𝒜.directed.isDirectedOrder
instance (𝒜 : Atlas K Λ Y) : Nonempty 𝒜.pieces := (𝒜.mem 0).nonempty

end

variable [Meets d P] {Y : Numbers E (d + 1)}

variable (P) in
def allConvex : Tests.Space P where
  Convex := { carrier := {D | IsConvex D}, zero_mem' := Divisors.unit_mem (zero_mem _), add_mem' := Divisors.add_mem, smul_mem' c _ := Divisors.smul_mem c.2 }
  sup_mem := Divisors.sup_mem

variable (P Y) in
structure Orders where
  val : P → Val E
  mem_units (u) : u ∈ units P ↔ ∃ φ, (val · φ) = u
  vol {Q} : IsPolytope Q → Y.num (.of Q ^ (d + 1)) = deg (cl (Q ∘ val) ^ (d + 1))
  big : ∃ D : P → ℝ, IsConvex D ∧ 0 < Tests.volume (D ⊔ 0)

variable (o : Orders P Y)

abbrev Piece.stage (A : Piece K Λ Y) : Stage K P where
  E := A.V
  X := A.X
  val p := (o.val p).comp A.V.subtype.toAddMonoidHom
  unit φ := (o.mem_units _).2 ⟨φ, rfl⟩
  vol q := by rw [A.X.vol_eq q, A.numbers, Numbers.comap_num, map_pow, Chow.map_of _ q.toric, o.vol (q.comp _)]; rfl

namespace Atlas
variable (𝒜 : Atlas K Λ Y) {D : P → ℝ} {s : ℕ → Λ}

variable {𝒜} in
abbrev stages (X : ℕ → 𝒜.pieces) (n : ℕ) : Stage K P := (X n).1.stage o

variable {𝒜 o} in
theorem near_mono {X X' : ℕ → 𝒜.pieces} (l : ∀ᶠ n in late, X n ≤ X' n) {Q} (q : Stage.Near (stages o X) D Q) : ∃ Q, Stage.Near (stages o X') D Q :=
  have ⟨_, h⟩ := Filter.skolem.1 (l.mono fun n ⟨f, _, e⟩ => (⟨f.exp, fun p => AddMonoidHom.ext fun φ => congrArg (o.val p) (e φ)⟩ :
    ∃ g, ∀ p, ((stages o X' n).val p).comp g = (stages o X n).val p))
  ⟨_, Bounded.id.near h q⟩

theorem exists_has {t : Set (P → ℝ)} (c : t.Countable) (sub : t ⊆ units P) :
    ∃ X : ℕ → 𝒜.pieces, ∀ X' : ℕ → 𝒜.pieces, (∀ᶠ n in late, X n ≤ X' n) → ∀ u ∈ t, ∀ᶠ n in late, (stages o X' n).Has u := by
  have := c.to_subtype
  choose φ e using fun u : t => (o.mem_units u).1 (sub u.2)
  choose A m using 𝒜.mem
  refine (exists_above fun u _ => A (φ u)).imp fun X a X' b u i => ?_
  filter_upwards [a ⟨u, i⟩, b] with n a b
  obtain ⟨f, -, k⟩ := a.trans b
  exact ⟨f.exp ⟨_, m _⟩, .trans (funext fun p => congrArg (o.val p) (k _)) (e ⟨u, i⟩)⟩

abbrev Seq := {X : ℕ → 𝒜.pieces // ∃ D Q, Stage.Near (stages o X) D Q ∧ 0 < Tests.volume (D ⊔ 0)}

theorem exists_seq (X : ℕ → 𝒜.pieces) : ∃ X' : 𝒜.Seq o, X ≤ X'.1 := by
  obtain ⟨D, c, pos⟩ := o.big
  obtain ⟨t, sub, count, near⟩ := exists_near (K := K) c
  obtain ⟨A, h⟩ := exists_has o 𝒜 count sub
  obtain ⟨B, a, b⟩ := exists_ge_ge A X
  exact ⟨⟨B, D, (near _ (h B (.of_forall a))).imp fun _ q => ⟨q, pos⟩⟩, b⟩

instance : Nonempty (𝒜.Seq o) := (exists_seq o 𝒜 (Classical.arbitrary _)).nonempty

instance : IsDirectedOrder (𝒜.Seq o) := ⟨fun A B => let ⟨X, a, b⟩ := exists_ge_ge A.1 B.1; (exists_seq o 𝒜 X).imp fun _ l => ⟨a.trans l, b.trans l⟩⟩

theorem eventually_has {t : Set (P → ℝ)} (c : t.Countable) (sub : t ⊆ units P) : ∀ᶠ X : 𝒜.Seq o in atTop, ∀ u ∈ t, ∀ᶠ n in late, (stages o X.1 n).Has u :=
  let ⟨A, h⟩ := exists_has o 𝒜 c sub; let ⟨B, l⟩ := exists_seq o 𝒜 A
  (eventually_ge_atTop B).mono fun X k => h X (.of_forall (l.trans k))

theorem eventually_near (c : IsConvex D) : ∀ᶠ X : 𝒜.Seq o in atTop, ∃ Q, Stage.Near (stages o X.1) D Q :=
  let ⟨_, sub, count, near⟩ := exists_near (K := K) c; (eventually_has o 𝒜 count sub).mono fun _ => near _

variable {o 𝒜}

abbrev Seq.tower (X : 𝒜.Seq o) : Tower K (d + 1) P := Stage.tower _ X.2

def Seq.iso (X : 𝒜.Seq o) : (ℕ → Λ) ≃+* X.tower.Ring := .piCongrRight fun n => (X.1 n).1.iso

theorem Seq.mem_sec {X X' : 𝒜.Seq o} {γ : Λ →+* Λ} {f F} (b : Bounded F) (val : ∀ p φ, o.val p (f φ) = o.val (F p) φ)
    (h : ∀ᶠ n in late, Piece.Maps γ f (X.1 n).1 (X'.1 n).1) (m : X.iso s ∈ X.tower.sec D) : X'.iso (γ ∘ s) ∈ X'.tower.sec (D <| F ·) :=
  b.mem_sec (by simp +contextual) (h.mono fun _ ⟨j, a, e⟩ => ⟨j, fun p => AddMonoidHom.ext fun φ => (congrArg (o.val p) (e φ)).trans (val ..), a _⟩) m

theorem Seq.mono {X X' : 𝒜.Seq o} (l : ∀ᶠ n in late, X.1 n ≤ X'.1 n) : X.iso s ∈ X.tower.sec D → X'.iso s ∈ X'.tower.sec D :=
  Seq.mem_sec (γ := .id Λ) (f := id) .id (fun _ _ => rfl) l

variable (o 𝒜) in
def sec (D : P → ℝ) : AddSubgroup (ℕ → Λ) := .ofSub {s | ∀ᶠ X : 𝒜.Seq o in atTop, X.iso s ∈ X.tower.sec D} ⟨0, .of_forall (by simp)⟩ fun s a t b =>
  (Eventually.and a b).mono fun X m => by rw [← sub_eq_add_neg, map_sub]; exact sub_mem m.1 m.2

theorem mem_sec : s ∈ sec o 𝒜 D ↔ ∀ᶠ X : 𝒜.Seq o in atTop, X.iso s ∈ X.tower.sec D := .rfl

theorem Seq.mem (X : 𝒜.Seq o) (m : X.iso s ∈ X.tower.sec D) : s ∈ sec o 𝒜 D := (eventually_ge_atTop X).mono fun _ l => Seq.mono (.of_forall l) m

theorem Seq.symm_mem (X : 𝒜.Seq o) {s} (m : s ∈ X.tower.sec D) : X.iso.symm s ∈ sec o 𝒜 D := X.mem (by rwa [RingEquiv.apply_symm_apply])

theorem map_mem {γ : Λ →+* Λ} {f F} (b : Bounded F) (val : ∀ p φ, o.val p (f φ) = o.val (F p) φ) (h : ∀ A : 𝒜.pieces, ∃ B : 𝒜.pieces, Piece.Maps γ f A.1 B.1)
    (m : s ∈ sec o 𝒜 D) : γ ∘ s ∈ sec o 𝒜 (D <| F ·) := by
  obtain ⟨X, m⟩ := (mem_sec.1 m).exists
  choose B h using h
  obtain ⟨X', l⟩ := exists_seq o 𝒜 (B ∘ X.1)
  refine X'.mem (Seq.mem_sec b val (.of_forall fun n => ?_) m)
  exact (h _).trans (l n)

variable (o 𝒜)

theorem const_mem (A : 𝒜.pieces) {Q} (q : IsPolytope Q) {s} (m : A.1.iso s ∈ A.1.X.𝒜 Q) : (fun _ => s) ∈ sec o 𝒜 (Q ∘ (A.1.stage o).val) := by
  obtain ⟨X, le⟩ := exists_seq o 𝒜 fun _ => A
  choose f a b using fun n => (le n : Piece.Maps ..)
  exact X.mem ((Tower.mem_sec (T := X.tower) (Bounded.id.near (S := fun _ => A.1.stage o) (S' := stages o X.1) (g := (f · |>.exp)) (Q := fun _ => Q)
    (.of_forall fun n p => AddMonoidHom.ext fun φ => congrArg (o.val p) (b n φ)) ⟨(A.1.stage o).convex q, fun _ => q, .of_eq (.of_forall fun _ => rfl)⟩)).2
      (.of_mem fun n => ((f n).mem_of_eq m (a n s).symm fun _ => rfl :)))

theorem eventually_mem {t : Set ((ℕ → Λ) × (P → ℝ))} (c : t.Countable) (h : ∀ p ∈ t, p.1 ∈ sec o 𝒜 p.2) :
    ∀ᶠ X : 𝒜.Seq o in atTop, ∀ p ∈ t, X.iso p.1 ∈ X.tower.sec p.2 := by
  have := c.to_subtype
  choose A m using fun p : t => (mem_sec.1 (h p p.2)).exists
  obtain ⟨B, a⟩ := exists_above (A · |>.1)
  obtain ⟨C, b⟩ := exists_seq o 𝒜 B
  exact (eventually_ge_atTop C).mono fun X l p i => Seq.mono ((a ⟨p, i⟩).mono fun n a => a.trans (b.trans l n)) (m ⟨p, i⟩)

def IsChart (U : P → ℝ) (y : Fin (d + 1 + 1) → Subring.center (ℕ → Λ)) : Prop := ∀ᶠ X : 𝒜.Seq o in atTop,
  ∃ (L : _) (x : ∀ n, _ → Cen (X.tower.X n)), X.tower.Near U L ∧ (∀ n, IsParams _ (L n) (x n)) ∧ ∀ i, X.iso (y i) = (Tower.scalar (x · i)).1

variable [Algebra ℚ K]

theorem exists_isChart (c : IsConvex D) : ∃ y, IsChart o 𝒜 D y := by
  obtain ⟨X, L, l⟩ := (eventually_near o 𝒜 c).exists
  choose x h _ using fun n => exists_params_sup (X.1 n).1.X (l.2 n) (l.2 n)
  simp only [sup_idem] at h
  choose y e using fun n i => (Subring.centerCongr (X.1 n).1.iso).surjective (x n i)
  refine ⟨fun i => ⟨(y · i), Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 (y n i).2 (s n)⟩, (eventually_ge_atTop X).mono fun X' le => ?_⟩
  choose f a b using fun n => (le n : Piece.Maps ..)
  have near := Bounded.id.near (S' := stages o X'.1) (g := (f · |>.exp)) (.of_forall fun n p => AddMonoidHom.ext fun φ => congrArg (o.val p) (b n φ)) l
  have params (n : ℕ) := (f n).isParams (y := fun i => Subring.centerCongr (X'.1 n).1.iso (y n i)) (l.2 n) (h n) fun i => by rw [← e]; exact (a n (y n i)).symm
  exact ⟨_, _, near, params, fun _ => rfl⟩

def filtration : Filtration (allConvex P) (d + 1) (ℕ → Λ) where
  sec := sec o 𝒜
  one l := mem_sec.2 (.of_forall fun _ => by rw [map_one]; exact one_mem_sec l)
  mul a b := ((mem_sec.1 a).and b).mono fun _ m => by rw [map_mul]; exact mul_mem_sec m.1 m.2
  X := 0
  mem := zero_mem (sec o 𝒜 0)
  IsChart := IsChart o 𝒜
  params l := by
    refine (exists_isChart o 𝒜 l).imp fun y h => ⟨h, fun i => Eventually.mono h fun X ⟨L, x, l, p, e⟩ => e i ▸ (Tower.mem_sec l).2 (.of_mem fun n => (p n).mem i),
      fun D q c _ m _ z => ?_⟩
    obtain ⟨X, ⟨L, x, l, p, e⟩, ⟨Q, q⟩, m⟩ := (Eventually.and h ((eventually_near o 𝒜 q).and (eventually_all.2 m))).exists
    have eq (c S) : X.iso (RamanujanBound.Koszul.d y c S) = RamanujanBound.Koszul.d (fun i => Tower.scalar (x · i)) (X.iso <| c ·) S :=
      map_koszul X.iso.toAddMonoidHom (fun i s => (map_mul X.iso (y i).1 s).trans (congrArg (· * _) (e i))) c S
    obtain ⟨b, m, k⟩ := Tower.koszul p l q m (funext fun S => by rw [← eq, z, zero_smul]; exact map_zero X.iso)
    exact ⟨(X.iso.symm <| b ·), 0, (X.symm_mem <| m ·), fun _ => zero_mem _, funext fun S => X.iso.injective <| by
      rw [smul_zero, add_zero, eq]; simp only [RingEquiv.apply_symm_apply]; exact congrFun k S⟩
  skoda u v m := by
    obtain ⟨X, m, u, v⟩ := ((mem_sec.1 m).and ((eventually_near o 𝒜 u).and (eventually_near o 𝒜 v))).exists
    obtain ⟨a, p, b, q, f, -, e⟩ := X.tower.whole.skoda u v m
    rw [show X.tower.whole.X = 0 from rfl, zero_smul, add_zero] at e
    exact ⟨_, X.symm_mem p, _, X.symm_mem q, 0, zero_mem _, by rw [smul_zero, add_zero, ← map_add, e, RingEquiv.symm_apply_apply]⟩

end Atlas
end
end FormsAsCovers.Cover.Model
