namespace OneAleph.Reports
variable {X Y Z A O : Type}

def Retains (p : X → Y) (q : X → Z) := ∀ x y, p x = p y → q x = q y

theorem joint (r : X → O) (p : X → Y) (q : X → Z) :
    Retains r (fun x => (p x, q x)) ↔ Retains r p ∧ Retains r q := by
  constructor
  · intro h
    exact ⟨fun x y e => congrArg Prod.fst (h x y e),
           fun x y e => congrArg Prod.snd (h x y e)⟩
  · rintro ⟨a,b⟩ x y e
    exact Prod.ext (a x y e) (b x y e)

theorem realized (p : X → Y) (q : X → Z) :
    Retains p q ↔ ∀ y, (∃ x, p x = y) →
      ∃ z, (∀ x, p x = y → q x = z) ∧
        ∀ w, (∀ x, p x = y → q x = w) → w = z := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact ⟨q x, fun u e => h u x e, fun _ hw => (hw x rfl).symm⟩
  · intro h x y e
    obtain ⟨_,g,_⟩ := h (p y) ⟨y,rfl⟩
    exact (g x e).trans (g y rfl).symm

theorem total (p : X → Y) (q : X → Z) :
    (∃ d : Y → Z, ∀ x, d (p x) = q x) ↔
    Retains p q ∧ ((∀ y, ∃ x, p x = y) ∨ Nonempty Z) := by
  classical
  constructor
  · rintro ⟨d,h⟩
    refine ⟨fun x y e => (h x).symm.trans ((congrArg d e).trans (h y)), ?_⟩
    by_cases g : Nonempty Z
    · exact Or.inr g
    · exact Or.inl fun y => (g ⟨d y⟩).elim
  · rintro ⟨h,h'⟩
    have g : ∀ y, ∃ z, ∀ x, p x = y → q x = z := by
      intro y
      by_cases e : ∃ x, p x = y
      · obtain ⟨z,hz,_⟩ := (realized p q).mp h y e
        exact ⟨z,hz⟩
      · obtain ⟨z⟩ := h'.resolve_left fun s => e (s y)
        exact ⟨z,fun x hx => (e ⟨x,hx⟩).elim⟩
    exact ⟨fun y => Classical.choose (g y),
      fun x => (Classical.choose_spec (g (p x)) x rfl).symm⟩

theorem binary [DecidableEq X] (p : X → Y) :
    (∀ q : X → Bool, Retains p q) ↔ ∀ x y, p x = p y → x = y := by
  constructor
  · intro h x y e
    have g := h (fun u => decide (x = u)) x y e
    simpa using g
  · intro h q x y e
    exact congrArg q (h x y e)

def run (step : X → A → X) (x : X) (w : List A) := w.foldl step x
def Future (step : X → A → X) (q : X → O) (x y : X) :=
  ∀ w, q (run step x w) = q (run step y w)

theorem largest (step : X → A → X) (q : X → O) (R : X → X → Prop)
    (out : ∀ x y, R x y → q x = q y)
    (stable : ∀ x y, R x y → ∀ a, R (step x a) (step y a)) :
    ∀ x y, R x y → Future step q x y := by
  intro x y h w
  induction w generalizing x y with
  | nil => exact out x y h
  | cons a w ih => exact ih _ _ (stable x y h a)

theorem stableFuture (step : X → A → X) (q : X → O) (x y : X)
    (h : Future step q x y) (a : A) : Future step q (step x a) (step y a) :=
  fun w => h (a :: w)

theorem criterion (step : X → A → X) (p : X → Y) :
    (∀ x y, p x = p y → Future step p x y) ↔
    ∀ x y, p x = p y → ∀ a, p (step x a) = p (step y a) :=
  ⟨fun h x y e a => h x y e [a],
   largest step p (fun x y => p x = p y) (fun _ _ e => e)⟩

theorem mergeFeasible (step : X → A → X) (q : X → O) (M : X → X → Prop) :
    (∃ R : X → X → Prop, Equivalence R ∧ (∀ x y, M x y → R x y) ∧
      (∀ x y, R x y → q x = q y) ∧
      (∀ x y, R x y → ∀ a, R (step x a) (step y a))) ↔
    ∀ x y, M x y → Future step q x y := by
  constructor
  · rintro ⟨R,_,m,o,s⟩ x y e
    exact largest step q R o s x y (m x y e)
  · intro h
    exact ⟨Future step q, ⟨fun _ _ => rfl, fun g w => (g w).symm,
      fun g k w => (g w).trans (k w)⟩,h,fun _ _ e => e [],stableFuture step q⟩

#print axioms joint
#print axioms realized
#print axioms total
#print axioms binary
#print axioms largest
#print axioms stableFuture
#print axioms criterion
#print axioms mergeFeasible

def Same (D : A → X → O) (s : List A) (x y : X) :=
  ∀ a, a ∈ s → D a x = D a y
def Recovers (D : A → X → O) (s : List A) (a : A) :=
  ∀ x y, Same D s x y → D a x = D a y

theorem adjoin (D : A → X → O) (s : List A) (a : A) :
    Recovers D s a ↔ ∀ x y, Same D s x y ↔ Same D (a::s) x y := by
  constructor
  · intro h x y
    constructor
    · intro e b hb
      rcases List.mem_cons.mp hb with rfl | h'
      · exact h x y e
      · exact e _ h'
    · exact fun e b hb => e b (List.mem_cons_of_mem _ hb)
  · intro h x y e
    exact (h x y).mp e a (by simp)

theorem collapseCriterion (D : A → X → O) (build : List A → A → Prop)
    (law : ∀ s a, build s a ↔ ∀ b, build s b ↔ build (a::s) b) :
    (∀ s t, (∀ x y, Same D s x y ↔ Same D t x y) ↔
      (∀ b, build s b ↔ build t b)) ↔ (∀ s a, Recovers D s a ↔ build s a) := by
  constructor
  · intro h s a
    exact (adjoin D s a).trans ((h s (a::s)).trans (law s a).symm)
  · intro h s t
    constructor
    · intro e a
      rw [← h, ← h]
      exact ⟨fun g x y z => g x y ((e x y).mpr z),fun g x y z => g x y ((e x y).mp z)⟩
    · intro e x y
      have r : ∀ a, Recovers D s a ↔ Recovers D t a :=
        fun a => (h s a).trans ((e a).trans (h t a).symm)
      exact ⟨fun g a ha => (r a).mpr (fun _ _ z => z a ha) x y g,
        fun g a ha => (r a).mp (fun _ _ z => z a ha) x y g⟩

#print axioms adjoin
#print axioms collapseCriterion
end OneAleph.Reports
