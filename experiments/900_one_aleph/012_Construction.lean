namespace OneAleph.Construction
variable {J : Type}
abbrev V (J : Type) := J → Nat
inductive Gen (A : V J → Prop) : V J → Prop where
  | gen {v} : A v → Gen A v
  | zero : Gen A (fun _ => 0)
  | one : Gen A (fun _ => 1)
  | add {x y} : Gen A x → Gen A y → Gen A (fun i => x i + y i)
  | mul {x y} : Gen A x → Gen A y → Gen A (fun i => x i * y i)

theorem substitute {A B : V J → Prop} (h : ∀ x, A x → Gen B x)
    {v} (g : Gen A v) : Gen B v := by
  induction g with
  | gen a => exact h _ a
  | zero => exact .zero
  | one => exact .one
  | add _ _ u v => exact .add u v
  | mul _ _ u v => exact .mul u v

def cap (r a : Nat) := min (r+1) a

theorem exactTarget (r a : Nat) : cap r a = r ↔ a = r := by
  unfold cap
  omega

theorem capAdd (r a b : Nat) :
    cap r (cap r a + cap r b) = cap r (a+b) := by
  unfold cap
  omega

theorem capLeft (r a b : Nat) : cap r (cap r a * b) = cap r (a*b) := by
  cases b with
  | zero => simp
  | succ b =>
    by_cases h : a ≤ r+1
    · have e : cap r a = a := by unfold cap; omega
      rw [e]
    · have e : cap r a = r+1 := by unfold cap; omega
      rw [e,Nat.mul_succ,Nat.mul_succ]
      unfold cap
      omega

theorem capMul (r a b : Nat) :
    cap r (cap r a * cap r b) = cap r (a*b) := by
  rw [capLeft,Nat.mul_comm,capLeft,Nat.mul_comm]

inductive Sat (A : V J → Prop) (r : V J) : V J → Prop where
  | gen {v} : A v → Sat A r (fun i => cap (r i) (v i))
  | zero : Sat A r (fun _ => 0)
  | one : Sat A r (fun _ => 1)
  | add {x y} : Sat A r x → Sat A r y → Sat A r (fun i => cap (r i) (x i + y i))
  | mul {x y} : Sat A r x → Sat A r y → Sat A r (fun i => cap (r i) (x i * y i))

theorem capOne (r : Nat) : cap r 1 = 1 := by unfold cap; omega
#print axioms capOne

theorem forward {A : V J → Prop} (r : V J) {v} (g : Gen A v) :
    Sat A r (fun i => cap (r i) (v i)) := by
  induction g with
  | gen a => exact .gen a
  | zero => exact .zero
  | one => simp only [capOne]; exact .one
  | add _ _ u v => simpa only [capAdd] using Sat.add u v
  | mul _ _ u v => simpa only [capMul] using Sat.mul u v

theorem backward {A : V J → Prop} {r v} (g : Sat A r v) :
    ∃ w, Gen A w ∧ ∀ i, cap (r i) (w i) = v i := by
  induction g with
  | gen a => exact ⟨_,.gen a,fun _ => rfl⟩
  | zero => exact ⟨_,.zero,fun _ => rfl⟩
  | one => exact ⟨_,.one,fun _ => capOne _⟩
  | add _ _ u v =>
    obtain ⟨x,hx,ex⟩ := u
    obtain ⟨y,hy,ey⟩ := v
    exact ⟨_,.add hx hy,fun i => by simp only [← ex i,← ey i,capAdd]⟩
  | mul _ _ u v =>
    obtain ⟨x,hx,ex⟩ := u
    obtain ⟨y,hy,ey⟩ := v
    exact ⟨_,.mul hx hy,fun i => by simp only [← ex i,← ey i,capMul]⟩

theorem saturation (A : V J → Prop) (r : V J) : Gen A r ↔ Sat A r r := by
  constructor
  · intro g
    have e : (fun i => cap (r i) (r i)) = r := funext fun _ => (exactTarget _ _).mpr rfl
    exact Eq.mp (congrArg (Sat A r) e) (forward r g)
  · intro g
    obtain ⟨w,h,e⟩ := backward g
    have eq : w = r := funext fun i => (exactTarget _ _).mp (e i)
    exact eq ▸ h

def Hit (w : V J) (f : J → Prop) := ∃ i, w i ≠ 0 ∧ f i
def Recover (A : V J → Prop) (r : V J) :=
  ∀ f g, (∀ w, A w → (Hit w f ↔ Hit w g)) → (Hit r f ↔ Hit r g)
def Covered (A : V J → Prop) (r : V J) :=
  ∀ i, r i ≠ 0 → ∃ w, A w ∧ w i ≠ 0 ∧ ∀ j, w j ≠ 0 → r j ≠ 0

theorem hitTransfer {A : V J → Prop} {r} (c : Covered A r) {f g}
    (h : ∀ w, A w → Hit w f → Hit w g) : Hit r f → Hit r g := by
  rintro ⟨i,t,u⟩
  obtain ⟨w,a,b,d⟩ := c i t
  obtain ⟨j,k,l⟩ := h w a ⟨i,b,u⟩
  exact ⟨j,d j k,l⟩

theorem unionCriterion (A : V J → Prop) (r : V J) : Recover A r ↔ Covered A r := by
  classical
  constructor
  · intro recov i hi
    apply Classical.byContradiction
    intro bad
    have e := recov (fun j => r j = 0) (fun j => r j = 0 ∨ j = i)
    have k : ∀ w, A w → (Hit w (fun j => r j = 0) ↔ Hit w (fun j => r j = 0 ∨ j = i)) := by
      intro w a
      constructor
      · rintro ⟨j,h,g⟩
        exact ⟨j,h,.inl g⟩
      · rintro ⟨j,h,g|rfl⟩
        · exact ⟨j,h,g⟩
        · exact Classical.byContradiction fun u =>
            bad ⟨w,a,h,fun j hj z => u ⟨j,hj,z⟩⟩
    obtain ⟨_,a,b⟩ := (e k).mpr ⟨i,hi,.inr rfl⟩
    exact a b
  · intro c _ _ h
    exact ⟨hitTransfer c fun w a => (h w a).mp,hitTransfer c fun w a => (h w a).mpr⟩

theorem invisible {A : V J → Prop} {i j : J}
    (h : ∀ w, A w → w i = w j) {v} (g : Gen A v) : v i = v j := by
  induction g with
  | gen a => exact h _ a
  | zero | one => rfl
  | add _ _ x y => simp only [x,y]
  | mul _ _ x y => simp only [x,y]

theorem emptyFailure (A : V Bool → Prop)
    (h : ∀ w, A w → Recover (fun _ => False) w) :
    ¬ Gen A (fun b => if b then 2 else 1) := by
  intro g
  have z : ∀ w, A w → ∀ i, w i = 0 := by
    intro w a i
    exact Classical.byContradiction fun t => by
      obtain ⟨_,f,_⟩ := (unionCriterion _ _).mp (h w a) i t
      exact f
  have e := invisible (i:=false) (j:=true)
    (fun w a => (z w a false).trans (z w a true).symm) g
  exact absurd e (by decide)

def EvenFamily (w : V J) := ∀ i, w i % 2 = 0

theorem parity {v : V J} (g : Gen EvenFamily v) (i j : J) : v i % 2 = v j % 2 := by
  induction g with
  | gen a => exact (a i).trans (a j).symm
  | zero | one => rfl
  | add _ _ x y => exact (Nat.add_mod _ _ 2).trans ((congrArg (fun z => z % 2) (congr (congrArg Nat.add x) y)).trans (Nat.add_mod _ _ 2).symm)
  | mul _ _ x y => exact (Nat.mul_mod _ _ 2).trans ((congrArg (fun z => z % 2) (congr (congrArg Nat.mul x) y)).trans (Nat.mul_mod _ _ 2).symm)

theorem noUnitVector : ¬ Gen EvenFamily (fun i : Fin 3 => if i = 1 then 1 else 0) :=
  fun h => absurd (parity h 0 1) (by decide)

#print axioms substitute
#print axioms exactTarget
#print axioms capAdd
#print axioms capLeft
#print axioms capMul
#print axioms forward
#print axioms backward
#print axioms saturation
#print axioms hitTransfer
#print axioms unionCriterion
#print axioms invisible
#print axioms emptyFailure
#print axioms parity
#print axioms noUnitVector

def UnionOf (A : V J → Prop) (S : J → Prop) :=
  ∀ i, S i → ∃ w, A w ∧ w i ≠ 0 ∧ ∀ j, w j ≠ 0 → S j

inductive Meet (A : V J → Prop) : (J → Prop) → Prop where
  | leaf {S} : UnionOf A S → Meet A S
  | both {S T} : Meet A S → Meet A T → Meet A (fun i => S i ∧ T i)

variable {A : V J → Prop} {S T : J → Prop}

theorem transport (h : Meet A S) (e : ∀ i, S i ↔ T i) : Meet A T :=
  (funext fun i => propext (e i) : S = T) ▸ h

theorem unionLeaf (h : UnionOf A S) (g : Meet A T) :
    Meet A (fun i => S i ∨ T i) := by
  induction g with
  | leaf u =>
    apply Meet.leaf
    rintro i (a|a)
    · obtain ⟨w,b,c,d⟩ := h i a
      exact ⟨w,b,c,fun j z => Or.inl (d j z)⟩
    · obtain ⟨w,b,c,d⟩ := u i a
      exact ⟨w,b,c,fun j z => Or.inr (d j z)⟩
  | both _ _ x y =>
    apply transport (.both x y)
    intro i
    exact or_and_left.symm

theorem unionMeet (h : Meet A S) (g : Meet A T) :
    Meet A (fun i => S i ∨ T i) := by
  induction h with
  | leaf u => exact unionLeaf u g
  | both _ _ x y =>
    apply transport (.both x y)
    intro i
    exact and_or_right.symm

def Offset (A : V J → Prop) (v : V J) :=
  ∃ c : Nat, (∀ i, c ≤ v i) ∧ Meet A (fun i => c < v i)

theorem constantOffset (A : V J → Prop) (c : Nat) : Offset A (fun _ => c) :=
  ⟨c,fun _ => Nat.le_refl _,.leaf fun _ h => (Nat.lt_irrefl c h).elim⟩

theorem necessary {v} (h : Gen (Recover A) v) : Offset A v := by
  induction h with
  | gen g =>
    refine ⟨0,fun _ => Nat.zero_le _,.leaf ?_⟩
    intro i hi
    obtain ⟨w,a,b,c⟩ := (unionCriterion _ _).mp g i (Nat.ne_of_gt hi)
    exact ⟨w,a,b,fun j d => Nat.pos_of_ne_zero (c j d)⟩
  | zero => exact constantOffset A 0
  | one => exact constantOffset A 1
  | add _ _ x y =>
    obtain ⟨a,p,u⟩ := x
    obtain ⟨b,q,v⟩ := y
    refine ⟨a+b,fun i => Nat.add_le_add (p i) (q i),transport (unionMeet u v) ?_⟩
    intro i
    have := p i
    have := q i
    dsimp only
    omega
  | @mul f g _ _ x y =>
    obtain ⟨a,p,u⟩ := x
    obtain ⟨b,q,v⟩ := y
    refine ⟨a*b,fun i => Nat.mul_le_mul (p i) (q i),?_⟩
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        exact transport (.both u v) fun i => by simp [Nat.mul_eq_zero, not_or, Nat.pos_iff_ne_zero]
      · apply transport u
        intro i
        have hg : 0 < g i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hb) (q i)
        simp [Nat.mul_eq_zero,Nat.pos_iff_ne_zero,Nat.ne_of_gt hg]
    · by_cases hb : b = 0
      · subst b
        apply transport v
        intro i
        have hf : 0 < f i := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) (p i)
        simp [Nat.mul_eq_zero,Nat.pos_iff_ne_zero,Nat.ne_of_gt hf]
      · apply transport (unionMeet u v)
        intro i
        constructor
        · rintro (l|l)
          · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right l (Nat.pos_of_ne_zero hb))
              (Nat.mul_le_mul_left _ (q i))
          · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (Nat.pos_of_ne_zero ha))
              (Nat.mul_le_mul_right _ (p i))
        · intro lt
          have e := p i
          have d := q i
          by_cases h : a = f i
          · by_cases k : b = g i
            · rw [h,k] at lt
              exact (Nat.lt_irrefl _ lt).elim
            · exact Or.inr (by omega)
          · exact Or.inl (by omega)

theorem realizeMeet (h : Meet A S) (v : V J) (e : ∀ i, S i ↔ v i ≠ 0) :
    Gen (Recover A) v := by
  classical
  induction h generalizing v with
  | leaf u =>
    apply Gen.gen
    apply (unionCriterion _ _).mpr
    intro i hi
    obtain ⟨w,a,b,c⟩ := u i ((e i).mpr hi)
    exact ⟨w,a,b,fun j d => (e j).mp (c j d)⟩
  | @both P Q _ _ x y =>
    let f := fun i => if P i then (if Q i then v i else 1) else 0
    let g := fun i => if Q i then 1 else 0
    have a := x f (by
      intro i
      have k := e i
      by_cases p : P i <;> by_cases q : Q i <;> simp_all [f])
    have b := y g (by intro i; simp [g])
    have z : (fun i => f i * g i) = v := by
      funext i
      have k := e i
      by_cases p : P i <;> by_cases q : Q i <;> simp_all [f,g]
    exact z ▸ Gen.mul a b

theorem numeral (A : V J → Prop) (c : Nat) : Gen A (fun _ => c) := by
  induction c with
  | zero => exact .zero
  | succ _ ih => exact .add ih .one

theorem repair (A : V J → Prop) (v : V J) : Gen (Recover A) v ↔ Offset A v := by
  refine ⟨necessary,?_⟩
  rintro ⟨c,h,m⟩
  have r := realizeMeet m (fun i => v i - c) (by intro i; omega)
  have e : (fun i => c + (v i - c)) = v := by funext i; have := h i; omega
  exact e ▸ Gen.add (numeral _ c) r

#print axioms transport
#print axioms unionLeaf
#print axioms unionMeet
#print axioms constantOffset
#print axioms necessary
#print axioms realizeMeet
#print axioms numeral
#print axioms repair
end OneAleph.Construction
