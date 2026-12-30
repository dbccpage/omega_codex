import Recovery.Minimal

/-! FL129, FL157 and FL130/142. Index restrictions separately even when they coincide. -/
namespace Recovered.Support
variable {I H : Type} (E : H → Prop) (R : I → H → Prop) (φ : H → Prop)

def Model (s : I → Prop) (h : H) := E h ∧ ∀ i, s i → R i h
def Entails (s : I → Prop) := ∀ h, Model E R s h → φ h

/-- The extra index is the restriction ¬φ. Keeping it separate prevents aliasing. -/
def Bad (s : I → Prop) (star : Prop) :=
  ¬ ∃ h, Model E R s h ∧ (star → ¬ φ h)

def Projected (s : I → Prop) :=
  ∃ star, Bad E R φ s star ∧
    ∀ t bit, Sub t s → (bit → star) → Bad E R φ t bit → Sub s t ∧ (star → bit)

theorem bad_iff (s : I → Prop) : Bad E R φ s True ↔ Entails E R φ s :=
  ⟨fun b h m => Classical.byContradiction fun n => b ⟨h, m, fun _ => n⟩,
   fun e ⟨h, m, n⟩ => n trivial (e h m)⟩

theorem projected_entails {s} : Projected E R φ s → Entails E R φ s := by
  rintro ⟨star, b, _⟩ h m
  exact Classical.byContradiction fun n => b ⟨h, m, fun _ => n⟩

theorem support_projects {s} (h : Minimal (Entails E R φ) s) : Projected E R φ s := by
  let star := ∃ x, Model E R s x
  refine ⟨star, fun ⟨x, m, n⟩ => n ⟨x, m⟩ (h.1 x m), ?_⟩
  intro t bit ts _ bad
  refine ⟨h.2 t ts (fun x m => Classical.byContradiction fun n =>
    bad ⟨x, m, fun _ => n⟩), ?_⟩
  rintro ⟨x, m⟩
  exact Classical.byContradiction fun n =>
    bad ⟨x, ⟨m.1, fun i hi => m.2 i (ts i hi)⟩, fun b => (n b).elim⟩

theorem support_iff_min_projected (xs : List I) (all : ∀ i, i ∈ xs) (s : I → Prop) :
    Minimal (Entails E R φ) s ↔ Minimal (Projected E R φ) s := by
  constructor
  · exact fun h => ⟨support_projects E R φ h, fun t ts p =>
      h.2 t ts (projected_entails E R φ p)⟩
  · intro h
    refine ⟨projected_entails E R φ h.1, ?_⟩
    intro t ts ht
    obtain ⟨u, ut, m⟩ := shrink xs _ t (fun i _ => all i) ht
    have su := h.2 u (fun i hi => ts i (ut i hi)) (support_projects E R φ m)
    exact fun i hi => ut i (su i hi)

theorem indispensable (xs : List I) (all : ∀ i, i ∈ xs)
    (full : Entails E R φ (fun _ => True)) (i : I) :
    (∃ s, Minimal (Entails E R φ) s) ∧
    ((∀ s, Minimal (Entails E R φ) s → s i) ↔ ¬ Entails E R φ (fun j => j ≠ i)) := by
  obtain ⟨s, _, m⟩ := shrink xs _ _ (fun j _ => all j) full
  refine ⟨⟨s, m⟩, ?_, ?_⟩
  · intro h e
    obtain ⟨t, sub, mt⟩ := shrink xs _ _ (fun j _ => all j) e
    exact sub i (h t mt) rfl
  · intro n t mt
    exact Classical.byContradiction fun nt => n fun x mx =>
      mt.1 x ⟨mx.1, fun j hj => mx.2 j (fun eq => nt (eq ▸ hj))⟩

/-- The ordinary inconsistent pair {p, ¬p} projects unchanged, although {p} suffices. -/
theorem projection_needs_minimizing :
    let e := fun _ : Bool => True
    let r := fun i h : Bool => h = i
    let p := fun h : Bool => h = true
    Projected e r p (fun _ => True) ∧ ¬ Minimal (Entails e r p) (fun _ => True) := by
  intro e r p
  constructor
  · refine ⟨False, fun ⟨h, m, _⟩ => Bool.false_ne_true
      ((m.2 false trivial).symm.trans (m.2 true trivial)), ?_⟩
    intro t bit _ off bad
    refine ⟨?_, False.elim⟩
    intro i _
    apply Classical.byContradiction
    intro n
    apply bad
    refine ⟨!i, ⟨trivial, fun j hj => ?_⟩, fun b => (off b).elim⟩
    have : j ≠ i := fun eq => n (eq ▸ hj)
    change (!i) = j
    cases i <;> cases j <;> simp_all
  · intro m
    exact Bool.false_ne_true (m.2 (fun j => j = true) (fun _ _ => trivial)
      (fun _ h => h.2 true rfl) false trivial)

section Budgets
variable {P : Type} [LE P] [Std.IsPreorder P] (cost : H → P)

def Possible (b : P) := ∃ h, φ h ∧ cost h ≤ b
def Forced (b : P) := Possible φ cost b ∧ ¬ Possible (fun h => ¬ φ h) cost b

theorem possible_up {a b} (ab : a ≤ b) : Possible φ cost a → Possible φ cost b :=
  fun ⟨h, yes, ha⟩ => ⟨h, yes, Std.le_trans ha ab⟩

omit [Std.IsPreorder P] in
theorem regions (b : P) :
    let yes := Possible φ cost b
    let no := Possible (fun h => ¬ φ h) cost b
    (¬ yes ∧ ¬ no) ∨ Forced φ cost b ∨ (no ∧ ¬ yes) ∨ (yes ∧ no) := by
  unfold Forced
  grind

theorem forced_convex {a b c} (ab : a ≤ b) (bc : b ≤ c)
    (ha : Forced φ cost a) (hc : Forced φ cost c) : Forced φ cost b :=
  ⟨possible_up φ cost ab ha.1, fun n => hc.2 (possible_up _ cost bc n)⟩

theorem ambiguous_above {a b c} (ac : a ≤ c) (bc : b ≤ c)
    (ha : Possible φ cost a) (hb : Possible (fun h => ¬ φ h) cost b) :
    Possible φ cost c ∧ Possible (fun h => ¬ φ h) cost c :=
  ⟨possible_up _ cost ac ha, possible_up _ cost bc hb⟩

end Budgets
end Recovered.Support
