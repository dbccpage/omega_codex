import Recovery.Minimal

/-! FL142. A sequence formulation of the well-quasi-order criterion.
Minimality uses antisymmetry. No countability condition on the carrier. -/
namespace Recovered.Budgets
variable {P : Type} [LE P]

def WQO (P : Type) [LE P] := ∀ f : Nat → P, ∃ i j, i < j ∧ f i ≤ f j

def Covers (U B : P → Prop) :=
  Sub B U ∧ ∀ x, U x → ∃ b, B b ∧ b ≤ x

def IsMinimum (U : P → Prop) (b : P) := U b ∧ ∀ x, U x → x ≤ b → b = x

theorem finite_cover (w : WQO P) (U : P → Prop) :
    ∃ L : List P, Covers U (fun x => x ∈ L) := by
  classical
  apply Classical.byContradiction
  intro bad
  let L := {l : List P // ∀ x ∈ l, U x}
  have next (l : L) : ∃ y, U y ∧ ∀ x ∈ l.val, ¬ x ≤ y := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨l.val, l.property, fun y hy => ?_⟩
    exact Classical.byContradiction fun m => no ⟨y,hy,fun x hx xy => m ⟨x,hx,xy⟩⟩
  obtain ⟨pick,hp⟩ := Classical.axiomOfChoice next
  let push : L → L := fun l => ⟨pick l :: l.val, List.forall_mem_cons.mpr ⟨(hp l).1,l.property⟩⟩
  let seq := Nat.rec (motive := fun _ => L) ⟨[],by simp⟩ (fun _ l => push l)
  have earlier (i j : Nat) (h : i < j) : pick (seq i) ∈ (seq j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      change pick (seq i) ∈ pick (seq j) :: (seq j).val
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
      · simp
      · exact List.mem_cons_of_mem _ (ih lt)
  obtain ⟨i,j,lt,le⟩ := w (fun n => pick (seq n))
  exact (hp (seq j)).2 _ (earlier i j lt) le

variable [Std.IsPartialOrder P]

theorem finite_basis (w : WQO P) (U : P → Prop) :
    Covers U (IsMinimum U) ∧ ∃ l : List P, ∀ b, IsMinimum U b → b ∈ l := by
  obtain ⟨l, c⟩ := finite_cover w U
  obtain ⟨B, sub, m⟩ := shrink l (Covers U) _ (fun _ => id) c
  have minimal (b) (hb : B b) : IsMinimum U b := by
    refine ⟨m.1.1 b hb, fun x hx xb => ?_⟩
    obtain ⟨a, ha, ax⟩ := m.1.2 x hx
    by_cases e : a = b
    · subst a
      exact Std.le_antisymm ax xb
    have smaller : Covers U (fun y => B y ∧ y ≠ b) := by
      refine ⟨fun y hy => m.1.1 y hy.1, fun y hy => ?_⟩
      obtain ⟨d, hd, dy⟩ := m.1.2 y hy
      by_cases eq : d = b
      · subst d
        exact ⟨a, ⟨ha,e⟩, Std.le_trans ax (Std.le_trans xb dy)⟩
      · exact ⟨d, ⟨hd,eq⟩, dy⟩
    exact absurd rfl (m.2 _ (fun _ h => h.1) smaller b hb).2
  refine ⟨⟨fun _ h => h.1, fun x hx => ?_⟩, l, fun b hb => ?_⟩
  · obtain ⟨b, hb, le⟩ := m.1.2 x hx
    exact ⟨b, minimal b hb, le⟩
  · obtain ⟨x, hx, le⟩ := c.2 b hb.1
    rw [hb.2 x (c.1 x hx) le]
    exact hx

theorem wqo_iff :
    WQO P ↔ ∀ U : P → Prop, (∀ x y, U x → x ≤ y → U y) →
      Covers U (IsMinimum U) ∧ ∃ l : List P, ∀ b, IsMinimum U b → b ∈ l := by
  refine ⟨fun h u _ => finite_basis h u, ?_⟩
  intro basis f
  let U := fun x => ∃ i, f i ≤ x
  obtain ⟨cov, l, fin⟩ := basis U (by
    rintro x y ⟨i,hi⟩ le
    exact ⟨i, Std.le_trans hi le⟩)
  have bound (s : List P) : ∃ n, ∀ b ∈ s, U b → ∃ i, i < n ∧ f i ≤ b := by
    induction s with
    | nil => exact ⟨0, by simp⟩
    | cons a s ih =>
      obtain ⟨n,hn⟩ := ih
      by_cases h : U a
      · obtain ⟨i,hi⟩ := h
        refine ⟨n+i+1, fun b hb ub => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hs
        · exact ⟨i, by omega, hi⟩
        obtain ⟨j,lt,le⟩ := hn b hs ub
        exact ⟨j, by omega, le⟩
      · exact ⟨n,List.forall_mem_cons.mpr ⟨fun u => absurd u h,hn⟩⟩
  obtain ⟨n,hn⟩ := bound l
  obtain ⟨b,hb,le⟩ := cov.2 (f n) ⟨n,Std.le_refl _⟩
  obtain ⟨i,lt,hi⟩ := hn b (fin b hb) hb.1
  exact ⟨i,n,lt,Std.le_trans hi le⟩

end Recovered.Budgets
