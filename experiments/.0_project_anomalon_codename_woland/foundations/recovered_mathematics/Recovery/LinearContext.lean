/-! C11-031 and C12-046. Scalar measurements on the difference space ker A.
A row is linear for the operation x − t • v. Rank counts independent output
pivots, so no choice of basis for the state space is needed. -/
namespace Recovered.LinearContext

variable {V K : Type} [Lean.Grind.Field K] (sub : V → K → V → V)

structure Row where
  val : V → K
  linear : ∀ x t v, val (sub x t v) = val x - t * val v

variable {sub}

def ZeroOn (rows : List (Row sub)) (x : V) := ∀ r ∈ rows, r.val x = 0
def Enough (W : V → Prop) (Q C : List (Row sub)) :=
  ∀ x, W x → ZeroOn C x → ZeroOn Q x

/-- Pivot definition of dim Q(W). Restricting to a nonzero coordinate's
kernel removes exactly one output direction. -/
inductive Rank (Q : List (Row sub)) : (V → Prop) → Nat → Prop
  | zero {W} (trivial : ∀ x, W x → ZeroOn Q x) : Rank Q W 0
  | pivot {W n} (q) (mem : q ∈ Q) (v) (hv : W v) (nz : q.val v ≠ 0)
      (tail : Rank Q (fun x => W x ∧ q.val x = 0) n) : Rank Q W (n+1)

theorem rank_exists (W : V → Prop) (Q : List (Row sub)) : ∃ n, Rank Q W n := by
  suffices ∀ L : List (Row sub), ∀ U : V → Prop, Enough U Q L →
      (∀ r ∈ L, r ∈ Q) → ∃ n, Rank Q U n from
    this Q W (fun _ _ => id) (fun _ => id)
  intro L
  induction L with
  | nil => exact fun _ e _ => ⟨0, .zero (fun x hx => e x hx (by simp [ZeroOn]))⟩
  | cons q L ih =>
    intro U e incl
    have aux (x) (hx : U x) (hz : q.val x = 0) (h : ZeroOn L x) : ZeroOn Q x :=
      e x hx (List.forall_mem_cons.mpr ⟨hz,h⟩)
    have inside := fun r (hr : r ∈ L) => incl r (List.mem_cons_of_mem q hr)
    by_cases h : ∃ v, U v ∧ q.val v ≠ 0
    · obtain ⟨v, hv, nz⟩ := h
      obtain ⟨n, tail⟩ := ih (fun x => U x ∧ q.val x = 0)
        (fun x hx => aux x hx.1 hx.2) inside
      exact ⟨_, .pivot q (incl q (by simp)) v hv nz tail⟩
    · exact ih U (fun x hx => aux x hx (Classical.byContradiction fun n => h ⟨x,hx,n⟩)) inside

def eliminate (c : Row sub) (v : V) (r : Row sub) : Row sub where
  val x := r.val x - c.val x / c.val v * r.val v
  linear x t y := by rw [r.linear, c.linear]; grind

theorem lower {W : V → Prop} {Q : List (Row sub)} {n} (rank : Rank Q W n)
    (closed : ∀ x t v, W x → W v → W (sub x t v))
    (C : List (Row sub)) (suff : Enough W Q C) : n ≤ C.length := by
  classical
  induction rank generalizing C with
  | zero => exact Nat.zero_le _
  | @pivot W n q mem v hv nz tail ih =>
    have hit : ∃ c ∈ C, c.val v ≠ 0 := Classical.byContradiction fun h =>
      nz (suff v hv (fun r hr => Classical.byContradiction fun ne => h ⟨r,hr,ne⟩) q mem)
    obtain ⟨c, hc, nonzero⟩ := hit
    have closed' (x t y) (hx : W x ∧ q.val x = 0) (hy : W y ∧ q.val y = 0) :
        W (sub x t y) ∧ q.val (sub x t y) = 0 := by
      refine ⟨closed _ _ _ hx.1 hy.1, ?_⟩
      rw [q.linear, hx.2, hy.2]
      grind
    have enough : Enough (fun x => W x ∧ q.val x = 0) Q
        ((C.erase c).map (eliminate c v)) := by
      intro x hx h
      let t := c.val x / c.val v
      have zero : ZeroOn Q (sub x t v) := by
        apply suff _ (closed _ _ _ hx.1 hv)
        intro r hr
        rw [r.linear]
        by_cases eq : r = c
        · subst r
          unfold t
          grind
        · exact h _ (List.mem_map.mpr ⟨r, (List.mem_erase_of_ne eq).mpr hr, rfl⟩)
      have hq := zero q mem
      rw [q.linear, hx.2] at hq
      have ht : t = 0 := by grind
      intro r hr
      have := zero r hr
      rw [r.linear, ht] at this
      grind
    have := ih closed' _ enough
    rw [List.length_map, List.length_erase_of_mem hc] at this
    have := List.length_pos_of_mem hc
    omega

theorem attain {W : V → Prop} {Q : List (Row sub)} {n} (rank : Rank Q W n) :
    ∃ C, C.length = n ∧ (∀ r ∈ C, r ∈ Q) ∧ Enough W Q C := by
  induction rank with
  | zero h => exact ⟨[], rfl, by simp, fun x hx _ => h x hx⟩
  | pivot q mem _ _ _ _ ih =>
    obtain ⟨C, len, incl, e⟩ := ih
    refine ⟨q :: C, by simp [len], List.forall_mem_cons.mpr ⟨mem,incl⟩, ?_⟩
    intro x hx hz
    exact e x ⟨hx, hz q (by simp)⟩ (fun r hr => hz r (by simp [hr]))

theorem minimum (A Q : List (Row sub)) :
    ∃ n, Rank Q (ZeroOn A) n ∧
      (∃ C, C.length = n ∧ (∀ r ∈ C, r ∈ Q) ∧ Enough (ZeroOn A) Q C) ∧
      ∀ C, Enough (ZeroOn A) Q C → n ≤ C.length := by
  obtain ⟨n, rank⟩ := rank_exists (ZeroOn A) Q
  refine ⟨n, rank, attain rank, lower rank ?_⟩
  intro x t v hx hv r hr
  rw [r.linear, hx r hr, hv r hr]
  grind

end Recovered.LinearContext
