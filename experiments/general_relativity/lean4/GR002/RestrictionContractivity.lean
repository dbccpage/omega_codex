import GR002.ExactRat

/-!
# Restriction Contractivity Under Cellular Inclusion

For a cellular inclusion `ι : E ↪ E'` where restriction `i^* ω' e := ω' (ι e)`
commutes with coboundary (`d0' α' (ι e) = d0 (i0 α') e`) and weights satisfy
`wK e ≤ wK' (ι e)` with `0 ≤ wK' e'`, pulling back any repair `α'` on `K'` gives
a repair `i0 α'` on `K` of no greater weighted `ℓ¹` cost, hence
`Φ_K(i^* ω') ≤ Φ_{K'}(ω')`.

Does not claim that cell attachment repairs a non-exact old datum or settles
non-inclusion subdivisions without declared transfer weights.
-/

namespace GR002.RestrictionContractivity

open GR002.ExactRat

inductive NoDup {α : Type} : List α → Prop
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

def removeFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: removeFirst x ys

theorem mem_of_mem_removeFirst {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (h : y ∈ removeFirst x l) : y ∈ l := by
  induction l with
  | nil => cases h
  | cons z zs ih =>
    dsimp [removeFirst] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · cases h with
      | head => exact List.mem_cons_self
      | tail _ hz => exact List.mem_cons_of_mem _ (ih hz)

theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ removeFirst x l := by
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    dsimp [removeFirst]
    split
    · next hxz =>
      cases hy with
      | head => exact absurd hxz.symm hne
      | tail _ hmem => exact hmem
    · next hxz =>
      cases hy with
      | head => exact List.mem_cons_self
      | tail _ hmem => exact List.mem_cons_of_mem _ (ih hmem)

theorem sumOver_removeFirst {E : Type} [DecidableEq E]
    (x : E) (l : List E) (g : E → Q) (hx : x ∈ l) :
    sumOver l g = g x + sumOver (removeFirst x l) g := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    dsimp [removeFirst]
    split
    · next hxy =>
      subst hxy
      rfl
    · next hxy =>
      have hx_ys : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hxy
        | tail _ hmem => exact hmem
      simp only [sumOver_cons, ih hx_ys]
      rat_ring

def weightedL1 {E : Type} (es : List E) (w : E → Q) (r : E → Q) : Q :=
  sumOver es (fun e => w e * qabs (r e))

def repairCost {C0 E : Type} (es : List E) (w : E → Q) (d0 : C0 → E → Q)
    (ω : E → Q) (α : C0) : Q :=
  weightedL1 es w (fun e => ω e - d0 α e)

/-- Infimum specification for `Φ_K(ω) = inf_α repairCost es w d0 ω α`. -/
def IsRepairInf {C0 E : Type} (es : List E) (w : E → Q) (d0 : C0 → E → Q)
    (ω : E → Q) (phi : Q) : Prop :=
  (∀ α : C0, phi ≤ repairCost es w d0 ω α) ∧
  (∀ b : Q, (∀ α : C0, b ≤ repairCost es w d0 ω α) → b ≤ phi)

/-- Attained minimum specification for `Φ_K(ω) = min_α repairCost es w d0 ω α`. -/
def IsRepairMin {C0 E : Type} (es : List E) (w : E → Q) (d0 : C0 → E → Q)
    (ω : E → Q) (phi : Q) : Prop :=
  (∀ α : C0, phi ≤ repairCost es w d0 ω α) ∧
  (∃ α : C0, repairCost es w d0 ω α = phi)

theorem isRepairInf_of_isRepairMin {C0 E : Type}
    {es : List E} {w : E → Q} {d0 : C0 → E → Q} {ω : E → Q} {phi : Q}
    (h : IsRepairMin es w d0 ω phi) : IsRepairInf es w d0 ω phi := by
  refine ⟨h.1, ?_⟩
  intro b hb
  rcases h.2 with ⟨α, hα⟩
  rw [← hα]
  exact hb α

def restrictCochain {E E' : Type} (ι : E → E') (ω' : E' → Q) : E → Q :=
  fun e => ω' (ι e)

structure CellularInclusion {E E' : Type} (esK : List E) (esK' : List E') (ι : E → E') : Prop where
  nodup : NoDup esK
  inj_on : ∀ a b, a ∈ esK → b ∈ esK → ι a = ι b → a = b
  mem_target : ∀ e, e ∈ esK → ι e ∈ esK'

/-- Summing nonnegative terms over an injectively embedded `NoDup` list is `≤` total sum. -/
theorem sumOver_map_le_of_nonneg {E E' : Type} [DecidableEq E']
    {esK : List E} {esK' : List E'} {ι : E → E'}
    (hinc : CellularInclusion esK esK' ι)
    (g : E' → Q) (hg : ∀ e' ∈ esK', 0 ≤ g e') :
    sumOver esK (fun e => g (ι e)) ≤ sumOver esK' g := by
  induction esK generalizing esK' with
  | nil =>
    simp only [sumOver_nil]
    exact sumOver_nonneg esK' g hg
  | cons e es ih =>
    have hnodup_cons := hinc.nodup
    cases hnodup_cons with
    | cons he_notin hnodup_es =>
      have he_mem : e ∈ e :: es := List.mem_cons_self
      have hie_mem : ι e ∈ esK' := hinc.mem_target e he_mem
      have hsplit := sumOver_removeFirst (ι e) esK' g hie_mem
      let esK'' := removeFirst (ι e) esK'
      have hg'' : ∀ x ∈ esK'', 0 ≤ g x :=
        fun x hx => hg x (mem_of_mem_removeFirst hx)
      have hinc_es : CellularInclusion es esK'' ι :=
        { nodup := hnodup_es
          inj_on := fun a b ha hb =>
            hinc.inj_on a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
          mem_target := fun x hx => by
            have hne : ι x ≠ ι e := by
              intro heq
              have hxe : x = e := hinc.inj_on x e
                (List.mem_cons_of_mem _ hx) he_mem heq
              subst hxe
              exact he_notin hx
            exact mem_removeFirst_of_ne (hinc.mem_target x (List.mem_cons_of_mem _ hx)) hne }
      have htail := ih hinc_es hg''
      simp only [sumOver_cons]
      rw [hsplit]
      exact Q.add_le_add_left htail (g (ι e))

/-- Weighted `ℓ¹` contractivity of pullback under non-increased weights. -/
theorem restriction_weighted_l1_contractive {E E' : Type} [DecidableEq E']
    {esK : List E} {esK' : List E'} {ι : E → E'}
    (hinc : CellularInclusion esK esK' ι)
    (wK : E → Q) (wK' : E' → Q)
    (hw_match : ∀ e ∈ esK, wK e ≤ wK' (ι e))
    (hw_nonneg : ∀ e' ∈ esK', 0 ≤ wK' e')
    (r' : E' → Q) :
    weightedL1 esK wK (restrictCochain ι r') ≤ weightedL1 esK' wK' r' := by
  dsimp [weightedL1, restrictCochain]
  have h1 : sumOver esK (fun e => wK e * qabs (r' (ι e))) ≤
      sumOver esK (fun e => wK' (ι e) * qabs (r' (ι e))) := by
    apply sumOver_le
    intro e he
    exact Q.mul_le_mul_of_nonneg_right (hw_match e he) (qabs_nonneg (r' (ι e)))
  have h2 : sumOver esK (fun e => wK' (ι e) * qabs (r' (ι e))) ≤
      sumOver esK' (fun e' => wK' e' * qabs (r' e')) :=
    sumOver_map_le_of_nonneg hinc (fun e' => wK' e' * qabs (r' e'))
      (fun e' he' => Q.mul_nonneg (hw_nonneg e' he') (qabs_nonneg (r' e')))
  exact Q.le_trans h1 h2

theorem sumOver_congr {E : Type} (es : List E) (f g : E → Q)
    (h : ∀ e ∈ es, f e = g e) : sumOver es f = sumOver es g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [sumOver_cons]
    rw [h e List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Every extended repair `α'` restricts to `i0 α'` with no greater weighted `ℓ¹` cost. -/
theorem restriction_repair_cost_le {C0 C0' E E' : Type} [DecidableEq E']
    {esK : List E} {esK' : List E'} {ι : E → E'}
    (hinc : CellularInclusion esK esK' ι)
    (wK : E → Q) (wK' : E' → Q)
    (hw_match : ∀ e ∈ esK, wK e = wK' (ι e))
    (_hw_pos : ∀ e ∈ esK, 0 < wK e)
    (hw_nonneg : ∀ e' ∈ esK', 0 ≤ wK' e')
    (d0 : C0 → E → Q) (d0' : C0' → E' → Q)
    (i0 : C0' → C0)
    (hcomm : ∀ α' : C0', ∀ e ∈ esK, d0' α' (ι e) = d0 (i0 α') e)
    (ω' : E' → Q) (α' : C0') :
    repairCost esK wK d0 (restrictCochain ι ω') (i0 α') ≤ repairCost esK' wK' d0' ω' α' := by
  have hcongr : repairCost esK wK d0 (restrictCochain ι ω') (i0 α') =
      weightedL1 esK wK (restrictCochain ι (fun e' => ω' e' - d0' α' e')) := by
    dsimp [repairCost, weightedL1, restrictCochain]
    apply sumOver_congr
    intro e he
    rw [hcomm α' e he]
  rw [hcongr]
  exact restriction_weighted_l1_contractive hinc wK wK'
    (fun e he => by rw [hw_match e he]; exact Q.le_refl _)
    hw_nonneg (fun e' => ω' e' - d0' α' e')

/-- Main Theorem (Feature 6): `Φ_K(i^* ω') ≤ Φ_{K'}(ω')`. -/
theorem restriction_inf_contractivity {C0 C0' E E' : Type} [DecidableEq E']
    {esK : List E} {esK' : List E'} {ι : E → E'}
    (hinc : CellularInclusion esK esK' ι)
    (wK : E → Q) (wK' : E' → Q)
    (hw_match : ∀ e ∈ esK, wK e = wK' (ι e))
    (hw_pos : ∀ e ∈ esK, 0 < wK e)
    (hw_nonneg : ∀ e' ∈ esK', 0 ≤ wK' e')
    (d0 : C0 → E → Q) (d0' : C0' → E' → Q)
    (i0 : C0' → C0)
    (hcomm : ∀ α' : C0', ∀ e ∈ esK, d0' α' (ι e) = d0 (i0 α') e)
    (ω' : E' → Q) (phiK phiK' : Q)
    (hK : ∀ α : C0, phiK ≤ repairCost esK wK d0 (restrictCochain ι ω') α)
    (hK' : IsRepairInf esK' wK' d0' ω' phiK') :
    phiK ≤ phiK' := by
  apply hK'.2 phiK
  intro α'
  exact Q.le_trans (hK (i0 α'))
    (restriction_repair_cost_le hinc wK wK' hw_match hw_pos hw_nonneg d0 d0' i0 hcomm ω' α')

/-! ### Concrete Witnesses -/

def f2D0 (a : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor a.1 a.2.1, xor a.2.1 a.2.2, xor a.2.2 a.1)

def f2D1 (w : Bool × Bool × Bool) : Bool :=
  xor w.1 (xor w.2.1 w.2.2)

def f2Hamming (u v : Bool × Bool × Bool) : Nat :=
  (if u.1 != v.1 then 1 else 0) +
  (if u.2.1 != v.2.1 then 1 else 0) +
  (if u.2.2 != v.2.2 then 1 else 0)

/-- Witness 1 (`scaling_spectral/checks.py:triangle_attachment`):
`F₂` triangle face attachment preserves Hamming repair distance `= 1` for
`ω = (false, false, true)` while making `d1 ω = true` (nonclosed), and every
closed `F₂` 1-cochain on the filled triangle is exact. -/
theorem f2_triangle_face_attachment_preserves_phi_exposes_d1 :
    let ω : Bool × Bool × Bool := (false, false, true)
    (∀ a, f2D1 (f2D0 a) = false) ∧
    (∀ w, f2D1 w = false → ∃ a, f2D0 a = w) ∧
    (∀ a, 1 ≤ f2Hamming ω (f2D0 a)) ∧
    f2Hamming ω (f2D0 (false, false, false)) = 1 ∧
    f2D1 ω = true := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · intro ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> decide
  · intro ⟨w1, w2, w3⟩ hw
    cases w1 <;> cases w2 <;> cases w3 <;>
      (dsimp [f2D1] at hw; try contradiction)
    · exact ⟨(false, false, false), rfl⟩
    · exact ⟨(false, false, true), rfl⟩
    · exact ⟨(false, true, true), rfl⟩
    · exact ⟨(false, true, false), rfl⟩
  · intro ⟨a1, a2, a3⟩; cases a1 <;> cases a2 <;> cases a3 <;> decide

private def triD0Q (a : QVec 3) : Fin 3 → Q
  | ⟨0, _⟩ => a 1 - a 0
  | ⟨1, _⟩ => a 2 - a 1
  | ⟨2, _⟩ => a 0 - a 2

private def extD0Q (a : QVec 3) : Fin 4 → Q
  | ⟨0, _⟩ => a 1 - a 0
  | ⟨1, _⟩ => a 2 - a 1
  | ⟨2, _⟩ => a 0 - a 2
  | ⟨3, _⟩ => 0

private def unitW {n : Nat} : Fin n → Q := fun _ => 1

private def omegaExt : Fin 4 → Q
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

/-- Witness 2: attaching an extra edge `3` with `ω' = (0, 0, 1, 2)` yields
`Φ_K(i^* ω') = 1 < 3 = Φ_{K'}(ω')` under unit weights. -/
theorem triangle_plus_edge_strict_contractivity_witness :
    let esK : List (Fin 3) := List.finRange 3
    let esK' : List (Fin 4) := List.finRange 4
    let ι : Fin 3 → Fin 4 := Fin.castSucc
    let ω := restrictCochain ι omegaExt
    IsRepairMin esK unitW triD0Q ω 1 ∧
    IsRepairMin esK' unitW extD0Q omegaExt 3 ∧
    (1 : Q) < 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by decide⟩
  · intro a
    have htri := qabs_add_le (-(a 1 - a 0) + -(a 2 - a 1)) (1 - (a 0 - a 2))
    have hsum : (-(a 1 - a 0) + -(a 2 - a 1)) + (1 - (a 0 - a 2)) = (1 : Q) := by rat_ring
    rw [hsum] at htri
    have h1 : (1 : Q) ≤ qabs (0 - (a 1 - a 0)) + qabs (0 - (a 2 - a 1)) +
        qabs (1 - (a 0 - a 2)) := by
      have hneg1 : qabs (-(a 1 - a 0)) = qabs (0 - (a 1 - a 0)) := by
        have : -(a 1 - a 0) = 0 - (a 1 - a 0) := by rat_ring
        rw [this]
      have hneg2 : qabs (-(a 2 - a 1)) = qabs (0 - (a 2 - a 1)) := by
        have : -(a 2 - a 1) = 0 - (a 2 - a 1) := by rat_ring
        rw [this]
      have h1val : qabs (1 : Q) = 1 := by decide
      have h12 := qabs_add_le (-(a 1 - a 0)) (-(a 2 - a 1))
      rw [h1val] at htri
      rw [hneg1, hneg2] at h12
      exact Q.le_trans htri (Q.add_le_add_right h12 _)
    change 1 ≤ 1 * qabs (0 - (a 1 - a 0)) + (1 * qabs (0 - (a 2 - a 1)) +
        (1 * qabs (1 - (a 0 - a 2)) + 0))
    have heq : 1 * qabs (0 - (a 1 - a 0)) + (1 * qabs (0 - (a 2 - a 1)) +
        (1 * qabs (1 - (a 0 - a 2)) + 0)) =
        qabs (0 - (a 1 - a 0)) + qabs (0 - (a 2 - a 1)) + qabs (1 - (a 0 - a 2)) := by rat_ring
    rw [heq]
    exact h1
  · exact ⟨vzero, by decide⟩
  · intro a
    have htri := qabs_add_le (-(a 1 - a 0) + -(a 2 - a 1)) (1 - (a 0 - a 2))
    have hsum : (-(a 1 - a 0) + -(a 2 - a 1)) + (1 - (a 0 - a 2)) = (1 : Q) := by rat_ring
    rw [hsum] at htri
    have h1 : (1 : Q) ≤ qabs (0 - (a 1 - a 0)) + qabs (0 - (a 2 - a 1)) +
        qabs (1 - (a 0 - a 2)) := by
      have hneg1 : qabs (-(a 1 - a 0)) = qabs (0 - (a 1 - a 0)) := by
        have : -(a 1 - a 0) = 0 - (a 1 - a 0) := by rat_ring
        rw [this]
      have hneg2 : qabs (-(a 2 - a 1)) = qabs (0 - (a 2 - a 1)) := by
        have : -(a 2 - a 1) = 0 - (a 2 - a 1) := by rat_ring
        rw [this]
      have h1val : qabs (1 : Q) = 1 := by decide
      have h12 := qabs_add_le (-(a 1 - a 0)) (-(a 2 - a 1))
      rw [h1val] at htri
      rw [hneg1, hneg2] at h12
      exact Q.le_trans htri (Q.add_le_add_right h12 _)
    change 3 ≤ 1 * qabs (0 - (a 1 - a 0)) + (1 * qabs (0 - (a 2 - a 1)) +
        (1 * qabs (1 - (a 0 - a 2)) + (1 * qabs (2 - (0 : Q)) + 0)))
    have h2val : qabs (2 - (0 : Q)) = 2 := by decide
    have heq : 1 * qabs (0 - (a 1 - a 0)) + (1 * qabs (0 - (a 2 - a 1)) +
        (1 * qabs (1 - (a 0 - a 2)) + (1 * qabs (2 - (0 : Q)) + 0))) =
        (qabs (0 - (a 1 - a 0)) + qabs (0 - (a 2 - a 1)) + qabs (1 - (a 0 - a 2))) + 2 := by
      rw [h2val]
      have h2 : (2 : Q) = 1 + 1 := rfl
      rw [h2]
      rat_ring
    rw [heq]
    have h3 : (3 : Q) = 1 + 2 := by decide
    rw [h3]
    exact Q.add_le_add_right h1 2
  · exact ⟨vzero, by decide⟩

end GR002.RestrictionContractivity
