import GR002.ExactRat
import GR002.RestrictionContractivity

/-!
# Compositional Loss Cocycle and Contractive Cochain Transport

Proves:
1. Exact additive cocycle bookkeeping `L_{G ∘ F}(ω) = L_F(ω) + L_G(F ω)` for
   arbitrary maps and residual functionals valued in `Q`.
2. Nonnegativity `0 ≤ L_F(ω)` conditionally when `(F0, F1)` is a contractive
   cochain map (`F1 ∘ d0 = d0' ∘ F0` and `‖F1 r‖₁' ≤ ‖r‖₁`).
3. Concrete coarse-loss witness `F(x, y) = x + y` erasing residual mass `2 → 0`
   at `(1, -1)` without repair.
-/

namespace GR002.LossCocycle

open GR002.ExactRat
open GR002.RestrictionContractivity

/-- Bookkeeping loss induced by map `F` between declared residual functionals `Φ_X` and `Φ_Y`. -/
def loss {X Y : Type} (Φ_X : X → Q) (Φ_Y : Y → Q) (F : X → Y) (ω : X) : Q :=
  Φ_X ω - Φ_Y (F ω)

/-- Exact compositional loss cocycle over `Q` (Feature 7). -/
theorem loss_cocycle_additivity {X Y Z : Type}
    (Φ_X : X → Q) (Φ_Y : Y → Q) (Φ_Z : Z → Q)
    (F : X → Y) (G : Y → Z) (ω : X) :
    loss Φ_X Φ_Z (fun x => G (F x)) ω =
      loss Φ_X Φ_Y F ω + loss Φ_Y Φ_Z G (F ω) := by
  simp only [loss]
  rat_ring

/-- Contractive cochain transport: `F1 d0 = d0' F0` and `‖F1 r‖₁' ≤ ‖r‖₁` imply
`Φ'(F1 ω) ≤ Φ(ω)`. -/
theorem cochain_map_contractive_transport {C0 C0' E E' : Type}
    (es : List E) (es' : List E') (w : E → Q) (w' : E' → Q)
    (d0 : C0 → E → Q) (d0' : C0' → E' → Q)
    (F0 : C0 → C0') (F1 : (E → Q) → (E' → Q))
    (h_sub : ∀ a b : E → Q, F1 (fun e => a e - b e) = fun e' => F1 a e' - F1 b e')
    (h_comm : ∀ α : C0, F1 (d0 α) = d0' (F0 α))
    (h_contr : ∀ r : E → Q, weightedL1 es' w' (F1 r) ≤ weightedL1 es w r)
    (ω : E → Q) (phi phi' : Q)
    (hphi : IsRepairInf es w d0 ω phi)
    (hphi' : ∀ α' : C0', phi' ≤ repairCost es' w' d0' (F1 ω) α') :
    phi' ≤ phi := by
  apply hphi.2 phi'
  intro α
  have h1 := hphi' (F0 α)
  have hrep : repairCost es' w' d0' (F1 ω) (F0 α) =
      weightedL1 es' w' (F1 (fun e => ω e - d0 α e)) := by
    dsimp [repairCost]
    rw [h_sub ω (d0 α), h_comm α]
  have h2 : weightedL1 es' w' (F1 (fun e => ω e - d0 α e)) ≤
      repairCost es w d0 ω α :=
    h_contr (fun e => ω e - d0 α e)
  rw [hrep] at h1
  exact Q.le_trans h1 h2

/-- Nonnegativity of loss `0 ≤ Φ(ω) - Φ'(F1 ω)` under contractive cochain transport. -/
theorem contractive_transport_loss_nonneg {C0 C0' E E' : Type}
    (es : List E) (es' : List E') (w : E → Q) (w' : E' → Q)
    (d0 : C0 → E → Q) (d0' : C0' → E' → Q)
    (F0 : C0 → C0') (F1 : (E → Q) → (E' → Q))
    (Φ : (E → Q) → Q) (Φ' : (E' → Q) → Q)
    (h_sub : ∀ a b : E → Q, F1 (fun e => a e - b e) = fun e' => F1 a e' - F1 b e')
    (h_comm : ∀ α : C0, F1 (d0 α) = d0' (F0 α))
    (h_contr : ∀ r : E → Q, weightedL1 es' w' (F1 r) ≤ weightedL1 es w r)
    (ω : E → Q)
    (hphi : IsRepairInf es w d0 ω (Φ ω))
    (hphi' : ∀ α' : C0', Φ' (F1 ω) ≤ repairCost es' w' d0' (F1 ω) α') :
    0 ≤ loss Φ Φ' F1 ω := by
  have hle := cochain_map_contractive_transport es es' w w' d0 d0' F0 F1
    h_sub h_comm h_contr ω (Φ ω) (Φ' (F1 ω)) hphi hphi'
  exact (Q.le_iff_sub_nonneg (Φ' (F1 ω)) (Φ ω)).mp hle

/-! ### Concrete Coarse-Loss Witness (`scaling_spectral/checks.py:coarse_loss`) -/

def coarseSum2 (p : Q × Q) : Q := p.1 + p.2

theorem coarseSum2_contractive (p : Q × Q) :
    qabs (coarseSum2 p) ≤ qabs p.1 + qabs p.2 :=
  qabs_add_le p.1 p.2

theorem coarse_loss_cocycle_witness :
    let Φ3 := fun (t : Q × Q × Q) => qabs t.1 + qabs t.2.1 + qabs t.2.2
    let Φ2 := fun (p : Q × Q) => qabs p.1 + qabs p.2
    let Φ1 := fun (z : Q) => qabs z
    let F := fun (t : Q × Q × Q) => (t.1 + t.2.1, t.2.2)
    let G := fun (p : Q × Q) => p.1 + p.2
    (∀ t, Φ2 (F t) ≤ Φ3 t) ∧
    (∀ p, Φ1 (G p) ≤ Φ2 p) ∧
    loss Φ3 Φ1 (fun t => G (F t)) (1, -1, 2) =
      loss Φ3 Φ2 F (1, -1, 2) + loss Φ2 Φ1 G (F (1, -1, 2)) ∧
    loss Φ3 Φ2 F (1, -1, 2) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact Q.add_le_add_right (qabs_add_le t.1 t.2.1) (qabs t.2.2)
  · intro p
    exact qabs_add_le p.1 p.2
  · decide
  · decide

end GR002.LossCocycle
