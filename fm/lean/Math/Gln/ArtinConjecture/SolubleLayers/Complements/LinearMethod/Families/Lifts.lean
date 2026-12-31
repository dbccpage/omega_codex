import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] {χ ψ ν : Ch L}
  {χ' ψ' : ℕ → GQ → ℂ_[p]} {k l : GQ → ℤ} {G : ℕ → Subgroup GQ} {S S₀ : Set (Place p)} {S' : ℕ → Set QPlace} {π π₁ : ℕ → Form} {C : Coef p}
  {t : Bool}

open LimitFieldTwists
open ArtinSoluble.C.Zeta.LimitFieldCharacters (exists_fields ae_open)

variable (h : IsLim B W L π S₀ C)
include h

theorem IsLim.cen_congr (e : ∀ᶠ m in NatHyperfilter, (π m).IsConj 1 (π₁ m)) : cen B L π₁ = cen B L π := by
  refine congrArg Classical.epsilon (funext fun ϰ => propext (exists_congr fun ω => and_congr_right' (eventually_congr ?_)))
  filter_upwards [e, h.basic] with m c b
  have eG : (π₁ m).G = (π m).G := Subgroup.ext (by simpa only [one_mul, inv_one, mul_one] using c.field)
  rw [IsCC, IsCC, eG, (Partner.locWell.2.2.2 _ _ 1 (Aut.tc b.le_E) c).2.1]
  exact and_congr_right' (eventually_congr (c.frob.mono fun v h => by rw [one_smul] at h; simp only [Form.H, h]))
end ArtinSoluble.L.Fam

