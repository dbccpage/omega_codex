import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.Scal
open Filter Topology Ultra
open Loc (integerWeights)
open scoped Nat
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime]

variable (B : Base p) [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p} [B.Over L.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel L.toSubgroup S)] {ν ϰ χ : Ch L} {χ' : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ}

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : L.toSubgroup →ₜ* G) [B.HasEll π] (g : 𝔾 p)

end

variable {B}

theorem hasL_perAt_prod_smul {π S₀ C} (hπ : IsLim B W L π S₀ C) (l : IsLift B χ χ' k) {per a} (h : HasL B π per S χ a) (n) :
    HasL B π (perAt per n) S χ ((∏ v : B.PrimesAboveP L, ∏ σ, pf p W n (k (toAbsoluteGalois p (glob v σ)))) • a) := fun ψ k' S' l' hS => by
  obtain rfl := (l.unique l' hπ.field).1
  obtain ⟨H, α, -, -, a, -⟩ := l.exists_fixed
  obtain ⟨e, he⟩ := B.exists_embEquiv L
  rw [Algebra.smul_def]
  refine ((HasLim.const _).mul (h ψ k S' l' hS)).congr ?_
  filter_upwards [hπ.basic, l'.alg _ hπ.field, Hecke.eventually_prod hπ.field ⟨H, (Z.PadicHeckeCharacter.isAlg_iff.1 a).1⟩ (fun x : Σ v : B.PrimesAboveP L, Emb p v.K => glob x.1 x.2)
    ((congrArg Function.Bijective (funext fun ⟨v, σ⟩ => by obtain ⟨s, rfl, q⟩ := glob_spec v σ; rw [he, ← q])).mp e.bijective)] with m b w q
  have inv : ∀ {G α}, HasWt B G α k → ∀ a b, a⁻¹ * b ∈ G → pf p W n (k a) = pf p W n (k b) := fun w a b m => by
    rw [← Aut.wt_mul w a _ m, mul_inv_cancel_left]
  replace q := q (fun g => pf p W n (k g)) (inv a) (inv w)
  rw [Fintype.prod_sigma] at q
  have := (π m).G.quotient_finite_of_isOpen (Z.PadicHeckeCharacter.isAlg_iff.1 w).1
  rw [← q, NormalizedLValue, NormalizedLValue, (isTwist_twist b.le_E w).field, ← mul_assoc, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
  congr 1
  refine finprod_congr fun σ => ?_
  simp only [twist_wt b.le_E w, b.wt, pf, Finset.prod_image (add_left_injective _).injOn, perAt, Finset.prod_mul_distrib]
  exact mul_comm _ _

end ArtinSoluble.L.Fam.Scal
