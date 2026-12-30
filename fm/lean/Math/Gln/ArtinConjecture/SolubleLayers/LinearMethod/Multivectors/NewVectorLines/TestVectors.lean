import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {N c : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {𝒱 : Weight N}
  {δ : Kˣ →ₜ* ℂ_[p]ˣ} {α : EndValuedBanachSpace F 𝒱}

theorem tr_tr (g h g' h' : GL (Fin N) K) : tr δ g' h' (tr δ g h α) = tr δ (g * g') (h' * h) α := by
  funext u v
  simp only [tr, map_sum, map_smul, F.pull_pull, map_mul, Matrix.mul_apply, Finset.sum_mul_sum, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congr_arg₂ _ (by ring) rfl

theorem move_onSide (s : Bool) (y g : GL (Fin N) K) : move δ s (onSide s y g) α = move δ s g (move δ s y α) := by
  cases s <;> simp only [move, onSide, tr_tr, mul_inv_rev, mul_one]

theorem Level.mono (h : Level δ c α) {c' : ℕ} (le : c ≤ c') : Level δ c' α := fun s g hg => h s g (hasBasis_cong.antitone le hg)

theorem Level.inv (h : Level δ c α) (s : Bool) {X : Type} (f : EndValuedBanachSpace F 𝒱 → X) : Inv s c fun g => f (move δ s g α) :=
  fun y hy => funext fun g => by rw [Function.comp, move_onSide, h s y hy]

end ArtinSoluble.L.Multivectors
