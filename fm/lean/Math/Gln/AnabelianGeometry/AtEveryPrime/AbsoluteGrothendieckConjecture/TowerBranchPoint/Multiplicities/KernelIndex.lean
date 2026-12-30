import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Multiplicities.KernelIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.LatticeConjugation

namespace AbsoluteGrothendieck.W82.Mu
open AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def mu_red_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (k : ℕ) : M.V →* Multiplicative (Fin M.h → ZMod (p ^ k)) where
  toFun v := Multiplicative.ofAdd fun i => PadicInt.toZModPow k (M.ab v i)
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    funext i
    simp [AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.abelianCoords_one (AbsoluteGrothendieck.W72.Sex.isHom_and_surjective_abelianisation_atEveryPrime M).1]
  map_mul' x y := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    funext i
    simp [AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.abelianCoords_mul (AbsoluteGrothendieck.W72.Sex.isHom_and_surjective_abelianisation_atEveryPrime M).1 x.2 y.2]

theorem mu_red_one_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (k : ℕ) (v : M.V) :
    mu_red_atEveryPrime M k v = 1 ↔ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i := by
  show Multiplicative.ofAdd _ = 1 ↔ _
  rw [ofAdd_eq_one, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.zero_apply, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem mu_red_onto_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (k : ℕ) : Function.Surjective (mu_red_atEveryPrime M k) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro t
  obtain ⟨v, hv, e⟩ := (AbsoluteGrothendieck.W72.Sex.isHom_and_surjective_abelianisation_atEveryPrime M).2 fun i => ((Multiplicative.toAdd t i).val : ℤ_[p])
  refine ⟨⟨v, hv⟩, ?_⟩
  show Multiplicative.ofAdd _ = t
  rw [e]
  simp

theorem mu_idx_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {k : ℕ} {W : Subgroup X.F} (hk : M.IsModPowerKernel k W) :
    W.relIndex M.V = p ^ (k * M.h) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hker : W.subgroupOf M.V = (mu_red_atEveryPrime M k).ker := by
    ext v
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mu_red_one_atEveryPrime, hk]
    exact ⟨fun h => h.2, fun h => ⟨v.2, h⟩⟩
  rw [Subgroup.relIndex, hker, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ (mu_red_onto_atEveryPrime M k),
    Subgroup.card_top]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_mul]

end

end AbsoluteGrothendieck.W82.Mu
