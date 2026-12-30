import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.RamificationTests
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Defect
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.LimitForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
namespace ArtinSoluble.L.Purity₂.Mod
open Fam LimitFormBaseChange
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {π π₁ π₂ : ℕ → Z.Form} {f : ℕ} {L N : Subgroup (𝔾 p)} {O : Coef p}

theorem up_trans (a : IsUp π L π₁) (b : IsUp π₁ N π₂) : IsUp π N π₂ := ⟨b.1, by
  filter_upwards [a.2, b.2] with m a b
  refine ⟨b.le.trans a.le, ?_⟩
  filter_upwards [a.frob, b.frob] with v ⟨x, e, e₁⟩ ⟨y, k, k₁⟩
  refine ⟨x, e, k₁.trans ((Z.ofRoots_pow_congr (k.symm.trans e₁) (b.deg_ne_zero v)).trans ?_)⟩
  simp only [Multiset.map_map, Function.comp, ← pow_mul', Nat.div_mul_div (Z.resDeg_dvd b.le v) (Z.resDeg_dvd a.le v)]⟩

variable (D π f L) in
structure IsCuspidalGenericField : Prop where
  isOpen : IsOpen (L : Set (𝔾 p))
  reach : Reach D.K.toSubgroup L
  relIndexEqPow : ∃ n, L.relIndex D.Kω = p ^ n
  cusp : ∃ π₁, IsUp π L π₁
  keeps : Keeps (cen D.B D.K π) f L

theorem relIndex_eq_prime_pow_of_le {K} (le : N ≤ L) : (∃ n, N.relIndex K = p ^ n) → ∃ n, L.relIndex K = p ^ n := fun ⟨_, e⟩ =>
  ((Nat.dvd_prime_pow hp.1).1 ((Subgroup.relIndex_dvd_of_le_left K le).trans e.dvd)).imp fun _ => And.right

namespace IsCuspidalGenericField
end IsCuspidalGenericField
end ArtinSoluble.L.Purity₂.Mod
