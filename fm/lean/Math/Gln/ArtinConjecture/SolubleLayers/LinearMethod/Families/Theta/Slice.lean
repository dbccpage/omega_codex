import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.HeckeAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Tower
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Main.LayerFamilies

theorem conj_of_sat (hM : AuxiliaryFamilyStatements) {k : DworkFamily.St.Fld} [NumberField k] {n} {φ ψ : RamanujanSelberg.G k n → ℂ} {π π' : Z.Form} (a : π.IsUnitaryFormOf φ) (b : π'.IsUnitaryFormOf ψ)
    (h : ∀ᶠ u in Z.almostAll, ∀ a, RamanujanSelberg.Sat (pl k u) ψ a → RamanujanSelberg.Sat (pl k u) φ a) : π.IsConj 1 π' ∧ ∀ v e, ToralAt π v e → ToralAt π' v e := by
  refine (fun c k => ⟨c, k c⟩ : π.IsConj 1 π' → (π.IsConj 1 π' → ∀ v e, ToralAt π v e → ToralAt π' v e) → _ ∧ _) ?_ fun c => ?_
  · obtain ⟨g, -, e⟩ := euler_sat hM a
    obtain ⟨g', sp, e'⟩ := euler_sat hM b
    refine ⟨by simp only [g, g', one_mul, inv_one, mul_one, implies_true], ?_⟩
    filter_upwards [Main.LayerFamilies.tendsto_place_cofinite _ sp, h] with v ⟨r, s⟩ h
    rw [one_smul, e' v r s, e v r (h r s)]
  obtain ⟨ψ', b', same⟩ := like_of_conj hM a b c
  obtain ⟨_, _, _, _, _, _, rfl⟩ := a
  obtain ⟨_, _, _, _, _, _, rfl⟩ := b'
  rintro v e ⟨V, ⟨a, ε, r, σ, L, loc, iso⟩, t⟩
  exact ⟨V, ⟨a, ε, r, σ, L, loc.imp fun T z => ⟨z.1, z.2.1, fun y n =>
    (z.2.2 y n).imp_right fun s => (s.and same).mono fun _ s a t => s.1 a ((s.2 a).1 t)⟩, iso⟩, t⟩

end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Model
open Fam
end ArtinSoluble.L.Model
