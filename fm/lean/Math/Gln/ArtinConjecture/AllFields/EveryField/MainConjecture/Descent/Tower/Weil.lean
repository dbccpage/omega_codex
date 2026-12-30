import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.CyclicDescent
import Gln.ArtinConjecture.AllFields.Assembly.ConstantLimitField
noncomputable section
namespace ArtinAllFields.EF.MC.TupleDescent.DescentTower
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {K : IntermediateField ℚ Qb} [NumberField K]

theorem exists_deg (hK : F.K = .ofField p K) (P : QPlace) (g : GQ) (hg : g ∈ WeilDeligneTheory.WW K P.ideal) (ne : WeilDeligneTheory.deg K P.ideal g ≠ 0) :
    ∃ (k : 𝔾 p) (D : ℕ), 0 < D ∧ (∃ φ, (Place.ofQ p P).IsFrobQ φ ∧ (φ ^ D)⁻¹ * k ∈ (Place.ofQ p P).I) ∧ ∀ H : Subgroup GQ, toAbsoluteGalois p k ∈ H ↔ g ∈ H := by
  obtain ⟨φ, a, b⟩ := Top.Const.exists_frob hK P
  have i : (φ⁻¹ ^ WeilDeligneTheory.deg K P.ideal g)⁻¹ * g ∈ P.I := (WeilDeligneTheory.frob_dec (k := K) (P := P.ideal) b hg).1
  rw [← Place.ofAbsGaloisRat_mem_I_ofQ (p := p), inv_zpow, inv_inv, map_mul, map_zpow] at i
  obtain ⟨k, d, pos, i, e⟩ : ∃ (k : 𝔾 p) (d : ℕ), 0 < d ∧ (ofAbsGaloisRat p φ ^ d)⁻¹ * k ∈ (Place.ofQ p P).I ∧ ∀ H : Subgroup GQ, toAbsoluteGalois p k ∈ H ↔ g ∈ H := by
    obtain ⟨d, e | e⟩ := (WeilDeligneTheory.deg K P.ideal g).eq_nat_or_neg <;> rw [e] at i ne
    · exact ⟨(ofAbsGaloisRat p g)⁻¹, d, by omega, by simpa using inv_mem (Place.conj_mem_I (inv_mem (pow_mem a.mem_D d)) i), by simp⟩
    · exact ⟨ofAbsGaloisRat p g, d, by omega, by simpa using i, by simp⟩
  exact ⟨k, _, Nat.mul_pos (Place.resDeg_pos F.K (.ofQ p P)) pos, (Place.Aux.frob_pow a d).imp fun _ h => ⟨h.1, Place.Aux.tr h.2 i⟩, e⟩

end ArtinAllFields.EF.MC.TupleDescent.DescentTower
