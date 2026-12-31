import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InitialFamily
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.BoundaryFunctionProperties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Reflection
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Congruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Descent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.InertPivot
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Assembly.Main
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem IsPadicFamilySystem Cyc toReciprocityData)

section
variable {p : ℕ} [Fact p.Prime] {D D' : ArtinSoluble.R.Setting p} {n : ℕ} (C : Cyc D.F (p ^ n))

def piT : D.GK →ₜ* Ups (p ^ n) := ⟨piK C, (continuous_of_continuousAt_one C.π
  (Filter.EventuallyEq.continuousAt (y := 1) (C.opn.mem_nhds (one_mem _)))).comp (continuous_inclusion D.K_le_F)⟩

theorem piT_surjective : Function.Surjective (piT C) := fun a => by
  have h := ((D.K.toSubgroup.subgroupOf D.F).map C.π).index_dvd_card.trans (Nat.card_zmod _).dvd
  have := Subgroup.index_eq_one.1 (Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.2 D.not_dvd_relIndex).pow_left n) h (Subgroup.index_map_dvd _ C.surj))
  obtain ⟨g, hg, e⟩ := this.ge (Subgroup.mem_top a)
  exact ⟨⟨g, hg⟩, e⟩

theorem piT_spec (E : ArtinGalois.ReciprocityTheoremAssembly.Ext D D') (hC : C.Cuts D'.F) (hp : ∀ v ∈ pPlaces p, C.Split v) :
    IsPrimeSet D.K C.Z ∧ (∀ g, piT C g = 1 ↔ g.1 ∈ D'.K) ∧ ∀ w ∉ C.Z, ∀ g : D.GK, g.1 ∈ w.I → piT C g = 1 := by
  have c := InertPivot.cyclic E C hC hp (piT_surjective C _).choose_spec
  have k (g : D.GK) : piT C g = 1 ↔ g.1 ∈ D'.K := E.K ▸ (hC.2 _).symm.trans (and_iff_right g.2).symm
  exact ⟨c.primeSet, k, fun w hw g hg => (k g).2 (c.unr w hw ⟨hg, g.2⟩)⟩
end

end ArtinSoluble.L.Fix
