import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.Descent.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open Topology Sh.PatchedCuspForms
open ArtinSoluble (QPlace GQ)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)
variable {p n : ℕ} [Fact p.Prime] {K : CharactersWithLocalConditions.Fld} [NumberField K] (ι : PadicAlgCl p ≃+* ℂ) (ρ : DworkFamily.St.Rep p (n + 1)) (π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1))) (P : QPlace)

def tr (w : (pt K P).W) : ℂ := WeilDeligneTheory.chP (pt K P) (AutomorphicRepresentationsGL.Cusp.par (pt K P) π) w * (‖(recip K P w).1‖ : ℂ) ^ (-n / 2 : ℂ)

section
variable {v : AdelicSymplecticBasics.Pl K} (ξ : Fin (n + 1) → (AdelicSymplecticBasics.Fv K v)ˣ →* ℂ)

def mu (i : Fin (n + 1)) (u : (AdelicSymplecticBasics.Fv K v)ˣ) : ℂ := ξ i u / (‖u.1‖ : ℂ) ^ (i.rev : ℕ)

def Unlinked : Prop := ∀ i k, i ≠ k → ∃ u, mu ξ i u ≠ ‖u.1‖ * mu ξ k u
end

def SatAt : Prop := ∀ g, DworkFamily.St.IsFrob K P.ideal g⁻¹ → Sat (π.loc (pl K P)) ((ρ g).1.charpolyRev.map ι.toRingHom)

def Carries (wt : Fin (n + 1) → ℤ) (t : QPlace → GQ → ℂ) (L : CharactersWithLocalConditions.Fld) : Prop := ∃ (_ : NumberField L) (π : AutomorphicRepresentationsGL.Cusp L (Fin (n + 1))), (π.Wt fun _ => wt) ∧
  (∀ P : QPlace, P.char ≠ p → RegularReciprocity.St.UnrAt L P.ideal ρ ∧ SatAt ι ρ π P) ∧ ∀ P : QPlace, P.char = p → ∀ w, tr π P w = t P w

variable (K) in
structure Towers (Φ : CharactersWithLocalConditions.Fld → Prop) : Prop where
  split : ∃ S₀ : Finset ℕ, ∀ T T' : Finset ℕ, (∀ l ∈ T, l.Prime) → Disjoint T S₀ → ∃ m t, 0 < m ∧ ArtinGalois.BEnd.CycTower T T' K m t ∧ Φ (t m)
  fixed : ∀ (P : QPlace) (w : (pt K P).W), WeilDeligneTheory.deg K P.ideal w ≠ 0 → ∃ m t, ThetaMeasures.Desc.Cyc K m t ∧ w.1 ∈ DworkFamily.St.Gal (t m) ∧ Φ (t m)

end ArtinAllFields.EF.MC.TupleDescent
