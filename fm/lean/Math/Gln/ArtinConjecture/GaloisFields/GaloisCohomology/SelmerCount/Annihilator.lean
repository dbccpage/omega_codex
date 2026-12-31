import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.AdjointSelmerVanishing
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.DualCocycleCoboundary
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.ChangeOfConditions
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinSoluble.PoitouTate₃.GreenbergWiles₃
namespace ArtinGaloisProofs.SelmerCountProof

variable {p : ℕ} [Fact p.Prime]

theorem base_of {inv : Subgroup GQ → QPlace → InvMap GQ} (hsys : IsInvSystem p inv)
    (hglob : ∀ (U : Subgroup GQ) (ι : Type) [Fintype ι] (v : ι → QPlace), ArtinGalois.Newton.NumberFieldLevel p U v →
      GlobalDuality (ratCyclotomicCharacter p) U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) fun i => inv U (v i)) : Base p inv where
  loc := hsys.loc
  euler := by
    intro M M' A _ _ _ ρ ρ' B U hU v h
    exact ArtinSoluble.LocEuler.localEuler (inv := inv ⊤ v) (by simpa using hsys.loc ⊤ isOpen_univ v) hU h
  sum := by
    intro U ι _ v hv A _ t c hc hl
    exact (hglob U ι v ⟨hv.isOpen, hv.inj, hv.over_p⟩).sum t hc hl

variable {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]

def localAnnihilator {H : Subgroup GQ} {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} (β : Loc H ρ →+ Loc H ρ' →+ A)
    (L : AddSubgroup (H → M)) : AddSubgroup (H → M') :=
  (⨅ x : Loc H ρ, ⨅ (_ : x.1 ∈ L), (β x).ker).map (Loc H ρ').subtype

theorem mem_localAnnihilator {H : Subgroup GQ} {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} (β : Loc H ρ →+ Loc H ρ' →+ A)
    (L : AddSubgroup (H → M)) (y : Loc H ρ') : y.1 ∈ localAnnihilator β L ↔ ∀ x : Loc H ρ, x.1 ∈ L → β x y = 0 := by
  constructor
  · rintro ⟨y', hy', e⟩ x hx
    have e' : y' = y := Subtype.ext e
    subst e'
    exact AddMonoidHom.mem_ker.1 (AddSubgroup.mem_iInf.1 (AddSubgroup.mem_iInf.1 hy' x) hx)
  · intro h
    refine ⟨y, ?_, rfl⟩
    exact AddSubgroup.mem_iInf.2 fun x => AddSubgroup.mem_iInf.2 fun hx => AddMonoidHom.mem_ker.2 (h x hx)

theorem perp_of {H : Subgroup GQ} {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} (β : Loc H ρ →+ Loc H ρ' →+ A)
    (L : AddSubgroup (H → M)) (hc : ∀ m, cob H ρ m ∈ L) (hl : L ≤ Loc H ρ) : Perp β L (localAnnihilator β L) :=
  ⟨hc, hl, mem_localAnnihilator β L⟩

end ArtinGaloisProofs.SelmerCountProof
