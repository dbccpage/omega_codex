import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
set_option autoImplicit false
noncomputable section
open ArtinSoluble
namespace ArtinGaloisProofs.ChebotarevResidueCharacteristicBound

theorem const_inj {a b : ℕ} (h : (Filter.Germ.const a : Filter.Germ (NatHyperfilter : Filter ℕ) ℕ) = Filter.Germ.const b) :
    a = b := Filter.Germ.const_inj.1 h

theorem char_ofQ (p : ℕ) (v : QPlace) : (Place.ofQ p v).char = Filter.Germ.const v.char :=
  Place.char_ofSeq _

theorem exists_bound {p : ℕ} {S : Set (Place p)} (hS : (Place.char '' S).Finite) :
    ∃ n, p ≤ n ∧ ∀ m, n < m → ∀ w ∈ S, w.char ≠ Filter.Germ.const m := by
  obtain ⟨b, hb⟩ := (hS.preimage (f := fun m : ℕ => Filter.Germ.const m)
    (fun a _ c _ h => const_inj h)).bddAbove
  exact ⟨max p b, le_max_left _ _, fun m hm w hw e =>
    absurd (hb ⟨w, hw, e⟩) (by omega)⟩

end ArtinGaloisProofs.ChebotarevResidueCharacteristicBound

namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGaloisProofs.ChebotarevResidueCharacteristicBound

theorem chebFix_holds : ChebFix := by
  intro hin p _ F M hF hM g hg S hS
  obtain ⟨U, hU, eU⟩ := ArtinSoluble.R.Setting.Aux.exists_comap (U := F ⊓ M)
    (fun x hx => ⟨hF x hx, hM x hx⟩)
  obtain ⟨n, hp, hn⟩ := exists_bound hS
  obtain ⟨v, hv, hI, hfrob⟩ := hin.AbsoluteGalois_chebotarev hU (toAbsoluteGalois p g) n
  obtain ⟨s, hs⟩ := v.exists_isFrob
  have mem : ∀ {x : 𝔾 p}, toAbsoluteGalois p x ∈ U ↔ x ∈ F ∧ x ∈ M := fun {x} => by
    show x ∈ U.comap (toAbsoluteGalois p).toMonoidHom ↔ _
    rw [eU]; exact Iff.rfl
  have hgs : g⁻¹ * ofAbsGaloisRat p s ∈ F ∧ g⁻¹ * ofAbsGaloisRat p s ∈ M := by
    refine mem.1 ?_
    rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat]
    simpa using inv_mem (hfrob s hs)
  have hsF : ofAbsGaloisRat p s ∈ F := by simpa using mul_mem hg hgs.1
  have hfix : (Place.ofQ p v).IsFixed := ⟨v.char, char_ofQ p v⟩
  have hIU : ∀ x ∈ (Place.ofQ p v).I, x ∈ F ∧ x ∈ M := fun x hx => by
    obtain ⟨v', hv', -, -, hbij, -⟩ := hin.Place_IsFixed_exists_qPlace hfix
    exact mem.1 (hI v' (const_inj ((char_ofQ p v).symm.trans hv')).symm (hbij.mapsTo hx))
  have hQ : (Place.ofQ p v).IsFrobQ (ofAbsGaloisRat p s) := Place.isFrobQ_ofSeq fun _ => hs
  have hdeg : (Place.ofQ p v).resDeg F.toSubgroup = 1 :=
    Nat.dvd_one.1 ((Place.Aux.resDeg_dvd_iff hQ F 1).2 (by
      rw [pow_one]; exact ⟨ofAbsGaloisRat p s, hsF, by rw [inv_mul_cancel]; exact one_mem _⟩))
  refine ⟨Place.ofQ p v, ofAbsGaloisRat p s, ⟨hfix, fun h => ?_⟩, fun h => hn _ hv _ h (char_ofQ p v),
    fun x hx => (hIU x hx).2, ⟨hsF, ofAbsGaloisRat p s, hQ, by rw [hdeg, pow_one, inv_mul_cancel]; exact one_mem _⟩, hgs.2⟩
  have := const_inj ((char_ofQ p v).symm.trans h)
  omega

end ArtinGalois.ReciprocityTheoremAssembly
end
