import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open ArtinSoluble

theorem UnrOffP.char_ne {p : ℕ} (v : QPlace) (hp : (p : AlgebraicIntegers₃) ∉ v.ideal) : v.char ≠ p := by
  intro h
  apply hp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← h]
  exact ringChar.Nat.cast_ringChar

theorem UnrOffP.ofQ_not_mem {p : ℕ} (v : QPlace) (hp : (p : AlgebraicIntegers₃) ∉ v.ideal) : Place.ofQ p v ∉ pPlaces p := by
  intro h
  have h1 : (Place.ofQ p v).char = Filter.Germ.const p := h
  rw [Place.ofQ, Place.char_ofSeq] at h1
  have h2 : ∀ᶠ m in (NatHyperfilter : Filter ℕ), v.char = p := Filter.Germ.coe_eq.1 h1
  obtain ⟨_, h3⟩ := h2.exists
  exact UnrOffP.char_ne v hp h3

theorem UnrOffP.ofAbsGaloisRat_mem_I {p : ℕ} (v : QPlace) {g : GQ} (hg : g ∈ v.I) : ofAbsGaloisRat p g ∈ (Place.ofQ p v).I := by
  rw [Place.ofQ, Place.I_ofSeq]
  exact ofSeq_mem_limSub (Filter.Eventually.of_forall fun _ => hg)

theorem unrOff_holds : UnrOff := by
  intro p _ D K _ n x r hK _ hx hxr P hP hp g hg
  obtain ⟨hgI, hgK⟩ := Subgroup.mem_inf.1 hg
  let v : QPlace := ⟨P, hP⟩
  have hG : ofAbsGaloisRat p g ∈ D.K.G := by
    change ofAbsGaloisRat p g ∈ (D.K.K : Subgroup (𝔾 p))
    rw [hK]
    change toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ IntermediateField.fixingSubgroup K
    rw [toAbsGaloisRat_ofAbsGaloisRat]
    exact hgK
  have hoff : (⟨ofAbsGaloisRat p g, hG⟩ : D.K.G) ∈ inertiaOff D.K.G (pPlaces p) :=
    ⟨Place.ofQ p v, UnrOffP.ofQ_not_mem v hp, UnrOffP.ofAbsGaloisRat_mem_I v hgI⟩
  have h1 := hx _ hoff
  rw [hxr, toAbsGaloisRat_ofAbsGaloisRat] at h1
  exact Units.ext h1

end ArtinAllFieldsProofs.EfAuto
