import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.ArtinRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeValueAtP
open ArtinGalois.Fam ArtinGalois.Fam.DescentLocalUnramified ArtinGalois.Fam.CharacterUnramifiedAtP ArtinGalois.Fam.HeckeValueAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)

theorem join : ArtinGalois.Fam.HeckeValueAtP.N_join := by
  unfold ArtinGalois.Fam.HeckeValueAtP.N_join
  intro h1 h2 h4
  unfold SmallVal
  intro _ hI h10 hW B D A η hA hOK hS0 _ χ hχ hB a ε r hL w' P' hp hP K1 _ h w e U hdeg hFC hRes hSm j χa hJ hμ
    v _ _ x z hx hz
  obtain ⟨k, hk⟩ := hW B D A η hA
  have hk' : KOk B D A η k := hk
  obtain ⟨hTC, s, hsE, hsk⟩ := h1 hI h10 hW B D A η hA hOK hS0 _ χ hχ hB k hk'
  have hp0 : ((B.p : ℕ) : (lf w').K) ≠ 0 := by
    have := B.fp.out.pos
    exact_mod_cast (Nat.cast_ne_zero (R := (lf w').K)).2 (by omega)
  let x' : (lf w').Kˣ := Units.mk0 _ hp0
  have hz' : ∀ g : (lf w').W, a (lf w') g = x' → P'.ρ g 0 0 = z :=
    resArt hI.llc (lf w') (lf w) e hdeg a ε r hL P' U hRes B.p z x' x rfl hx hz
  have hv := h2 hI B.p B.iC _ χ hχ s hsE a ε r hL w' P' hp hP x' z rfl hz'
  rw [hv, h4 hI h10 B D A η hA hOK hS0 _ w' hp hSm K1 h w e hdeg hFC j χa hJ hμ k hk' s hsk]

end ArtinGaloisProofs.HeckeValueAtP
