import Gln.ArtinConjecture.GaloisFields.NumberFields.GaloisTowers.GaloisLift
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField
noncomputable section
namespace ArtinGaloisProofs.fields
open DworkFamily.St
open ArtinGalois.GaloisTowerLayers (IsPrimeDegreeGaloisStep NormalQ)

theorem fd_le' {E E' : Fld} (h : E ≤ E') [FiniteDimensional ℚ E'] : FiniteDimensional ℚ E :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (RingHom.injective _)

theorem eq_of_finrank_one {C D : Fld} (h : C ≤ D) (h1 : letI := ArtinGalois.alg h; Module.finrank C D = 1) : C = D := by
  letI := ArtinGalois.alg h
  refine le_antisymm h fun x hx => ?_
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).1 h1 ⟨x, hx⟩
  have : ((c • (1 : D) : D) : Qb) = x := congrArg Subtype.val hc
  rw [Algebra.smul_def, mul_one] at this
  rw [← this]
  exact c.2

theorem lift_step {E E' : Fld} (hs : IsPrimeDegreeGaloisStep E E') (F : Fld) [FiniteDimensional ℚ F] :
    E ⊔ F = E' ⊔ F ∨ IsPrimeDegreeGaloisStep (E ⊔ F) (E' ⊔ F) := by
  obtain ⟨h, hfin, hG, hp⟩ := hs
  haveI := hfin
  haveI : FiniteDimensional ℚ E := fd_le' h
  have hD : E' ⊔ (E ⊔ F) = E' ⊔ F := by rw [← sup_assoc, sup_of_le_left h]
  have h' : E ⊔ F ≤ E' ⊔ F := sup_le_sup_right h F
  obtain ⟨hG', hd⟩ := gal_lift h le_sup_left hD hG h'
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hd) with h1 | h1
  · exact Or.inl (eq_of_finrank_one h' h1)
  · exact Or.inr ⟨h', inferInstance, hG', h1 ▸ hp⟩

theorem lift_chain' {E E' : Fld} (h : Relation.ReflTransGen IsPrimeDegreeGaloisStep E E') (F : Fld) (hF : FiniteDimensional ℚ F) :
    Relation.ReflTransGen IsPrimeDegreeGaloisStep (E ⊔ F) (E' ⊔ F) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases lift_step hs F with he | hs'
    · rw [← he]; exact ih
    · exact ih.tail hs'

theorem chain_le {E E' : Fld} (h : Relation.ReflTransGen IsPrimeDegreeGaloisStep E E') : E ≤ E' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.1

theorem steps_of_chain' {E E' : Fld} [NumberField E] [IsTotallyComplex E] (h : Relation.ReflTransGen IsPrimeDegreeGaloisStep E E') :
    ArtinGalois.TopFieldSteps.StepsTC E E' := by
  induction h with
  | refl => exact .refl
  | @tail b c hb hs ih =>
    refine ih.tail ?_
    obtain ⟨h, hfin, hG, hp⟩ := hs
    haveI : FiniteDimensional ℚ c := hfin
    haveI : FiniteDimensional ℚ b := fd_le' h
    haveI nb : NumberField b := ⟨⟩
    haveI nc : NumberField c := ⟨⟩
    letI := ArtinGalois.alg (chain_le hb)
    exact ⟨h, nb, nc, isTotallyComplex_of_algebra E b, hG, hp⟩

theorem gal_sup' {k k' L K : Fld} (hS : ArtinGalois.FieldTowers.Setting k k' L K) (F : Fld) [FiniteDimensional ℚ F]
    (h : k' ⊔ F ≤ L ⊔ F) : letI := ArtinGalois.alg h; IsGalois ↥(k' ⊔ F) ↥(L ⊔ F) := by
  haveI : FiniteDimensional ℚ L := hS.fin
  haveI : FiniteDimensional ℚ k' := fd_le' (hS.le2.trans hS.le3)
  have hk'L : k' ≤ L := hS.le2.trans hS.le3
  have hD : L ⊔ (k' ⊔ F) = L ⊔ F := by rw [← sup_assoc, sup_of_le_left hk'L]
  exact (gal_lift hk'L le_sup_left hD hS.gal2 h).1

end ArtinGaloisProofs.fields
