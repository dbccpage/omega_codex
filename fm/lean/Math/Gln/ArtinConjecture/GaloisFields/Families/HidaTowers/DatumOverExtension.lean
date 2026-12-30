import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ChainData
import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.TwoAlteredData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReachedChainDatum
open DworkFamily.St (Fld Gal)
open ArtinGalois.Fam (Datum PlaceLiesAbove Reach)

variable {B : ArtinGalois.Fam.Base}

abbrev mk (D : Datum B) (K1 : Fld) [NumberField K1] (h : D.K ≤ K1) (S0' : Finset (RamanujanSelberg.Pl D.F))
    (hS : D.S0 ⊆ S0') (nn' : Ideal (𝓞 D.F)) (hnn' : nn' ≠ ⊥) : Datum B :=
  { D with
    K := K1
    nK := ‹NumberField K1›
    hEK := D.hEK.trans h
    hFK := D.hFK.trans h
    S0 := S0'
    hS0 := fun v hv => hS (D.hS0 v hv)
    nn := nn'
    hnn := hnn'
    r := 0
    q := fun i => i.elim0
    hq := fun x => x.1.elim0
    qS := fun i => i.elim0
    qt := fun i => i.elim0
    hqt := fun i => i.elim0
    q_splitsCompletely := fun i => i.elim0
    qnorm := fun i => i.elim0
    unif := fun i => i.elim0
    hunif := fun i => i.elim0
    lg := fun i => i.elim0
    hlg := fun i => i.elim0 }

theorem eq_of_liesOver_same_field {A : Fld} {v' v : RamanujanSelberg.Pl A} (h : PlaceLiesAbove v' v) : v' = v := by
  obtain ⟨P, -, h1, h2⟩ := h
  exact HeightOneSpectrum.ext (h1.symm.trans h2)

theorem liesOver_self_place {A : Fld} [NumberField A] (v : RamanujanSelberg.Pl A) : PlaceLiesAbove v v := by
  obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over v
  exact ⟨P, hP, e, e⟩

theorem exists_place_liesOver₄ (D : Datum B) (v : RamanujanSelberg.Pl D.F) : ∃ w : RamanujanSelberg.Pl D.K, PlaceLiesAbove w v := by
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.e_e51.exists_over (K := D.K) v
  obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w
  refine ⟨w, P, hP, e, ?_⟩
  rw [← hw]
  show _ = (w.asIdeal).under (𝓞 D.F)
  rw [← e, Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
  exact congrArg (fun g => Ideal.comap g P) (RingHom.ext fun x => Subtype.ext rfl)

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨e, he⟩ := hs; exact ih.trans he.1

theorem reach_chain (F : ℕ → Fld) (e : ℕ → ℕ) (m : ℕ) (h : ∀ i < m, ArtinGalois.Data.CycExt (e i) (F i) (F (i + 1))) :
    ∀ i ≤ m, Reach (F 0) (F i) := by
  intro i
  induction i with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ i ih => intro hi; exact (ih (by omega)).tail ⟨e i, h i (by omega)⟩

end ArtinGaloisProofs.ReachedChainDatum
