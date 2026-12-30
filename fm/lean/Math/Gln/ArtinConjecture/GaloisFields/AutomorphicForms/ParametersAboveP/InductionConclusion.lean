import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.GlobalInduction
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InductionAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem p_mem {E1 E2 : Fld} [NumberField E1] [NumberField E2] (hle : E1 ≤ E2) (n : ℕ) (v : RamanujanSelberg.Pl E1) (z : RamanujanSelberg.Pl E2)
    (hz : letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra; z.under (𝓞 E1) = v)
    (hv : (n : 𝓞 E1) ∈ v.asIdeal) : (n : 𝓞 E2) ∈ z.asIdeal := by
  letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  subst hz
  have : algebraMap (𝓞 E1) (𝓞 E2) (n : 𝓞 E1) ∈ z.asIdeal := hv
  rwa [map_natCast] at this

theorem ext_dat (hL : LocalCorrespondence.LLC) (hSpl : ArtinGalois.Fam.InductionAtP.SplDeg) {B : Base} {D : Datum B} (A : F0 D) {E1 E2 : Fld} [NumberField E1]
    [NumberField E2] (hle : E1 ≤ E2) (hF : D.F ≤ E1) (hK : E2 ≤ A.TildeCompositumField) (v : RamanujanSelberg.Pl E1) (z : RamanujanSelberg.Pl E2)
    (hp : (B.p : 𝓞 E2) ∈ z.asIdeal)
    (hz : letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra; z.under (𝓞 E1) = v) :
    ∃ e : LocalCorrespondence.Ext (lf v) (lf z), EOv hle e ∧ e.deg = 1 ∧ (lf z).q = (lf v).q := by
  letI : Algebra E1 E2 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  subst hz
  obtain ⟨e, he⟩ := hL.2.1.2.2 E1 E2 z
  obtain ⟨hr, hi⟩ := hSpl B D A E1 E2 hle hF hK z hp
  obtain ⟨hd, hq⟩ := ArtinGaloisProofs.e_deg.deg_eq z e he
  exact ⟨e, he, by rw [hd, hr, hi], by rw [hq, hi, pow_one]⟩

theorem join : ArtinGalois.Fam.InductionAtP.N_join := by
  intro hPlc hWd
  have hSpl := splDeg
  unfold ArtinGalois.Fam.DescentLocalUnramified.IndAtP
  intro _ hPFld _ hNotInvariantOfWeights hPLoc hIns _ _ hdesc hWt B D A η hη _ _ _ χ hχ hBel K _ h hω φ hφ
  obtain ⟨-, hFD, -⟩ := hPFld B D A K h hω
  let _ : NumberField ↥(K ⊔ A.Mt) := ⟨⟩
  obtain ⟨hML, χ', hχ', ⟨hfd, hWI⟩, hloc⟩ := glob hPFld hNotInvariantOfWeights hPLoc hIns hdesc hWt A η hη χ hχ hBel K h hω φ hφ
  unfold ArtinGalois.Fam.DescentLocalUnramified.IsSumOfCharactersAboveP
  intro ar ε r hr w hw V hV
  have hKt : K ⊔ A.Mt ≤ A.TildeCompositumField := sup_le h.2 le_sup_right
  have hFK : D.F ≤ K := (le_sup_right : D.F ≤ D.kF).trans h.1.1
  have hFG : D.F ≤ D.kF ⊔ A.M := ArtinGalois.Fam.DescentLocalUnramified.hF0 D A
  obtain ⟨z, y, hyinj, hycov, hzy⟩ := hPlc B D A K hML h hω w hw
  have hpz : ∀ j, (B.p : 𝓞 ↥(K ⊔ A.Mt)) ∈ (z j).1.asIdeal := fun j =>
    p_mem (le_sup_left : K ≤ K ⊔ A.Mt) B.p w (z j).1 (z j).2 hw
  have ex2 : ∀ j, ∃ e : LocalCorrespondence.Ext (lf w) (lf (z j).1), EOv (le_sup_left : K ≤ K ⊔ A.Mt) e ∧ e.deg = 1 ∧
      (lf (z j).1).q = (lf w).q := fun j =>
    ext_dat hIns.llc hSpl A le_sup_left hFK hKt w (z j).1 (hpz j) (z j).2
  have ex1 : ∀ j, ∃ e : LocalCorrespondence.Ext (lf (y j)) (lf (z j).1), EOv hML e ∧ e.deg = 1 ∧
      (lf (z j).1).q = (lf (y j)).q := fun j =>
    ext_dat hIns.llc hSpl A hML hFG hKt (y j) (z j).1 (hpz j) (hzy j).1
  choose e2 he2 hd2 hq2 using ex2
  choose e1 he1 hd1 hq1 using ex1
  have hCu : IsAlmostSphericalCuspForm χ := ⟨hχ, hBel.1⟩
  have exP : ∀ j, ∃ P : LocalCorrespondence.WD (lf (y j)) 1, ArtinGalois.Aut.HasFiniteLocalParameter r (y j) χ P := fun j =>
    ((hIns.smo _ 1 χ one_pos hCu).1 ar ε r hr (y j)).1
  choose P' hP' using exP
  obtain ⟨V', e, U, Vi, hres1, hE, hind, hsum⟩ :=
    hWd (lf w) D.N (fun j => lf (y j)) (fun j => lf (z j).1) e1 e2 hIns.llc hd1 hd2 hq2 hq1 P'
  have hV' : ∀ j, ArtinGalois.Aut.HasFiniteLocalParameter r (z j).1 χ' (V' j) := fun j =>
    hloc ar ε r hr (y j) (z j).1 (e1 j) (P' j) (V' j) (he1 j) (hP' j) (hres1 j)
  have hl3 := hIns.l3b K (K ⊔ A.Mt) le_sup_left B.p B.fp.out.pos χ' hχ' φ hφ.1 hfd hWI w (Fin D.N) z e2 he2
    ar ε r hr V' hV' Vi hind U hsum
  refine ⟨U, y, e, P', hl3.2 V hV, hyinj, hycov, fun j => ⟨(hE j).1, ?_, (hzy j).2.1, hP' j, (hE j).2.2, (hzy j).2.2⟩⟩
  intro x
  apply (e2 j).f.injective
  rw [(hE j).2.1, he1 j, he2 j]
  rfl

end ArtinGaloisProofs.InductionAtP
