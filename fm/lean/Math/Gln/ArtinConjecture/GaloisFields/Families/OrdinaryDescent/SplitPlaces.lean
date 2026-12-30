import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Statement
import Gln.ArtinConjecture.GaloisFields.NumberFields.DecompositionGroups.FrobeniusWeilElement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ResidueLift
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceOrdinarity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt)
open LocalCorrespondence (lf)

variable {F K : Fld} [NumberField F] [NumberField K]

theorem under_eq (h : F ≤ K) {w : RamanujanSelberg.Pl K} {v : RamanujanSelberg.Pl F} (ho : PlaceLiesAbove w v) :
    letI := ArtinGalois.alg h; w.under (𝓞 F) = v := by
  letI := ArtinGalois.alg h
  obtain ⟨P, -, hPK, hPF⟩ := ho
  refine HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
  show algebraMap (𝓞 F) (𝓞 K) y ∈ w.asIdeal ↔ y ∈ v.asIdeal
  have zb : algebraMap (𝓞 K) Zb (algebraMap (𝓞 F) (𝓞 K) y) = algebraMap (𝓞 F) Zb y := RingOfIntegers.ext rfl
  rw [← hPK, ← hPF, Ideal.mem_comap, Ideal.mem_comap, zb]

theorem ram_one (h : F ≤ K) {w : RamanujanSelberg.Pl K} {v : RamanujanSelberg.Pl F} (ho : PlaceLiesAbove w v)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → DecompositionGroupAt P ⊓ Gal F ≤ Gal K) :
    letI := ArtinGalois.alg h; w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  letI := ArtinGalois.alg h
  obtain ⟨P, hP, hPK, hPF⟩ := ho
  haveI := hP
  haveI : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← hPK, WeilDeligneTheory.ram_eq, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
  exact Subgroup.relIndex_eq_one.2
    (le_trans (inf_le_inf_right _ fun g hg => Ideal.inertia_le_stabilizer P hg) (hdec P hP hPF))

theorem inert_one (h : F ≤ K) {w : RamanujanSelberg.Pl K} {v : RamanujanSelberg.Pl F} (ho : PlaceLiesAbove w v)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → DecompositionGroupAt P ⊓ Gal F ≤ Gal K) :
    letI := ArtinGalois.alg h; w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  letI := ArtinGalois.alg h
  have hu := under_eq h ho
  have := w.isMaximal
  have := v.isMaximal
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← hu]; rfl⟩
  have hsurj : Function.Surjective (algebraMap (𝓞 F ⧸ v.asIdeal) (𝓞 K ⧸ w.asIdeal)) := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨P, hPm, hPK, hPF⟩ := ho
    have hne : P.under (𝓞 F) ≠ ⊥ := by
      rw [hPF]
      exact v.ne_bot
    obtain ⟨y, hy⟩ := ArtinGaloisProofs.NebentypusDeterminant.res_exists F K P hne (hdec P hPm hPF) a
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    show Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 F) (𝓞 K) y) = _
    have zb : algebraMap (𝓞 K) Zb (algebraMap (𝓞 F) (𝓞 K) y) = algebraMap (𝓞 F) Zb y := RingOfIntegers.ext rfl
    rw [eq_comm, Ideal.Quotient.eq, ← hPK, Ideal.mem_comap, map_sub, zb]
    exact hy
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal]
  refine le_antisymm ?_ Module.finrank_pos
  refine (finrank_le_one (1 : 𝓞 K ⧸ w.asIdeal) fun z => ?_)
  obtain ⟨r, hr⟩ := hsurj z
  exact ⟨r, by rw [Algebra.smul_def, mul_one, hr]⟩

theorem deg_one (h : F ≤ K) {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (ho : PlaceLiesAbove w v)
    (hdec : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 F) = v.asIdeal → DecompositionGroupAt P ⊓ Gal F ≤ Gal K)
    (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : EOv h e) : e.deg = 1 := by
  letI := ArtinGalois.alg h
  exact ArtinGaloisProofs.DescentAtP.deg_of_surj e
    (ArtinGaloisProofs.decLayer.deg1 w v (under_eq h ho) (ram_one h ho hdec) (inert_one h ho hdec) e he).1

end ArtinGaloisProofs.SplitPlaceOrdinarity
