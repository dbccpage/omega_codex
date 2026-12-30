import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaAndFrobenius
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.DescentAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem under_eq {k K : Fld} (h : k ≤ K) {P : Ideal Zb} {w : RamanujanSelberg.Pl k} (hw : P.under (𝓞 k) = w.asIdeal)
    {w2 : RamanujanSelberg.Pl K} (hw2 : P.under (𝓞 K) = w2.asIdeal) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    w2.under (𝓞 k) = w := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 k) (𝓞 K) Zb := IsScalarTower.of_algebraMap_eq fun x => RingOfIntegers.ext rfl
  exact HeightOneSpectrum.ext (by
    show w2.asIdeal.under (𝓞 k) = w.asIdeal
    rw [← hw2, ← hw, Ideal.under_under])

theorem under_ideal {k K : Fld} (h : k ≤ K) {P Q : Ideal Zb} (hPQ : P.under (𝓞 K) = Q.under (𝓞 K)) :
    P.under (𝓞 k) = Q.under (𝓞 k) := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower (𝓞 k) (𝓞 K) Zb := IsScalarTower.of_algebraMap_eq fun x => RingOfIntegers.ext rfl
  rw [← Ideal.under_under (B := 𝓞 K) P, hPQ, Ideal.under_under]

theorem over_of_under_eq {k K1 K2 : Fld} (hk : k ≤ K1) {P : Ideal Zb} (hPm : P.IsMaximal) {w : RamanujanSelberg.Pl K1}
    (hw : P.under (𝓞 K1) = w.asIdeal) {w2 : RamanujanSelberg.Pl K2} (hw2 : P.under (𝓞 K2) = w2.asIdeal) {u : RamanujanSelberg.Pl k}
    (hu : PlaceLiesAbove w u) : PlaceLiesAbove w2 u := by
  obtain ⟨Q, -, hQ1, hQ2⟩ := hu
  exact ⟨P, hPm, hw2, by rw [← hQ2]; exact under_ideal hk (hw.trans hQ1.symm)⟩

theorem deg_one {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h12 : K1 ≤ K2) {P : Ideal Zb} [P.IsMaximal]
    (hD : DworkFamily.St.DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2) (w2 : RamanujanSelberg.Pl K2) (hw2 : P.under (𝓞 K2) = w2.asIdeal) :
    letI := (IntermediateField.inclusion h12).toRingHom.toAlgebra
    ∀ (e : LocalCorrespondence.Ext (lf (w2.under (𝓞 K1))) (lf w2)), e.Over → e.deg = 1 := by
  letI := (IntermediateField.inclusion h12).toRingHom.toAlgebra
  haveI : IsScalarTower K1 K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro e he
  have hd := (CharactersWithLocalConditions.dict K1 K2 P).2.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact hD)
  rw [(ArtinGaloisProofs.e_deg.deg_eq w2 e he).1, ← hw2, hd.1, hd.2]

section
variable {B : Base} {D : Datum B} (A : F0 D)

theorem dec_le {K1 K2 : Fld} (hK : A.Mid K1) (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K1 ∧ A.ω g = 1) {P : Ideal Zb}
    (hPm : P.IsMaximal) (hp : (B.p : Zb) ∈ P) : DworkFamily.St.DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2 := fun g hg =>
  (mem g).2 ⟨hg.2, ArtinGaloisProofs.DescentsExistUnique.omega_eq_one_of_mem_gal_Kt A (A.spl P ⟨hPm, hp⟩ ⟨hg.1, ArtinGaloisProofs.DescentsExistUnique.mid_le_F A hK hg.2⟩)⟩

end
end ArtinGaloisProofs.DescentAtP
