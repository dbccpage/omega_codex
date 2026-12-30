import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.SatakePowerRelation
set_option autoImplicit false
open scoped Classical Pointwise
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.ArithmeticDescent
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine qN IsRep)
open ArtinGalois.Fam

def triv {B : Base} (D : Datum B) : Arith D where
  μ := 1
  δ := 1
  cμ := by simpa using (continuous_const : Continuous fun _ : WeightGroup D => (1 : Ql B.p))
  cδ := by simpa using (continuous_const : Continuous fun _ : Dg D => (1 : Ql B.p))
  fδ := IsOfFinOrder.one
  χ := fun _ => 1
  fχ := fun _ => IsOfFinOrder.one
  m := fun _ => 0
  m0 := fun _ _ => rfl
  eq := fun v x => by simp

theorem arithmetic_one_of_isJ {B : Base} {D : Datum B} (A : F0 D) (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) : A.Ari 1 :=
  ⟨by simpa using (continuous_const : Continuous fun _ : A.Wax => (1 : Ql B.p)), j, triv D, hj,
    (MonoidHom.one_comp j).symm⟩

theorem desc_at (hd : DescentsExistUnique) (U : ArtinGalois.JG.At) (K0 : Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (hS : ArtinGalois.BEnd.Sol K0 U.Δ.d1.L) : ArtinGalois.IntegralGermMap.DescAt U K0 := by
  intro φ1 hφ1 P f w a hP hpP hw hq φ hφ hsat
  have hdat := U.Gr.datumOf
  have hf0 := U.Gr.initialFamilyOf
  have hE : U.B.E = U.Δ.d2.E := U.Δ.base.2.2.2.2
  have hKle : K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Gr.D.K := by
    rw [U.hK]
    show K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ≤ U.Δ.d1.L ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ DworkFamily.St.cyc U.B.p
    exact (sup_le_sup_right (sup_le_sup_right hS.1 _) _).trans le_sup_left
  have hkF : U.Gr.D.kF ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F := by
    show U.B.E ⊔ U.Gr.D.F ≤ _
    rw [hE, U.hGr]
    refine sup_le ?_ le_sup_right
    have : U.Δ.d2.E ≤ U.Δ.d2.k := by
      show U.Δ.d2.E ≤ U.Δ.d2.E ⊔ _ ⊔ _
      exact le_sup_left.trans le_sup_left
    exact this.trans (le_sup_right.trans le_sup_left)
  have hmid : U.Gr.A.Mid (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) := by
    obtain ⟨g, hg, h1, h2⟩ := U.Gr.A.onto 1 1 (Or.inl rfl)
    exact ⟨⟨hkF, g, IntermediateField.fixingSubgroup_le hKle hg, h1, h2⟩, hKle.trans le_sup_left⟩
  have hari : U.Gr.A.Ari 1 := arithmetic_one_of_isJ U.Gr.A U.Gr.axis.j U.Gr.axis.hj
  have hL : U.Gr.A.Mt ≤ K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F ⊔ U.Δ.d6.Mt := by
    rw [hf0.2.2.2.2.1, U.hGr]
    exact sup_le_sup_right le_sup_right _
  have hkkD : U.Gr.D.kk ≤ U.Gr.D.K := U.Gr.D.hkk.trans ArtinGaloisProofs.F10_two.kF_le_K_datum
  have hkk : Gal U.Gr.D.K ≤ Gal U.Δ.d7.kk := by
    rw [← hdat.2.2.1]; exact IntermediateField.fixingSubgroup_le hkkD
  have hkM : Gal (U.Gr.D.kF ⊔ U.Gr.A.M) ≤ Gal U.Δ.d7.frakKCompositumM := by
    apply IntermediateField.fixingSubgroup_le
    show U.Δ.d7.kk ⊔ U.Δ.d6.M ≤ _
    rw [← hdat.2.2.1, hf0.2.2.2.1]
    exact sup_le (U.Gr.D.hkk.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have hKM : Gal U.Gr.D.K ⊓ Gal U.Δ.d7.frakKCompositumM ≤ Gal (U.Gr.D.K ⊔ U.Gr.A.M) := by
    intro g hg
    rw [Subgroup.mem_inf] at hg
    rw [ArtinGaloisProofs.F10_two.mem_sup, hf0.2.2.2.1, ArtinGaloisProofs.F10_two.mem_sup]
    refine ⟨hg.1, ArtinGaloisProofs.F10_two.mem_gal_F_of_mem_gal_K hg.1, ?_⟩
    have h2 := hg.2
    simp only [ArtinGalois.Data.I7.frakKCompositumM] at h2
    exact (ArtinGaloisProofs.F10_two.mem_sup.1 h2).2
  have hψ : IsRep U.Δ.d7.frakKCompositumM U.Gr.A.ψ := by rw [hf0.1]; exact U.Δ.d8.hψ.1
  have := core U.Gr.A hd hari hmid hL le_sup_left U.Δ.d8.cos hψ hkk hkM hKM φ1 hφ1 P f w a hP hpP hw hq φ hφ hsat
  rw [hf0.1] at this
  exact this

end ArtinGaloisProofs.ArithmeticDescent

theorem ArtinGalois.IntegralGermMap.impAt_desc_holds : ArtinGalois.IntegralGermMap.ImpAt_desc := by
  unfold ArtinGalois.IntegralGermMap.ImpAt_desc
  intro hd U K0 _ _ hS
  exact ArtinGaloisProofs.ArithmeticDescent.desc_at hd U K0 hS
