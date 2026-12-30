import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ConditionalHypotheses
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.PrimeDataNonempty
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.AlgebraicallyClosedIsomorphism

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.b1_i3emb2
open Cardinal

lemma cardinal_algClosure_rat_le_aleph0 : #DworkFamily.St.Qb ≤ ℵ₀ :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ DworkFamily.St.Qb).trans (max_le (by simp) le_rfl)

lemma cardinal_algClosure_padic_eq_complex (p : ℕ) [Fact p.Prime] : ℵ₀ < #(DworkFamily.St.Ql p) ∧ #(DworkFamily.St.Ql p) = #ℂ := by
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota p
  have e : #(DworkFamily.St.Ql p) = #ℂ := Cardinal.mk_congr ι.toEquiv
  exact ⟨by rw [e, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum, e⟩

lemma iota_ext (p : ℕ) [Fact p.Prime] (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) :
    ∃ ι : DworkFamily.St.Ql p ≃+* ℂ, ∀ x, ArtinSoluble.Qb.toC x = ι (j x) := by
  letI : Algebra DworkFamily.St.Qb (DworkFamily.St.Ql p) := j.toAlgebra
  letI : Algebra DworkFamily.St.Qb ℂ := (ArtinSoluble.Qb.toC : DworkFamily.St.Qb →+* ℂ).toAlgebra
  obtain ⟨φ, hφ⟩ := ext_equiv (R := DworkFamily.St.Qb) (K := DworkFamily.St.Ql p) (L := ℂ) cardinal_algClosure_rat_le_aleph0 (cardinal_algClosure_padic_eq_complex p).1 (cardinal_algClosure_padic_eq_complex p).2
  exact ⟨φ, fun x => (hφ x).symm⟩

end ArtinGaloisProofs.b1_i3emb2

theorem ArtinGalois.BNodes3.i3EmbEx_holds : ArtinGalois.BNodes3.I3EmbEx := by
  unfold ArtinGalois.BNodes3.I3EmbEx
  intro hI hC d1 d2 M
  obtain ⟨p, hpM, hp, h7, hu, hc, hs, hi⟩ := hI hC d1 d2 M
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨d3⟩ := ArtinGaloisProofs.AuxiliaryFieldData.i3_nonempty (p := p) h7 hu hc hs hi
  obtain ⟨ι, hι⟩ := ArtinGaloisProofs.b1_i3emb2.iota_ext p d3.j
  exact ⟨p, hpM, ⟨hp⟩, { d3 with ι := ι }, hι⟩
