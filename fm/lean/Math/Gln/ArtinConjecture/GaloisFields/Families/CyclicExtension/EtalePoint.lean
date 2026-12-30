import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_one
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem p_et : ArtinGalois.Fam.F12_one.P_et := by
  intro _ hUp hFk B D c 𝔊 φ0 𝓕 Q _ χ x Fs hAp hQ
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, hFK, -⟩ := (hFk B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, -, hJg, hJe⟩, -⟩ := hP
  have hg : C.Good ((x.comp (algebraMap 𝓕.A 𝓕.TT)).comp 𝓕.π) := hAp.1.1
  obtain ⟨a, haJ, hxa⟩ := (hJg (Ql B.p) (x.comp (algebraMap 𝓕.A 𝓕.TT))).1 hg
  have hbij := hFK.2 J hJg a haJ
  have : Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a) := hJe a haJ
  let e : Localization.Away a ≃ₐ[WeightDiamondIwasawaAlgebra D c] Localization.Away (algebraMap 𝓕.A 𝓕.TT a) :=
    AlgEquiv.ofBijective ⟨Localization.awayMap (algebraMap 𝓕.A 𝓕.TT) a, fun s => by
      rw [IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) 𝓕.A (Localization.Away a),
        IsScalarTower.algebraMap_apply (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (Localization.Away (algebraMap 𝓕.A 𝓕.TT a))]
      show Localization.awayMap (algebraMap 𝓕.A 𝓕.TT) a
        (algebraMap 𝓕.A (Localization.Away a) (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s)) = _
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      rfl⟩ hbij
  have : Algebra.FormallyEtale (WeightDiamondIwasawaAlgebra D c) (Localization.Away (algebraMap 𝓕.A 𝓕.TT a)) :=
    Algebra.FormallyEtale.of_equiv e
  have hsub := (Algebra.basicOpen_subset_etaleLocus_iff (R := WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT)
    (f := algebraMap 𝓕.A 𝓕.TT a)).2 this
  have htQ : algebraMap 𝓕.A 𝓕.TT a ∉ Q := fun h => hxa (hQ h)
  exact hsub (show (⟨Q, inferInstance⟩ : PrimeSpectrum 𝓕.TT) ∈ PrimeSpectrum.basicOpen (algebraMap 𝓕.A 𝓕.TT a) from htQ)
end ArtinGaloisProofs.F12_one
