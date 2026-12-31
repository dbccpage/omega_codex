import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.IsobaricAtOrigin

set_option autoImplicit false

open Polynomial Filter ArtinGalois.Fam ArtinGalois.BImp
open scoped NumberField Classical

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

theorem germ_hecke_compatibility_conditional (U : ArtinGalois.JG.At) (V : ArtinGalois.JG.GermData U) (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)]
    (hS : ArtinGalois.BEnd.Sol K0 U.Δ.d1.L)
    (hH1 : ∀ φ1, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 → ∀ (w : RamanujanSelberg.Pl ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) a i,
      (U.B.p : 𝓞 ↥(K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) ∉ w.asIdeal → SatAt w φ1 a → (hp U.B a).coeff i ∈ Oof U.B U.c.Ep)
    (hH2 : ∀ z : DworkFamily.St.Ql U.B.p, z ^ (DworkFamily.St.Gal U.Gr.D.K).relIndex (DworkFamily.St.Gal (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F)) = 1 →
      z ∈ Oof U.B U.c.Ep)
    (intg : ∀ s : WeightDiamondIwasawaAlgebra U.Gr.D U.c, ∃ u, V.j (V.g (algebraMap (WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT s)) =
      MvPowerSeries.map (toE U.S.E) u)
    (F2b : ∀ (T : Cmp (U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (kF_le_sup₂ U K0) (le_K U K0 hS.1)) U.c)
      (x1 : T.A →+* DworkFamily.St.Ql U.B.p) (g1 : T.A →+* Germ U.Gr.D U.c),
      (∃ φ1 χ, U.Gr.A.IsDesc (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) φ1 ∧ Arith.IsOrigin χ ∧ T.IsPt χ x1 φ1) →
      ToGerm (D := U.Gr.D.sub (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (kF_le_sup₂ U K0) (le_K U K0 hS.1)) x1 g1 →
      ClosedPointRootsOn U V K0 (kF_le_sup₂ U K0) (le_K U K0 hS.1) T g1) :
    ImpF2 U.Δ.d8 U.Δ.d9 U.S.E (ArtinGalois.JG.GermOf U V) K0 := by
  have hsol := sol_K1 U K0 hS
  obtain ⟨hOK, ⟨φ1, hφ1⟩, -⟩ := U.hF.f13_0 U.B U.Gr.D U.Gr.A U.c U.Gr.φ0 U.Gr.seed
    (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (kF_le_sup₂ U K0) (le_K U K0 hS.1) hsol
  obtain ⟨𝔊1, hcan⟩ := U.hF.complexes U.B _ U.c hOK
  obtain ⟨T, x1, -, ⟨χ, hχ, hpt⟩, -, -, ⟨hloc, hfin, -, -, -⟩, ⟨e, -, -, he, hpow, g1, hg1, hg1e⟩, hc⟩ :=
    U.hF.f13_1 U.B U.Gr.D U.c U.Gr.𝔊 U.Gr.φ0 U.Gr.fam U.Gr.A U.Gr.seed (K0 ⊔ U.Δ.d2.k ⊔ U.Δ.d9.F) (kF_le_sup₂ U K0)
      (le_K U K0 hS.1) hsol φ1 hφ1 (hH1 φ1 hφ1) hH2 𝔊1 hcan
  exact hecke_compatibility_of_base_change_family U V K0 _ _ T hfin e he hpow g1 hg1e intg (F2b T x1 g1 ⟨φ1, χ, hφ1, hχ, hpt⟩ hg1)
    (isobaric_sum_above_origin U V K0 _ _ T x1 g1 ⟨φ1, χ, hφ1, hχ, hpt⟩ hg1 hc)

end ArtinGaloisProofs.ReflectedHeckePolynomial
