import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.FieldTowers.SplitPlaces

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.FieldTowerEmbeddings
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.RecurrencesAndSeparation

theorem main : St_pt → St_em1 → St_em := by
  intro hpt hem F K M _ _ _ _ _ _ _ _ _ o N S hS u hu hP
  have A : ∀ g : K →ₐ[F] M, (gU g u).under (𝓞 F) = u.under (𝓞 F) ∧
      (gU g u).asIdeal.inertiaDeg (𝓞 F) = 1 ∧ gF g u = 1 := by
    intro g
    letI := g.toRingHom.toAlgebra
    have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
    exact tw hpt u hP
  have B : ∀ w : Pl K, w.under (𝓞 F) = u.under (𝓞 F) → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
      w.asIdeal.inertiaDeg (𝓞 F) = 1 ∧ ∃ g : K →ₐ[F] M, gU g u = w := by
    intro w hw
    letI := o.toRingHom.toAlgebra
    have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun x => (o.commutes x).symm)
    obtain ⟨h1, h2, σ, hσ⟩ := place_over_split_place_degree_one hpt hem N S hS u hu hP w hw
    refine ⟨h1, h2, (σ : M →ₐ[F] M).comp o, ?_⟩
    apply HeightOneSpectrum.ext
    ext x
    rw [hσ x]
    rfl
  let f' : (K →ₐ[F] M) → {w : Pl K // w.under (𝓞 F) = u.under (𝓞 F)} := fun g => ⟨gU g u, (A g).1⟩
  have hs : Function.Surjective f' := fun w => by
    obtain ⟨g, hg⟩ := (B w.1 w.2).2.2
    exact ⟨g, Subtype.ext hg⟩
  have : Finite {w : Pl K // w.under (𝓞 F) = u.under (𝓞 F)} := Finite.of_surjective f' hs
  have hc : Nat.card (K →ₐ[F] M) = Module.finrank F K := by
    rw [← Fintype.card_eq_nat_card]
    refine AlgHom.card_of_splits F K M (fun x => ?_)
    rw [← minpoly.algHom_eq o o.injective x]
    exact Normal.splits inferInstance (o x)
  have hb := hs.bijective_of_nat_card_le
    (hc.le.trans (cnt (u.under (𝓞 F)) (fun w hw => ⟨(B w hw).1, (B w hw).2.1⟩)))
  refine ⟨⟨fun g _ => (A g).1, fun a _ b _ hab => hb.1 (Subtype.ext hab), fun w hw => ?_⟩,
    fun g => (A g).2.2, fun w hw => (B w hw).2.1⟩
  obtain ⟨g, hg⟩ := (B w hw).2.2
  exact ⟨g, trivial, hg⟩

end GeneralLinearForms.Proofs₂.FieldTowerEmbeddings
