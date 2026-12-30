import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
set_option autoImplicit false
open scoped Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Sel

theorem ArtinGalois.Sel.locDeg_holds : ArtinGalois.Sel.LocDeg := by
  unfold ArtinGalois.Sel.LocDeg
  intro p _ F V hF hV
  classical
  obtain ⟨⟨hmax, hdist⟩, -⟩ := hV
  obtain ⟨w0, hw0⟩ := ArtinSoluble.QPlace.exists_char_eq (Fact.out : p.Prime)
  have hg : ∀ P ∈ V, ∃ g : G, g • w0.ideal = P := by
    intro P hP
    obtain ⟨hm, hp⟩ := hmax P hP
    let v : ArtinSoluble.QPlace := ⟨P, hm⟩
    have hv : v.char = p := ArtinSoluble.QPlace.char_eq_of_mem (Fact.out : p.Prime) hp
    obtain ⟨g, hg⟩ := ArtinSoluble.QPlace.exists_smul_eq (v := w0) (w := v) (hw0.trans hv.symm)
    exact ⟨g, congrArg ArtinSoluble.QPlace.ideal hg⟩
  choose! gP hgP using hg
  let β : V → Type := fun P => Dec P.1 ⧸ (Gal F).subgroupOf (Dec P.1)
  let f : (Σ P : V, β P) → G ⧸ Gal F := fun x =>
    (QuotientGroup.mk ((gP x.1.1)⁻¹ * ((Quotient.out x.2 : Dec x.1.1) : G)) : G ⧸ Gal F)
  have hinj : Function.Injective f := by
    rintro ⟨⟨P, hP⟩, a⟩ ⟨⟨P', hP'⟩, b⟩ hab
    simp only [f] at hab
    rw [QuotientGroup.eq] at hab
    set d : G := ((Quotient.out a : Dec P) : G) with hd
    set d' : G := ((Quotient.out b : Dec P') : G) with hd'
    have hdP : d • P = P := (Quotient.out a).2
    have hdP' : d' • P' = P' := (Quotient.out b).2
    have hsame : P = (((gP P)⁻¹ * d)⁻¹ * ((gP P')⁻¹ * d')) • P' := by
      have hw : (gP P')⁻¹ • P' = w0.ideal := by rw [inv_smul_eq_iff]; exact (hgP P' hP').symm
      have hdi : d⁻¹ • P = P := by rw [inv_smul_eq_iff]; exact hdP.symm
      rw [mul_smul, mul_smul, hdP', hw, mul_inv_rev, inv_inv, mul_smul, hgP P hP, hdi]
    have hPP : P' = P := hdist P' hP' P hP ⟨_, hab, hsame⟩
    subst hPP
    have hq : a = b := by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have : ((gP P')⁻¹ * d)⁻¹ * ((gP P')⁻¹ * d') = d⁻¹ * d' := by group
      rw [this] at hab
      simpa [hd, hd'] using hab
    subst hq
    rfl
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hidx : Module.finrank ℚ F = (Gal F).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb F
  have : (Gal F).FiniteIndex := ⟨by omega⟩
  have hfin : Finite (G ⧸ Gal F) := Subgroup.finite_quotient_of_finiteIndex
  have hS : Finite (Σ P : V, β P) := Finite.of_injective f hinj
  have hB : ∀ P : V, Finite (β P) := fun P => Finite.of_injective (Sigma.mk P) sigma_mk_injective
  calc ∑ P ∈ V, (Gal F).relIndex (Dec P) = ∑ P : V, Nat.card (β P) := by
        rw [← Finset.sum_coe_sort V]; rfl
    _ = Nat.card (Σ P : V, β P) := (Nat.card_sigma).symm
    _ ≤ Nat.card (G ⧸ Gal F) := Nat.card_le_card_of_injective f hinj
    _ = Module.finrank ℚ F := by rw [hidx]; rfl
