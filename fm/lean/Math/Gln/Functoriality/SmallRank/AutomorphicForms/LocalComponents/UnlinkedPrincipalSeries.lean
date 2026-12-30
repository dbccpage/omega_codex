import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces
open scoped Classical
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ}

theorem gal_closure (N : Fld) [FiniteDimensional ℚ N] :
    ∃ L : Fld, N ≤ L ∧ FiniteDimensional ℚ L ∧ GalOver ⊥ L := by
  have : Normal ℚ (IntermediateField.normalClosure ℚ N Qb) := normalClosure.normal ℚ N Qb
  refine ⟨IntermediateField.normalClosure ℚ N Qb, IntermediateField.le_normalClosure N, inferInstance,
    bot_le, fun g _ h hh => mem_Gal.2 fun x hx => ?_⟩
  have hm : g⁻¹ x ∈ IntermediateField.normalClosure ℚ N Qb := by
    have := AlgEquiv.restrictNormal_commutes (g⁻¹) (IntermediateField.normalClosure ℚ N Qb) ⟨x, hx⟩
    rw [← show (algebraMap _ Qb) (⟨x, hx⟩ : IntermediateField.normalClosure ℚ N Qb) = x from rfl, ← this]
    exact SetLike.coe_mem _
  have e := mem_Gal.1 hh _ hm
  simp only [AlgEquiv.mul_apply, e]
  exact AlgEquiv.apply_symm_apply g x

theorem ex_N (x : WeilDeligneTheory.Pt) (χ : BaseChangeAndInduction.Chr x) (hc : Continuous χ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine x.P ⊓ Gal x.k, g ∈ Gal N → chQ x χ g = 1 := by
  obtain ⟨m, hm⟩ := WeilDeligneTheory.F.exists_principalUnits_le_ker χ hc
  obtain ⟨N, hN, H⟩ := WeilDeligneTheory.F.rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (WeilDeligneTheory.F.isOpen_principalUnits₃ x.v m)
  refine ⟨N, hN, fun g hg hN' => ?_⟩
  lift g to x.W using (weil.le x).1 hg
  rw [DefiniteUnitaryGroup.weilCharacter_apply, hm _ (H g hg hN'), Units.val_one]

theorem ex_N_all (x : WeilDeligneTheory.Pt) (Y : Multiset (BaseChangeAndInduction.Chr x)) (hc : ∀ χ ∈ Y, Continuous χ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ χ ∈ Y, ∀ g ∈ Ine x.P ⊓ Gal x.k, g ∈ Gal N → chQ x χ g = 1 := by
  induction Y using Multiset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | cons a Y ih =>
    obtain ⟨N1, f1, h1⟩ := ex_N x a (hc a (Multiset.mem_cons_self a Y))
    obtain ⟨N2, f2, h2⟩ := ih fun χ hχ => hc χ (Multiset.mem_cons_of_mem hχ)
    refine ⟨N1 ⊔ N2, inferInstance, fun χ hχ g hg hN => ?_⟩
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hN
    rcases Multiset.mem_cons.1 hχ with rfl | hχ
    · exact h1 g hg g1
    · exact h2 χ hχ g hg g2

theorem card_eq_dm_of_supp_eq_map_ch {x : WeilDeligneTheory.Pt} {a : Cl x} (h : 0 < dm a) (Y : Multiset (BaseChangeAndInduction.Chr x)) (hc : ∀ χ ∈ Y, Continuous χ)
    (e : supp a = Y.map BaseChangeAndInduction.ch) : Multiset.card Y = dm a := by
  rw [← BaseChangeAndInduction.rk_supp h, e, BaseChangeAndInduction.rk, Multiset.map_map,
    Multiset.map_congr rfl fun χ hχ => show (dm ∘ BaseChangeAndInduction.ch) χ = 1 from BaseChangeAndInduction.dim_charClass (hc χ hχ)]
  simp

variable {π : Cusp K (Fin n)} {P : Ideal Zb} {X : Multiset (G → ℂ)}

theorem card_eq_of_isUnlinkedPrincipalSeries (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) (h : IsUnlinkedPrincipalSeries π P X) : Multiset.card X = n := by
  obtain ⟨hP, Y, hs, hY, hr⟩ := h
  have hdm : dm (clP π P hP) = n := (hG K n π (pt K P hP).v hn).2.2.2.1
  rw [← Multiset.card_eq_card_of_rel hr, card_eq_dm_of_supp_eq_map_ch (by rw [hdm]; exact hn) Y
    (fun χ hχ => (hY χ hχ).1) hs, hdm]

theorem isUnlinkedPrincipalSeries_of_rel (h : IsUnlinkedPrincipalSeries π P X) {X' : Multiset (G → ℂ)}
    (h' : Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X X') : IsUnlinkedPrincipalSeries π P X' := by
  obtain ⟨hP, Y, hs, hY, hr⟩ := h
  exact ⟨hP, Y, hs, hY, rel_comp (fun _ _ _ a b g hg => (a g hg).trans (b g hg)) hr h'⟩

theorem exists_field_trivialising_principalSeries (h : IsUnlinkedPrincipalSeries π P X) : ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧
    ∀ ξ ∈ X, ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, ξ g = 1 := by
  obtain ⟨hP, Y, -, hY, hr⟩ := h
  obtain ⟨N, fN, hN⟩ := ex_N_all _ Y fun χ hχ => (hY χ hχ).1
  obtain ⟨L, NL, fL, gL⟩ := gal_closure N
  refine ⟨L, fL, gL, fun ξ hξ g hg => ?_⟩
  obtain ⟨χ, hχ, e⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 hr) hξ
  exact (e g hg.1).symm.trans (hN χ hχ g hg.1 (Gal_anti NL hg.2))

theorem isPotentiallyPrincipalSeries_of_unlinked (hn : 0 < n) (hu : π.Unitary) (h : IsUnlinkedPrincipalSeries π P X) : IsPotentiallyPrincipalSeries π P X := by
  obtain ⟨hP, Y, hs, hY, hr⟩ := h
  refine ⟨K, inferInstance, le_rfl, hn, {AutomorphicTensorProduct.cf π hn}, Relation.ReflTransGen.refl, inf_le_right,
    fun π' hπ' => ?_, AutomorphicTensorProduct.isWeakBaseChange_refl _, hP, Y, ?_, hY, hr⟩
  · rw [Multiset.mem_singleton] at hπ'; subst hπ'; exact hu
  · rw [Multiset.singleton_bind]; exact hs

end kb
end PolarisedDeformation
