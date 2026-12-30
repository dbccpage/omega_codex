import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberShape.InertPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.memShape

theorem pairs : ∀ (n : ℕ) (t : Multiset ℂ), Multiset.card t = 2 * n + 1 → t.map (·⁻¹) = t →
    (∀ z ∈ t, z ≠ 0) → t.prod = 1 → ∃ l : Fin n → ℂ, t = {1} + ∑ j, {l j, (l j)⁻¹} := by
  intro n
  induction n with
  | zero =>
    intro t hc _ _ hp
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hc
    exact ⟨Fin.elim0, by simpa using hp⟩
  | succ n ih =>
    intro t hc hi h0 hp
    suffices H : ∃ a s, t = a ::ₘ a⁻¹ ::ₘ s by
      obtain ⟨a, s, rfl⟩ := H
      have ha : a ≠ 0 := h0 a (by simp)
      have hs : s.map (·⁻¹) = s := by
        simp only [Multiset.map_cons, inv_inv] at hi
        rw [Multiset.cons_swap] at hi
        exact (Multiset.cons_inj_right _).1 ((Multiset.cons_inj_right _).1 hi)
      obtain ⟨l, hl⟩ := ih s (by simp only [Multiset.card_cons] at hc; omega) hs
        (fun z hz => h0 z (by simp [hz])) (by
          simpa [Multiset.prod_cons, ← mul_assoc, mul_inv_cancel₀ ha] using hp)
      refine ⟨Fin.cons a l, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [add_left_comm, ← hl]
      simp [Multiset.insert_eq_cons, Multiset.cons_add]
    by_cases hA : ∃ a ∈ t, a⁻¹ ≠ a
    · obtain ⟨a, ha, hne⟩ := hA
      have hm : a⁻¹ ∈ t.erase a := (Multiset.mem_erase_of_ne hne).2 (hi ▸ Multiset.mem_map_of_mem _ ha)
      exact ⟨a, (t.erase a).erase a⁻¹, by rw [Multiset.cons_erase hm, Multiset.cons_erase ha]⟩
    · push Not at hA
      by_cases hN : t.Nodup
      · exfalso
        have hsub : t.toFinset ⊆ ({1, -1} : Finset ℂ) := by
          intro z hz
          have hz' := Multiset.mem_toFinset.1 hz
          have h := mul_inv_cancel₀ (h0 z hz')
          rw [hA z hz'] at h
          rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]
        have h1 := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [Multiset.toFinset_card_of_nodup hN] at h1
        omega
      · rw [Multiset.nodup_iff_count_le_one] at hN
        push Not at hN
        obtain ⟨a, ha⟩ := hN
        have h1 : a ∈ t := Multiset.count_pos.1 (by omega)
        have h2 : a ∈ t.erase a := Multiset.count_pos.1 (by rw [Multiset.count_erase_self]; omega)
        exact ⟨a, (t.erase a).erase a, by rw [hA a h1, Multiset.cons_erase h2, Multiset.cons_erase h1]⟩

section
variable (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k]

theorem dual_sat {n : ℕ} (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hu : π.Unitary)
    (hc : π.cj (IsCMField.complexConj k).toRingEquiv = π.dual) (v : RamanujanSelberg.Pl k)
    (s1 : (π.loc v).Sph) (s2 : (π.loc (AutomorphicTensorProduct.cv v)).Sph) :
    AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.cv v)) = (AutomorphicTensorProduct.sat (π.loc v)).map (·⁻¹) := by
  have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hu v s1).2
  have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hu (IsCMField.complexConj k).toRingEquiv _ s2).2
  have e0 : AutomorphicTensorProduct.below (IsCMField.complexConj k).toRingEquiv.toRingHom (AutomorphicTensorProduct.cv v) = v := DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF v
  rw [e0, hc, d1] at d2
  rw [d2]

theorem wt_sum {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp k (Fin n)} {a} (h : π.Wt a) (τ : k →+* ℂ) (l : Multiset ℤ)
    (e : π.inf τ = l.map fun m : ℤ => (m : ℂ)) : l.sum = -∑ i, a τ i := by
  have h1 := congrArg Multiset.sum ((h τ).2.symm.trans e)
  rw [LocalCoefficients.Det.sum_wt, ← Int.cast_multiset_sum] at h1
  exact_mod_cast h1.symm

theorem member_det {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hra : π.IsRegularAlgebraic)
    (hc : π.cj (IsCMField.complexConj k).toRingEquiv = π.dual) (l : (k →+* ℂ) → Multiset ℤ)
    (hl : ∀ τ, π.inf τ = (l τ).map fun m : ℤ => (m : ℂ))
    (hconj : ∀ τ, l ((starRingEnd ℂ).comp τ) = (l τ).map Neg.neg)
    (w : RamanujanSelberg.Pl k) (hs : (π.loc w).Sph) (hw : UnitaryTraceFormula.IsConjugatePlace w w)
    (hB : ∃ x y : 𝓞 k, (y : k) = IsCMField.complexConj k x ∧ y - x ∉ w.asIdeal) :
    (AutomorphicTensorProduct.sat (π.loc w)).prod = 1 := by
  obtain ⟨ω, cω⟩ := π.exists_cc
  obtain ⟨a, ha⟩ := hra
  have E : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj ω (IsCMField.complexConj k).toRingEquiv = ω.pow (-1) :=
    π.dual.cc_unique (hc ▸ AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isCentralCharacter_conj cω _) (AutomorphicRepresentationsGL.cc_dual cω)
  have hc' : ∀ x, ω.χ (AutomorphicRepresentationsGL.cjI (IsCMField.complexConj k).toRingEquiv x) = (ω.χ x)⁻¹ := fun x => by
    rw [← AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.heckeConj_apply, E]; simp [AutomorphicRepresentationsGL.Hecke.pow]
  have hi : ∀ p : AutomorphicRepresentationsGL.CP k, ω.co p (-1) = 1 := fun p => Units.ext (by
    rw [LocalCoefficients.Det.cc_co ha cω, Units.val_neg, Units.val_one, map_neg, map_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h1 := wt_sum k ha _ _ (hl p.1.embedding)
    have h2 := wt_sum k ha _ _ (hl (ComplexEmbedding.conjugate p.1.embedding))
    rw [show ComplexEmbedding.conjugate p.1.embedding = (starRingEnd ℂ).comp p.1.embedding from rfl, hconj,
      Multiset.sum_map_neg, Multiset.map_id', h1, neg_neg] at h2
    rw [show ComplexEmbedding.conjugate p.1.embedding = (starRingEnd ℂ).comp p.1.embedding from rfl]
    rw [h2, neg_neg, add_neg_cancel, zpow_zero])
  obtain ⟨hur, hv⟩ := loc_prod π cω w hs
  have h := inert_one k ω (res_triv k ω hc' hi) w hur hw hB
  rw [h, Units.val_one] at hv
  exact hv.symm

end

end ArtinGaloisProofs.memShape
