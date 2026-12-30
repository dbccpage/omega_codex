import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.GeneratorValuations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFrobeniusValues
open CharactersWithLocalConditions WeilDeligneTheory ArtinGaloisProofs.UnramifiedZpCharacter

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
  [IsTopologicalGroup A]

lemma toAb_mul' (a b : Gal k) : (toAb (a * b) : Ab (Gal k)) = toAb a * toAb b := rfl

lemma F_frob (F : Ab (Gal k) →* A) (Q : Ideal Zb)
    (hF : ∀ g : Gal k, (g : G) ∈ Ine Q → F (toAb g) = 1)
    {φ ψ : G} (hφ : IsFrob k Q φ) (hψ : IsFrob k Q ψ) :
    F (toAb (⟨ψ, hψ.1⟩ : Gal k)) = F (toAb (⟨φ, hφ.1⟩ : Gal k)) := by
  have e : (⟨ψ, hψ.1⟩ : Gal k) = ⟨ψ * φ⁻¹, mul_mem hψ.1 (inv_mem hφ.1)⟩ * ⟨φ, hφ.1⟩ :=
    Subtype.ext (by simp)
  rw [e, toAb_mul', map_mul, hF _ (mul_inv_mem_inertia_of_isFrob hψ hφ), one_mul]

lemma nu_frob (F : Ab (Gal k) →* A) (Q : Ideal Zb) (hQ : Q.IsMaximal) (l : HeightOneSpectrum (𝓞 k))
    (hl : Q.under (𝓞 k) = l.asIdeal)
    (hF : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = l.asIdeal →
      ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (φ : G) (hφ : IsFrob k Q φ) (h : ℕ) (b : (l.adicCompletion k)ˣ)
    (hb : Valued.v (b : l.adicCompletion k) = WithZero.exp (-(h : ℤ))) :
    nu F (WeilDeligneTheory.F.atI l b) = F (toAb (⟨φ, hφ.1⟩ : Gal k)) ^ h := by
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi l
  set u : (l.adicCompletion k)ˣ := b * π ^ (-(h : ℤ)) with hu_def
  have hod : WeilDeligneTheory.F.od u = 0 := by
    rw [hu_def, WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hπ, WeilDeligneTheory.F.completion_ord_eq_iff.2 hb]; ring
  have hu : Valued.v (u : l.adicCompletion k) = 1 := by
    have := WeilDeligneTheory.F.completion_ord_eq_iff.1 hod
    rw [this, neg_zero, WithZero.exp_zero]
  have hbu : b = u * π ^ (h : ℤ) := by
    rw [hu_def, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have hL := WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr ⟨k, inferInstance, l, Q, hQ, hl⟩
  obtain ⟨g2, e2⟩ := WeilDeligneTheory.F.toAb_surj (localArtinMap₂ ⟨k, inferInstance, l, Q, hQ, hl⟩ π)
  have f2 := hL.1 _ g2 (WeilDeligneTheory.F.completion_ord_eq_iff.1 hπ) e2
  have key := (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 l Q hQ hl π (WeilDeligneTheory.F.atI l π) g2 (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele l π) e2
  have h1 : nu F (WeilDeligneTheory.F.atI l π) = F (toAb (⟨φ, hφ.1⟩ : Gal k)) := by
    show F (globalArtinMap₂ k (WeilDeligneTheory.F.atI l π)) = _
    rw [key]
    exact F_frob F Q (fun g hg => hF Q hQ hl g hg) hφ f2
  rw [hbu, map_mul, map_mul, nu_unit' F l hF u hu, one_mul, map_zpow, map_zpow, h1, zpow_natCast]

theorem frob_prod [IsTotallyComplex k] (F : Ab (Gal k) →* A) (hFc : Continuous F)
    (T : Finset (HeightOneSpectrum (𝓞 k)))
    (hF : ∀ w, w ∉ T → ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = w.asIdeal →
      ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (Q : Ideal Zb) (hQ : Q.IsMaximal) (l : HeightOneSpectrum (𝓞 k)) (hl : Q.under (𝓞 k) = l.asIdeal)
    (hlT : l ∉ T) (φ : G) (hφ : IsFrob k Q φ) (u : kˣ) (h : ℕ) (α : 𝓞 k) (hu : (u : k) = α)
    (hα : Ideal.span {α} = l.asIdeal ^ h) :
    F (toAb (⟨φ, hφ.1⟩ : Gal k)) ^ h * ∏ w ∈ T, nu F (WeilDeligneTheory.F.atI w (WeilDeligneTheory.evI w (principalIdele₄ k u))) = 1 := by
  set c : IdeleGroup₄ k := (1, (principalIdele₄ k u).2) with hc_def
  have hc : nu F c = 1 := by
    have e : principalIdele₄ k u = ((principalIdele₄ k u).1, 1) * c := Prod.ext (mul_one _).symm (one_mul _).symm
    have h0 : nu F (principalIdele₄ k u) = 1 := by
      show F (globalArtinMap₂ k _) = 1; rw [(ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 u, map_one]
    rw [e, map_mul] at h0
    have h3 : nu F ((principalIdele₄ k u).1, 1) = 1 := by show F (globalArtinMap₂ k _) = 1; rw [phi_inf, map_one]
    rwa [h3, one_mul] at h0
  have hev : ∀ w, WeilDeligneTheory.evI w c = WeilDeligneTheory.evI w (principalIdele₄ k u) := fun w => rfl
  set S := insert l T with hS
  set pr : IdeleGroup₄ k := ∏ w ∈ S, WeilDeligneTheory.F.atI w (WeilDeligneTheory.evI w c) with hpr
  have hr : nu F (c * pr⁻¹) = 1 := by
    refine nu_fin_units' F hFc _ ?_ fun w => ?_
    · have : pr.1 = 1 := by
        rw [hpr, Prod.fst_prod]
        exact Finset.prod_eq_one fun w _ => (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w _).1
      rw [Prod.fst_mul, Prod.fst_inv, this, inv_one, mul_one]
    · rw [map_mul, map_inv, hpr, WeilDeligneTheory.F.ideleComponent_prod_localIdele₂]
      by_cases hw : w ∈ S
      · left; rw [if_pos hw, mul_inv_cancel]
      · right
        rw [if_neg hw, inv_one, mul_one]
        have hwl : w ≠ l := fun e => hw (e ▸ Finset.mem_insert_self l T)
        have hwT : w ∉ T := fun e => hw (Finset.mem_insert_of_mem e)
        refine ⟨?_, hF w hwT⟩
        have e2 : ((WeilDeligneTheory.evI w c : (w.adicCompletion k)ˣ) : w.adicCompletion k) =
            ((α : k) : w.adicCompletion k) := by rw [← hu]; rfl
        rw [e2]; exact val_ne' hα hwl
  have hcp : c = pr * (c * pr⁻¹) := by rw [mul_comm c, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hcp, map_mul, hr, mul_one, hpr, map_prod, Finset.prod_insert hlT] at hc
  have hl1 : nu F (WeilDeligneTheory.F.atI l (WeilDeligneTheory.evI l c)) = F (toAb (⟨φ, hφ.1⟩ : Gal k)) ^ h := by
    refine nu_frob F Q hQ l hl (hF l hlT) φ hφ h _ ?_
    have e2 : ((WeilDeligneTheory.evI l c : (l.adicCompletion k)ˣ) : l.adicCompletion k) =
        ((α : k) : l.adicCompletion k) := by rw [← hu]; rfl
    rw [e2]; exact val_at' hα
  rw [hl1] at hc
  simpa only [hev] using hc

end ArtinGaloisProofs.HeckeFrobeniusValues
