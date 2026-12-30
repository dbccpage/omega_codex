import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.DeepCentralCharacter
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

variable {k : Fld} [NumberField k] [IsCMField k]

theorem heckeCharacter_mul_inv {c c0 : (RamanujanSelberg.Ad k)ˣ →* Circle} (h : IsUnitaryHeckeCharacter₆ c) (h0 : IsUnitaryHeckeCharacter₆ c0) : IsUnitaryHeckeCharacter₆ (c * c0⁻¹) := by
  refine ⟨?_, fun y => ?_⟩
  · show Continuous fun z => c z * (c0 z)⁻¹
    exact h.1.mul h0.1.inv
  · show c _ * (c0 _)⁻¹ = 1
    rw [h.2 y, h0.2 y, inv_one, mul_one]

theorem ratio_props (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t t0 : Tw.Dat}
    {f f0 : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (hm0 : Tw.Member e t0 f0) {c c0 : (RamanujanSelberg.Ad k)ˣ →* Circle}
    (hc : Cen f.φ c) (hc0 : Cen f0.φ c0)
    (hdeep : ∀ w ∈ Tw.Sd, ∀ x : (w.adicCompletion k)ˣ, c (ArtinGaloisProofs.F8B_cen.loc w x) = c0 (ArtinGaloisProofs.F8B_cen.loc w x)) :
    (∀ w E z, (c * c0⁻¹) (infinitePlaceIdele₂ w E z) = 1) ∧
    (∀ v ∉ Tw.Sf, ∀ u : (v.adicCompletionIntegers k)ˣ,
      (c * c0⁻¹) (uF v (Units.map (v.adicCompletionIntegers k).subtype.toMonoidHom u)) = 1) ∧
    (∀ v ∈ Tw.Sf, ∀ z : (v.adicCompletion k)ˣ, Valued.v (z : v.adicCompletion k) = 1 →
      Valued.v ((z : v.adicCompletion k) - 1) ≤ WithZero.exp (-(Tw.e₀ : ℤ)) → (c * c0⁻¹) (uF v z) = 1) := by
  refine ⟨fun w E z => ?_, fun v hv u => ?_, fun v hv z hz1 hz => ?_⟩
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, cen_inf_eq pr hm hm0 hc hc0 w E z, mul_inv_cancel]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]
    by_cases hS : v ∈ Tw.Sd
    · rw [uF_apply_eq_loc]; exact hdeep v hS _
    · have hvS : v ∉ Tw.S := fun h => (Finset.mem_union.1 h).elim hS hv
      rw [ArtinGaloisProofs.F8B_hk2.cen_unit hc f.cusp.ne v (hm.2.2.1 ⟨v, hvS⟩).2.1 u,
        ArtinGaloisProofs.F8B_hk2.cen_unit hc0 f0.cusp.ne v (hm0.2.2.1 ⟨v, hvS⟩).2.1 u]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one, uF_apply_eq_loc]
    have a1 := centralCharacter_eq_one_of_conductor_le f ((hm.2.2.2.2 v hv).1) z hz1 hz
    have a0 := centralCharacter_eq_one_of_conductor_le f0 ((hm0.2.2.2.2 v hv).1) z hz1 hz
    apply Circle.ext
    rw [eq_centralCharacter_of_scalar_mul f.cusp hc, eq_centralCharacter_of_scalar_mul f0.cusp hc0, a1, a0]

theorem cenBound : ArtinGalois.AutomorphicHeckeAnalysis.CenBoundP := by
  intro pr k _ _ hk Tw
  have tr := pr.tree
  obtain ⟨C, c, hB⟩ := pr.brumleyThornerZaman₂ k 1
  set Q : ℝ := ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀ with hQdef
  have hQ : 1 ≤ Q := by
    calc (1 : ℝ) = ∏ _v ∈ Tw.Sf, (1 : ℝ) := by simp
      _ ≤ Q := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun v _ => one_le_pow₀ (one_le_q v))
  refine ⟨max (c * Q ^ C) 0, fun e s hs hD hsep => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
  · simp
  obtain ⟨f0, hm0⟩ := hs ht0
  obtain ⟨c0, hk0, hc0⟩ := ArtinGaloisProofs.F8B_hk2.cen_exists f0.cusp
  have hfl : ∀ t ∈ s, ∃ f, Tw.Member e t f := fun t ht => hs ht
  haveI : Nonempty (RamanujanSelberg.Form k) := ⟨f0⟩
  choose! fm hfm using hfl
  have hcx : ∀ t ∈ s, ∃ c, IsUnitaryHeckeCharacter₆ c ∧ Cen (fm t).φ c := fun t ht => ArtinGaloisProofs.F8B_hk2.cen_exists (fm t).cusp
  choose! cm hcmk hcm using hcx
  let ρ : Tw.Dat → (RamanujanSelberg.Ad k)ˣ →* Circle := fun t => cm t * c0⁻¹
  have hρ : ∀ t ∈ s, IsUnitaryHeckeCharacter₆ (ρ t) := fun t ht => heckeCharacter_mul_inv (hcmk t ht) hk0
  have hpr : ∀ t ∈ s, _ := fun t ht => ratio_props pr hk (hfm t ht) hm0 (hcm t ht) hc0
    (fun w hw x => deep_cc pr hk (hD t ht t0 ht0) (hfm t ht) hm0 (hcm t ht) hc0 w hw x)
  let g : Fin s.card → RamanujanSelberg.Form k := fun i => chF (ρ (s.equivFin.symm i)) (hρ _ (s.equivFin.symm i).2)
  have hbt : ∀ i, IsNormalizedForm (g i) ∧ (g i).n ≤ 1 ∧ cond (g i) ≤ Q := fun i => by
    obtain ⟨a1, a2, a3⟩ := hpr _ (s.equivFin.symm i).2
    exact chF_normalized_and_cond_le tr _ _ a1 Tw.Sf Tw.e₀ a2 a3
  have hnear : ∀ i j, ArtinGalois.Pair.Near (g i) (g j) → i = j := by
    intro i j hij
    obtain ⟨-, a2, -⟩ := hpr _ (s.equivFin.symm i).2
    obtain ⟨-, b2, -⟩ := hpr _ (s.equivFin.symm j).2
    have he := eq_of_near_characterForm _ _ _ _ Tw.Sf a2 b2 hij
    have he' : cm (s.equivFin.symm i).1 = cm (s.equivFin.symm j).1 := by
      have := congrArg (fun r => r * c0) he
      simpa [ρ] using this
    have hsc : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e (s.equivFin.symm i).1 (s.equivFin.symm j).1 :=
      ⟨fm _, fm _, fun z => (cm (s.equivFin.symm i).1 z : ℂ), hfm _ (s.equivFin.symm i).2, hfm _ (s.equivFin.symm j).2,
        hcm _ (s.equivFin.symm i).2, by rw [he']; exact hcm _ (s.equivFin.symm j).2⟩
    have := hsep _ (s.equivFin.symm i).2 _ (s.equivFin.symm j).2 hsc
    exact s.equivFin.symm.injective (Subtype.ext this)
  have := hB Q s.card g hQ hbt hnear
  exact le_max_of_le_left this

end ArtinGaloisProofs.FamilyCount
