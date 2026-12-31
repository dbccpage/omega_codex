import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistCount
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

theorem ratio_props_u (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ} {t t0 : Tw.Dat}
    {f f0 : RamanujanSelberg.Form k} (hm : Tw.Member e t f) (hm0 : Tw.Member e t0 f0) {c c0 : (RamanujanSelberg.Ad k)ˣ →* Circle}
    (hc : Cen f.φ c) (hc0 : Cen f0.φ c0)
    (hdeep : ∀ w ∈ Tw.Sd, ∀ u : (w.adicCompletionIntegers k)ˣ,
      c (uF w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u)) =
        c0 (uF w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom u))) :
    (∀ w E z, (c * c0⁻¹) (infinitePlaceIdele₂ w E z) = 1) ∧
    (∀ v ∉ Tw.Sf, ∀ u : (v.adicCompletionIntegers k)ˣ,
      (c * c0⁻¹) (uF v (Units.map (v.adicCompletionIntegers k).subtype.toMonoidHom u)) = 1) ∧
    (∀ v ∈ Tw.Sf, ∀ z : (v.adicCompletion k)ˣ, Valued.v (z : v.adicCompletion k) = 1 →
      Valued.v ((z : v.adicCompletion k) - 1) ≤ WithZero.exp (-(Tw.e₀ : ℤ)) → (c * c0⁻¹) (uF v z) = 1) := by
  refine ⟨fun w E z => ?_, fun v hv u => ?_, fun v hv z hz1 hz => ?_⟩
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, cen_inf_eq pr hm hm0 hc hc0 w E z, mul_inv_cancel]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]
    by_cases hS : v ∈ Tw.Sd
    · exact hdeep v hS u
    · have hvS : v ∉ Tw.S := fun h => (Finset.mem_union.1 h).elim hS hv
      rw [ArtinGaloisProofs.F8B_hk2.cen_unit hc f.cusp.ne v (hm.2.2.1 ⟨v, hvS⟩).2.1 u,
        ArtinGaloisProofs.F8B_hk2.cen_unit hc0 f0.cusp.ne v (hm0.2.2.1 ⟨v, hvS⟩).2.1 u]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one, uF_apply_eq_loc]
    have a1 := centralCharacter_eq_one_of_conductor_le f ((hm.2.2.2.2 v hv).1) z hz1 hz
    have a0 := centralCharacter_eq_one_of_conductor_le f0 ((hm0.2.2.2.2 v hv).1) z hz1 hz
    apply Circle.ext
    rw [eq_centralCharacter_of_scalar_mul f.cusp hc, eq_centralCharacter_of_scalar_mul f0.cusp hc0, a1, a0]

theorem twFibre : ArtinGalois.AutomorphicHeckeAnalysis.TwFibreP := by
  intro pr k _ _ hk Tw H hHS hcov
  have tr := pr.tree
  obtain ⟨C, c, hB⟩ := pr.brumleyThornerZaman₂ k 1
  set Q : ℝ := ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀ with hQdef
  have hQ : 1 ≤ Q := by
    calc (1 : ℝ) = ∏ _v ∈ Tw.Sf, (1 : ℝ) := by simp
      _ ≤ Q := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun v _ => one_le_pow₀ (one_le_q v))
  refine ⟨(⌈(Tw.N : ℝ) ^ H.card⌉₊ : ℝ) * max (c * Q ^ C) 0, fun e s hs hTw hsep => ?_⟩
  refine pigeon s (ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e) (fun a ha => sameCC_refl (hs ha)) (fun a ha b hb h => sameCC_symm h)
    (fun a ha b hb c hc h h' => sameCC_trans pr membersShareCentralCharacter_holds hk h h') (max (c * Q ^ C) 0) ((Tw.N : ℝ) ^ H.card) ?_ ?_
  ·
    intro u hu hp
    have hs' : (↑u : Set Tw.Dat) ⊆ Tw.Floor e := (Finset.coe_subset.2 hu).trans hs
    rcases u.eq_empty_or_nonempty with rfl | ⟨t0, ht0⟩
    · simp
    obtain ⟨f0, hm0⟩ := hs' ht0
    obtain ⟨c0, hk0, hc0⟩ := ArtinGaloisProofs.F8B_hk2.cen_exists f0.cusp
    have hfl : ∀ t ∈ u, ∃ f, Tw.Member e t f := fun t ht => hs' ht
    haveI : Nonempty (RamanujanSelberg.Form k) := ⟨f0⟩
    choose! fm hfm using hfl
    have hcx : ∀ t ∈ u, ∃ c, IsUnitaryHeckeCharacter₆ c ∧ Cen (fm t).φ c := fun t ht => ArtinGaloisProofs.F8B_hk2.cen_exists (fm t).cusp
    choose! cm hcmk hcm using hcx
    have hdeep : ∀ t ∈ u, ∀ w ∈ Tw.Sd, ∀ v : (w.adicCompletionIntegers k)ˣ,
        cm t (uF w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom v)) =
          c0 (uF w (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom v)) := by
      intro t ht w hw v
      obtain ⟨σ, l⟩ := comp_ex tr (fm t) (member_sph (hfm t ht)) w
      obtain ⟨σ0, l0⟩ := comp_ex tr f0 (member_sph hm0) w
      exact units_eq (member_n (hfm t ht)) (member_n hm0) (hcm t ht) hc0 w σ σ0 l l0
        (twAt_all pr hcov (hTw t (hu ht) t0 (hu ht0)) _ _ (hfm t ht) hm0 w hw σ σ0 l l0) v
    let ρ : Tw.Dat → (RamanujanSelberg.Ad k)ˣ →* Circle := fun t => cm t * c0⁻¹
    have hρ : ∀ t ∈ u, IsUnitaryHeckeCharacter₆ (ρ t) := fun t ht => heckeCharacter_mul_inv (hcmk t ht) hk0
    have hpr : ∀ t ∈ u, _ := fun t ht => ratio_props_u pr hk (hfm t ht) hm0 (hcm t ht) hc0 (hdeep t ht)
    let g : Fin u.card → RamanujanSelberg.Form k := fun i => chF (ρ (u.equivFin.symm i)) (hρ _ (u.equivFin.symm i).2)
    have hbt : ∀ i, IsNormalizedForm (g i) ∧ (g i).n ≤ 1 ∧ cond (g i) ≤ Q := fun i => by
      obtain ⟨a1, a2, a3⟩ := hpr _ (u.equivFin.symm i).2
      exact chF_normalized_and_cond_le tr _ _ a1 Tw.Sf Tw.e₀ a2 a3
    have hnear : ∀ i j, ArtinGalois.Pair.Near (g i) (g j) → i = j := by
      intro i j hij
      obtain ⟨-, a2, -⟩ := hpr _ (u.equivFin.symm i).2
      obtain ⟨-, b2, -⟩ := hpr _ (u.equivFin.symm j).2
      have he := eq_of_near_characterForm _ _ _ _ Tw.Sf a2 b2 hij
      have he' : cm (u.equivFin.symm i).1 = cm (u.equivFin.symm j).1 := by
        have := congrArg (fun r => r * c0) he
        simpa [ρ] using this
      have hsc : ArtinGalois.AutomorphicHeckeAnalysis.SameCC Tw e (u.equivFin.symm i).1 (u.equivFin.symm j).1 :=
        ⟨fm _, fm _, fun z => (cm (u.equivFin.symm i).1 z : ℂ), hfm _ (u.equivFin.symm i).2,
          hfm _ (u.equivFin.symm j).2, hcm _ (u.equivFin.symm i).2, by rw [he']; exact hcm _ (u.equivFin.symm j).2⟩
      have := hp _ (u.equivFin.symm i).2 _ (u.equivFin.symm j).2 hsc
      exact u.equivFin.symm.injective (Subtype.ext this)
    have := hB Q u.card g hQ hbt hnear
    exact le_max_of_le_left this
  ·
    intro u hu hp
    have hs' : (↑u : Set Tw.Dat) ⊆ Tw.Floor e := (Finset.coe_subset.2 hu).trans hs
    have := prod_count u H (fun w a b => IsoAt Tw e w a b) (fun w hw a ha => isoAt_refl tr w)
      (fun w hw a ha b hb h => isoAt_symm h) (fun w hw a ha b hb c hc h h' => isoAt_trans tr (hs' hb) h h')
      (fun a ha b hb h => hsep a (hu ha) b (hu hb) (deepIso_of_H pr hcov (hs' ha) (hs' hb) h))
      (fun _ => (Tw.N : ℝ))
      (fun w hw v hv hpv => tw_count_w pr hk hHS hcov v ((Finset.coe_subset.2 hv).trans hs')
        (fun a ha b hb => hTw a (hu (hv ha)) b (hu (hv hb))) (fun a ha b hb => hp a (hv ha) b (hv hb)) w hw hpv)
    rwa [Finset.prod_const] at this

end ArtinGaloisProofs.FamilyCount
