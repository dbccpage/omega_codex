import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.HeckeCharacterForm
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Fam.F8B_hk2

variable {F : Type} [Field F] [NumberField F]

theorem chF_normalized_and_cond_le (tr : Tree) [IsTotallyComplex F] (ρ : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ)
    (h1 : ∀ w E z, ρ (infinitePlaceIdele₂ w E z) = 1) (Sf : Finset (RamanujanSelberg.Pl F)) (e₀ : ℕ)
    (hu : ∀ v ∉ Sf, ∀ u : (v.adicCompletionIntegers F)ˣ,
      ρ (uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)) = 1)
    (hSf : ∀ v ∈ Sf, ∀ z : (v.adicCompletion F)ˣ, Valued.v (z : v.adicCompletion F) = 1 →
      Valued.v ((z : v.adicCompletion F) - 1) ≤ WithZero.exp (-(e₀ : ℤ)) → ρ (uF v z) = 1) :
    IsNormalizedForm (chF ρ h) ∧ (chF ρ h).n ≤ 1 ∧ cond (chF ρ h) ≤ ∏ v ∈ Sf, RamanujanSelberg.q v ^ e₀ := by
  have hs : ArtinGalois.Aut.Sph (chF ρ h).φ := ArtinGaloisProofs.F8B_hk2.spherical_characterForm h
  refine ⟨⟨hs, by simp [infinitesimalChar_characterForm tr ρ h h1]⟩, le_rfl, ?_⟩
  have hz : ∀ v ∉ Sf, aExp (chF ρ h) v = 0 := fun v hv => by
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
    exact ((tr.conductorInfCharCompat₂ F _ hs).1 v).2 ⟨hs, toG ρ, ArtinGaloisProofs.F8B_hk2.self_mem_formSpace hs (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h),
      (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h).ne, _, satake_characterForm₂ ρ (hu v hv) hϖ⟩
  have hle : ∀ v ∈ Sf, aExp (chF ρ h) v ≤ e₀ := fun v hv =>
    (tr.newform F (chF ρ h) v e₀ hs).1 (conductor_le_characterForm ρ h (hSf v hv))
  have hfp : (∏ᶠ v, RamanujanSelberg.q v ^ aExp (chF ρ h) v) = ∏ v ∈ Sf, RamanujanSelberg.q v ^ aExp (chF ρ h) v := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hn
    exact hv (by simp [hz v hn])
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  rw [hfp]
  simp only [infinitesimalChar_characterForm tr ρ h h1, Multiset.map_singleton, Multiset.prod_singleton, norm_zero, add_zero,
    Finset.prod_const_one, mul_one]
  exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (by unfold RamanujanSelberg.q; positivity) _)
    (fun v hv => pow_le_pow_right₀ (one_le_q v) (hle v hv))

theorem unit_decomp {v : RamanujanSelberg.Pl F} {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) (x : (v.adicCompletion F)ˣ) :
    ∃ (m : ℤ) (u : (v.adicCompletionIntegers F)ˣ),
      x = Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u * ϖ ^ m := by
  have hx : Valued.v (x : v.adicCompletion F) ≠ 0 := by simp
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (x : v.adicCompletion F) = WithZero.exp m := by
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 hx
    exact ⟨Multiplicative.toAdd a, by rw [← ha]; rfl⟩
  have hv : Valued.v (((x * ϖ ^ m : (v.adicCompletion F)ˣ)) : v.adicCompletion F) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hm,
      show Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1 : ℤ) from hϖ, ← WithZero.exp_zsmul,
      ← WithZero.exp_add]
    simp
  refine ⟨-m, intUnit _ hv, Units.ext ?_⟩
  simp only [intUnit, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, zpow_neg]
  show (x : v.adicCompletion F) = ((x * ϖ ^ m : (v.adicCompletion F)ˣ) : v.adicCompletion F) *
    (((ϖ ^ m)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F)
  rw [← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]

theorem eq_of_near_characterForm (ρ ρ' : (RamanujanSelberg.Ad F)ˣ →* Circle) (h : IsUnitaryHeckeCharacter₆ ρ) (h' : IsUnitaryHeckeCharacter₆ ρ') (T : Finset (RamanujanSelberg.Pl F))
    (hu : ∀ v ∉ T, ∀ u : (v.adicCompletionIntegers F)ˣ,
      ρ (uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)) = 1)
    (hu' : ∀ v ∉ T, ∀ u : (v.adicCompletionIntegers F)ˣ,
      ρ' (uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u)) = 1)
    (hn : ArtinGalois.Pair.Near (chF ρ h) (chF ρ' h')) : ρ = ρ' := by
  let H : Subgroup (RamanujanSelberg.Ad F)ˣ := MonoidHom.eqLocus ρ ρ'
  have hc : IsClosed (H : Set (RamanujanSelberg.Ad F)ˣ) := isClosed_eq h.1 h'.1
  have hp : ∀ γ, ArtinGaloisProofs.F8B_cen.principalIdeleHom γ ∈ H := fun γ => by
    show ρ _ = ρ' _
    exact (h.2 γ).trans (h'.2 γ).symm
  have hB := Filter.eventually_cofinite.1 hn
  let S0 : Finset (RamanujanSelberg.Pl F) := T ∪ hB.toFinset
  have hl : ∀ v, v ∉ S0 → ∀ x, ArtinGaloisProofs.F8B_cen.loc v x ∈ H := by
    intro v hv x
    have hvT : v ∉ T := fun hh => hv (Finset.mem_union_left _ hh)
    have hvB : ¬ ¬ (∀ m, 0 < m → ArtinGalois.Pair.cuspFormDatum (chF ρ h) v m = ArtinGalois.Pair.cuspFormDatum (chF ρ' h') v m) := fun hh =>
      hv (Finset.mem_union_right _ (hB.mem_toFinset.2 hh))
    push_neg at hvB
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.e_tw.exists_unif v
    have s1 := ArtinGaloisProofs.e_tw.sat_eq (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h).ne (satake_characterForm₂ ρ (hu v hvT) hϖ)
    have s2 := ArtinGaloisProofs.e_tw.sat_eq (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm h').ne (satake_characterForm₂ ρ' (hu' v hvT) hϖ)
    have e1 := hvB 1 one_pos
    simp only [ArtinGalois.Pair.cuspFormDatum, ArtinGalois.Pair.ps, chF] at e1
    rw [s1, s2] at e1
    simp at e1
    have heq : ρ (uF v ϖ) = ρ' (uF v ϖ) := Circle.ext e1
    obtain ⟨m, u, rfl⟩ := unit_decomp hϖ x
    show ρ _ = ρ' _
    rw [← uF_apply_eq_loc, show uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u * ϖ ^ m) =
      ArtinGaloisProofs.F8B_hk2.localIdeleHom v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u * ϖ ^ m) from rfl,
      map_mul, map_zpow, map_mul, map_mul, map_zpow, map_zpow]
    rw [show ArtinGaloisProofs.F8B_hk2.localIdeleHom v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) =
      uF v (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u) from rfl, hu v hvT, hu' v hvT,
      show ArtinGaloisProofs.F8B_hk2.localIdeleHom v ϖ = uF v ϖ from rfl, heq]
  ext z
  have := ArtinGaloisProofs.F8B_cen.rigid H hc hp S0 hl z
  exact congrArg (fun c : Circle => (c : ℂ)) this

end ArtinGaloisProofs.FamilyCount
