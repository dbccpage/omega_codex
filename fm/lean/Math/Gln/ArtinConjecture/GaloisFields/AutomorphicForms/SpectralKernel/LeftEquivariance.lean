import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.UnipotentCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance borelSpace_unipotentAdelic : BorelSpace (AdelicUpperUnipotent k r) := ⟨rfl⟩

theorem cntG : Countable ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) := by
  have hk : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  have : Countable (GL (Fin r) k) :=
    Function.Injective.countable (f := (Units.val : GL (Fin r) k → Matrix (Fin r) (Fin r) k)) fun a b h => Units.ext h
  have h2 : Countable (RationalGeneralLinear k r) :=
    (Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap k (RamanujanSelberg.Ad k))).rangeRestrict_surjective.countable
  exact Function.Injective.countable (f := fun x : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r) =>
    (⟨x.1.1, Subgroup.mem_subgroupOf.1 x.2⟩ : RationalGeneralLinear k r))
    (fun a b h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))

theorem Phi_inv (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) (γ : (RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) (x : AdelicUpperUnipotent k r) :
    (∑' a : RationalGeneralLinear k r, f ((γ • x).1⁻¹ * a.1 * g)) * Z.χ (γ • x).1 = (∑' a : RationalGeneralLinear k r, f (x.1⁻¹ * a.1 * g)) * Z.χ x.1 := by
  have hγ : (γ.1 : RamanujanSelberg.G k r) ∈ RationalGeneralLinear k r := Subgroup.mem_subgroupOf.1 γ.2
  have e1 : (γ • x).1 = γ.1.1 * x.1 := rfl
  rw [e1, chi_mul Z γ.1.2 x.2, character_eq_one_of_mem_rationalPoints Z hγ, one_mul]
  congr 1
  let γ' : RationalGeneralLinear k r := ⟨γ.1.1, hγ⟩
  have := (Equiv.mulLeft γ'⁻¹).tsum_eq (fun a : RationalGeneralLinear k r => f (x.1⁻¹ * a.1 * g))
  rw [← this]
  refine tsum_congr fun a => ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, Subgroup.coe_inv, γ', mul_inv_rev, mul_assoc]

theorem P_left (Z : Fix k r) (hR : Z.μU.IsMulRightInvariant) (f : RamanujanSelberg.G k r → ℂ) (m : RamanujanSelberg.G k r) (hm : m ∈ AdelicUpperUnipotent k r) :
    Z.P (fun z => f (m⁻¹ * z)) = fun g => (Z.χ m)⁻¹ * Z.P f g := by
  funext g
  let mU : AdelicUpperUnipotent k r := ⟨m, hm⟩
  let Φ : AdelicUpperUnipotent k r → ℂ := fun u => (∑' a : RationalGeneralLinear k r, f (u.1⁻¹ * a.1 * g)) * Z.χ u.1
  have hne : Z.χ m ≠ 0 := by
    intro h0; have := chi_norm Z m; rw [h0, norm_zero] at this; exact zero_ne_one this
  have h1 : ∀ u : AdelicUpperUnipotent k r, (∑' a : RationalGeneralLinear k r, f (m⁻¹ * (u.1⁻¹ * a.1 * g))) * Z.χ u.1 = (Z.χ m)⁻¹ * Φ (u * mU) := by
    intro u
    have hχ : Z.χ (u.1 * m) = Z.χ u.1 * Z.χ m := chi_mul Z u.2 hm
    have e2 : (u * mU).1 = u.1 * m := rfl
    have e3 : ∀ a : RationalGeneralLinear k r, m⁻¹ * (u.1⁻¹ * a.1 * g) = (u.1 * m)⁻¹ * a.1 * g := by
      intro a; simp only [mul_inv_rev, mul_assoc]
    simp only [Φ, e2, hχ, e3]
    field_simp
  show (∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, f (m⁻¹ * (u.1⁻¹ * a.1 * g))) * Z.χ u.1 ∂Z.μU) = (Z.χ m)⁻¹ * Z.P f g
  simp only [h1]
  rw [integral_const_mul]
  congr 1
  have hmp : MeasurePreserving (· * mU) Z.μU Z.μU := measurePreserving_mul_right Z.μU mU
  have hme : MeasurableEmbedding (· * mU) := (MeasurableEquiv.mulRight mU).measurableEmbedding
  have e1 := hmp.setIntegral_preimage_emb hme Φ ((· * mU⁻¹) ⁻¹' Z.DU)
  have hpre : (· * mU) ⁻¹' ((· * mU⁻¹) ⁻¹' Z.DU) = Z.DU := by
    ext u; simp
  rw [hpre] at e1
  rw [e1]
  have hfd : IsFundamentalDomain ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) ((· * mU⁻¹) ⁻¹' Z.DU) Z.μU :=
    Z.fdU.preimage_of_equiv (measurePreserving_mul_right Z.μU mU⁻¹).quasiMeasurePreserving
      (e := id) Function.bijective_id (fun γ x => by simp [Subgroup.smul_def, mul_assoc])
  have := cntG (k := k) (r := r)
  have : Z.μU.IsHaarMeasure := Z.hU
  have : SMulInvariantMeasure ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) (AdelicUpperUnipotent k r) Z.μU :=
    ⟨fun c s _ => measure_preimage_mul Z.μU (c : AdelicUpperUnipotent k r) s⟩
  exact hfd.setIntegral_eq Z.fdU (fun γ x => Phi_inv Z f g γ x)

end ArtinGaloisProofs.SpectralMeasureRelations
