import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularCrystalline.SeparatedWeights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineRankTwo
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.TangentBoundIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies

open PadicHodge Polynomial
noncomputable section
namespace ArtinAllFieldsProofs.TriangularFamilyCrystalline
variable {p : ℕ} [Fact p.Prime]

theorem deg_of_hasDeg {s : Γ p} {n : ℕ} (h : ArtinSoluble.L.HasDeg s n) : Deg s 0 n := fun x hx => by simpa using h x hx

theorem hasDeg_of_deg {s : Γ p} {n : ℕ} (h : Deg s 0 n) : ArtinSoluble.L.HasDeg s n := fun x hx => by simpa using h x hx

theorem good_of {H : Subgroup (Γ p)} {f : ℕ} {χ : LRep p 1} (rep : IsRepL H χ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {h : ℤ} {ζ : Qp p}
    {g₀ : Γ p} (hg : g₀ ∈ H) (hd : Deg g₀ 0 f) (unr : ∀ g ∈ H, Deg g 0 0 → (χ g).val 0 0 = ((epsL g ^ h : (Qp p)ˣ) : Qp p))
    (h₀ : (χ g₀).val 0 0 = ((epsL g₀ ^ h : (Qp p)ˣ) : Qp p) * ζ) :
    Good H f χ (-h) ((p : Qp p) ^ (-((f : ℤ) * h)) * ζ) := by
  classical
  have eps : ArtinSoluble.P.IsChar H (epsL (p := p)) := ArtinSoluble.P.PadicPeriodWeights.isChar_eps
  let b : Γ p → Qp p := fun g => ((epsL g ^ (-h) : (Qp p)ˣ) : Qp p)
  have cb : ContinuousOn b H := by
    refine (eps.2.zpow₀ (-h) fun g _ => Or.inl (Units.ne_zero _)).congr fun g _ => ?_
    simp [b]
  have bm : ∀ x ∈ H, ∀ y ∈ H, b (x * y) = b x * b y := fun x hx y hy => by
    simp only [b, eps.1 x hx y hy, mul_zpow, Units.val_mul]
  have b1 : b 1 = 1 := by
    have e : (epsL (1 : Γ p)) = 1 := by
      have := eps.1 1 H.one_mem 1 H.one_mem
      rwa [mul_one, right_eq_mul] at this
    simp [b, e]
  obtain ⟨τ, rτ, eτ⟩ := ArtinAllFields.SL.Loc.Ch.exists_rep rep.1 (fun g => b g • (χ g).val)
    (by rw [PhiModuleTheory.T.SenMatrixLift.rep_one rep, b1, one_smul, Units.val_one])
    (fun x hx y hy => by rw [bm x hx y hy, rep.2.1 x hx y hy, Units.val_mul, smul_mul_smul_comm])
    (cb.smul rep.2.2)
  have back : ∀ g ∈ H, (χ g).val = ((epsL g ^ h : (Qp p)ˣ) : Qp p) • (τ g).val := fun g hg => by
    rw [eτ g hg, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  have t1 : ∀ g ∈ H, Deg g 0 0 → τ g = 1 := fun g hg hd => Units.ext <| Matrix.ext fun i j => by
    rw [i.eq_zero, j.eq_zero, eτ g hg, Matrix.smul_apply, unr g hg hd, smul_eq_mul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one]
    rfl
  obtain ⟨cτ, tτ⟩ := (PadicHodge.local_admissibility_laws p).unr 1 H τ rτ t1
  obtain ⟨cχ, -, -, wχ⟩ := (PadicHodge.local_admissibility_laws p).twist 1 H τ χ h back
  refine ⟨cχ cτ, fun γ i => ?_, ?_⟩
  · rw [wχ γ i, ← tτ γ (i + h)]
    simp [Multiset.count_singleton, eq_neg_iff_add_eq_zero]
  · have fm := (EichlerShimuraIwahori.laws_holds p).unr 1 H τ f g₀ hf rτ t1 hg hd
    have e : (τ g₀).val = Matrix.scalar _ ζ := Matrix.ext fun i j => by
      rw [i.eq_zero, j.eq_zero, eτ g₀ hg, Matrix.smul_apply, h₀, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, one_mul]
      simp
    rw [e, EichlerShimuraIwahori.CyclotomicPeriodFrobenius.hasFrobeniusMatrix_scalar_iff] at fm
    obtain ⟨w, hw, ew⟩ := fm
    let cu : (EichlerShimuraIwahori.BQ p)ˣ := EichlerShimuraIwahori.CyclotomicPeriodFrobenius.lt_unit.unit
    let al : Qp p →+* EichlerShimuraIwahori.BQ p := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)
    refine ⟨w * cu ^ (-h), fun g hg => ?_, ?_⟩
    · have eS : Units.map ((algClosureTensorMap (σB g) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) : EichlerShimuraIwahori.BQ p →* EichlerShimuraIwahori.BQ p) cu =
          Units.map (al : Qp p →* EichlerShimuraIwahori.BQ p) (epsL g) * cu := Units.ext (EichlerShimuraIwahori.CyclotomicPeriodFrobenius.lt_sig g)
      have eS' := congrArg (fun u : (EichlerShimuraIwahori.BQ p)ˣ => (u : EichlerShimuraIwahori.BQ p)) (map_zpow (Units.map ((algClosureTensorMap (σB g) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p) : EichlerShimuraIwahori.BQ p →* EichlerShimuraIwahori.BQ p)) cu (-h))
      rw [eS, mul_zpow, ← map_zpow, Units.coe_map, Units.val_mul, Units.coe_map] at eS'
      simp only [MonoidHom.coe_coe] at eS'
      have hw' : al ((τ g).val 0 0) * algClosureTensorMap (σB g) (w : EichlerShimuraIwahori.BQ p) = (w : EichlerShimuraIwahori.BQ p) := hw g hg
      have eχ : (χ g).val 0 0 * ((epsL g ^ (-h) : (Qp p)ˣ) : Qp p) = (τ g).val 0 0 := by
        rw [eτ g hg, Matrix.smul_apply, smul_eq_mul, mul_comm]
      rw [← eχ, map_mul] at hw'
      show al ((χ g).val 0 0) * algClosureTensorMap (σB g) ((w * cu ^ (-h) : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) = _
      rw [Units.val_mul, map_mul, eS']
      linear_combination ((cu ^ (-h) : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) * hw'
    · have eF : Units.map ((PeriodFrobeniusPow (p := p) f) : EichlerShimuraIwahori.BQ p →* EichlerShimuraIwahori.BQ p) cu =
          Units.map (al : Qp p →* EichlerShimuraIwahori.BQ p) (Units.mk0 ((p : Qp p) ^ f) (pow_ne_zero _ (NeZero.ne _))) * cu := by
        refine Units.ext ?_
        show PeriodFrobeniusPow f (EichlerShimuraIwahori.CyclotomicPeriodFrobenius.cyclotomicPeriodBcris (p := p)) = al ((p : Qp p) ^ f) * EichlerShimuraIwahori.CyclotomicPeriodFrobenius.cyclotomicPeriodBcris
        rw [PeriodFrobeniusPow, AlgHom.coe_pow]
        clear * -
        induction f with
        | zero => simp [al]
        | succ f ih =>
          rw [Function.iterate_succ_apply', ih, map_mul, pow_succ, map_mul, map_pow, map_pow]
          show (EichlerShimuraIwahori.FrobeniusOnPeriodVectors.CoefficientLinearFrobenius p) (algebraMap (Qp p) _ (p : Qp p)) ^ f * coeffTensorMap (Qp p) (φB (p := p)) EichlerShimuraIwahori.CyclotomicPeriodFrobenius.cyclotomicPeriodBcris = _
          rw [AlgHom.commutes, EichlerShimuraIwahori.CyclotomicPeriodFrobenius.lt_phi, mul_assoc]
      have eF' := congrArg (fun u : (EichlerShimuraIwahori.BQ p)ˣ => (u : EichlerShimuraIwahori.BQ p)) (map_zpow (Units.map ((PeriodFrobeniusPow (p := p) f) : EichlerShimuraIwahori.BQ p →* EichlerShimuraIwahori.BQ p)) cu (-h))
      rw [eF, mul_zpow, ← map_zpow, Units.coe_map, Units.val_mul, Units.coe_map] at eF'
      simp only [MonoidHom.coe_coe, Units.val_zpow_eq_zpow_val, Units.val_mk0] at eF'
      have e2 : ((p : Qp p) ^ f) ^ (-h) = (p : Qp p) ^ (-((f : ℤ) * h)) := by
        rw [← zpow_natCast, ← zpow_mul, mul_neg]
      rw [e2] at eF'
      have ew' : PeriodFrobeniusPow f (w : EichlerShimuraIwahori.BQ p) = (w : EichlerShimuraIwahori.BQ p) * al ζ := by rw [PeriodFrobeniusPow, AlgHom.coe_pow]; exact ew
      show (coeffTensorMap (Qp p) (φB (p := p)))^[f] ((w * cu ^ (-h) : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) = _
      have e3 : ∀ x, (coeffTensorMap (Qp p) (φB (p := p)))^[f] x = PeriodFrobeniusPow f x := fun x => by rw [PeriodFrobeniusPow, AlgHom.coe_pow]
      rw [e3, Units.val_mul, map_mul, ew']
      rw [show PeriodFrobeniusPow f ((cu ^ (-h) : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) = _ from eF', map_mul]
      ring
end ArtinAllFieldsProofs.TriangularFamilyCrystalline
