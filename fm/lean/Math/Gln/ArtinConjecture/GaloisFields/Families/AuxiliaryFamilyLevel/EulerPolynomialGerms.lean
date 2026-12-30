import Gln.ArtinConjecture.GaloisFields.Families.Patching.FamilyRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FamilyLevelEulerPolynomial
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor Lies PlaceLiesAbove)

theorem under_fix {K : DworkFamily.St.Fld} [NumberField K] {k : ArtinSoluble.GQ} (hk : k ∈ K.fixingSubgroup) (P : Ideal ArtinSoluble.AlgebraicIntegers₃) :
    (k • P).under (𝓞 K) = P.under (𝓞 K) := by
  refine Ideal.ext fun x => ?_
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap]
  have hx : k • algebraMap (𝓞 K) ArtinSoluble.AlgebraicIntegers₃ x = algebraMap (𝓞 K) ArtinSoluble.AlgebraicIntegers₃ x :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ (x : K).2)
  conv_lhs => rw [← hx]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem wd {p : ℕ} {K : DworkFamily.St.Fld} [NumberField K] {g1 g2 : ArtinSoluble.𝔾 p}
    (h1 : ArtinSoluble.toAbsoluteGalois p g1 ∈ K.fixingSubgroup) (h2 : ArtinSoluble.toAbsoluteGalois p g2 ∈ K.fixingSubgroup) {v1 v2 : ℕ → ArtinSoluble.QPlace}
    (he : g1 • ArtinSoluble.Place.ofSeq p v1 = g2 • ArtinSoluble.Place.ofSeq p v2) :
    ∀ᶠ n in ArtinSoluble.NatHyperfilter, (v1 n).ideal.under (𝓞 K) = (v2 n).ideal.under (𝓞 K) := by
  rw [ArtinSoluble.Place.Aux.eq_iff] at he
  obtain ⟨s, hs, hd⟩ := he
  have hGK : IsOpen (K.fixingSubgroup : Set ArtinSoluble.GQ) := IntermediateField.fixingSubgroup_isOpen _
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (⟨Subgroup.isClosed_of_isOpen _ hGK, hGK⟩ : IsClopen (K.fixingSubgroup : Set ArtinSoluble.GQ)) (one_mem _)
  let L : ArtinSoluble.LimitField p :=
    OpenSubgroup.comap (ArtinSoluble.toAbsoluteGalois p).toMonoidHom (ArtinSoluble.toAbsoluteGalois p).continuous N.toOpenSubgroup
  obtain ⟨t, ht, htL⟩ := ArtinSoluble.exists_ofSeq_of_mem_limSub hd L
  have hy : ArtinSoluble.toAbsoluteGalois p ((g1⁻¹ * g2 * ArtinSoluble.ofSeq p s)⁻¹ * ArtinSoluble.ofSeq p t) ∈ N := htL
  have ha : ArtinSoluble.toAbsoluteGalois p (g1⁻¹ * g2) ∈ K.fixingSubgroup := by
    rw [map_mul, map_inv]; exact mul_mem (inv_mem h1) h2
  have hy' : (ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p s))⁻¹ * (ArtinSoluble.toAbsoluteGalois p (g1⁻¹ * g2))⁻¹ *
      ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p t) ∈ N := by
    simpa only [map_mul, map_inv, mul_inv_rev, mul_assoc] using hy
  have hts : ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p t) * (ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p s))⁻¹ ∈ K.fixingSubgroup := by
    have e : ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p t) * (ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p s))⁻¹ =
        ArtinSoluble.toAbsoluteGalois p (g1⁻¹ * g2) * (ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p s) * ((ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p s))⁻¹ *
          (ArtinSoluble.toAbsoluteGalois p (g1⁻¹ * g2))⁻¹ * ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p t)) * (ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p s))⁻¹) := by
      group
    rw [e]
    exact mul_mem ha (hN (N.isNormal'.conj_mem _ hy' _))
  let E : OpenSubgroup ArtinSoluble.GQ := ⟨K.fixingSubgroup, hGK⟩
  have hev : ∀ᶠ m in ArtinSoluble.NatHyperfilter, t m * (s m)⁻¹ ∈ K.fixingSubgroup := by
    have : ArtinSoluble.toAbsoluteGalois p (ArtinSoluble.ofSeq p (t * s⁻¹)) ∈ E := by
      rw [map_mul, map_inv, map_mul, map_inv]
      exact hts
    exact (ArtinSoluble.Z.toGQ_ofSeq_mem_iff_eventually E _).1 this
  filter_upwards [hs, hev] with m hm hk
  have hfix : (t m)⁻¹ • v1 m = v1 m := inv_smul_eq_iff.2 (ht m).symm
  have e2 : v2 m = (t m * (s m)⁻¹)⁻¹ • v1 m := by
    rw [mul_inv_rev, inv_inv, mul_smul, hfix, hm]
  rw [e2, ArtinSoluble.QPlace.smul_ideal, under_fix (inv_mem hk)]

theorem pi_zero (hF : ArtinGalois.ZZ.FIn) {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (z : ArtinGalois.Fam.bT D c) (hz : ∀ᶠ n in ArtinSoluble.NatHyperfilter, z n = 0) :
    𝓕.π z = 0 := by
  obtain ⟨hUp, -, -, -, hApi, -⟩ := hF
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hzero, -⟩ := (hApi B D c H C 𝓕.can h0).2 φ0 𝓕
  exact hzero z hz

theorem eulerPolynomial_coeff_congr {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} (w w' : ℕ → RamanujanSelberg.Pl D.K) (n : ℕ)
    (hn : w n = w' n) (i : ℕ) : (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i n = (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i n := by
  let ev : ArtinGalois.Fam.bT D c →+* ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n := Pi.evalRingHom (fun n => ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c n) n
  show ev ((ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i) = ev ((ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i)
  unfold ArtinGalois.Fam.LimitHeckePolynomial₂
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hev : ∀ f : ArtinGalois.Fam.bT D c, ev f = f n := fun f => rfl
  rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases hij : j = i
  · rw [if_pos hij, if_pos hij, hev, hev]
    exact congrArg (fun x => if h : ¬D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) x then (ArtinGalois.Fam.LevelHeckePolynomial D c n ⟨x, h⟩).coeff j
      else if j = 0 then 1 else 0) hn
  · rw [if_neg hij, if_neg hij]

theorem HT_congr (hF : ArtinGalois.ZZ.FIn) {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B}
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) {w w' : ℕ → RamanujanSelberg.Pl D.K}
    (h : ∀ᶠ n in ArtinSoluble.NatHyperfilter, w n = w' n) : 𝓕.FamilyHeckePolynomial w = 𝓕.FamilyHeckePolynomial w' := by
  ext i
  simp only [ArtinGalois.Fam.FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map]
  rw [← sub_eq_zero, ← map_sub]
  show algebraMap 𝓕.A 𝓕.TT (𝓕.π _) = 0
  rw [pi_zero hF 𝓕 _ (h.mono fun n hn => ?_), map_zero]
  show (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i n - (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i n = 0
  rw [eulerPolynomial_coeff_congr w w' n hn i, sub_self]

end ArtinGaloisProofs.FamilyLevelEulerPolynomial
