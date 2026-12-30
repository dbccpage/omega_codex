import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.Statement
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_fam
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ}

theorem api (F : FIn) (𝓕 : FamilyThroughAnchor 𝔊 φ) : Module.Finite (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT ∧ IsIntegrallyClosed 𝓕.TT ∧
    IsLocalRing 𝓕.TT ∧ (∀ t : ArtinGalois.Fam.bT D c, (∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, t.at n = 0) → 𝓕.π t = 0) := by
  obtain ⟨H, C, hC, h0, -⟩ := F.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hC
  obtain ⟨-, -, -, -, -, h1, h2, h3, -, -, -, h4, -, -⟩ := (F.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ 𝓕
  exact ⟨h1, h2, h3, h4⟩

omit [CanP] in
theorem sum_mono_coeff {R : Type} [Semiring R] (N : ℕ) (f : ℕ → R) (i : ℕ) :
    (∑ j ∈ Finset.range (N + 1), Polynomial.monomial j (f j)).coeff i = if i < N + 1 then f i else 0 := by
  simp [Polynomial.coeff_monomial]

theorem coeff_HW_apply (w : ℕ → RamanujanSelberg.Pl D.K) (i n : ℕ) : (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i n =
    if i < D.N + 1 then (if h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) then (ArtinGalois.Fam.LevelHeckePolynomial D c n ⟨w n, h⟩).coeff i
      else if i = 0 then 1 else 0) else 0 := by
  rw [ArtinGalois.Fam.LimitHeckePolynomial₂, sum_mono_coeff]
  by_cases hi : i < D.N + 1
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi]; rfl

theorem HT_congr (F : FIn) (𝓕 : FamilyThroughAnchor 𝔊 φ) {w w' : ℕ → RamanujanSelberg.Pl D.K} (h : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, w n = w' n) :
    𝓕.FamilyHeckePolynomial w = 𝓕.FamilyHeckePolynomial w' := by
  have hk := (api F 𝓕).2.2.2
  ext i
  simp only [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map, FamilyThroughAnchor.πT, RingHom.comp_apply]
  congr 1
  rw [← sub_eq_zero, ← map_sub]
  apply hk
  filter_upwards [h] with n hn
  show (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff i n - (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w').coeff i n = 0
  rw [coeff_HW_apply, coeff_HW_apply, hn, sub_self]

omit [CanP] in
theorem coeff_zero_Hn_eq_one (n : ℕ) (w : ArtinGalois.Fam.PlaceOutsideLevel D n) : (ArtinGalois.Fam.LevelHeckePolynomial D c n w).coeff 0 = 1 := by
  simp only [ArtinGalois.Fam.LevelHeckePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  rw [if_pos (Nat.succ_pos _)]
  simp [ArtinGalois.Fam.ringZPow, ArtinGalois.Fam.T]

theorem coeff_zero_HW_eq_one (w : ℕ → RamanujanSelberg.Pl D.K) : (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).coeff 0 = 1 := by
  funext n
  rw [coeff_HW_apply, if_pos (Nat.succ_pos _)]
  split_ifs with h h'
  all_goals first | exact coeff_zero_Hn_eq_one n _ | rfl | (exfalso; simp_all)

theorem natDegree_HW_le (w : ℕ → RamanujanSelberg.Pl D.K) : (ArtinGalois.Fam.LimitHeckePolynomial₂ D c w).natDegree ≤ B.p := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  funext n
  rw [coeff_HW_apply, if_neg (by simp only [ArtinGalois.Fam.Datum.N]; omega)]
  rfl

theorem Hf_deg (𝓕 : FamilyThroughAnchor 𝔊 φ) (x : Place B.p) : (HeckePolynomialAtPlace 𝓕 x).coeff 0 = 1 ∧ (HeckePolynomialAtPlace 𝓕 x).natDegree ≤ B.p := by
  unfold HeckePolynomialAtPlace
  split_ifs
  · refine ⟨?_, (Polynomial.natDegree_map_le).trans (natDegree_HW_le _)⟩
    rw [FamilyThroughAnchor.FamilyHeckePolynomial, Polynomial.coeff_map, coeff_zero_HW_eq_one, map_one]
  · simp

theorem Hf_eq (F : FIn) (hGL : PlacesBelowEventuallyEq) (𝓕 : FamilyThroughAnchor 𝔊 φ) {x : Place B.p} {w' : ℕ → RamanujanSelberg.Pl D.K} (h : Rep D x w') :
    HeckePolynomialAtPlace 𝓕 x = 𝓕.FamilyHeckePolynomial w' := by
  have he : ∃ w', Rep D x w' := ⟨w', h⟩
  unfold HeckePolynomialAtPlace
  rw [dif_pos he]
  obtain ⟨g', v', hg', hx', hv', -⟩ := he.choose_spec
  obtain ⟨g, v, hg, rfl, hv, -⟩ := h
  refine HT_congr F 𝓕 ?_
  have hx : (g'⁻¹ * g) • Place.ofSeq B.p v = Place.ofSeq B.p v' := by rw [mul_smul, hx', inv_smul_smul]
  have := hGL B D (g'⁻¹ * g) v v' w' he.choose (by rw [map_mul, map_inv]; exact mul_mem (inv_mem hg') hg) hv hv' hx
  exact this.mono fun n hn => hn.symm

theorem Hf_smul (F : FIn) (hGL : PlacesBelowEventuallyEq) (𝓕 : FamilyThroughAnchor 𝔊 φ) {g : 𝔾 B.p} (hg : toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal D.K)
    (x : Place B.p) : HeckePolynomialAtPlace 𝓕 (g • x) = HeckePolynomialAtPlace 𝓕 x := by
  by_cases h : ∃ w', Rep D x w'
  · obtain ⟨w', g1, v, hg1, hx, hv, ho⟩ := h
    have h1 : Rep D x w' := ⟨g1, v, hg1, hx, hv, ho⟩
    have h2 : Rep D (g • x) w' := ⟨g * g1, v, by rw [map_mul]; exact mul_mem hg hg1, by rw [hx, mul_smul], hv, ho⟩
    rw [Hf_eq F hGL 𝓕 h1, Hf_eq F hGL 𝓕 h2]
  · have h' : ¬ ∃ w', Rep D (g • x) w' := by
      rintro ⟨w', g1, v, hg1, hx, hv, ho⟩
      exact h ⟨w', g⁻¹ * g1, v, by rw [map_mul, map_inv]; exact mul_mem (inv_mem hg) hg1,
        by rw [mul_smul, ← hx, inv_smul_smul], hv, ho⟩
    unfold HeckePolynomialAtPlace
    rw [dif_neg h, dif_neg h']
end
end ArtinGaloisProofs.rk_fam
