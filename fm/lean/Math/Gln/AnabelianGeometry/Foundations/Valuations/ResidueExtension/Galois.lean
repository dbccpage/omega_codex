import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.FixedResidues

noncomputable section

namespace PadicSections
namespace G

open Polynomial

attribute [-instance] IsLocalRing.ResidueField.algebraOfIsIntegral

theorem GrdResGal_holds : ResidueExtensionGaloisOfPGroup := by
  intro K L _ _ _ _ _ l hl hG W hl0
  classical
  letI : Algebra (IsLocalRing.ResidueField (W.comap (algebraMap K L))) (IsLocalRing.ResidueField W) :=
    (grdResGalMap (K := K) W).toAlgebra
  obtain ⟨hN, hS⟩ := GrdResSurj_holds K L W
  choose σf hσk hσr using hS
  have hinj : Function.Injective σf := by
    intro τ τ' h
    ext x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    have h1 := hσr τ y y.2 ((hσk τ y).2 y.2)
    have h2 := hσr τ' y y.2 ((hσk τ' y).2 y.2)
    rw [← h1, ← h2]
    congr 2
    rw [h]
  haveI : Finite (IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
      IsLocalRing.ResidueField W) := Finite.of_injective σf hinj
  letI := Fintype.ofFinite (IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
      IsLocalRing.ResidueField W)
  have hsep : Algebra.IsSeparable (IsLocalRing.ResidueField (W.comap (algebraMap K L)))
      (IsLocalRing.ResidueField W) := by
    refine ⟨fun x => ?_⟩
    let O := Finset.univ.image (fun τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField
      (W.comap (algebraMap K L))] IsLocalRing.ResidueField W => τ x)
    let f : (IsLocalRing.ResidueField W)[X] := ∏ y ∈ O, (X - C y)
    have hxO : x ∈ O := Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
    have hfix : ∀ τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField
        (W.comap (algebraMap K L))] IsLocalRing.ResidueField W, f.map (τ : _ →+* _) = f := by
      intro τ
      have himg : O.image τ = O := by
        ext z
        simp only [O, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩; exact ⟨τ * σ, rfl⟩
        · rintro ⟨σ, rfl⟩; exact ⟨_, ⟨τ⁻¹ * σ, rfl⟩, by simp [AlgEquiv.mul_apply]⟩
      simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      conv_rhs => rw [← himg]
      rw [Finset.prod_image (fun a _ b _ h => τ.injective h)]
      rfl
    have hcoef : ∀ n, f.coeff n ∈ Set.range (grdResGalMap (K := K) W) := by
      intro n
      refine GrdResC2_fixed l hl hG W hl0 _ (fun τ => ?_)
      have h := congrArg (fun q => q.coeff n) (hfix τ)
      simpa [coeff_map] using h
    have hl2 : f ∈ Polynomial.lifts (grdResGalMap (K := K) W) :=
      (Polynomial.lifts_iff_coeff_lifts f).2 hcoef
    have hfm : f.Monic := monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
    obtain ⟨g, hg, -, hgm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl2 hfm
    have hfs : f.Separable := (Polynomial.separable_prod_X_sub_C_iff' ).2 (Set.injOn_id _)
    have hgs : g.Separable := by
      rw [← Polynomial.separable_map (grdResGalMap (K := K) W)]
      rw [hg]; exact hfs
    have hgx : aeval x g = 0 := by
      rw [aeval_def, ← eval_map]
      show eval x (g.map (grdResGalMap (K := K) W)) = 0
      rw [hg, eval_prod]
      exact Finset.prod_eq_zero hxO (by simp)
    exact Polynomial.Separable.of_dvd hgs (minpoly.dvd _ x hgx)
  haveI : IsGalois (IsLocalRing.ResidueField (W.comap (algebraMap K L))) (IsLocalRing.ResidueField W) :=
    isGalois_iff.2 ⟨hsep, hN⟩
  refine ⟨IsGalois.finiteDimensional_of_finite _ _, inferInstance, fun τ => ?_⟩
  obtain ⟨k, hk⟩ := hG (σf τ)
  refine ⟨k, ?_⟩
  have hpow : ∀ (n : ℕ) (a : L) (ha : a ∈ W), ∃ hs : ((σf τ) ^ n) a ∈ W,
      IsLocalRing.residue W ⟨((σf τ) ^ n) a, hs⟩ = (τ ^ n) (IsLocalRing.residue W ⟨a, ha⟩) := by
    intro n
    induction n with
    | zero => intro a ha; exact ⟨ha, rfl⟩
    | succ n ih =>
      intro a ha
      obtain ⟨hs, h⟩ := ih a ha
      have hs2 : (σf τ) (((σf τ) ^ n) a) ∈ W := (hσk τ _).2 hs
      refine ⟨by rw [pow_succ', AlgEquiv.mul_apply]; exact hs2, ?_⟩
      have e1 : ((σf τ) ^ (n + 1)) a = (σf τ) (((σf τ) ^ n) a) := by
        rw [pow_succ', AlgEquiv.mul_apply]
      rw [show (⟨((σf τ) ^ (n + 1)) a, _⟩ : W) = ⟨(σf τ) (((σf τ) ^ n) a), hs2⟩ from Subtype.ext e1,
        hσr τ _ hs hs2, h, pow_succ', AlgEquiv.mul_apply]
  ext x
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨hs, h⟩ := hpow (l ^ k) y y.2
  rw [← h]
  simp only [hk, AlgEquiv.one_apply]
