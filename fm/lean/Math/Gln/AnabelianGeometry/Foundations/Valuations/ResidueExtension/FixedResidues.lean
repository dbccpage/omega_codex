import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ResidueAutomorphism

noncomputable section

namespace PadicSections
namespace G

open Polynomial

attribute [-instance] IsLocalRing.ResidueField.algebraOfIsIntegral

theorem GrdResC2_fixed {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (l : ℕ) (hl : l.Prime) (hG : IsPGroup l (L ≃ₐ[K] L)) (W : ValuationSubring L)
    (hl0 : ((l : ℕ) : IsLocalRing.ResidueField W) ≠ 0) (x : IsLocalRing.ResidueField W)
    (hx : letI := (grdResGalMap (K := K) W).toAlgebra
      ∀ τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
        IsLocalRing.ResidueField W, τ x = x) :
    x ∈ Set.range (grdResGalMap (K := K) W) := by
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨b, hb, hby, hbo⟩ := GrdResB1_approx (K := K) W y y.2
  have hb0 : b ∈ W := by simpa using hb 1
  have hresb : IsLocalRing.residue W ⟨b, hb0⟩ = IsLocalRing.residue W y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((ValuationSubring.valuation_lt_one_iff W _).2 hby)
  let c : (L ≃ₐ[K] L) → IsLocalRing.ResidueField W := fun σ =>
    if σ ∈ valuationDecompositionSubgroup W then IsLocalRing.residue W y else 0
  have hres : ∀ σ : L ≃ₐ[K] L, IsLocalRing.residue W ⟨σ b, hb σ⟩ = c σ := by
    intro σ
    simp only [c]
    split_ifs with hσ
    · obtain ⟨τ, hτ⟩ := GrdResC1_aut W σ hσ
      rw [hτ b hb0 (hb σ), hresb]
      exact hx τ
    · have hne : W.comap (σ : L →+* L) ≠ W := fun h => hσ (fun z => by
        rw [← SetLike.ext_iff.1 h z]; rfl)
      exact (IsLocalRing.residue_eq_zero_iff _).2
        ((ValuationSubring.valuation_lt_one_iff W _).2 (hbo σ hne))
  let pW : W[X] := ∏ σ : L ≃ₐ[K] L, (X - C ⟨σ b, hb σ⟩)
  let pE : (IsLocalRing.ResidueField W)[X] := pW.map (IsLocalRing.residue W)
  have hpE : pE = ∏ σ : L ≃ₐ[K] L, (X - C (c σ)) := by
    simp only [pE, pW, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, hres]
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  let D := Finset.univ.filter (fun σ : L ≃ₐ[K] L => σ ∈ valuationDecompositionSubgroup W)
  let m := (Finset.univ.filter (fun σ : L ≃ₐ[K] L => ¬ σ ∈ valuationDecompositionSubgroup W)).card
  set r := IsLocalRing.residue W y with hr
  have hpE2 : pE = (X - C r) ^ D.card * X ^ m := by
    rw [hpE]
    have h1 : ∀ σ : L ≃ₐ[K] L, (X - C (c σ)) = if σ ∈ valuationDecompositionSubgroup W then X - C r else X := by
      intro σ; simp only [c]; split_ifs <;> simp [hr]
    rw [Finset.prod_congr rfl (fun σ _ => h1 σ), Finset.prod_ite, Finset.prod_const,
      Finset.prod_const]
  have hD1 : 1 ≤ D.card := Finset.card_pos.2 ⟨1, by simp [D, (valuationDecompositionSubgroup (K := K) W).one_mem]⟩
  have hdcard : Nat.card (valuationDecompositionSubgroup (K := K) W) = D.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdvd : D.card ∣ l ^ k := by
    rw [← hdcard, ← hk]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hl).1 hdvd
  have hdE : ((D.card : ℕ) : IsLocalRing.ResidueField W) ≠ 0 := by
    rw [hj, Nat.cast_pow]; exact pow_ne_zero _ hl0
  have hcoefm : pE.coeff (D.card - 1 + m) = -((D.card : ℕ) : IsLocalRing.ResidueField W) * r := by
    rw [hpE2, mul_comm, coeff_X_pow_mul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow,
      show D.card - (D.card - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega : 1 ≤ D.card),
      Nat.choose_one_right]
    ring
  have hinvK : Algebra.IsInvariant K L (L ≃ₐ[K] L) := by
    refine ⟨fun a ha => ?_⟩
    have h := ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp (inferInstance : IsGalois K L)
    have ha' : a ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rintro ⟨g, -⟩; exact ha g
    rw [h, IntermediateField.mem_bot] at ha'
    exact ha'
  haveI := hinvK
  have hpWmap : pW.map W.subtype = MulSemiringAction.charpoly (L ≃ₐ[K] L) b := by
    simp only [pW, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      MulSemiringAction.charpoly_eq, AlgEquiv.smul_def]
    rfl
  have hcoef : ∀ n, pE.coeff n ∈ Set.range (grdResGalMap (K := K) W) := by
    intro n
    have hl2 := Algebra.IsInvariant.charpoly_mem_lifts (A := K) (B := L) (G := L ≃ₐ[K] L) b
    obtain ⟨a, ha⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hl2 n
    have hpn : ((pW.coeff n : W) : L) = algebraMap K L a := by
      rw [ha, ← hpWmap, coeff_map]; rfl
    have haW : a ∈ W.comap (algebraMap K L) := by
      show algebraMap K L a ∈ W; rw [← hpn]; exact (pW.coeff n).2
    haveI := grdResGalIncl_isLocalHom (K := K) W
    refine ⟨IsLocalRing.residue _ ⟨a, haW⟩, ?_⟩
    simp only [grdResGalMap, pE, coeff_map]
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext hpn.symm
  obtain ⟨z, hz⟩ := hcoef (D.card - 1 + m)
  rw [hcoefm] at hz
  have hdF : ((D.card : ℕ) : IsLocalRing.ResidueField (W.comap (algebraMap K L))) ≠ 0 := by
    intro h; apply hdE; rw [← map_natCast (grdResGalMap (K := K) W), h, map_zero]
  refine ⟨-z / (D.card : IsLocalRing.ResidueField (W.comap (algebraMap K L))), ?_⟩
  rw [map_div₀, map_neg, hz, map_natCast]
  field_simp
