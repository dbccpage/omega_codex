import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Approximation
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.GaloisDefs02
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.IntegralAtInfinity

noncomputable section

namespace PadicSections
namespace G

open Polynomial
open scoped Pointwise

attribute [-instance] IsLocalRing.ResidueField.algebraOfIsIntegral

theorem GrdResB2_mem {L : Type} [Field L] (W : ValuationSubring L) (x : L) (m : ℕ) (a : Fin m → L)
    (heq : x ^ m + ∑ j, a j * x ^ (j : ℕ) = 0) (ha : ∀ j, a j ∈ W) : x ∈ W := by
  apply (W.valuation_le_one_iff _).1
  exact GrdNineCShift_bound W x m a heq 1 le_rfl (fun j => (W.valuation_le_one_iff _).2 (ha j))

theorem GrdResSurj_holds : DecompositionGroupSurjectsOnResidue := by
  intro K L _ _ _ _ _ W
  classical
  let A := W.comap (algebraMap K L)
  letI : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let B := integralClosure A L
  letI := IsIntegralClosure.MulSemiringAction A K L B
  haveI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  haveI := Algebra.isInvariant_of_isGalois A K L B
  have hsmul : ∀ (σ : L ≃ₐ[K] L) (b : B), ((σ • b : B) : L) = σ (b : L) := fun σ b =>
    algebraMap_galRestrict_apply A σ b
  have hBW : ∀ b : B, (b : L) ∈ W := by
    intro b
    obtain ⟨p, hpm, hp⟩ := (mem_integralClosure_iff _ _).1 b.2
    refine GrdResB2_mem W _ p.natDegree (fun j => algebraMap A L (p.coeff j)) ?_ (fun j => (p.coeff j).2)
    have h := hp
    rw [hpm.as_sum, eval₂_add, eval₂_X_pow, eval₂_finset_sum] at h
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => algebraMap A L (p.coeff j) * (b : L) ^ j)]
    exact h
  have hint : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x ∈ W) → x ∈ B := by
    intro x hx
    obtain ⟨p, hpm, hpA, hpx⟩ := GrdResA_int W x hx
    have hl : p ∈ Polynomial.lifts (algebraMap A K) :=
      (Polynomial.lifts_iff_coeff_lifts p).2 (fun n => ⟨⟨_, hpA n⟩, rfl⟩)
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hpm
    refine (mem_integralClosure_iff _ _).2 ⟨q, hqm, ?_⟩
    rw [show algebraMap A L = (algebraMap K L).comp (algebraMap A K) from rfl, ← eval₂_map, hq]
    exact hpx
  haveI : SMulCommClass (L ≃ₐ[K] L) A B := ⟨fun g a b => Subtype.ext (by
    show ((g • (a • b) : B) : L) = ((a • (g • b) : B) : L)
    rw [hsmul, Subalgebra.coe_smul, Subalgebra.coe_smul, hsmul, Algebra.smul_def, Algebra.smul_def,
      map_mul]
    congr 1
    exact g.commutes (a : K))⟩
  let ιB : B →+* W := (B.val.toRingHom).codRestrict W.toSubring (fun b => hBW b)
  let P := IsLocalRing.maximalIdeal A
  let Q : Ideal B := (IsLocalRing.maximalIdeal W).comap ιB
  have hQ : ∀ b : B, b ∈ Q ↔ W.valuation (b : L) < 1 := fun b =>
    ValuationSubring.valuation_lt_one_iff W (ιB b)
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  haveI : Q.LiesOver P := by
    constructor
    ext x
    rw [Ideal.under, Ideal.mem_comap, hQ]
    show x ∈ IsLocalRing.maximalIdeal A ↔ _
    rw [ValuationSubring.valuation_lt_one_iff A x, valuation_comap_lt_one_iff_map₂ (algebraMap K L) W]
    rfl
  haveI : P.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  haveI : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let e0 : B ⧸ Q →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift Q ((IsLocalRing.residue W).comp ιB)
      (fun b hb => (IsLocalRing.residue_eq_zero_iff _).2 hb)
  have he0 : ∀ b : B, e0 (Ideal.Quotient.mk Q b) = IsLocalRing.residue W (ιB b) := fun b => rfl
  have hinj : Function.Injective e0 := e0.injective
  have happ : ∀ y : W, ∃ b : B, W.valuation ((b : L) - y) < 1 := by
    intro y
    obtain ⟨b, hb, hby, -⟩ := GrdResB1_approx (K := K) W y y.2
    exact ⟨⟨b, hint b hb⟩, hby⟩
  have hres_eq : ∀ (u v : W), W.valuation ((u : L) - v) < 1 →
      IsLocalRing.residue W u = IsLocalRing.residue W v := fun u v h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((ValuationSubring.valuation_lt_one_iff W _).2 h)
  have hsurj : Function.Surjective e0 := by
    intro ybar
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective ybar
    obtain ⟨b, hb⟩ := happ y
    exact ⟨Ideal.Quotient.mk Q b, by rw [he0]; exact hres_eq _ _ hb⟩
  letI : Algebra (A ⧸ P) (IsLocalRing.ResidueField W) := (grdResGalMap (K := K) W).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField W) :=
    (grdResGalMap (K := K) W).toAlgebra
  letI : Algebra (A ⧸ P) (B ⧸ Q) := Ideal.Quotient.algebraOfLiesOver Q P
  letI : Algebra (IsLocalRing.ResidueField A) (B ⧸ Q) := Ideal.Quotient.algebraOfLiesOver Q P
  have hcomm : ∀ r : A ⧸ P, e0 (algebraMap (A ⧸ P) (B ⧸ Q) r) = grdResGalMap (K := K) W r := by
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    haveI := grdResGalIncl_isLocalHom (K := K) W
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, he0]
    show _ = grdResGalMap (K := K) W (IsLocalRing.residue A a)
    simp only [grdResGalMap]
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  let e : (B ⧸ Q) ≃ₐ[A ⧸ P] IsLocalRing.ResidueField W :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e0 ⟨hinj, hsurj⟩) hcomm
  have he : ∀ b : B, e (Ideal.Quotient.mk Q b) = IsLocalRing.residue W (ιB b) := fun b => rfl
  have hN := Ideal.Quotient.normal (L ≃ₐ[K] L) P Q
  refine ⟨Normal.of_algEquiv (h := hN) e, fun τ => ?_⟩
  let τ' : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) := (e.trans τ).trans e.symm
  obtain ⟨σs, hσs⟩ := Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[K] L) P Q τ'
  set σ : L ≃ₐ[K] L := σs.1 with hσdef
  have hkeep : W.comap (σ : L →+* L) = W := by
    by_contra hne
    obtain ⟨b1, hb1, hb11, hb1o⟩ := GrdResB1_approx (K := K) W 1 W.one_mem
    let b1B : B := ⟨b1, hint b1 hb1⟩
    have h1 : σ • b1B ∈ Q := by
      rw [hQ, hsmul]; exact hb1o σ hne
    have h2 : b1B ∈ Q := by
      have h3 : σ • Q = Q := MulAction.mem_stabilizer_iff.1 σs.2
      rw [← h3] at h1
      exact (Ideal.smul_mem_pointwise_smul_iff).1 h1
    rw [hQ] at h2
    have h4 : W.valuation (1 : L) < 1 := by
      have e1 : (1 : L) = b1 - (b1 - 1) := by ring
      rw [e1]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hb11)
    rw [map_one] at h4; exact lt_irrefl _ h4
  have hkeep' : ∀ y, σ y ∈ W ↔ y ∈ W := fun y => by
    rw [← SetLike.ext_iff.1 hkeep y]; rfl
  refine ⟨σ, hkeep', fun a ha hs => ?_⟩
  obtain ⟨b, hb⟩ := happ ⟨a, ha⟩
  have hlt : ∀ z : L, W.valuation z < 1 → W.valuation (σ z) < 1 := by
    intro z hz
    rw [valuation_lt_one_iff_mem_and_imp_inv_notMem] at hz ⊢
    refine ⟨(hkeep' z).2 hz.1, fun hz0 hzi => hz.2 (fun h => hz0 (by rw [h, map_zero])) ?_⟩
    rw [← hkeep', map_inv₀]; exact hzi
  have h5 : W.valuation (σ (b : L) - σ a) < 1 := by rw [← map_sub]; exact hlt _ hb
  have h6 : IsLocalRing.residue W ⟨σ a, hs⟩ = IsLocalRing.residue W (ιB (σ • b)) := by
    apply hres_eq
    show W.valuation (σ a - ((σ • b : B) : L)) < 1
    rw [hsmul, ← Valuation.map_neg, neg_sub]; exact h5
  have h7 : Ideal.Quotient.mk Q (σ • b) = τ' (Ideal.Quotient.mk Q b) := by
    rw [← hσs]; rfl
  rw [h6, ← he, h7]
  rw [show τ' (Ideal.Quotient.mk Q b) = e.symm (τ (e (Ideal.Quotient.mk Q b))) from rfl,
    AlgEquiv.apply_symm_apply, he]
  congr 1
  exact hres_eq _ _ hb
