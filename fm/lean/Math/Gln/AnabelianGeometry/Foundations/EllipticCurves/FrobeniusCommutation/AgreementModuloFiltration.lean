import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem ringClassFiltration_mono {K : Type} [NormedCommRing K] (C : Ce K) {δ δ' : ℝ} (h : δ ≤ δ') : C.G δ ≤ C.G δ' :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem smul_system_succ {l : ℕ} {K : Type} [NormedCommRing K] (C : Ce K) (y : C.Z l) (n : ℕ) :
    l • C.at y (n + 1) = C.at y n := by
  have h0 : l • y.1 (n + 1) = y.1 n := by
    have := congrFun (AddMonoidHom.mem_ker.1 y.2) n
    simpa [sub_eq_zero, LinearMap.funLeft] using this
  show l • ((y.1 (n + 1) : C.Q)) = (y.1 n : C.Q)
  rw [← AddSubgroup.coe_nsmul, h0]

theorem system_eq_of_sub_mem_filtration (hN2 : N2) {l : ℕ} (hl : l.Prime) {K : Type} [NormedCommRing K] (C : Ce K) (hK : ‖(l : K)‖ < 1)
    (y y' : C.Z l) (δ : ℝ) (hδ : δ < 1) (h : ∀ n, C.at y n - C.at y' n ∈ C.G δ) : y = y' := by
  obtain ⟨w, _, hu⟩ := hN2 l K C (max δ 0) (fun n => C.at y' n) hl hK (le_max_right _ _) (max_lt hδ zero_lt_one)
    (fun n => ⟨(y'.1 n).2, by rw [smul_system_succ, sub_self]; exact zero_mem _⟩)
  have e1 := hu y (fun n => ringClassFiltration_mono C (le_max_left _ _) (h n))
  have e2 := hu y' (fun n => by simp)
  exact e1.trans e2.symm

theorem norm_prime_padicComplex_lt_one₆ (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ < 1 := by
  have h1 : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [h1] at h2
  rw [h2]
  exact Padic.norm_p_lt_one

theorem norm_prime_cover_lt_one {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) : ‖(l : K)‖ < 1 := by
  have hc : (l : K) = C.c (l : ℂ_[l]) := (map_natCast C.c l).symm
  have hle : ‖(l : K)‖ ≤ ‖(l : ℂ_[l])‖ := by
    rw [hc]
    refine (C.nr _ _ (norm_nonneg _)).2 fun j i => ?_
    rw [C.cs]
    split_ifs
    · exact le_rfl
    · simp
  exact hle.trans_lt (norm_prime_padicComplex_lt_one₆ l)

def FrobeniusAgreementModFiltration : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (S : Sv P r) x' y' e (J' : E.toSv.Z →ₗ[ℚ_[l]] S.Z),
  IsModelMapWithOrders E S x' y' e → Up E S x' y' e J' → ∀ z, ∃ δ < (1 : ℝ), ∀ n, S.at (S.V.π (J' z)) n - S.at (J' (E.V.π z)) n ∈ S.C.toCe.G δ

theorem frobenius_commutation_of_agreement (hN2 : N2) (hFc : FrobeniusAgreementModFiltration) : CoverMapCommutesFrobenius := by
  intro l f r _ k ρ R Ω κ _ _ _ P b a ε E S x' y' e J' hSh hUp z
  obtain ⟨δ, hδ, h⟩ := hFc l f r k ρ R Ω κ P b a ε E S x' y' e J' hSh hUp z
  exact system_eq_of_sub_mem_filtration hN2 Fact.out S.C.toCe (norm_prime_cover_lt_one S.C) _ _ δ hδ h

end PadicSections.G.LocalCurveModels
