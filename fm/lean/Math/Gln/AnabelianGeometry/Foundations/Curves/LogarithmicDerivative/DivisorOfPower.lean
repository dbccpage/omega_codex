import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.AutomorphismAdditive
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRational
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DivisorOfProduct

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties CharacterProjectionAdditive

namespace DivisorOfProductPower

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem div_zpow {f : C.F} {D : C.Dv} (hf : B.IsDivOf Ω C.F f D) (m : ℤ) :
    B.IsDivOf Ω C.F (f ^ m) (m • D) := fun V t ht => by
  rw [map_zpow₀, hf V t ht, Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem div_prod {ι : Type} (s : Finset ι) (f : ι → C.F) (D : ι → C.Dv)
    (h : ∀ i, B.IsDivOf Ω C.F (f i) (D i)) :
    B.IsDivOf Ω C.F (∏ i ∈ s, f i) (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V t ht; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact B.CutNOPushA_mul (h a) ih

theorem dlog_prod_zpow (Δ : CoordinateDerivation₂ C) {ι : Type} (s : Finset ι) (f : ι → C.F) (m : ι → ℤ)
    (h : ∀ i, f i ≠ 0) : Δ.dl (∏ i ∈ s, f i ^ m i) = ∑ i ∈ s, m i • Δ.dl (f i) := by
  induction s using Finset.induction_on with
  | empty => unfold CoordinateDerivation₂.dl; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      coordinateLogDeriv_mul Δ (zpow_ne_zero _ (h a)) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h i)),
      coordinateLogDeriv_zpow Δ (h a), ih, zsmul_eq_mul]

theorem eX_sub {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)
    (A B' : C.Dv) : eX ρ ε (A - B') = eX ρ ε A - eX ρ ε B' := by
  unfold eX; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_sub, smul_sub]

theorem eX_nsmul {G : Type} [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ)
    (n : ℕ) (A : C.Dv) : eX ρ ε (n • A) = n • eX ρ ε A := by
  unfold eX; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_nsmul, smul_comm]

end DivisorOfProductPower

open DivisorOfProductPower

theorem divisorOfProductPower_q1 (hAu0 : CurveAutomorphismProperties) (hDe2 : DerivationStatementTwo) : PdQ1 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ G _ _ ρ ε hG hρ hOd E₁ X Y' hk hX hX0 hY' heX ga hga
    hdiv w₀ hw₀ hreg
  have hAu := fun g => hAu0 p K k Ω hp hU C hC Δ (ρ g) (hρ g)
  have hDe := hDe2 p K k Ω hp hU C hC Δ
  have : CharP K p := hU.1
  have hcF : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  set n := Fintype.card G
  have hsh : ∀ g, ∀ w ∈ C.FunctionSubfieldOver E₁, Δ.sh (ρ g) w ∈ C.FunctionSubfieldOver E₁ := by
    intro g w hw
    unfold CoordinateDerivation₂.sh
    have hL := ((hAu g).2.2.2.2.2.2.1 E₁ hk).1
    exact mul_mem ((hL w).1 hw) ((hDe.2.2.2 E₁).2 _ ((hL Δ.t₀).1
      (Subfield.subset_closure (Or.inl Δ.h₀))))
  have hehw : Δ.eh ρ ε w₀ ∈ C.FunctionSubfieldOver E₁ := sum_mem fun g _ => zsmul_mem (hsh g w₀ hw₀) _
  have hρga : ∀ g, ρ g ga ≠ 0 := fun g h => hga ((ρ g).injective (by rw [h, map_zero]))
  set Γ := ∏ g : G, (ρ g ga) ^ (ε g) with hΓ
  have hΓ0 : Γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun g _ => zpow_ne_zero _ (hρga g)
  have hehdl : Δ.eh ρ ε (Δ.dl ga) = Δ.dl Γ := by
    rw [hΓ, dlog_prod_zpow Δ _ _ _ hρga]
    unfold CoordinateDerivation₂.eh
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [(hAu g).2.2.2.2.1 ga]
  obtain ⟨h₁, hh₁0, hh₁⟩ := heX
  have hdlp : Δ.dl (h₁ ^ p) = 0 := by
    rw [coordinateLogDeriv_pow Δ hh₁0, CharP.cast_eq_zero, zero_mul]
  set g₀ := ga ^ n * Γ⁻¹ * h₁ ^ p with hg₀
  have hg₀0 : g₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hga) (inv_ne_zero hΓ0)) (pow_ne_zero _ hh₁0)
  have hdlg₀ : Δ.dl g₀ = n • Δ.dl ga - Δ.eh ρ ε (Δ.dl ga) := by
    rw [hg₀, coordinateLogDeriv_mul Δ (mul_ne_zero (pow_ne_zero _ hga) (inv_ne_zero hΓ0))
      (pow_ne_zero _ hh₁0), coordinateLogDeriv_mul Δ (pow_ne_zero _ hga) (inv_ne_zero hΓ0),
      coordinateLogDeriv_inv Δ hΓ0, coordinateLogDeriv_pow Δ hga, hdlp, hehdl, nsmul_eq_mul]
    ring
  set D₀ : C.Dv := eX ρ ε X - n • X with hD₀
  have hdivg₀ : B.IsDivOf Ω C.F g₀ D₀ := by
    have h1 : B.IsDivOf Ω C.F (ga ^ n) (n • (p • Y' - X)) := B.CutNOPushA_pow hdiv n
    have h2 : B.IsDivOf Ω C.F Γ (eX ρ ε (p • Y' - X)) := by
      unfold eX
      exact div_prod _ _ _ fun g => div_zpow (B.CutNOPushA_push (ka (ρ g)) hdiv) (ε g)
    have h3 : B.IsDivOf Ω C.F (h₁ ^ p) (p • (eX ρ ε Y' - n • Y')) := B.CutNOPushA_pow hh₁ p
    have h4 := B.CutNOPushA_mul (B.CutNOPushA_mul h1 (B.CutNOPushA_inv h2)) h3
    refine B.CutNOPushA_congr h4 ?_
    rw [hD₀, eX_sub, eX_nsmul]
    simp only [smul_sub, smul_smul, mul_comm n p]
    abel
  obtain ⟨GG, hGG, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E₁
  have hGl : ∀ D : C.Dv, D ∈ RationallySpannedDivisors C E₁ ↔ D ∈ GG := fun D => (hGG D).symm
  have hD₀Gl : D₀ ∈ RationallySpannedDivisors C E₁ := by
    rw [hGl, hD₀]
    refine GG.sub_mem (GG.sum_mem fun g _ => GG.zsmul_mem ?_ _) (GG.nsmul_mem ((hGl X).1 hX) _)
    exact (hGl _).1 (((hAu g).2.2.2.2.2.2.1 E₁ hk).2.1 X hX)
  have hOvr := hD₀Gl 0
  have hnInf : C.nInf 0 = 0 := by simp [Cv.nInf]
  rw [hnInf, add_zero] at hOvr
  have hginv : g₀⁻¹ ∈ B.LSp D₀ := by
    rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃]
    intro V t ht
    rw [map_inv₀, hdivg₀ V t ht, ← zpow_neg]
  obtain ⟨h, ⟨hhL, hhE⟩, hh0⟩ : ∃ h ∈ (B.LSp D₀ : Set C.F) ∩ C.FunctionSubfieldOver E₁, h ≠ 0 := by
    by_contra hc
    push_neg at hc
    have hb : B.LSp D₀ = ⊥ := by
      rw [hOvr]
      exact (Submodule.span_eq_bot).2 hc
    have h0 : g₀⁻¹ = 0 := by
      have h' := hginv; rw [hb] at h'; exact (Submodule.mem_bot Ω).1 h'
    exact inv_ne_zero hg₀0 h0
  have hhg : h * g₀ ∈ B.LSp (0 : C.Dv) := by
    rw [PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃]
    intro V t ht
    have hb := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hhL) V t ht
    rw [map_mul, hdivg₀ V t ht]
    have hvt := B.Voc_unif_ne_zero V ht
    calc V.1.valuation h * V.1.valuation t ^ D₀ V ≤ V.1.valuation t ^ (-D₀ V) *
          V.1.valuation t ^ D₀ V := by gcongr
      _ = V.1.valuation t ^ (-((0 : C.Dv) V)) := by
          rw [← zpow_add₀ hvt]; simp
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_mem_riemannRochSpace_zero hC.1 hhg
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact mul_ne_zero hh0 hg₀0 hc
  have hg₀e : g₀ = algebraMap Ω C.F c * h⁻¹ := by
    rw [← hc]; field_simp
  have hdlc : Δ.dl (algebraMap Ω C.F c) = 0 := by
    unfold CoordinateDerivation₂.dl; rw [Derivation.map_algebraMap, zero_div]
  have hdlg₀' : Δ.dl g₀ = -Δ.dl h := by
    rw [hg₀e, coordinateLogDeriv_mul Δ ((map_ne_zero _).2 hc0) (inv_ne_zero hh0), hdlc, zero_add,
      coordinateLogDeriv_inv Δ hh0]
  have hdlE : Δ.dl h ∈ C.FunctionSubfieldOver E₁ := by
    unfold CoordinateDerivation₂.dl
    exact div_mem ((hDe.2.2.2 E₁).2 h hhE) hhE
  have hkey : n • Δ.dl ga - Δ.eh ρ ε (Δ.dl ga) ∈ C.FunctionSubfieldOver E₁ := by
    rw [← hdlg₀, hdlg₀']; exact neg_mem hdlE
  have e : n • (Δ.dl ga - w₀) - Δ.eh ρ ε (Δ.dl ga - w₀) =
      (n • Δ.dl ga - Δ.eh ρ ε (Δ.dl ga)) - (n • w₀ - Δ.eh ρ ε w₀) := by
    rw [eh_map_sub, smul_sub]; abel
  rw [e]
  exact sub_mem hkey (sub_mem (nsmul_mem hw₀ n) hehw)

end PadicSections.G.Mv
