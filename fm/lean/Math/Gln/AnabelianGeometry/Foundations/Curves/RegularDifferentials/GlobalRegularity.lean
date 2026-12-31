import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.LocalRegularity
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section
namespace PadicSections
namespace G
namespace DifferentialCharPower
open PadicSections.B PadicSections.O PadicSections.V TensorProduct MvPowerSeries PadicSections.G.RegularFormTensorAction PadicSections.G.DifferentialsRegularAtPlace PadicSections.G.TruncatedSeriesEntries
  PadicSections.G.RegularFormPowers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem kaehlerD_pow_baseChar_eq_zero (p : ℕ) [CharP k p] (a : F) :
    KaehlerDifferential.D k F (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]

theorem kaehlerD_zpow_neg_char_eq_zero (p : ℕ) [CharP k p] (τ : F) :
    KaehlerDifferential.D k F (τ ^ (-(p : ℤ))) = 0 := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, kaehlerD_pow_baseChar_eq_zero p]

theorem y_mem [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {g : ℕ} (hF : IsFunField k F)
    {B : HDiv k F} {t : F} {b : Fin g → HPlace k F} {c : Fin g → k}
    {gb : Fin g × Fin (p - 1) → F} {a : Fin g × Fin (p - 1) → Fin g → ℕ → k}
    (hD : NonspecialDivisorLocalData p g B t b c gb a) (I : Ideal (MvPowerSeries (Fin g) k))
    (hI : VariablesIdeal₂ k g ^ (p ^ g + 1) ≤ I) (σ : Fin g × Fin (p - 1) → MvPowerSeries (Fin g) k ⧸ I)
    (K0 : ℕ) (hK0 : (∑ r, σ r ⊗ₜ[k] gb r) ^ K0 = 0)
    (H : ∀ (j : Fin g) (s : Fin p), Ideal.Quotient.mk I (CoordinateSeriesVector (k := k) (g := g) (p := p) (j, s)) =
      ∑ r, σ r * Ideal.Quotient.mk I (HPsEnt p j s (a r j)))
    (V : HPlace k F) (t0 : F) (ht0 : IsUnif V t0) :
    act (M := KaehlerDifferential k F) (∑ i ∈ Finset.range K0, (∑ r, σ r ⊗ₜ[k] gb r) ^ i)
      (dl (KaehlerDifferential.D k F) (1 - ∑ r, σ r ⊗ₜ[k] gb r)) ∈ Tsub (RegularFormsAtPlace₂ V) := by
  set D := KaehlerDifferential.D k F
  set Nn := ∑ r, σ r ⊗ₜ[k] gb r with hNn
  set G : (MvPowerSeries (Fin g) k ⧸ I) ⊗[k] F := 1 - Nn with hG
  set Ginv := ∑ i ∈ Finset.range K0, Nn ^ i with hGinv
  have hGG : G * Ginv = 1 := by rw [hG, hGinv, mul_neg_geom_sum, hK0, sub_zero]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hOR : ∀ f ∈ V.ring, ∀ r ∈ RegularFormsAtPlace₂ V, f • r ∈ RegularFormsAtPlace₂ V := fun f hf r hr => ring_smul hf hr
  have hOO : ∀ f ∈ V.ring, ∀ g' ∈ V.ring, f * g' ∈ V.ring := fun f hf g' hg => ring_mul hf hg
  have hDO : ∀ f ∈ V.ring, D f ∈ RegularFormsAtPlace₂ V := fun f hf => differential_mem_of_mem_ring hF hf
  have inv_mem : ∀ z : (MvPowerSeries (Fin g) k ⧸ I) ⊗[k] F, z ∈ Tsub V.ring → ∀ K : ℕ,
      ∑ i ∈ Finset.range K, z ^ i ∈ Tsub V.ring := fun z hz K =>
    Submodule.sum_mem _ fun i _ => pow_mem' _ hOO (ring_one V) hz i
  by_cases hBV : B V = 0
  ·
    have hgb : ∀ r, gb r ∈ V.ring := by
      intro r
      have h1 := (mem_riemannRochSpace_iff_inL₃.1 (hD.2.2.2.1 r)) V t0 ht0
      rw [Finsupp.smul_apply, hBV, smul_zero, neg_zero, zpow_zero] at h1
      exact mem_ring.2 h1
    have hN : Nn ∈ Tsub V.ring := Submodule.sum_mem _ fun r _ => tmul_mem_Tsub _ (hgb r)
    have hGm : G ∈ Tsub V.ring := Submodule.sub_mem _ (one_mem' _ (ring_one V)) hN
    exact act_mem _ _ hOR (inv_mem Nn hN K0) (tensorDerivation_mem D _ _ hDO hGm)
  ·
    have hV : ∃ j, b j = V := by
      by_contra hne
      push Not at hne
      apply hBV
      rw [hD.2.1, DivisorOfPlaces, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne j).symm
    obtain ⟨j, rfl⟩ := hV
    set τ := t - algebraMap k F (c j)
    obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF (b j) τ (hD.2.2.1 j)
    set x := Ideal.Quotient.mk I (X j : MvPowerSeries (Fin g) k)
    set q : (MvPowerSeries (Fin g) k ⧸ I) ⊗[k] F := x ⊗ₜ[k] (τ ^ (-(p : ℤ))) with hq
    set u := ∑ i ∈ Finset.range (p ^ g + 1), q ^ i with hu
    set w := G * u with hw
    have hwm : w ∈ Tsub (b j).ring :=
      w_mem I p hp (p ^ g) (p ^ g + 1) hI le_rfl j σ gb (fun r => a r j) hφ
        (fun r => hD.2.2.2.2.2.2 r j) (H j)
    have hqK : q ^ (p ^ g + 1) = 0 := by
      rw [hq, Algebra.TensorProduct.tmul_pow, quotient_mk_X_pow_eq_zero I (p ^ g) hI j le_rfl, zero_tmul]
    have hqu : (1 - q) * u = 1 := by rw [hu, mul_neg_geom_sum, hqK, sub_zero]
    have hGw : G = w * (1 - q) := by rw [hw, mul_assoc, mul_comm u, hqu, mul_one]
    have hqn : IsNilpotent q := ⟨_, hqK⟩
    have hNnil : IsNilpotent Nn := ⟨_, hK0⟩
    have hwn : IsNilpotent (1 - w) := by
      have e : 1 - w = Nn * u - q * u := by
        have : u = 1 + q * u := by linear_combination hqu
        rw [hw, hG]; linear_combination -this
      rw [e]
      exact (Commute.all _ _).isNilpotent_sub ((Commute.all _ _).isNilpotent_mul_right hNnil)
        ((Commute.all _ _).isNilpotent_mul_right hqn)
    obtain ⟨K1, hK1⟩ := hwn
    set winv := ∑ i ∈ Finset.range K1, (1 - w) ^ i with hwinv
    have hww : w * winv = 1 := by
      have := mul_neg_geom_sum (1 - w) K1
      rw [hK1, sub_zero, sub_sub_cancel] at this
      exact this
    have hwi : Ginv * (1 - q) = winv := by
      linear_combination (-(Ginv * (1 - q))) * hww + winv * hGG + (-(winv * Ginv)) * hGw
    have hdq : dl D (1 - q) = 0 := by
      rw [map_sub, hq, Algebra.TensorProduct.one_def, dl_apply_tmul_derivation, dl_apply_tmul_derivation, Derivation.map_one_eq_zero,
        kaehlerD_zpow_neg_char_eq_zero p τ, tmul_zero, tmul_zero, sub_zero]
    have hdl : dl D G = act (1 - q) (dl D w) := by
      rw [hGw, tensorDerivation_mul, hdq, map_zero, zero_add]
    have hfin : act (M := KaehlerDifferential k F) Ginv (dl D G) = act winv (dl D w) := by
      rw [hdl, ← LinearMap.comp_apply, ← act_mul, hwi]
    rw [hfin]
    have hwinv : winv ∈ Tsub (b j).ring :=
      inv_mem _ (Submodule.sub_mem _ (one_mem' _ (ring_one _)) hwm) K1
    exact act_mem _ _ hOR hwinv (tensorDerivation_mem D _ _ hDO hwm)

end DifferentialCharPower
end G
end PadicSections
