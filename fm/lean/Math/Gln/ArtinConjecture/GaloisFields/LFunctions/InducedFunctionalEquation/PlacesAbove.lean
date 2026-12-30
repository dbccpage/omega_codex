import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField ArtinGalois.Par
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

theorem llc : LocalCorrespondence.LLC := AutomorphicRepMainTheorems.localLanglands.1

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem fib_finite (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite :=
  @Set.toFinite _ _ (ArtinGaloisProofs.e_e51.finite_over (K := K) v)

def fib (v : RamanujanSelberg.Pl F) : Finset (RamanujanSelberg.Pl K) := (fib_finite (K := K) v).toFinset

theorem mem_fib {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} : w ∈ fib v ↔ w.under (𝓞 F) = v := by
  simp [fib]

theorem ext_over (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (hv : w.under (𝓞 F) = v) :
    ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := by
  subst hv; exact llc.2.1.2.2 F K w

theorem inverse_lFactor_induced_eq_prod (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ)
    {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W} {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ')
    (v : RamanujanSelberg.Pl F) (s : ℂ) :
    (φ.fin v).WeilDeligneLFactorInv (Φ v) s = ∏ w ∈ fib v, (φ'.fin w).WeilDeligneLFactorInv (Φ' w) s := by
  let ι := {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}
  have : Finite ι := ArtinGaloisProofs.e_e51.finite_over v
  letI : Fintype ι := Fintype.ofFinite ι
  let eqv : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  choose e he using fun i => ext_over (eqv i).1 v (eqv i).2
  have hII := h.1 v (Fin (Nat.card ι)) eqv e he
  have := (hW (lf v) _ φ.n (fun i => lf (eqv i).1) e φ'.n (fun i => φ'.fin (eqv i).1) (φ.fin v) hII).2.2
    (Φ v) (fun i => Φ' (eqv i).1) s (hΦ v) (fun i => hΦ' _)
  rw [this, Equiv.prod_comp eqv (fun x : ι => (φ'.fin x.1).WeilDeligneLFactorInv (Φ' x.1) s)]
  exact (Finset.prod_subtype (fib v) (fun w => mem_fib) (fun w => (φ'.fin w).WeilDeligneLFactorInv (Φ' w) s)).symm

theorem diff_prod {ι : Type} (U : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun s => ∏ i ∈ U, f i s := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

theorem inverse_lFactor_ne_zero_of_large_re {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (Φ : x.W) :
    ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → V.WeilDeligneLFactorInv Φ s ≠ 0 := by
  set M : ℝ := ((ArtinGaloisProofs.e_e22.S V Φ).map fun l => ‖l‖).sum + 1
  have hM : 0 < M := by
    have : 0 ≤ ((ArtinGaloisProofs.e_e22.S V Φ).map fun l => ‖l‖).sum :=
      Multiset.sum_nonneg fun a ha => by obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ha; exact norm_nonneg _
    linarith
  have hq : (1 : ℝ) < x.q := ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, (x.q : ℝ) ^ (-x₀) < M⁻¹ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hM) (inv_lt_one_of_one_lt₀ hq)
    refine ⟨k, ?_⟩
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]; exact hk
  refine ⟨x₀, fun s hs => ?_⟩
  rw [ArtinGaloisProofs.e_e22.invLFactor_eq_prod]
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨l, hl, he⟩ := Multiset.mem_map.1 h0
  have hn : ‖(x.q : ℂ) ^ (-s)‖ = (x.q : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (zero_lt_one.trans hq))]; simp
  have hl' : ‖l‖ < M := by
    have := Multiset.single_le_sum (s := (ArtinGaloisProofs.e_e22.S V Φ).map fun l => ‖l‖)
      (fun a ha => by obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ha; exact norm_nonneg _) _
      (Multiset.mem_map_of_mem _ hl)
    linarith
  have h1 : ‖(x.q : ℂ) ^ (-s) * l‖ < 1 := by
    rw [norm_mul, hn]
    have hqs : (x.q : ℝ) ^ (-s.re) < M⁻¹ :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)) hx₀
    calc (x.q : ℝ) ^ (-s.re) * ‖l‖ ≤ (x.q : ℝ) ^ (-s.re) * M :=
          mul_le_mul_of_nonneg_left hl'.le (by positivity)
      _ < M⁻¹ * M := mul_lt_mul_of_pos_right hqs hM
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have : (x.q : ℂ) ^ (-s) * l = 1 := by linear_combination -he
  rw [this, norm_one] at h1
  exact lt_irrefl _ h1

end ArtinGaloisProofs.InductionFunctionalEquation
