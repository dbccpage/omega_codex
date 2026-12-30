import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DivisorOnDiscs
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Factorization
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem onDiscDivisorExists_isAwayFromConstantTerms (hW : W1) : OnDiscDivisorExists := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t u ν hL
  obtain ⟨-, v, yv, hh, hn, huv, -, -, hc⟩ := hL
  have hρ : ρ < 1 := P.ul.2.2.2.1
  obtain ⟨N, zs, hzs, hv⟩ := DeL.exists_eq_prod_pointFactor hW b S'.C k' v hh (lt_of_le_of_lt hn hρ) (fun j n => (hc j n).2.1)
  have hu : u * ∏ j, ∏ i, S'.C.pt j (b.j (zs j i)) = mo S'.C ν := by rw [← hv]; exact huv
  have key : ∀ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E → ∀ (e : ℤ) j,
      (∀ n' < (0 : ℤ), S'.C.co (X'.ex s * u * mo S'.C (fun _ => e)) j n' = 0) ↔
        ∀ z : Ω, ‖b.j z‖ < 1 → 0 ≤ E (X'.Q j z) + (ν j + e) * (if z = 0 then 1 else 0) -
          ∑ i, ((if zs j i = z then 1 else 0) - (if z = 0 then 1 else 0)) := by
    intro s E hE e j
    rw [DeL.coeff_on_disc_eq_expansion X' zs hzs u ν hu s j e, DeL.coeff_neg_eq_zero_iff_regular_on_disc X' j]
    exact forall₂_congr fun z hz => DeL.mul_inv_prod_factors_mem_place_iff X' j (zs j) s E hE _ hz
  have hsh : ∀ (x : S'.K) (e : ℤ) (j : Fin (r' + 1)) (n' : ℤ), S'.C.co (x * mo S'.C (fun _ => e)) j n' = S'.C.co x j (n' - e) := by
    intro x e j n'
    rw [mul_comm]
    exact DeL.laurent_coeff_monomial_mul S'.C.toLr j e (by rw [DeL.coeff_monomial_on_disc]) x n'
  refine ⟨DeL.DiscFactorDivisor X' zs ν, ⟨DeL.discFactorDivisor_apply_off_discs X' zs hzs ν, N, zs, hzs, hu, fun j z hz => DeL.discFactorDivisor_apply_discPlace X' zs hzs ν j hz⟩,
    fun s E hE => ⟨fun n => ?_, fun j o ho => ?_⟩⟩
  · rw [DeL.mem_B_iff_coeff_neg_eq_zero]
    simp_rw [key s E hE]
    constructor
    · rintro h Q ⟨j, z, hz, rfl⟩
      have := h j z hz
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, DeL.discFactorDivisor_apply_discPlace X' zs hzs ν j hz, DeL.centreDivisor_apply_discPlace X' j hz, nsmul_eq_mul]
      split_ifs at this ⊢ <;> push_cast at * <;> linarith
    · intro h j z hz
      have := h _ ⟨j, z, hz, rfl⟩
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, DeL.discFactorDivisor_apply_discPlace X' zs hzs ν j hz, DeL.centreDivisor_apply_discPlace X' j hz, nsmul_eq_mul] at this
      split_ifs at this ⊢ <;> push_cast at * <;> linarith
  · have h1 := (key s E hE (-o) j).1 (fun n' hn' => by rw [hsh]; exact ho.2 _ (by omega))
    have h2 : ¬ (∀ n' < (0 : ℤ), S'.C.co (X'.ex s * u * mo S'.C (fun _ => -o - 1)) j n' = 0) := by
      intro h
      have := h (-1) (by norm_num)
      rw [hsh] at this
      exact ho.1 (by rw [show (-1 : ℤ) - (-o - 1) = o by ring] at this; exact this)
    rw [key s E hE (-o - 1) j] at h2
    push Not at h2
    obtain ⟨z, hz, hlt⟩ := h2
    have hz1 := h1 z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [Finsupp.add_apply, DeL.discFactorDivisor_apply_discPlace X' zs hzs ν j hz]
      simp only [if_true] at hz1 hlt ⊢
      linarith
    · simp only [hz0, if_false] at hz1 hlt
      linarith
end PadicSections.G.LocalCurveModels.Q
