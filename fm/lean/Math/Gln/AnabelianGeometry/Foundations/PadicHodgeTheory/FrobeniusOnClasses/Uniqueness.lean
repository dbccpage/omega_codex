import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.MapOnSystems
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.CoverFrobenius
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.PrincipalUnitPower
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem cover_frobenius_unique_holds (hN : N1) (hW2 : W2) : CoverFrobeniusUnique := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U Fq hG hcl hfl z n
  have : CharP κ l := (U.xt.1 (X.w 0).1).2.1
  have : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have hT := Y.tt.1
  have : IsUltrametricDist B := hT.ul.1.1
  have hl : l.Prime := Fact.out
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by rw [padicComplex_norm_prime₁₁]; exact P.ul.2.2.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by rw [padicComplex_norm_prime₁₁]; exact inv_pos.2 (by exact_mod_cast hl.pos)) hlρ
  have hlS : ‖(l : ℂ_[l])‖ < 1 := lt_of_le_of_lt hlρ hρ1
  have hlB0 : ‖(l : B)‖ = 0 := by rw [CharP.cast_eq_zero, norm_zero]
  have hfl1 := hT.ul.2.2.2.1
  have hNq : IsApproximateHom (fun x : ℂ_[l] => x ^ l ^ (2 * f)) ρ := isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ
  have hNqB : IsApproximateHom (fun x : B => x ^ l ^ (2 * f)) ρ := isApproximateHom_pow_prime_pow₂ hl hρ0.le (by rw [hlB0]; exact hρ0.le)
  have hNs : IsApproximateHom (fun c => Y.fl c ^ l ^ (2 * f)) ρ := isApproximateHom_frobenius_comp hfl1 hρ1.le
  have hπ : S.C.LiftsCoefficientMap S.C (· ^ l ^ (2 * f)) ρ S.V.π.toLinearMap.toAddMonoidHom := S.V.md.2.2.2.1
  have hψ : S.C.LiftsCoefficientMap U.C Y.fl ρ U.ψ := U.xt.2.2.2.1
  have A1 := lifts_comp₂ hN S.C S.C U.C _ Y.fl hρ0 hρ1 hNq hfl1 _ U.ψ hπ hψ
  have A1' := lifts_congr_of_close S.C U.C _ (fun c => Y.fl c ^ l ^ (2 * f))
    (fun c hc => by simpa using approximateHom_norm_pow_sub_pow_le hfl1 hρ1.le hc (l ^ (2 * f))) _ A1
  have hB := lifts_pow_systemMapOfClassMap (m := 2 * f) hN U.C hρ1 Fq hG hcl
  have A2 := lifts_comp₂ hN S.C U.C U.C Y.fl _ hρ0 hρ1 hfl1 hNqB U.ψ _ hψ hB
  have hιc : ∀ c : IntegerSubring₃ k, ‖c‖ ≤ 1 → ‖(fun c => Y.fl c ^ l ^ (2 * f)) (S.C.ι c) - U.C.ι c‖ ≤ ρ := by
    intro c _
    have h1 : S.C.ι c = c := by rw [S.V.md.1]; rfl
    have h2 := ringHom_pow_prime_pow_eq_self P U.C.ι c
    have h3 : U.C.ι c = U.rd c := U.xt.2.2.1 c
    simp only
    rw [h1, ← h2, ← sub_pow_char_pow, norm_pow, h3]
    exact (pow_le_of_le_one hρ0.le hρ1.le (pow_ne_zero _ hl.ne_zero)).trans' (pow_le_pow_left₀ (norm_nonneg _) (hfl c) _)
  obtain ⟨χ, -, hχ⟩ := hW2 l r (IntegerSubring₃ k) ℂ_[l] S.K B U.K S.D S.C U.C _ ρ hl hlS (by rw [hlB0]; exact one_pos) hρ0 hρ1 hNs hιc
  have e := (hχ _ A1').trans (hχ _ A2).symm
  exact congrArg (fun g => ((g z).1 n).1) e
end PadicSections.G.LocalCurveModels
