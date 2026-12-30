import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummer.LocalUnit

namespace PadicSections
namespace G

open B

theorem twS1Unr : TwS1Unr := by
  intro k F _ _ _ S g n hyp f hf E _ _ _ _ _ _ y hy hadj W hW
  obtain ⟨hk, hF, -, hn, -⟩ := hyp
  have hn0 : n ≠ 0 := by omega
  ext σ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hσ
    obtain ⟨c, hc0, hcv⟩ := exists_valuation_mul_pow_eq_one₂ k F hF S n f hf E W hW
    set u : E := y * algebraMap F E c with hu
    have hun : u ^ n = algebraMap F E ((f : F) * c ^ n) := by
      rw [hu, mul_pow, hy, map_mul, map_pow]
    have huv : W.1.valuation u = 1 := valuation_eq_one_of_pow₃ W.1 hn0 (by rw [hun]; exact hcv)
    have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at huv; exact zero_ne_one huv
    have huW : u ∈ W.1 := (mem_of_val_one W.1 huv).1
    have hσu : σ u = σ y * algebraMap F E c := by rw [hu, map_mul, AlgEquiv.commutes]
    have hzn : (σ u / u) ^ n = 1 := by
      rw [div_pow, ← map_pow, hun, AlgEquiv.commutes, div_self]
      rw [← hun]; exact pow_ne_zero _ hu0
    obtain ⟨c0, hc0'⟩ := exists_algebraMap_eq_of_pow_eq_one₃ k E (by omega) hzn
    have hdiff : σ u - u = algebraMap k E (c0 - 1) * u := by
      rw [map_sub, hc0', map_one, sub_mul, div_mul_cancel₀ _ hu0, one_mul]
    have hfix : σ u = u := by
      by_contra hne
      have hc1 : c0 - 1 ≠ 0 := by
        intro h0
        apply hne
        have : σ u - u = 0 := by rw [hdiff, h0, map_zero, zero_mul]
        exact sub_eq_zero.1 this
      have hcv1 : W.1.valuation (algebraMap k E (c0 - 1)) = 1 :=
        valuation_eq_one_of_mem_of_inv_mem₂₁ W.1 ((map_ne_zero _).2 hc1) (W.2.1 _)
          (by rw [← map_inv₀]; exact W.2.1 _)
      have hlt := hσ.2 u huW
      rw [hdiff, map_mul, hcv1, huv, one_mul] at hlt
      exact lt_irrefl _ hlt
    have hcE : algebraMap F E c ≠ 0 := (map_ne_zero _).2 hc0
    have hσy : σ y = y := by
      have h := hfix
      rw [hσu, hu] at h
      exact mul_right_cancel₀ hcE h
    have key : ((σ : E →ₐ[F] E).comp (IntermediateField.val ⊤)) = IntermediateField.val ⊤ := by
      apply IntermediateField.algHom_ext_of_eq_adjoin (K := E) (hS := hadj.symm)
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simpa using hσy
    ext x
    have := congrArg (fun φ : (⊤ : IntermediateField F E) →ₐ[F] E => φ ⟨x, trivial⟩) key
    simpa using this
  · rintro rfl
    exact ⟨fun a => Iff.rfl, fun a _ => by simp⟩

end G
end PadicSections
