import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic

noncomputable section

namespace PadicSections
namespace G
namespace FunctionDescentToCover

theorem desc {K F' Om : Type} [Field K] [Field F'] [Field Om] [Algebra K F'] [Algebra K Om]
    (j : F' →ₐ[K] Om) (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F'))
    (hrs : ∀ σ (x : F'), σ (j x) = j (rs σ x)) (hrsS : Function.Surjective rs) (u : Om)
    (h : (Om ≃ₐ[K] Om) → Om) (hu0 : u ≠ 0) (hh0 : ∀ σ, h σ ≠ 0)
    (hhrs : ∀ σ τ, rs σ = rs τ → h σ = h τ) (p m0 q n : ℕ) (hdvd : p ^ m0 ∣ q)
    (hum : u ^ (p ^ m0) ∈ Set.range j) (hhm : ∀ σ, h σ ^ (p ^ m0) ∈ Set.range j)
    (hinv : ∀ σ, σ u * h σ ^ n = u) :
    ∃ (U : F') (H : (F' ≃ₐ[K] F') → F'), j U = u ^ q ∧ U ≠ 0 ∧
      (∀ σ, j (H (rs σ)) = h σ ^ q) ∧ (∀ σ', H σ' ≠ 0) ∧ ∀ σ', σ' U * H σ' ^ n = U := by
  obtain ⟨d, hd⟩ := hdvd
  have hr : ∀ x : Om, x ^ (p ^ m0) ∈ Set.range j → x ^ q ∈ Set.range j := by
    rintro x ⟨y, hy⟩
    exact ⟨y ^ d, by rw [map_pow, hy, ← pow_mul, hd]⟩
  choose lift hlift using hrsS
  obtain ⟨U, hU⟩ := hr u hum
  have hH : ∀ σ' : F' ≃ₐ[K] F', ∃ y : F', j y = h (lift σ') ^ q := fun σ' => hr _ (hhm _)
  choose H hHj using hH
  have hHrs : ∀ σ, j (H (rs σ)) = h σ ^ q := by
    intro σ
    rw [hHj, hhrs _ _ (hlift (rs σ))]
  refine ⟨U, H, hU, ?_, hHrs, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hU
    exact pow_ne_zero q hu0 hU.symm
  · intro σ' h0
    have := hHj σ'
    rw [h0, map_zero] at this
    exact pow_ne_zero q (hh0 _) this.symm
  · intro σ'
    apply j.injective
    have e1 : j (σ' U) = lift σ' (j U) := by rw [hrs, hlift]
    change j (σ' U * H σ' ^ n) = j U
    rw [map_mul, map_pow, e1, hHj, hU, map_pow, ← pow_mul, mul_comm q n, pow_mul, ← mul_pow, hinv]

theorem omH {k K F' Om : Type} [Field k] [Field K] [Field F'] [Field Om] [Algebra k K]
    [Algebra k F'] [Algebra K F'] [IsScalarTower k K F'] [Algebra K Om]
    (j : F' →ₐ[K] Om) (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F'))
    (hrs : ∀ σ (x : F'), σ (j x) = j (rs σ x)) (h : (Om ≃ₐ[K] Om) → Om)
    (H : (F' ≃ₐ[K] F') → F') (q : ℕ) (hHrs : ∀ σ, j (H (rs σ)) = h σ ^ q)
    (hH0 : ∀ σ', H σ' ≠ 0) (σ τ : Om ≃ₐ[K] Om) (z : k)
    (hc : h σ * σ (h τ) = algebraMap K Om (algebraMap k K z) * (h τ * τ (h σ))) :
    UnramifiedGaloisCover.omega H (rs σ) (rs τ) = algebraMap k F' (z ^ q) := by
  have hne : H (rs τ) * (rs τ) (H (rs σ)) ≠ 0 :=
    mul_ne_zero (hH0 _) ((map_ne_zero _).2 (hH0 _))
  unfold UnramifiedGaloisCover.omega
  rw [div_eq_iff hne]
  apply j.injective
  change j (H (rs σ) * (rs σ) (H (rs τ))) =
    j (algebraMap k F' (z ^ q) * (H (rs τ) * (rs τ) (H (rs σ))))
  simp only [map_mul]
  rw [← hrs, ← hrs, hHrs, hHrs, map_pow,
    IsScalarTower.algebraMap_apply k K F', AlgHom.commutes, ← mul_pow, hc, mul_pow, mul_pow,
    map_pow, map_pow, ← mul_pow]
  rw [map_pow, mul_pow]

end FunctionDescentToCover
end G
end PadicSections
