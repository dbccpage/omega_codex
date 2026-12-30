import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.RestrictionToPlane
import Gln.ForMathlib.Compatibility.MemLp

open MvPolynomial

namespace PadicSections
namespace G

variable {k : Type} [Field k]

theorem not_dvd_rename_mul_X_mul_prod (p0 q : Fin 3 → k) (La G : MvPolynomial (Option (Fin 3)) k)
    (D : MvPolynomial (Fin 3) k) (hLa : Irreducible La) (hrho : restrictToSpanPlane p0 q La = 0)
    (hG : La ∣ G) (v0 : Option (Fin 3) → k) (hv0 : v0 none = 0) (hGv0 : eval v0 G ≠ 0)
    (i0 : Fin 3) (hi0 : p0 i0 ≠ 0)
    (hD : ∃ w : Fin 2 → k, eval (fun i => w 0 * p0 i + w 1 * q i) D ≠ 0) (A : Finset k) :
    ¬ La ∣ rename some D * X (some i0) * ∏ α ∈ A, (X none - C α) := by
  have hP : Prime La := UniqueFactorizationMonoid.irreducible_iff_prime.mp hLa
  have key : ∀ x, La ∣ x → restrictToSpanPlane p0 q x = 0 := by
    rintro x ⟨y, rfl⟩
    rw [map_mul, hrho, zero_mul]
  intro hd
  rcases hP.dvd_or_dvd hd with h12 | h3
  · rcases hP.dvd_or_dvd h12 with h1 | h2
    · obtain ⟨w, hw⟩ := hD
      have := congrArg (eval w) (key _ h1)
      rw [restrictToSpanPlane_eval, rename_eval, map_zero] at this
      exact hw this
    · have := congrArg (eval ![1, 0]) (key _ h2)
      rw [restrictToSpanPlane_eval, eval_X, map_zero] at this
      simp at this
      exact hi0 this
  · rw [hP.dvd_finsetProd_iff] at h3
    obtain ⟨α, -, hα⟩ := h3
    by_cases hα0 : α = 0
    · subst hα0
      rw [map_zero, sub_zero] at hα
      obtain ⟨y, hy⟩ := hα
      have hLa0 : La ≠ 0 := hLa.ne_zero
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hy
        exact X_ne_zero _ hy
      have hdeg := totalDegree_mul_of_isDomain hLa0 hy0
      rw [← hy, totalDegree_X] at hdeg
      have hLdeg : La.totalDegree ≠ 0 := by
        intro h0
        rw [CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
        rw [h0] at hrho hLa0
        have : coeff 0 La = 0 := by
          have h2 := congrArg (eval ![0, 0]) hrho
          simpa [restrictToSpanPlane] using h2
        rw [this, map_zero] at hLa0
        exact hLa0 rfl
      have hyd : y.totalDegree = 0 := by omega
      rw [CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hyd
      have hc : coeff 0 y ≠ 0 := by
        intro h0; rw [h0, map_zero] at hyd; exact hy0 hyd
      have h1 := congrArg (eval v0) hy
      rw [eval_X, hv0, map_mul, hyd, eval_C] at h1
      have hLv : eval v0 La = 0 := by
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact h
        · exact absurd h hc
      obtain ⟨z, rfl⟩ := hG
      rw [map_mul, hLv, zero_mul] at hGv0
      exact hGv0 rfl
    · have := congrArg (eval ![0, 0]) (key _ hα)
      rw [restrictToSpanPlane_eval] at this
      simp at this
      exact hα0 this

end G
end PadicSections
