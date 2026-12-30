import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismSemisimplicity.AnisotropicFormCriterion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.LinearIndependence

noncomputable section

open Classical

namespace PadicSections.G.EndomorphismSemisimple

open Matrix

variable {l : ℕ} [Fact l.Prime] {G : Type} [AddCommGroup G] {n : Type} [Fintype n]

theorem semis (E : Subalgebra ℚ (Matrix n n ℚ_[l])) [FiniteDimensional ℚ E]
    (Hs Hom : Set (G →+ G)) (mat : (G →+ G) → Matrix n n ℚ_[l])
    (P : (G →+ G) → (G →+ G) → ℚ)
    (hrep : ∀ x ∈ E, ∃ N : ℕ, 0 < N ∧ ∃ u ∈ Hs, (N : ℚ) • x = mat u)
    (hmatE : ∀ u ∈ Hs, mat u ∈ E) (hHsHom : Hs ⊆ Hom)
    (hcomp : ∀ u ∈ Hs, ∀ w ∈ Hs, w.comp u ∈ Hs)
    (hmadd : ∀ u w, mat (u + w) = mat u + mat w) (hmcomp : ∀ u w, mat (w.comp u) = mat w * mat u)
    (hinj : ∀ u w, u ∈ Hom → w ∈ Hom → mat u = mat w → u = w)
    (hnsmHom : ∀ u ∈ Hom, ∀ m : ℕ, m • u ∈ Hom) (h0Hs : (0 : G →+ G) ∈ Hs)
    (hTwistDegreeConjSymm : ∀ u w, u ∈ Hom → w ∈ Hom → P u w = P w u) (hP0 : ∀ u, u ∈ Hom → P u 0 = 0)
    (hPan : ∀ u, u ∈ Hom → P u u = 0 → u = 0)
    (hPsc : ∀ u w, u ∈ Hom → w ∈ Hom → ∀ m : ℕ, P (m • u) w = m * P u w)
    (hAd : ∀ v ∈ Hs, ∃ v' ∈ Hs, ∀ u w, u ∈ Hom → w ∈ Hom → P (v.comp u) w = P u (v'.comp w)) :
    IsSemisimpleRing E := by
  have : IsArtinianRing E := IsArtinianRing.of_finite ℚ E
  choose Nf hNf uf huf hfe using fun x : E => hrep x x.2
  have hm0 : mat 0 = 0 := by
    have h := hmadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hNne : ∀ x, (Nf x : ℚ) ≠ 0 := fun x => by exact_mod_cast (hNf x).ne'
  have key : ∀ (x : E) (M : ℕ) (w : G →+ G), w ∈ Hs → (M : ℚ) • (x : Matrix n n ℚ_[l]) = mat w →
      ∀ y, y ∈ Hom → (M : ℚ) * P (uf x) y = (Nf x : ℚ) * P w y := by
    intro x M w hw hMw y hy
    have h1 : M • uf x = Nf x • w := by
      apply hinj _ _ (hnsmHom _ (hHsHom (huf x)) M) (hnsmHom _ (hHsHom hw) _)
      rw [PadicSections.G.HomMatrixIndependence.mat_nsmul mat hmadd, PadicSections.G.HomMatrixIndependence.mat_nsmul mat hmadd, ← hfe x, ← hMw]
      simp only [Nat.cast_smul_eq_nsmul]
      rw [smul_comm]
    have := congrArg (fun t => P t y) h1
    rw [hPsc _ _ (hHsHom (huf x)) hy, hPsc _ _ (hHsHom hw) hy] at this
    exact this
  have key2 : ∀ (x : E) (M : ℕ) (w : G →+ G), w ∈ Hs → (M : ℚ) • (x : Matrix n n ℚ_[l]) = mat w →
      ∀ y, y ∈ Hom → (M : ℚ) * P y (uf x) = (Nf x : ℚ) * P y w := by
    intro x M w hw hMw y hy
    rw [hTwistDegreeConjSymm y _ hy (hHsHom (huf x)), hTwistDegreeConjSymm y _ hy (hHsHom hw)]
    exact key x M w hw hMw y hy
  let F : E → E → ℚ := fun x y => P (uf x) (uf y) / ((Nf x : ℚ) * Nf y)
  have hu0 : uf 0 = 0 := by
    apply hinj _ _ (hHsHom (huf 0)) (hHsHom h0Hs)
    rw [← hfe 0, hm0]
    simp
  refine PadicSections.G.SemisimpleOfForm.isSemisimpleRing_of_anisotropic_form F ?_ ?_ ?_ ?_
  · intro a b
    simp only [F]
    rw [hTwistDegreeConjSymm _ _ (hHsHom (huf a)) (hHsHom (huf b)), mul_comm]
  · intro a
    simp only [F]
    rw [hu0, hP0 _ (hHsHom (huf a)), zero_div]
  · intro a ha
    simp only [F] at ha
    rcases div_eq_zero_iff.1 ha with h | h
    · have hu := hPan _ (hHsHom (huf a)) h
      have h2 := hfe a
      rw [hu, hm0] at h2
      apply Subtype.ext
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (hNne a)
      · exact h3
    · exact absurd h (mul_ne_zero (hNne a) (hNne a))
  · intro z
    obtain ⟨v', hv', hPad⟩ := hAd (uf z) (huf z)
    let z' : E := ⟨((Nf z : ℚ)⁻¹) • mat v', E.smul_mem (hmatE v' hv') _⟩
    refine ⟨z', fun a b => ?_⟩
    have hza : ((Nf z * Nf a : ℕ) : ℚ) • ((z * a : E) : Matrix n n ℚ_[l]) = mat ((uf z).comp (uf a)) := by
      rw [hmcomp, ← hfe z, ← hfe a, Subalgebra.coe_mul, smul_mul_smul_comm]
      push_cast; rfl
    have hzb : ((Nf z * Nf b : ℕ) : ℚ) • ((z' * b : E) : Matrix n n ℚ_[l]) = mat (v'.comp (uf b)) := by
      have : (Nf z : ℚ) • ((z' : E) : Matrix n n ℚ_[l]) = mat v' := by
        show (Nf z : ℚ) • (((Nf z : ℚ)⁻¹) • mat v') = mat v'
        rw [smul_smul, mul_inv_cancel₀ (hNne z), one_smul]
      rw [hmcomp, ← hfe b, ← this, Subalgebra.coe_mul, smul_mul_smul_comm]
      push_cast; rfl
    have e1 := key (z * a) _ _ (hcomp _ (huf a) _ (huf z)) hza (uf b) (hHsHom (huf b))
    have e2 := key2 (z' * b) _ _ (hcomp _ (huf b) _ hv') hzb (uf a) (hHsHom (huf a))
    rw [hPad _ _ (hHsHom (huf a)) (hHsHom (huf b))] at e1
    push_cast at e1 e2
    simp only [F]
    rw [div_eq_div_iff (mul_ne_zero (hNne _) (hNne _)) (mul_ne_zero (hNne _) (hNne _))]
    apply mul_left_cancel₀ (hNne z)
    linear_combination (Nf (z' * b) : ℚ) * e1 - (Nf (z * a) : ℚ) * e2

end PadicSections.G.EndomorphismSemisimple
