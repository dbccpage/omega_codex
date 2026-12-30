import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.Cusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.RelatorCupFormula

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cup_relativeCochain_eq_degree_smul {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g n g' n' : ℕ}
    (s : Gen g n → V) (s' : Gen g' n' → V) (d : ℤ_[p]) (π : Fin n' → Fin n) (k : Fin n' → ℤ_[p])
    (t : Fin n' → V) (hs : surfaceRelator₄ s = 1) (hO : Over p s s' d π k t)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] [UniformSpace R] (hR : IsCoef p R)
    (ψ : V →* Rˣ) (hψ : Continuous fun v : V => (ψ v : R)) (φ φ' : V → R) (m : Fin n → R)
    (m' : Fin n' → R) (hφ : IsCoc ψ φ) (hφ' : IsCoc ψ⁻¹ φ') (hJ : UnderlyingCochain (ψ ∘ s) (relativeCochain s φ' m) = φ' ∘ s)
    (hm' : ∀ c : Fin n', m' c = ((ψ (t c))⁻¹ : Rˣ) * m (π c) - φ' (t c))
    (z : V → R) (hzc : Continuous z) (hz : ∀ v w : V, z (v * w) = z v + z w + φ' v * ψ v * φ w) :
    UnderlyingCochain (ψ ∘ s') (relativeCochain s' φ' m') = φ' ∘ s' ∧
      cup (ψ ∘ s') (φ ∘ s') (relativeCochain s' φ' m') = d • cup (ψ ∘ s) (φ ∘ s) (relativeCochain s φ' m) := by
  obtain ⟨-, hTR, -, -, hT2, hCS⟩ := hR
  obtain ⟨hs', ⟨e, hec, he1, hes'⟩, exists_place_above₆, -⟩ := hO
  have hm : ∀ c : Fin n, ((((ψ (s (gx c)))⁻¹ : Rˣ) : R) - 1) * m c = φ' (s (gx c)) := by
    intro c
    simpa [UnderlyingCochain, jd, relativeCochain] using congrFun hJ (gx c)
  have cusp := fun (c : Fin n) (κ : ℤ_[p]) => crossedHom_cusp_pow_formula ψ hψ φ φ' z hφ.1 hφ'.1 hzc hφ.2 hφ'.2 hz (e c)
    (hec c) (m c) (by rw [he1]; exact hm c) κ
  have conj := fun c : Fin n' => cusp_cup_term_conj_invariant ψ φ φ' z hφ.2 hφ'.2 hz (t c)
    (e (π c) (Multiplicative.ofAdd (k c))) (m (π c)) (cusp (π c) (k c)).1
  have hJ' : UnderlyingCochain (ψ ∘ s') (relativeCochain s' φ' m') = φ' ∘ s' := by
    funext j
    rcases j with i | i | c
    · simp [UnderlyingCochain, jd, relativeCochain]
    · simp [UnderlyingCochain, jd, relativeCochain]
    · show jd (ψ ∘ s') (gx c) * m' c = φ' (s' (gx c))
      simp only [jd, Sum.elim_inr, Function.comp_apply]
      rw [hes' c, hm' c]
      exact (conj c).1
  refine ⟨hJ', ?_⟩
  rw [cup_relativeCochain_eq_sum_cusps ψ φ φ' z hφ.2 hφ'.2 hz s' hs' m' hJ', cup_relativeCochain_eq_sum_cusps ψ φ φ' z hφ.2 hφ'.2 hz s hs m hJ]
  have h3 : ∀ c : Fin n', m' c * φ (s' (gx c)) + z (s' (gx c)) =
      k c • (m (π c) * φ (s (gx (π c))) + z (s (gx (π c)))) := by
    intro c
    rw [hes' c, hm' c, (conj c).2, (cusp (π c) (k c)).2, he1]
  rw [Finset.sum_congr rfl fun c _ => h3 c, ← Finset.sum_fiberwise Finset.univ π, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← exists_place_above₆ c, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c' hc' => ?_
  rw [(Finset.mem_filter.1 hc').2]
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
