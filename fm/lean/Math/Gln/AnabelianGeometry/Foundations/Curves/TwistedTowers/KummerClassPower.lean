import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.KummerClass
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.KummerPowerTwist

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DivisorTransportEquiv PadicSections.G.DivisorClassMap PadicSections.G.FixedFieldEquivMap PadicSections.G.KummerTransportInverse

section Md

variable {k Ω Fk Fk₁ : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Field Fk₁]
  [Algebra k Fk] [Algebra k Fk₁] (σ : k ≃+* k)
  (E : Fk₁ ≃+* Fk) (hE : ∀ c, E (algebraMap k Fk₁ c) = algebraMap k Fk (σ c))
  (M : CurveModelData k Ω Fk) (M₁ : CurveModelData k Ω Fk₁) (τ : Ω ≃+* Ω) (Θ : M.C.F ≃+* M₁.C.F)
  (hΘa : ∀ ω, Θ (algebraMap Ω M.C.F ω) = algebraMap Ω M₁.C.F (τ ω))
  (hΘj : ∀ x, Θ (M.j x) = M₁.j (E.symm x))

include hΘj in
theorem hqe (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve M.C (k0 k k Ω) M.C.g M.j M.e) (hL₁ : ZarhinThetaJacobians.CarriesFunctionFieldToCurve M₁.C (k0 k k Ω) M₁.C.g M₁.j M₁.e)
    (v : HPlace k Fk) :
    hq Θ τ hΘa (M.e v) = M₁.e (hq E.symm σ.symm (he_symm E σ hE) v) := by
  obtain ⟨-, -, -, h4, -⟩ := hL
  obtain ⟨-, -, -, h4₁, -⟩ := hL₁
  refine (h4₁ _ _).2 ?_
  rw [hq_val_eq_comap, hq_val_eq_comap]
  have hv := (h4 v (M.e v)).1 rfl
  ext x
  simp only [ValuationSubring.mem_comap]
  have e1 : Θ.symm.toRingHom (M₁.j x) = M.j (E x) := by
    change Θ.symm (M₁.j x) = M.j (E x)
    rw [RingEquiv.symm_apply_eq, hΘj, RingEquiv.symm_apply_apply]
  rw [e1]
  have e2 : M.j (E x) ∈ (M.e v).1 ↔ E x ∈ v.1 := by
    rw [← hv]; rfl
  rw [e2]
  simp

include hΘj in
theorem divisorMap_md_eq_md_divisorMap (hL : ZarhinThetaJacobians.CarriesFunctionFieldToCurve M.C (k0 k k Ω) M.C.g M.j M.e) (hL₁ : ZarhinThetaJacobians.CarriesFunctionFieldToCurve M₁.C (k0 k k Ω) M₁.C.g M₁.j M₁.e)
    (D : HDiv k Fk) :
    dm Θ τ hΘa (M.md D) = M₁.md (dm E.symm σ.symm (he_symm E σ hE) D) := by
  unfold CurveModelData.md
  rw [divisorMap_eq_mapDomain, divisorMap_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  exact hqe σ E hE M M₁ τ Θ hΘa hΘj hL hL₁ v

end Md

section Ku

variable {k X₁ X₂ G : Type} [Field k] [Field X₁] [Field X₂]
  [Algebra k X₁] [Algebra k X₂] [Group G]
variable (φ : X₂ ≃+* X₁) (σ : k ≃+* k) (hφ : ∀ c, φ (algebraMap k X₂ c) = algebraMap k X₁ (σ c))
  (ρ₁ : G →* RingAut X₁) (ρ₂ : G →* RingAut X₂) (hρ : ∀ g x, ρ₁ g (φ x) = φ (ρ₂ g x))

theorem kummer_twisted_of_kummer_pow (p : ℕ) (hσp : ∀ c, σ c = c ^ p) (l : ℕ) (N : Subgroup G) (χ : N →* kˣ)
    (x : Pic k (fx k ρ₁ N)) (h : IsKummerClass₂ l ρ₁ N (χ ^ p) x) :
    IsKummerClass₂ l ρ₂ N χ (pm (eF φ σ hφ ρ₁ ρ₂ hρ N).symm σ.symm (he_symm _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N)) x) := by
  obtain ⟨n, y, f, D, hy, hf, hD, rfl, hg⟩ := h
  refine ⟨n, φ.symm y, (eF φ σ hφ ρ₁ ρ₂ hρ N).symm f,
    dm (eF φ σ hφ ρ₁ ρ₂ hρ N).symm σ.symm (he_symm _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N)) D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eFs_val, ← map_pow, hy]
  · intro h0
    exact hf ((eF φ σ hφ ρ₁ ρ₂ hρ N).symm.injective (h0.trans (map_zero _).symm))
  · convert (divOf_iff _ _ (he_symm _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N)) _ _).1 hD using 2
    exact (divisorMap_nsmul _ _ _ _ _).symm
  · rw [picardMap_mk]
  · intro g
    have hs : ∀ z, ρ₂ g (φ.symm z) = φ.symm (ρ₁ g z) := by
      intro z; apply φ.injective; rw [← hρ]; simp
    rw [hs, hg g, Algebra.smul_def, Algebra.smul_def, map_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
      ← hσp, ← hφ, RingEquiv.symm_apply_apply]

theorem kummer_pow_of_kummer_twisted (p : ℕ) (hσp : ∀ c, σ c = c ^ p) (l : ℕ) (N : Subgroup G) (χ : N →* kˣ)
    (x : Pic k (fx k ρ₂ N)) (h : IsKummerClass₂ l ρ₂ N χ x) :
    IsKummerClass₂ l ρ₁ N (χ ^ p) (pm (eF φ σ hφ ρ₁ ρ₂ hρ N) σ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N) x) := by
  obtain ⟨n, y, f, D, hy, hf, hD, rfl, hg⟩ := h
  refine ⟨n, φ y, eF φ σ hφ ρ₁ ρ₂ hρ N f, dm (eF φ σ hφ ρ₁ ρ₂ hρ N) σ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N) D,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [fixedFieldEquiv_val, ← map_pow, hy]
  · intro h0
    exact hf ((eF φ σ hφ ρ₁ ρ₂ hρ N).injective (h0.trans (map_zero _).symm))
  · convert (divOf_iff _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N) _ _).1 hD using 2
    exact (divisorMap_nsmul _ _ _ _ _).symm
  · rw [picardMap_mk]
  · intro g
    rw [hρ, hg g, Algebra.smul_def, Algebra.smul_def, map_mul, hφ, hσp, MonoidHom.pow_apply,
      Units.val_pow_eq_pow_val]

end Ku

end PadicSections.G.KummerPowerTwist
