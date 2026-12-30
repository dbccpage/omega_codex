import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FixedFields

noncomputable section

namespace PadicSections.G.KummerTransportInverse

open PadicSections.B PadicSections.G.Mv PadicSections.G.DivisorTransportEquiv PadicSections.G.FunctionFieldTransport PadicSections.G.DivisorClassMap PadicSections.G.FixedFieldEquivMap

section G

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

theorem placeEquiv_symm_val (W : HPlace k F') : ((hq e σ he).symm W).1 = W.1.comap e.symm.symm.toRingHom := rfl

theorem divisorMap_divisorMap_symm (D : HDiv k F') : dm e σ he (dm e.symm σ.symm (he_symm e σ he) D) = D := by
  ext W; rw [divisorMap_apply, divisorMap_apply]
  congr 1
  apply Subtype.ext; rw [placeEquiv_symm_val, placeEquiv_symm_val]; ext x; simp [ValuationSubring.mem_comap]

theorem picardMap_picardMap_symm (y : Pic k F') : pm e σ he (pm e.symm σ.symm (he_symm e σ he) y) = y := by
  induction y using QuotientAddGroup.induction_on with
  | H D => rw [picardMap_mk, picardMap_mk, divisorMap_divisorMap_symm]

end G

variable {K k X₁ X₂ G : Type} [Field K] [Field k] [Algebra K k] [Field X₁] [Field X₂]
  [Algebra k X₁] [Algebra k X₂] [Group G]
variable (φ : X₂ ≃+* X₁) (σ : k ≃+* k) (hφ : ∀ c, φ (algebraMap k X₂ c) = algebraMap k X₁ (σ c))
  (ρ₁ : G →* RingAut X₁) (ρ₂ : G →* RingAut X₂) (hρ : ∀ g x, ρ₁ g (φ x) = φ (ρ₂ g x))

theorem eFs_val (N : Subgroup G) (w : fx k ρ₁ N) :
    ((eF φ σ hφ ρ₁ ρ₂ hρ N).symm w).1 = φ.symm w.1 := by
  obtain ⟨x, hx⟩ := w; rfl

theorem kuT (p : ℕ) (hσp : ∀ c, σ c = c ^ p) (l : ℕ) (N : Subgroup G) (χ : N →* kˣ)
    (x : Pic k (fx k ρ₁ N)) (h : IsKummerClass₂ l ρ₁ N χ x) :
    IsKummerClass₂ l ρ₂ N χ (pm (eF φ σ hφ ρ₁ ρ₂ hρ N).symm σ.symm
      (he_symm _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N)) (p • x)) := by
  obtain ⟨n, y, f, D, hy, hf, hD, rfl, hg⟩ := h
  refine ⟨n, φ.symm (y ^ p), (eF φ σ hφ ρ₁ ρ₂ hρ N).symm (f ^ p),
    dm (eF φ σ hφ ρ₁ ρ₂ hρ N).symm σ.symm (he_symm _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N)) (p • D),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [eFs_val, ← map_pow, ← pow_mul, mul_comm, pow_mul, hy]; rfl
  · intro h0
    apply pow_ne_zero p hf
    exact (eF φ σ hφ ρ₁ ρ₂ hρ N).symm.injective (h0.trans (map_zero _).symm)
  · have h1 : IsDivOf k (fx k ρ₁ N) (f ^ p) (l ^ n • p • D) := by
      have := divOf_nsmul f (l ^ n • D) p hD
      rwa [smul_comm] at this
    convert (divOf_iff _ _ (he_symm _ _ (eF_algebraMap φ σ hφ ρ₁ ρ₂ hρ N)) _ _).1 h1 using 2
    exact (divisorMap_nsmul _ _ _ _ _).symm
  · rw [← QuotientAddGroup.mk_nsmul, picardMap_mk]
  · intro g
    have hs : ∀ z, ρ₂ g (φ.symm z) = φ.symm (ρ₁ g z) := by
      intro z; apply φ.injective; rw [← hρ]; simp
    rw [hs, map_pow, hg g, Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ← hσp, ← hφ,
      map_mul, RingEquiv.symm_apply_apply]

end PadicSections.G.KummerTransportInverse
