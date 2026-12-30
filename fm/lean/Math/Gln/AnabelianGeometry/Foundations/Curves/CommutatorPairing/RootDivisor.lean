import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.PullbackDegree
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.DivisorsOnCover

noncomputable section

namespace PadicSections
namespace G
namespace KummerRootDivisor

open B V K UnramifiedGaloisCover

section One

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

theorem placePush_mul (σ τ : E ≃ₐ[F] E) (V : HPlace k E) :
    HPlace.push (ConstantPreservingAut₄ (σ * τ)) V = HPlace.push (ConstantPreservingAut₄ σ) (HPlace.push (ConstantPreservingAut₄ τ) V) := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ConstantPreservingAut₄, ValuationSubring.mem_comap]
  rfl

theorem placePush_one (V : HPlace k E) : HPlace.push (ConstantPreservingAut₄ (1 : E ≃ₐ[F] E)) V = V := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ConstantPreservingAut₄, ValuationSubring.mem_comap]
  rfl

theorem divPush_mul (σ τ : E ≃ₐ[F] E) (D : HDiv k E) :
    HDiv.push (ConstantPreservingAut₄ (σ * τ)) D = HDiv.push (ConstantPreservingAut₄ σ) (HDiv.push (ConstantPreservingAut₄ τ) D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1

theorem divPush_one (D : HDiv k E) : HDiv.push (ConstantPreservingAut₄ (1 : E ≃ₐ[F] E)) D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : (HPlace.push (ConstantPreservingAut₄ (k := k) (1 : E ≃ₐ[F] E))) = id := funext placePush_one
  rw [this, Finsupp.mapDomain_id]

theorem isDivOf_push (σ : E ≃ₐ[F] E) {f : E} {D : HDiv k E} (hD : IsDivOf k E f D) :
    IsDivOf k E (σ f) (HDiv.push (ConstantPreservingAut₄ σ) D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push (ConstantPreservingAut₄ (k := k) σ) V = W := ⟨_, HPlace.push_inv _ W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀]
  have e : ((ConstantPreservingAut₄ (k := k) σ).σ.symm (σ f)) = f := by
    change σ.symm (σ f) = f
    exact σ.symm_apply_apply f
  rw [e, map_zpow₀]
  exact hD V _ (IsUnif.of_push _ V ht)

end One

section Two

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem isDivOf_one : IsDivOf k E 1 0 := fun V t _ => by simp

theorem isDivOf_mul {f g : E} {D D' : HDiv k E} (hf : IsDivOf k E f D) (hg : IsDivOf k E g D') :
    IsDivOf k E (f * g) (D + D') := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_pow {f : E} {D : HDiv k E} (hf : IsDivOf k E f D) (m : ℕ) :
    IsDivOf k E (f ^ m) (m • D) := by
  induction m with
  | zero => simpa using (isDivOf_one (k := k) (E := E))
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact isDivOf_mul ih hf

end Two


section Three

variable {k K K₁ F' : Type} [Field k] [Field K] [Field K₁] [Field F'] [Algebra k K]
    [Algebra k K₁] [Algebra k F'] [Algebra K K₁] [Algebra K F'] [Algebra K₁ F']
    [IsScalarTower k K K₁] [IsScalarTower k K F'] [IsScalarTower k K₁ F']

theorem res_equiv (c' : UnramifiedGaloisCover₂ k K₁ F') (ρ : F' ≃ₐ[K] F') (τE : K₁ ≃ₐ[K] K₁)
    (hρ : ∀ w : K₁, ρ (algebraMap K₁ F' w) = algebraMap K₁ F' (τE w)) (P : HPlace k F') :
    c'.res (HPlace.push (ConstantPreservingAut₄ ρ) P) = HPlace.push (ConstantPreservingAut₄ τE) (c'.res P) := by
  apply Subtype.ext
  have h1 := (c'.hres (HPlace.push (ConstantPreservingAut₄ ρ) P)).1
  have h2 := (c'.hres P).1
  unfold PlaceLiesOver₅ at h1 h2
  rw [← h1]
  change _ = ValuationSubring.comap (c'.res P).1 _
  rw [← h2]
  ext x
  simp only [ValuationSubring.mem_comap, HPlace.push, ConstantPreservingAut₄]
  change ρ.symm (algebraMap K₁ F' x) ∈ P.1 ↔ algebraMap K₁ F' (τE.symm x) ∈ P.1
  have e : ρ.symm (algebraMap K₁ F' x) = algebraMap K₁ F' (τE.symm x) := by
    apply ρ.injective
    rw [AlgEquiv.apply_symm_apply, hρ, AlgEquiv.apply_symm_apply]
  rw [e]

theorem pull_equiv (c' : UnramifiedGaloisCover₂ k K₁ F') (ρ : F' ≃ₐ[K] F') (τE : K₁ ≃ₐ[K] K₁)
    (hρ : ∀ w : K₁, ρ (algebraMap K₁ F' w) = algebraMap K₁ F' (τE w)) (D : HDiv k K₁) :
    HDiv.push (ConstantPreservingAut₄ ρ) (c'.pull D) = c'.pull (HDiv.push (ConstantPreservingAut₄ τE) D) := by
  ext W
  obtain ⟨W0, rfl⟩ : ∃ W0, HPlace.push (ConstantPreservingAut₄ (k := k) ρ) W0 = W := ⟨_, HPlace.push_inv _ W⟩
  rw [HDiv.push_apply, UnramifiedGaloisCover₂.pull_apply, UnramifiedGaloisCover₂.pull_apply, res_equiv c' ρ τE hρ, HDiv.push_apply]

end Three

section Four

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

theorem pull_sub (c : UnramifiedGaloisCover₂ k F E) (D D' : HDiv k F) : c.pull (D - D') = c.pull D - c.pull D' := by
  ext P; simp [UnramifiedGaloisCover₂.pull_apply]

theorem pull_nsmul (c : UnramifiedGaloisCover₂ k F E) (m : ℕ) (D : HDiv k F) : c.pull (m • D) = m • c.pull D := by
  ext P; simp [UnramifiedGaloisCover₂.pull_apply]

theorem val_pow_inj {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} {m : ℕ} (hm : m ≠ 0)
    (h : x ^ m = y ^ m) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hm))
  · exact hxy
  · exact absurd h.symm (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hm))

theorem root_div [IsAlgClosed k] (hF : IsFunField k F) (hE : IsFunField k E) (c : UnramifiedGaloisCover₂ k F E)
    (n : ℕ) (hn : 1 ≤ n) (D : HDiv k F) (f : F) (z : E) (hf : f ≠ 0) (hfD : IsDivOf k F f (n • D))
    (hz : z ^ n = algebraMap F E f) : IsDivOf k E z (c.pull D) := by
  have h1 := CoverDegreePullback.pullback_principal_holds k F E hF hE c f _ hf hfD
  intro V t ht
  have h2 := h1 V t ht
  rw [← hz, pull_nsmul, Finsupp.smul_apply, map_pow, nsmul_eq_mul, mul_comm, zpow_mul,
    zpow_natCast] at h2
  exact val_pow_inj (by omega) h2

end Four

end KummerRootDivisor
end G
end PadicSections
