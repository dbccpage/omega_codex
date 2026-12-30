import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CommutatorPairing.RootDivisor

noncomputable section

namespace PadicSections
namespace G
namespace KummerSubcoverDuality

open B V K UnramifiedGaloisCover FrobeniusTraceConstantExtension KummerRootDivisor

private theorem isDivOf_prod_range_pow_apply {k K K₁ : Type} [Field k] [Field K] [Field K₁] [Algebra k K]
    [Algebra k K₁] [Algebra K K₁] [IsScalarTower k K K₁] (c1 : UnramifiedGaloisCover₂ k K K₁) (τ : K₁ ≃ₐ[K] K₁)
    (M : HDiv k K₁) (D' : HDiv k K) (h : K₁)
    (hh : IsDivOf k K₁ h (HDiv.push (ConstantPreservingAut₄ τ) M - M - c1.pull D')) (a : ℕ) :
    IsDivOf k K₁ (∏ m ∈ Finset.range a, (τ ^ m) h)
      (HDiv.push (ConstantPreservingAut₄ (τ ^ a)) M - M - a • c1.pull D') := by
  induction a with
  | zero =>
    rw [Finset.prod_range_zero, pow_zero, divPush_one, sub_self, zero_nsmul, sub_zero]
    exact isDivOf_one
  | succ a ih =>
    rw [Finset.prod_range_succ]
    have h2 := isDivOf_push (τ ^ a) hh
    rw [map_sub, map_sub, ← divPush_mul, UnramifiedCoverDivisors.pull_fix] at h2
    have h3 := isDivOf_mul ih h2
    convert h3 using 1
    rw [pow_succ, succ_nsmul]
    abel

theorem fam_holds : PullbackFamilyCommutatorFormula := by
  intro k K K₁ F' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK hK₁ hF' c1 c' c hc n ζ hn hn0 hζ τ hτ hdeg i hi
    D' f' z i' hf' hfD hz hz' M h hh0 hh
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → K₁, ∀ a, P a = ∏ m ∈ Finset.range a, (τ ^ m) h :=
    ⟨_, fun _ => rfl⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hz
    exact hf' ((map_eq_zero_iff _ (algebraMap K F').injective).1 hz.symm)
  have hP : ∀ a, P a ≠ 0 := fun a => by
    rw [hPdef]
    exact Finset.prod_ne_zero_iff.2 fun m _ e => hh0 ((τ ^ m).injective (by rw [e, map_zero]))
  have hρz : ∀ (ρ : F' ≃ₐ[K] F') (m : ℕ),
      ρ (z ^ m) = algebraMap k F' ζ ^ ((i' ρ).val * m) * z ^ m := by
    intro ρ m; rw [map_pow, hz', mul_pow, pow_mul]
  have hρP : ∀ (ρ : F' ≃ₐ[K] F') (b : ℕ), ρ (algebraMap K₁ F' (P b)) =
      algebraMap K₁ F' (∏ m ∈ Finset.range b, (τ ^ ((i ρ).val + m)) h) := by
    intro ρ b
    rw [hi, hPdef, map_prod]
    refine congrArg _ (Finset.prod_congr rfl fun m _ => ?_)
    rw [pow_add, AlgEquiv.mul_apply]
  have hcomb : ∀ a b : ℕ, P (a + b) = P a * ∏ m ∈ Finset.range b, (τ ^ (a + m)) h := by
    intro a b
    rw [hPdef, hPdef]
    exact Finset.prod_range_add (fun m => (τ ^ m) h) a b
  refine ⟨fun ρ => z ^ (i ρ).val * algebraMap K₁ F' (P (i ρ).val), ?_, ?_⟩
  · intro ρ
    refine ⟨mul_ne_zero (pow_ne_zero _ hz0) ((map_ne_zero _).2 (hP _)), ?_⟩
    have d1 := isDivOf_pow (root_div hK hF' c n hn D' f' z hf' hfD hz) (i ρ).val
    have d2 := CoverDegreePullback.pullback_principal_holds k K₁ F' hK₁ hF' c' _ _ (hP (i ρ).val)
      (by rw [hPdef]; exact isDivOf_prod_range_pow_apply c1 τ M D' h hh (i ρ).val)
    have d3 := isDivOf_mul d1 d2
    rw [pull_sub, pull_sub, pull_nsmul] at d3
    have e1 : c'.pull (c1.pull D') = c.pull D' := by
      ext Q; simp only [UnramifiedGaloisCover₂.pull_apply, hc]
    rw [e1, ← pull_equiv c' ρ (τ ^ (i ρ).val) (hi ρ)] at d3
    convert d3 using 1
    abel
  · intro ρ ρ'
    unfold omega
    dsimp only
    have hk : ζ ^ ((i' ρ).val * (i ρ').val) =
        ζ ^ ((i' ρ * i ρ' - i' ρ' * i ρ).val) * ζ ^ ((i' ρ').val * (i ρ).val) := by
      have key : (i' ρ).val * (i ρ').val ≡
          (i' ρ * i ρ' - i' ρ' * i ρ).val + (i' ρ').val * (i ρ).val [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        simp only [ZMod.natCast_val, ZMod.cast_id', id]
        ring
      rw [← pow_add, ← pow_mod_orderOf ζ ((i' ρ).val * (i ρ').val), ← pow_mod_orderOf ζ (_ + _),
        ← hζ.eq_orderOf]
      exact congrArg _ key
    have num : z ^ (i ρ).val * algebraMap K₁ F' (P (i ρ).val) *
        ρ (z ^ (i ρ').val * algebraMap K₁ F' (P (i ρ').val)) =
        algebraMap k F' ζ ^ ((i' ρ).val * (i ρ').val) *
          (z ^ ((i ρ).val + (i ρ').val) * algebraMap K₁ F' (P ((i ρ).val + (i ρ').val))) := by
      rw [map_mul, hρz, hρP, hcomb, map_mul, pow_add]
      ring
    have den : z ^ (i ρ').val * algebraMap K₁ F' (P (i ρ').val) *
        ρ' (z ^ (i ρ).val * algebraMap K₁ F' (P (i ρ).val)) =
        algebraMap k F' ζ ^ ((i' ρ').val * (i ρ).val) *
          (z ^ ((i ρ).val + (i ρ').val) * algebraMap K₁ F' (P ((i ρ).val + (i ρ').val))) := by
      rw [map_mul, hρz, hρP, add_comm (i ρ).val (i ρ').val, hcomb, map_mul, pow_add]
      ring
    have hW : algebraMap k F' ζ ^ ((i' ρ').val * (i ρ).val) *
        (z ^ ((i ρ).val + (i ρ').val) * algebraMap K₁ F' (P ((i ρ).val + (i ρ').val))) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (hζ.ne_zero (by omega))))
        (mul_ne_zero (pow_ne_zero _ hz0) ((map_ne_zero _).2 (hP _)))
    rw [num, den, ← map_pow, hk, map_mul, map_pow (algebraMap k F') ζ ((i' ρ').val * (i ρ).val),
      mul_assoc, mul_div_assoc, div_self hW, mul_one]

end KummerSubcoverDuality
end G
end PadicSections
