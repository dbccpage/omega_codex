import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FixedElementPowers

noncomputable section

namespace PadicSections
namespace G
namespace Hilbert90AlgClosed



open FixedElementsPurelyInseparable

theorem h90 {B Om : Type} [Field B] [Field Om] [Algebra B Om] [IsAlgClosed Om]
    [Algebra.IsAlgebraic B Om] (q : ℕ) [ExpChar B q] (S : Finset Om)
    (f : (Om ≃ₐ[B] Om) → Om) (hf0 : ∀ σ, f σ ≠ 0) (hc : ∀ σ τ, f (σ * τ) = f σ * σ (f τ))
    (hS : ∀ σ, (∀ x ∈ S, σ x = x) → f σ = 1) :
    ∃ b : Om, b ≠ 0 ∧ ∀ σ, f σ * b = σ b := by
  classical
  have : IsAlgClosure B Om := ⟨inferInstance, inferInstance⟩
  obtain ⟨M, hMf, hMn, hMS⟩ := exM (B := B) S
  have hqO : ExpChar Om q := expChar_of_injective_algebraMap (algebraMap B Om).injective q
  have hstab : ∀ (σ : Om ≃ₐ[B] Om) (x : Om), x ∈ M → σ x ∈ M := fun σ x hx => by
    have := AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
    rw [← show algebraMap M Om ⟨x, hx⟩ = x from rfl, ← this]
    exact (σ.restrictNormal M ⟨x, hx⟩).2
  have hfix : ∀ ν : Om ≃ₐ[B] Om, (∀ x ∈ M, ν x = x) → f ν = 1 := fun ν hν =>
    hS ν fun x hx => hν x (by simpa using hMS 1 x hx)
  have hdep : ∀ σ τ : Om ≃ₐ[B] Om, (∀ x ∈ M, σ x = τ x) → f σ = f τ := by
    intro σ τ h
    have e : τ = σ * (σ⁻¹ * τ) := by rw [mul_inv_cancel_left]
    rw [e, hc, hfix (σ⁻¹ * τ) (fun x hx => ?_), map_one, mul_one]
    rw [AlgEquiv.mul_apply, ← h x hx]
    exact inv_smul_smul σ x
  have hval : ∀ σ (ν : Om ≃ₐ[B] Om), (∀ x ∈ M, ν x = x) → ν (f σ) = f σ := by
    intro σ ν hν
    have h1 : f (ν * σ) = ν (f σ) := by rw [hc, hfix ν hν, one_mul]
    have h2 : f (ν * σ) = f σ := hdep _ _ fun x hx => by
      rw [AlgEquiv.mul_apply, hν _ (hstab σ x hx)]
    rw [← h1, h2]
  have hpow : ∀ σ, ∃ n : ℕ, f σ ^ q ^ n ∈ M := by
    intro σ
    have : ExpChar M q := expChar_of_injective_algebraMap (algebraMap B M).injective q
    have : Algebra.IsAlgebraic M Om :=
      ⟨fun x => IsAlgebraic.tower_top M (Algebra.IsAlgebraic.isAlgebraic (R := B) x)⟩
    obtain ⟨n, y, hy⟩ := fix_pow (B := M) q (y := f σ) fun ν =>
      hval σ (ν.restrictScalars B) fun x hx => ν.commutes ⟨x, hx⟩
    exact ⟨n, hy ▸ y.2⟩
  choose nf hnf using hpow
  let lift : (M ≃ₐ[B] M) → (Om ≃ₐ[B] Om) := fun τ => τ.liftNormal Om
  have hlift : ∀ (τ : M ≃ₐ[B] M) (y : M), lift τ (y : Om) = (τ y : Om) := fun τ y =>
    AlgEquiv.liftNormal_commutes τ Om y
  have hres : ∀ σ : Om ≃ₐ[B] Om, f σ = f (lift (σ.restrictNormal M)) := fun σ =>
    hdep _ _ fun x hx => by
      rw [show x = ((⟨x, hx⟩ : M) : Om) from rfl, hlift]
      exact (AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩).symm
  let N : ℕ := Finset.univ.sup fun τ : M ≃ₐ[B] M => nf (lift τ)
  have hN : ∀ σ, f σ ^ q ^ N ∈ M := by
    intro σ
    rw [hres σ]
    obtain ⟨d, hd⟩ : ∃ d, N = nf (lift (σ.restrictNormal M)) + d := Nat.exists_eq_add_of_le
      (Finset.le_sup (f := fun τ : M ≃ₐ[B] M => nf (lift τ)) (Finset.mem_univ (σ.restrictNormal M)))
    rw [hd, pow_add, pow_mul]
    exact pow_mem (hnf _) _

  have hQ : 0 < q ^ N := pow_pos (expChar_pos B q) N
  let F' : (M ≃ₐ[B] M) → Mˣ := fun τ => Units.mk0 (⟨f (lift τ) ^ q ^ N, hN _⟩ : M) (by
    intro h
    exact pow_ne_zero _ (hf0 _) (congrArg Subtype.val h))
  have hmulres : ∀ g h : M ≃ₐ[B] M, f (lift (g * h)) = f (lift g * lift h) := fun g h =>
    hdep _ _ fun x hx => by
      rw [show x = ((⟨x, hx⟩ : M) : Om) from rfl, hlift, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        hlift, hlift]
  have hcoc : groupCohomology.IsMulCocycle₁ F' := by
    intro g h
    apply Units.ext
    apply Subtype.ext
    show f (lift (g * h)) ^ q ^ N = _
    rw [hmulres, hc, mul_pow, ← map_pow, mul_comm]
    have e1 : (lift g) (f (lift h) ^ q ^ N) = ((g (F' h : M)) : Om) := hlift g (F' h : M)
    rw [e1]
    rfl

  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units F' hcoc
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (((β : M) : Om)) hQ
  have hβ0 : ((β : M) : Om) ≠ 0 := fun h => β.ne_zero (Subtype.ext h)
  have hb0 : b ≠ 0 := fun h => hβ0 (by rw [← hb, h, zero_pow hQ.ne'])
  refine ⟨b, hb0, fun σ => ?_⟩
  have h2 : σ.restrictNormal M (β : M) = (F' (σ.restrictNormal M) : M) * (β : M) := by
    have := congrArg Units.val (hβ (σ.restrictNormal M))
    rw [Units.val_div_eq_div_val, div_eq_iff β.ne_zero] at this
    exact this
  have h3 : σ ((β : M) : Om) = f σ ^ q ^ N * ((β : M) : Om) := by
    have h4 := AlgEquiv.restrictNormal_commutes σ M (β : M)
    change _ = σ ((β : M) : Om) at h4
    rw [← h4, h2, hres σ]
    rfl
  apply (iterateFrobenius Om q N).injective
  rw [iterateFrobenius_def, iterateFrobenius_def, mul_pow, ← map_pow, hb, h3]

end Hilbert90AlgClosed
end G
end PadicSections
