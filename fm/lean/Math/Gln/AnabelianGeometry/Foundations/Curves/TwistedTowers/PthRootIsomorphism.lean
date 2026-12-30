import Mathlib

noncomputable section

namespace PadicSections.G.FrobeniusTwistPthRootIsomorphism

variable {Ω A B : Type} [Field Ω] [Field A] [Field B] [Algebra Ω A] [Algebra Ω B]
variable (p : ℕ) [Fact p.Prime] [CharP B p]
variable (J : A →ₐ[Ω] B) (hJ : ∀ x : B, x ∈ (J : A →+* B).range ↔ ∃ y : B, x = y ^ p ^ 1)

def th (x : A) : B := Classical.choose ((hJ (J x)).1 ⟨x, rfl⟩)

theorem th_pow (x : A) : th p J hJ x ^ p = J x := by
  have := Classical.choose_spec ((hJ (J x)).1 ⟨x, rfl⟩)
  calc th p J hJ x ^ p = th p J hJ x ^ p ^ 1 := by rw [pow_one]
    _ = J x := this.symm

theorem root_inj {y z : B} (h : y ^ p = z ^ p) : y = z :=
  frobenius_inj B p (by simpa [frobenius_def] using h)

theorem th_eq (x : A) (y : B) (h : y ^ p = J x) : th p J hJ x = y :=
  root_inj p (by rw [th_pow, h])

def thR : A →+* B where
  toFun := th p J hJ
  map_one' := th_eq p J hJ 1 1 (by simp)
  map_mul' x y := th_eq p J hJ (x * y) (th p J hJ x * th p J hJ y) (by rw [mul_pow, th_pow, th_pow, map_mul])
  map_zero' := th_eq p J hJ 0 0 (by simp [(Fact.out : p.Prime).ne_zero])
  map_add' x y := th_eq p J hJ (x + y) (th p J hJ x + th p J hJ y) (by rw [add_pow_char, th_pow, th_pow, map_add])

theorem pthRootMap_bijective : Function.Bijective (thR p J hJ) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have h2 : J x = J y := by
      rw [← th_pow p J hJ x, ← th_pow p J hJ y]; exact congrArg (· ^ p) h
    exact J.toRingHom.injective h2
  · obtain ⟨x, hx⟩ := (hJ (y ^ p)).2 ⟨y, by rw [pow_one]⟩
    exact ⟨x, th_eq p J hJ x y hx.symm⟩

def PthRootRingEquiv : A ≃+* B := RingEquiv.ofBijective (thR p J hJ) (pthRootMap_bijective p J hJ)

theorem Th_apply (x : A) : PthRootRingEquiv p J hJ x = th p J hJ x := rfl

theorem Th_pow (x : A) : PthRootRingEquiv p J hJ x ^ p = J x := th_pow p J hJ x

theorem Th_alg [CharP Ω p] [PerfectRing Ω p] (ω : Ω) :
    PthRootRingEquiv p J hJ (algebraMap Ω A ω) = algebraMap Ω B ((frobeniusEquiv Ω p).symm ω) := by
  rw [Th_apply]
  apply th_eq
  rw [← map_pow, AlgHom.commutes]
  congr 1
  have := (frobeniusEquiv Ω p).apply_symm_apply ω
  rw [frobeniusEquiv_apply, frobenius_def] at this
  exact this

end PadicSections.G.FrobeniusTwistPthRootIsomorphism
