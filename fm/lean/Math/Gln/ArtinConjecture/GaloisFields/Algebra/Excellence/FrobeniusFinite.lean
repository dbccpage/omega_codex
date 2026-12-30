import Mathlib
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.FrobeniusFiniteRings

def IsFrobeniusFinite (A : Type) [CommRing A] (p : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → A), ∀ a : A, ∃ c : ι → A, a = ∑ i, c i ^ p * g i

def FrobeniusAlgebra₂ (A : Type) (_p : ℕ) : Type := A

instance (A : Type) [CommRing A] (p : ℕ) : CommRing (FrobeniusAlgebra₂ A p) := inferInstanceAs (CommRing A)

instance (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] : Algebra A (FrobeniusAlgebra₂ A p) :=
  (frobenius A p : A →+* A).toAlgebra

def toF {A : Type} (p : ℕ) (a : A) : FrobeniusAlgebra₂ A p := a

theorem algebraMap_frobeniusAlgebra (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) :
    (algebraMap A (FrobeniusAlgebra₂ A p) a : A) = a ^ p := rfl

theorem key {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (hF : IsFrobeniusFinite A p) (I : Ideal A) (n : ℕ) :
    ∃ N, ∀ a : A, a ^ p ∈ I ^ N → a ∈ I ^ n := by
  classical
  have : Module.Finite A (FrobeniusAlgebra₂ A p) := by
    obtain ⟨ι, _, g, hg⟩ := hF
    refine ⟨⟨Finset.univ.image (fun i => toF p (g i)), ?_⟩⟩
    rw [eq_top_iff]
    rintro x -
    obtain ⟨c, hc⟩ := hg x
    have hx : x = ∑ i, c i • toF p (g i) := by rw [hc]; rfl
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp
  let N : Submodule A (FrobeniusAlgebra₂ A p) := LinearMap.range (Algebra.linearMap A (FrobeniusAlgebra₂ A p))
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I N
  let J : Ideal A := Ideal.map (frobenius A p) (I ^ (n + k))
  have hIJ : I ≤ J.radical := by
    intro b hb
    refine ⟨(n + k) * p, ?_⟩
    rw [pow_mul]
    have : (b ^ (n + k)) ^ p = frobenius A p (b ^ (n + k)) := (frobenius_def p _).symm
    rw [this]
    exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hb _)
  obtain ⟨N0, hN0⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hIJ (IsNoetherian.noetherian I)
  refine ⟨N0, fun a ha => ?_⟩
  have h1 : ((a ^ p : A) : FrobeniusAlgebra₂ A p) ∈ (I ^ (n + k) • ⊤ : Submodule A (FrobeniusAlgebra₂ A p)) := by
    rw [Ideal.smul_top_eq_map]
    exact hN0 ha
  have h2 : ((a ^ p : A) : FrobeniusAlgebra₂ A p) ∈ N := ⟨a, rfl⟩
  have h3 : ((a ^ p : A) : FrobeniusAlgebra₂ A p) ∈ I ^ n • N := by
    have := hk (n + k) (by omega)
    rw [Nat.add_sub_cancel] at this
    have h4 : ((a ^ p : A) : FrobeniusAlgebra₂ A p) ∈ I ^ (n + k) • ⊤ ⊓ N := ⟨h1, h2⟩
    rw [this] at h4
    exact (smul_mono_right (I ^ n) inf_le_right : I ^ n • (I ^ k • ⊤ ⊓ N) ≤ I ^ n • N) h4
  have h5 : I ^ n • N = Submodule.map (Algebra.linearMap A (FrobeniusAlgebra₂ A p)) (I ^ n • (⊤ : Submodule A A)) := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [h5] at h3
  obtain ⟨b, hb, hba⟩ := h3
  have hb' : b ∈ I ^ n := by simpa using hb
  have : frobenius A p b = frobenius A p a := hba
  rw [(frobenius_inj A p) this] at hb'
  exact hb'

theorem compat {A : Type} [CommRing A] (I : Ideal A) {n M : ℕ} (h : n ≤ M) (x : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I M x) =
      AdicCompletion.evalₐ I n x := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (by simp), ← AdicCompletion.factor_eval_eq_evalₐ I x (by simp)]
  have e : AdicCompletion.eval I A n x =
      AdicCompletion.transitionMap I A h (AdicCompletion.eval I A M x) :=
    (AdicCompletion.transitionMap_comp_eval_apply I A h x).symm
  rw [e]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A M x)
  rw [← hy]
  rfl

theorem hat_pow_eq_zero {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (hF : IsFrobeniusFinite A p) (I : Ideal A) (x : AdicCompletion I A) (hx : x ^ p = 0) : x = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero]
  obtain ⟨N, hN⟩ := key p hF I n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (max N n) x)
  have h1 : a ^ p ∈ I ^ max N n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ha, ← map_pow, hx, map_zero]
  have h2 : a ∈ I ^ n := hN a (Ideal.pow_le_pow_right (le_max_left _ _) h1)
  rw [← compat I (le_max_right N n) x, ← ha, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact h2

theorem hat_reduced {A : Type} [CommRing A] [IsNoetherianRing A] [IsReduced A] (p : ℕ) [Fact p.Prime]
    [CharP A p] (hF : IsFrobeniusFinite A p) (I : Ideal A) : IsReduced (AdicCompletion I A) := by
  refine ⟨fun x ⟨k, hk⟩ => ?_⟩
  have h : ∀ j : ℕ, x ^ p ^ j = 0 → x = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply ih
      apply hat_pow_eq_zero p hF I
      rw [← pow_mul, ← pow_succ]
      exact hj
  apply h k
  have : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  rw [← Nat.sub_add_cancel this, pow_add, hk, mul_zero]

end ArtinGaloisProofs.FrobeniusFiniteRings
