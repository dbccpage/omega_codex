import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Statement

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem mem_primaryComponent_of_pow_smul_eq_zero {G : Type} [AddCommGroup G] (l : ℕ) [Fact l.Prime] (y : G) (m : ℕ)
    (h : l ^ m • y = 0) : y ∈ AddCommGroup.primaryComponent G l := by
  exact ⟨m, h⟩

theorem torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent {G : Type} [AddCommGroup G] (l : ℕ) [Fact l.Prime] (y : G)
    (h : y ∈ AddCommGroup.primaryComponent G l) : ∃ m : ℕ, l ^ m • y = 0 := by
  exact h

def primaryComponentMap {G H : Type} [AddCommGroup G] [AddCommGroup H] (l : ℕ) [Fact l.Prime] (f : G →+ H) :
    AddCommGroup.primaryComponent G l →+ AddCommGroup.primaryComponent H l where
  toFun x := ⟨f x, by
    obtain ⟨m, hm⟩ := torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l (x : G) x.2
    exact mem_primaryComponent_of_pow_smul_eq_zero l (f x) m (by rw [← map_nsmul, hm, map_zero])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem exists_mul_pow_smul_eq_self_of_prime_ne (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (N n : ℕ) :
    ∃ q : ℤ, ∀ (G : Type) [AddCommGroup G] (y : G), l ^ n • y = 0 → (q * (p : ℤ) ^ N) • y = y := by
  have hc : Nat.Coprime (p ^ N) (l ^ n) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl).2 hlp.symm)
  have h1 : ((p ^ N : ℕ) : ℤ).gcd ((l ^ n : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hc
  have h2 := Int.gcd_eq_gcd_ab ((p ^ N : ℕ) : ℤ) ((l ^ n : ℕ) : ℤ)
  rw [h1] at h2
  refine ⟨Int.gcdA ((p ^ N : ℕ) : ℤ) ((l ^ n : ℕ) : ℤ), fun G _ y hy => ?_⟩
  have h3 : (Int.gcdA ((p ^ N : ℕ) : ℤ) ((l ^ n : ℕ) : ℤ) * (p : ℤ) ^ N) =
      1 - ((l ^ n : ℕ) : ℤ) * Int.gcdB ((p ^ N : ℕ) : ℤ) ((l ^ n : ℕ) : ℤ) := by
    push_cast at h2 ⊢; linarith
  rw [h3, sub_smul, one_smul, mul_comm, mul_smul, natCast_zsmul, hy, smul_zero, sub_zero]

def PicHomFromCorrespondencesAt {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (l : ℕ)
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') (n : ℕ) (ι : Type) [Fintype ι] : Prop :=
  ∃ (E : ι → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
    (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, F →ₐ[k] E i) (b : ∀ i, F' →ₐ[k] E i) (c : ι → ℤ),
      ∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F) (D' : ∀ i, HDiv k (E i))
        (D'' : ι → HDiv k F'), l ^ n • x = 0 → x.1 = QuotientAddGroup.mk D →
        (∀ i, IsDivisorPullback₂ (a i) D (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
        φ x = QuotientAddGroup.mk (∑ i, c i • D'' i)

theorem pullback_pushforward_cast {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] {ι : Type}
    (E : ι → Type) [∀ i, Field (E i)] [∀ i, Algebra k (E i)] (a : ∀ i, F →ₐ[k] E i)
    (b : ∀ i, F' →ₐ[k] E i) (D : HDiv k F) (D'' : HDiv k F') (t₁ t₂ : ι) (h : t₁ = t₂)
    (X : HDiv k (E t₁)) (hX : IsDivisorPullback₂ (a t₁) D X ∧ IsDivisorPushforward (b t₁) X D'') :
    IsDivisorPullback₂ (a t₂) D (cast (congrArg (fun t => B.HDiv k (E t)) h) X) ∧
      IsDivisorPushforward (b t₂) (cast (congrArg (fun t => B.HDiv k (E t)) h) X) D'' := by
  subst h
  exact hX

theorem picHom_eq_sum_correspondences {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (l : ℕ)
    (φ : AddCommGroup.primaryComponent (Pic k F) l →+ Pic k F') (n : ℕ) (ι : Type) [Fintype ι]
    (h : PicHomFromCorrespondencesAt l φ n ι) :
    ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra k (E i)),
      (∀ i, IsFunField k (E i)) ∧ ∃ (a : ∀ i, F →ₐ[k] E i) (b : ∀ i, F' →ₐ[k] E i) (c : Fin r → ℤ),
        ∀ (x : AddCommGroup.primaryComponent (Pic k F) l) (D : HDiv k F) (D' : ∀ i, HDiv k (E i))
          (D'' : Fin r → HDiv k F'), l ^ n • x = 0 → x.1 = QuotientAddGroup.mk D →
          (∀ i, IsDivisorPullback₂ (a i) D (D' i) ∧ IsDivisorPushforward (b i) (D' i) (D'' i)) →
          φ x = QuotientAddGroup.mk (∑ i, c i • D'' i) := by
  obtain ⟨E, iF, iA, hE, a, b, c, H⟩ := h
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun t => E (e.symm t), fun t => iF _, fun t => iA _, fun t => hE _,
    fun t => a (e.symm t), fun t => b (e.symm t), fun t => c (e.symm t), ?_⟩
  intro x D D'₀ D''₀ hx hxD hP
  have key := H x D (fun i => cast (congrArg (fun t => B.HDiv k (E t)) (e.symm_apply_apply i)) (D'₀ (e i)))
    (fun i => D''₀ (e i)) hx hxD (fun i => pullback_pushforward_cast E a b D (D''₀ (e i)) _ _ (e.symm_apply_apply i)
      (D'₀ (e i)) (hP (e i)))
  rw [key]
  congr 1
  rw [← Equiv.sum_comp e (fun t => c (e.symm t) • D''₀ t)]
  simp
