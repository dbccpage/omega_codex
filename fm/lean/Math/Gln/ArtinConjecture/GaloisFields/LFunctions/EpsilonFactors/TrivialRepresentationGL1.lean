import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.WhittakerFunctional
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueCardinalityPowers₂
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF}

def triv (x : LocalCorrespondence.LF) : LocalCorrespondence.Irr x 1 where
  V := ℂ
  π := 1
  smooth a := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun _ => rfl
  irr := by
    have : Nontrivial (Subrepresentation (1 : Representation ℂ (x.G 1) ℂ)) :=
      ⟨⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩⟩
    exact ⟨fun W => (eq_bot_or_eq_top W.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective h) (fun h => Subrepresentation.toSubmodule_injective h)⟩

theorem triv_cc : (triv x).IsCentralCharacter 1 := fun _ y => (one_smul ℂ y).symm

theorem triv_gen : (triv x).Generic := by
  intro ψ _ _
  refine ⟨fun _ => 1, ⟨LinearMap.id, (1 : ℂ), fun u hu h1 b => ?_, rfl⟩, fun h => one_ne_zero (α := ℂ) (congrFun h 1)⟩
  have : (∑ i : Fin 1, ∑ j : Fin 1, if i.val + 1 = j.val then u.val i j else 0) = 0 := by simp
  rw [this, AddChar.map_zero_eq_one]
  exact (one_mul _).symm


def IsLaurentPolynomialGLOne (x : LocalCorrespondence.LF) (e : ℂ → ℂ) : Prop :=
  ∃ (p : Polynomial ℂ) (N : ℕ), ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s)

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  simpa [LocalCorrespondence.LF.q, Ideal.absNorm_eq_zero_iff] using x.v.ne_bot

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := by exact_mod_cast q_ne x
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem cpow_ne (x : LocalCorrespondence.LF) (s : ℂ) : (x.q : ℂ) ^ s ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, q_ne x]

theorem IsLaurentPolynomialGLOne.const (c : ℂ) : IsLaurentPolynomialGLOne x (fun _ => c) := ⟨Polynomial.C c, 0, fun s => by simp⟩

theorem IsLaurentPolynomialGLOne.add {e f : ℂ → ℂ} (he : IsLaurentPolynomialGLOne x e) (hf : IsLaurentPolynomialGLOne x f) : IsLaurentPolynomialGLOne x (e + f) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  refine ⟨p * Polynomial.X ^ M + q * Polynomial.X ^ N, N + M, fun s => ?_⟩
  simp [← hp s, ← hq s, pow_add]; ring

theorem IsLaurentPolynomialGLOne.smul {e : ℂ → ℂ} (c : ℂ) (he : IsLaurentPolynomialGLOne x e) : IsLaurentPolynomialGLOne x (c • e) := by
  obtain ⟨p, N, hp⟩ := he
  refine ⟨Polynomial.C c * p, N, fun s => ?_⟩
  simp [← hp s]; ring

theorem IsLaurentPolynomialGLOne.isLaurentPolynomialGLOne_mul_polynomial {e P : ℂ → ℂ} (he : IsLaurentPolynomialGLOne x e)
    (hP : ∃ p : Polynomial ℂ, ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) : IsLaurentPolynomialGLOne x (e * P) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, hq⟩ := hP
  refine ⟨p * q.reverse, N + q.natDegree, fun s => ?_⟩
  have hu : (x.q : ℂ) ^ (-s) = ((x.q : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have : Invertible ((x.q : ℂ) ^ (-s)) := invertibleOfNonzero (cpow_ne x _)
  have key := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) ((x.q : ℂ) ^ (-s)) q
  simp only [Polynomial.eval₂_id, invOf_eq_inv, hu, inv_inv, inv_pow] at key
  simp only [Pi.mul_apply, Polynomial.eval_mul, ← hp s, hq s, hu, pow_add]
  rw [← key]
  field_simp [cpow_ne x s]

theorem IsLaurentPolynomialGLOne.eq {e f : ℂ → ℂ} (he : IsLaurentPolynomialGLOne x e) (hf : IsLaurentPolynomialGLOne x f) (c : ℝ) (h : ∀ s : ℂ, c < s.re → e s = f s)
    (s : ℂ) : e s = f s := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  have h2 : p * Polynomial.X ^ M = q * Polynomial.X ^ N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((x.q : ℂ) ^ ((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ))) ?_ fun k => ?_)
    · intro i j hij
      simp only [Complex.cpow_natCast] at hij
      have hij' : x.q ^ (⌈|c|⌉₊ + 1 + i) = x.q ^ (⌈|c|⌉₊ + 1 + j) := by exact_mod_cast hij
      have := Nat.pow_right_injective (q_gt x) hij'
      omega
    · have hc : c < (((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ)).re := by
        rw [Complex.natCast_re]; push_cast
        have := Nat.le_ceil |c|
        have := le_abs_self c
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      show Polynomial.eval _ _ = Polynomial.eval _ _
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq, h _ hc]
      ring
  have h3 := congrArg (Polynomial.eval ((x.q : ℂ) ^ s)) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq] at h3
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero N (cpow_ne x s)) (pow_ne_zero M (cpow_ne x s)))
    (by linear_combination h3)

end ArtinGaloisProofs.ResidueCardinalityPowers₂
