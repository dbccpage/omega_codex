import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.ParityComplexConjugationDeterminant

namespace FiniteCoverTheory.Rational
open Statement NumberField IsDedekindDomain Filter CongruenceSubgroup
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

variable (N) in
theorem eventually_not_dvd : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, ¬v.asIdeal.absNorm ∣ N :=
  (eventually_notMem ℚ N).mono fun _ => mt nat_mem_iff.2

theorem hasArtin (artin : ArtinAtEveryPrime) (h : HasAdelicForm χ a 0 0) : HasArtinRepresentation χ a (χ (-1)) := by
  obtain ⟨f, e, l⟩ := h
  obtain ⟨r, fin, irr, p⟩ := artin ℚ f (isAlgebraic (by simpa using e))
  have k (v) n : HasPolynomial r v (heckePolynomial χ a (0 : ℕ) v) := (l v).2 n ▸ p v (mt (l v).1.1 n)
  exact ⟨r, fin, irr, k, det_conj fin ((eventually_not_dvd N).mono fun v n => ⟨_, k v n, by simp [heckePolynomial]⟩)⟩

theorem hasAdic (galois : GaloisRepresentations) {w : ℕ} (h : HasAdelicForm χ a w (w / 2)) : HasAdicRepresentations χ a w := by
  obtain ⟨f, e, l⟩ := h
  obtain ⟨E, P, n, p, r⟩ := galois ℚ f w (isAlgebraic e)
  exact ⟨E, P, n, (p.and (eventually_not_dvd N)).mono fun v k => k.1.trans ((l v).2 k.2), r⟩

theorem maassForms (artin : ArtinAtEveryPrime) : MaassForms := fun N n χ f a h => by
  have := NeZero.of_pos n
  obtain ⟨z, ne : f z ≠ 0⟩ := Function.ne_iff.1 h.ne_zero
  have even : χ (-1) = 1 := by simpa [ne, -ModularGroup.sl_moeb] using h.modular (-1) (by simp) z
  exact even ▸ hasArtin artin (by simpa using dictionary.maass N n χ 0 f a (by simpa using h))

theorem holomorphicForms (artin : ArtinAtEveryPrime) (galois : GaloisRepresentations) : HolomorphicForms := fun N n k l χ f a h => by
  have := NeZero.of_pos n
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, k = w + 1 := ⟨(k - 1).toNat, by omega⟩
  have d := dictionary.holomorphic N n χ w f a h
  refine ⟨by simpa using hasAdic galois d, fun e => ?_⟩
  obtain rfl : w = 0 := by omega
  obtain ⟨z, ne : f z ≠ 0⟩ := DFunLike.ne_iff.1 h.ne_zero
  have odd : χ (-1) = -1 := mul_right_cancel₀ ne (by
    simpa [-ModularGroup.sl_moeb] using congrArg Neg.neg (h.modular (-1) (by simp) z).symm)
  exact odd ▸ hasArtin artin (by simpa using d)

end FiniteCoverTheory.Rational
