import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Embedding
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupFiniteIndex

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem exists_coprime_pow_eq_one_of_isOpen_ker {K k : Type} [Field K] [Field k] (q : ℕ) [ExpChar k q] (η : HE.GK K →* kˣ)
    (hη : IsOpen (η.ker : Set (HE.GK K))) : ∃ N, 0 < N ∧ Nat.Coprime q N ∧ ∀ g, η g ^ N = 1 := by
  have hfi : η.ker.FiniteIndex := finiteIndex_of_isOpen_algEquiv η.ker hη
  set I := η.ker.index with hI
  have hI0 : I ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hpowI : ∀ g, η g ^ I = 1 := fun g => by
    rw [← map_pow]; exact MonoidHom.mem_ker.1 (Subgroup.pow_index_mem _ g)
  rcases (expChar_is_prime_or_one k q) with hq | hq
  · refine ⟨ordCompl[q] I, Nat.ordCompl_pos q hI0, Nat.coprime_ordCompl hq hI0, fun g => ?_⟩
    have h1 : (η g ^ ordCompl[q] I) ^ (q ^ I.factorization q) = 1 := by
      rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, hpowI]
    apply Units.ext
    have hinj := iterateFrobenius_inj k q (I.factorization q)
    apply hinj
    rw [iterateFrobenius_def, iterateFrobenius_def, ← Units.val_pow_eq_pow_val, h1, Units.val_one, one_pow]
  · subst hq
    exact ⟨I, Nat.pos_of_ne_zero hI0, Nat.coprime_one_left I, hpowI⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
