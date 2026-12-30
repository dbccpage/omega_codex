import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G

open HE

theorem isSeparable_of_mem_kSet {K : Type} [Field K] {p : ℕ} [CharP K p] {x : Cl K}
    (hx : x ∈ kSet (K := K) p) : x ∈ separableClosure K (Cl K) := by
  obtain ⟨n, hn, hxn⟩ := hx
  rw [mem_separableClosure_iff]
  have hs := galois_poly_separable (K := K) p (p ^ n) (dvd_pow_self p (by omega))
  refine hs.of_dvd (minpoly.dvd K x ?_)
  simp [hxn]

theorem exists_aut_eq_frobenius_pow_on_kSet (p : ℕ) (_hp : p.Prime) (ka K : Type) [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : ∀ a : K, IsAlgebraic ka a → a ∈ Set.range (algebraMap ka K)) :
    ∃ s : GK K, ∃ f : ℕ, 1 ≤ f ∧ ∀ x ∈ kSet (K := K) p, s x = x ^ (p ^ f) := by
  have hchK : CharP K p := (Algebra.charP_iff ka K p).1 inferInstance
  have hch : CharP (Cl K) p := charP_closure_of_charP_base (K := K) p ka
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card, hf]
  obtain ⟨g, hg⟩ := exists_algEquiv_frobenius_on_constants (L := separableClosure K (Cl K)) hK
  refine ⟨g.liftNormal (Cl K), f, f.pos, ?_⟩
  intro x hx
  have hxs := isSeparable_of_mem_kSet hx
  have h1 := AlgEquiv.liftNormal_commutes g (Cl K) ⟨x, hxs⟩
  have h2 : g ⟨x, hxs⟩ = ⟨x, hxs⟩ ^ Nat.card ka := by
    apply hg
    obtain ⟨n, hn, hxn⟩ := hx
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    have := pow_pow_mul_eq_self_of_pow_pow_eq_self₅ p n x hxn f
    simp only [SubmonoidClass.coe_pow]
    rw [hq, ← pow_mul, mul_comm, this]
  rw [h2] at h1
  simpa [hf] using h1

end G
end PadicSections

end
