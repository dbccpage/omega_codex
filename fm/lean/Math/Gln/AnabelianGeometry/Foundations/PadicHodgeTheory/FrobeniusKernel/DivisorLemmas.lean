import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusKernel.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem divisor_aut_div_pow {K L : Type} [Field K] [Field L] [Algebra K L] (s : ConstantPreservingAut₃ K L) (q : ℕ) {g : L} {D : HDiv K L}
    (hg : IsPrincipalDivisorOf g D) : IsPrincipalDivisorOf (s.σ g / g ^ q) (HDiv.push s D - q • D) := by
  refine ⟨div_ne_zero (by simpa using hg.1) (pow_ne_zero _ hg.1), fun V t ht => ?_⟩
  have h1 : V.1.valuation (s.σ g) = V.1.valuation t ^ (HDiv.push s D V) := by
    obtain ⟨V', rfl⟩ : ∃ V', HPlace.push s V' = V := ⟨_, HPlace.push_inv s V⟩
    rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀, RingEquiv.symm_apply_apply]
    exact hg.2 V' _ (IsUnif.of_push s V' ht)
  have h2 := hg.2 V t ht
  have ht0 := Voc_unif_ne_zero V ht
  rw [map_div₀, map_pow, h1, h2, Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, nsmul_eq_mul,
    zpow_sub₀ ht0, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem pi_single_quotient_mk {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] (H : ∀ i, AddSubgroup (G i))
    (a : ι) (v : G a) (i : ι) :
    (Pi.single a (QuotientAddGroup.mk v : G a ⧸ H a) : ∀ i, G i ⧸ H i) i = QuotientAddGroup.mk ((Pi.single a v : ∀ i, G i) i) := by
  by_cases h : i = a
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; rfl

theorem pi_single_map_apply {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, AddCommGroup (G i)] (φ : ∀ i, G i →+ G i)
    (a : ι) (v : G a) (i : ι) : (Pi.single a (φ a v) : ∀ i, G i) i = φ i ((Pi.single a v : ∀ i, G i) i) := by
  by_cases h : i = a
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
end PadicSections.G.LocalCurveModels
