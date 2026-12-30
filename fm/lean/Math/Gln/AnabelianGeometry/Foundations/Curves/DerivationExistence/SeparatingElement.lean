import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.PBasisExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.KahlerDifferentialsRank

noncomputable section

open Classical Polynomial

namespace PadicSections.G
namespace SeparatingElementExists₂

open PthPowerSubfieldDegree AdjoinOverPthPowers

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p]

theorem const_mem (c : Ω) : algebraMap Ω F c ∈ E F p := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  rw [← hz, map_pow]; exact pow_mem _

theorem not_top (hF : B.IsFunField Ω F) : ∃ y : F, y ∉ E F p := by
  by_contra h
  push_neg at h
  have hD : ∀ f : F, KaehlerDifferential.D Ω F f = 0 := by
    intro f
    obtain ⟨e, rfl⟩ := (mem_iff f).1 (h f)
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  have htop := KaehlerDifferential.span_range_derivation Ω F
  have hbot : Submodule.span F (Set.range (KaehlerDifferential.D Ω F)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨f, rfl⟩
    exact hD f
  have h1 := PadicSections.V.finrank_kaehler_funField_eq_one Ω F hF
  rw [htop] at hbot
  have : Module.finrank F (Ω[F⁄Ω]) = 0 := by
    rw [← finrank_top F (Ω[F⁄Ω]), hbot, finrank_bot]
  omega


theorem exists_sep (hF : B.IsFunField Ω F) : ∃ x : F,
    Algebra.IsSeparable (IntermediateField.adjoin Ω ({x} : Set F)) F := by
  have : Algebra.EssFiniteType Ω F := IntermediateField.fg_top_iff.1 hF.1
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField Ω F
  obtain ⟨-, ⟨x, hx, halg⟩, -⟩ := hF
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin Ω {x}) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  have htb : IsTranscendenceBasis Ω (fun _ : PUnit.{1} => x) := by
    refine (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]; exact h1
  have h3 : Cardinal.mk s = 1 := by
    rw [hs.cardinalMk_eq_trdeg, ← htb.cardinalMk_eq_trdeg, Cardinal.mk_punit]
  have h4 : s.card = 1 := by
    have h5 := Cardinal.mk_fintype s
    rw [h3, Fintype.card_coe] at h5
    exact_mod_cast h5.symm
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h4
  refine ⟨y, ?_⟩
  rw [Finset.coe_singleton] at hsep
  exact hsep

theorem adjoin_x_top (x : F) [Algebra.IsSeparable (IntermediateField.adjoin Ω ({x} : Set F)) F] :
    IntermediateField.adjoin (E F p) {x} = ⊤ := by
  let K0 := IntermediateField.adjoin Ω ({x} : Set F)
  let M : IntermediateField Ω F := (IntermediateField.adjoin (E F p) {x}).toSubfield.toIntermediateField
    (fun c => (IntermediateField.adjoin (E F p) {x}).algebraMap_mem ⟨_, const_mem c⟩)
  have hK0 : K0 ≤ M := IntermediateField.adjoin_simple_le_iff.2
    (IntermediateField.mem_adjoin_simple_self (E F p) x)
  haveI : CharP K0 p := RingHom.charP (algebraMap K0 F) (algebraMap K0 F).injective p
  haveI : ExpChar K0 p := ExpChar.prime hp.out
  have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (F := K0) (E := F)
    (v := id) (by simp)
  rw [eq_top_iff]
  rintro f -
  have hf : f ∈ Submodule.span K0 (Set.range (fun y : F => id y ^ p ^ 1)) := by
    rw [hspan]; trivial
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    have := (IntermediateField.adjoin (E F p) {x}).algebraMap_mem ⟨z ^ p, pow_mem z⟩
    have h2 : id z ^ p ^ 1 = z ^ p := by simp
    show id z ^ p ^ 1 ∈ _
    rw [h2]
    exact this
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    rw [Algebra.smul_def]
    exact mul_mem (hK0 c.2) hy

end SeparatingElementExists₂
end PadicSections.G
