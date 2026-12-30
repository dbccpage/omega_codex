import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.PowerDecomposition

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem bOrdKer_core {k E : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field E] [Algebra k E]
    (hE : IsFunField k E) (C : KaehlerDifferential k E →+ KaehlerDifferential k E)
    (hC : IsCartier 2 C) {W : HPlace k E} {s : E} (hs : IsUnif W s)
    (ω : KaehlerDifferential k E) (h0 : C ω = 0) : ∃ g : E, ω = g ^ 2 • dd (k := k) s := by
  have hq : (2 : ℕ).Prime := Nat.prime_two
  have hF := PadicSections.K.frobenius_uniformizerPowersSpan_holds 2
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} 2 (PadicSections.K.frobeniusTermOrderGe_holds 2) (PadicSections.K.infiniteOrderEqZero_holds 2)
  have hS1 := formsSpannedByDUniformizerImplication_holds.{0} 2 hF
  have hDt := dUniformizerNeZeroImplication_holds.{0} 2 hF hDU
  have hCh := cartierTopCoeffFormulaUnconditional_holds.{0} 2
  obtain ⟨h, rfl⟩ := hS1 k E hq hE W s hs ω
  obtain ⟨g, hg⟩ := hF k E hq hE W s hs h
  have e := hCh k E hq hE C hC s g 1 rfl
  rw [← hg, h0] at e
  have g1 : g 1 = 0 := by
    rcases smul_eq_zero.1 e.symm with h1 | h1
    · exact h1
    · exact absurd h1 (hDt k E hq hE W s hs)
  refine ⟨g 0, ?_⟩
  rw [hg, Fin.sum_univ_two, g1]
  simp

theorem bOrdKer_pull {k F E : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (l : ℕ) (hl : l.Prime) (hl2 : l ≠ 2) (hF : IsFunField k F) (hE : IsFunField k E)
    (hdeg : Module.finrank F E = l) {t : F} (hdt : dd (k := k) t ≠ 0) :
    pull E (dd (k := k) t) ≠ 0 := by
  have hq : (2 : ℕ).Prime := Nat.prime_two
  have hS := formPullbackInjCoprimeDegImplication_holds.{0} 2 (separableOfCoprimeDegreeUnconditional_holds.{0} 2) (formPullbackInjSeparableUnconditional_holds.{0} 2)
  have hcop : l.Coprime 2 := (Nat.coprime_primes hl Nat.prime_two).2 hl2
  have inj := hS k F E hq hF hE l hl.pos hcop hdeg
  intro h
  exact hdt (inj (by rw [h, map_zero]))

theorem bOrdKer_main : CartierKernelSquares := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE hdeg CE hCE t hdt ω
  obtain ⟨-, hU, -, -, hI, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨W⟩ : Nonempty (HPlace k E) := inferInstance
  obtain ⟨s, hs⟩ := hU W
  have hpd : pull E (dd (k := k) t) = dd (k := k) (algebraMap F E t) := KaehlerDifferential.map_D k k F E t
  have hp0 := bOrdKer_pull l hl hl2 hF hE hdeg hdt
  have hCp : CE (pull E (dd (k := k) t)) = 0 := by rw [hpd]; exact hCE.exact _
  obtain ⟨a, ha⟩ := bOrdKer_core hE CE hCE hs _ hCp
  have a0 : a ≠ 0 := by
    rintro rfl
    exact hp0 (by rw [ha]; simp)
  constructor
  · intro h0
    obtain ⟨g, hg⟩ := bOrdKer_core hE CE hCE hs ω h0
    refine ⟨g / a, ?_⟩
    rw [hg, ha, smul_smul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ a0)]
  · rintro ⟨w, rfl⟩
    rw [hpd, hCE.semi, hCE.exact, smul_zero]

theorem bOrdNz_main : SquareMulFormNeZero := by
  intro l k F E _ _ _ _ _ _ _ _ _ hl hl2 hF hE hdeg t hdt w hw
  exact smul_ne_zero (pow_ne_zero _ hw) (bOrdKer_pull l hl hl2 hF hE hdeg hdt)

end G
end PadicSections
