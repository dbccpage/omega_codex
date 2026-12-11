import Aleph.«0.0.2.1.2.ApartnessSchemaPrices»
import Aleph.«1.1.0.0.119.NineReadings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/OneWayReading.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# One-way reading against the nine readings

Source: section B of `lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean`, the check
file of the referee answer
`dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md`
(2026-11-11). Taken over with the same arguments. Formal distinctions only: none of these
statements is an operational specification or a performed witnessing.

`O` says the designated edge runs from `a` to `b` and not back. Against the nine readings
of DER-103 this is two implications (`O` implies `W` and `D`) and sixteen countermodels.
`O` also excludes the symmetric reading on every setting. This module does not add `O` as
a tenth column of the matrix `kind` / `cell_sound` of DER-103, and it does not decide the
four OPEN cells into `Bl` (OWE-44). No comparison class and no cost measure is fixed, so
nothing here is a minimum.

Imports `WitnessedDifference.NineReadings` and `WitnessedDifference.ApartnessSchemaPrices`.
-/

namespace WitnessedDifference.OneWayReading

open WitnessedDifference.ApartnessSchemaPrices (Cotrans Located located_of_decidable)
open WitnessedDifference.NineReadings

/-- One-way designated edge: asserted from `a` to `b` and refuted from `b` to `a`.
No irreflexivity. -/
def O (S : Setting) : Prop := S.r S.a S.b ∧ ¬ S.r S.b S.a

theorem imp_o_w : ∀ S : Setting, O S → W S := fun _ h => h.1

/-- One-way-ness of the designated edge gives endpoint inequality with no irreflexivity. -/
theorem imp_o_d : ∀ S : Setting, O S → D S := fun S h =>
  (D_iff_ne S).mpr fun e => h.2 (by
    have h1 := h.1
    rw [e] at h1
    rw [e]
    exact h1)

/-- `O` and the symmetric reading exclude each other. -/
theorem o_excludes_bs : ∀ S : Setting, O S → ¬ Bs S := fun _ h hb => h.2 (hb.2 _ _ h.1)

/-- Every edge points at `1`: one-way from `0` to `1`, with a loop at `1`. -/
def loopR : Fin 2 → Fin 2 → Prop := fun _ y => y = 1

/-- One-way designated edge with a loop elsewhere. -/
def oLoop : Setting where
  X := Fin 2
  r := loopR
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- Symmetric two-point difference with retention and protection holding of every pair. -/
def s2Protected : Setting where
  X := Fin 2
  r := s2r
  a := 0
  b := 1
  ret := fun _ _ => True
  prot := fun _ _ => True
  Ops := fun _ => False

theorem oLoop_o : O oLoop := ⟨rfl, fun e => absurd (show (0 : Fin 2) = 1 from e) (by decide)⟩

theorem oLoop_not_a : ¬ A oLoop := fun h => h.2 (1 : Fin 2) rfl

theorem d2_no_back : ¬ d2r 1 0 := by decide

theorem d2Bare_o : O d2Bare := ⟨d2_edge, d2_no_back⟩

theorem d2Merged_o : O d2Merged := ⟨d2_edge, d2_no_back⟩

theorem s2_back : s2r 1 0 := by decide

theorem nimp_o_a : ∃ S : Setting, O S ∧ ¬ A S := ⟨oLoop, oLoop_o, oLoop_not_a⟩

theorem nimp_o_bs : ∃ S : Setting, O S ∧ ¬ Bs S := ⟨d2Bare, d2Bare_o, d2Bare_not_bs⟩

theorem nimp_o_bc : ∃ S : Setting, O S ∧ ¬ Bc S := ⟨oLoop, oLoop_o, fun h => oLoop_not_a h.1⟩

theorem nimp_o_bl : ∃ S : Setting, O S ∧ ¬ Bl S := ⟨oLoop, oLoop_o, fun h => oLoop_not_a h.1⟩

theorem nimp_o_c : ∃ S : Setting, O S ∧ ¬ C S := ⟨d2Bare, d2Bare_o, d2Bare_not_c⟩

theorem nimp_o_e : ∃ S : Setting, O S ∧ ¬ E S := ⟨d2Merged, d2Merged_o, d2Merged_not_e⟩

theorem nimp_o_f : ∃ S : Setting, O S ∧ ¬ F S := ⟨d2Bare, d2Bare_o, d2Bare_not_f⟩

theorem nimp_w_o : ∃ S : Setting, W S ∧ ¬ O S := ⟨unitBare, unitBare_w, fun h => h.2 True.intro⟩

theorem nimp_a_o : ∃ S : Setting, A S ∧ ¬ O S := ⟨s2Bare, s2Bare_bs.1, fun h => h.2 s2_back⟩

theorem nimp_bs_o : ∃ S : Setting, Bs S ∧ ¬ O S := ⟨s2Bare, s2Bare_bs, fun h => h.2 s2_back⟩

theorem nimp_bc_o : ∃ S : Setting, Bc S ∧ ¬ O S :=
  ⟨s2Bare, ⟨s2Bare_bs.1, cotrans_auto_on_two s2r s2_irrefl⟩, fun h => h.2 s2_back⟩

theorem nimp_bl_o : ∃ S : Setting, Bl S ∧ ¬ O S :=
  ⟨s2Bare, ⟨s2Bare_bs.1, located_of_decidable s2r⟩, fun h => h.2 s2_back⟩

theorem nimp_c_o : ∃ S : Setting, C S ∧ ¬ O S := ⟨unitFull, unitFull_c, fun h => h.2 True.intro⟩

theorem nimp_d_o : ∃ S : Setting, D S ∧ ¬ O S := ⟨boolEmpty, boolEmpty_d, fun h => h.1⟩

theorem nimp_e_o : ∃ S : Setting, E S ∧ ¬ O S := ⟨boolEmpty, boolEmpty_e, fun h => h.1⟩

theorem nimp_f_o : ∃ S : Setting, F S ∧ ¬ O S :=
  ⟨s2Protected, ⟨⟨Or.inl d2_edge, s2_irrefl⟩, True.intro, True.intro⟩, fun h => h.2 s2_back⟩

end WitnessedDifference.OneWayReading
