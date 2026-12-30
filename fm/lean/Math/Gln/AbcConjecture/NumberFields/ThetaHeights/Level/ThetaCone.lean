module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.ExactReduction
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Existence
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.FrameJacobianAlgebraic
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Main
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Main
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_factorial : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_siegelDim : Primrec siegelDim :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem primrec_siegelDenom : Primrec siegelDenom := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pow.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrec_pow.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrec_pow.comp .id (.const 2))) (primrec_pow.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrec_pow.comp h2 .id) (.const 1))

private theorem primrec_detDenom : Primrec detDenom := by
  have hs : Primrec fun g : ℕ => siegelDim g + 1 := Primrec.nat_add.comp primrec_siegelDim (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (primrec_factorial.comp hs)) hs) (primrec_pow.comp (.const 2) hs)

private theorem primrec_levelAt : Primrec₂ levelAt := by
  have hD2 : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := primrec_pow.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) hD2)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    primrec_pow.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) hD2))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * detDenom p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (primrec_pow.comp .snd (.const 6))) (primrec_detDenom.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computable_thetaLevel : Computable thetaLevel :=
  (Primrec.nat_mul.comp (.const 2) (primrec_levelAt.comp .id primrec_siegelDenom)).to_comp.of_eq fun g =>
    (thetaLevel.eq_1 g).symm

theorem levelGood_of_le {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : thetaLevel g ≤ M) :
    LevelGood g (1 / siegelDenom g) M := by
  have hD : (0 : ℝ) < siegelDenom g := by exact_mod_cast siegelDenom_pos g
  have hL : 2 * levelAt g (siegelDenom g) ≤ M := (thetaLevel.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, analyticGood_of_le (siegelDenom_pos g) (by omega),
    analyticGood_of_le (siegelDenom_pos g) (by omega)⟩
  refine (reducesTo_siegelDenom g' hM h4).anti (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast siegelDenom_pos g'
  · exact_mod_cast siegelDenom_mono hg'

theorem nonempty_thetaCone_of_le : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → thetaLevel g ≤ M → 4 ∣ M →
    (∃ T : ThetaCone g M, T.Complements) ∧ ModularTranscendence g M ∧ FrameAlgebraic g M ∧
      ModularRational g M := by
  intro g hg M hM hle h4
  have hL := levelGood_of_le hM h4 hle
  have hF : ∀ g' ≤ g, ModularFactsAt g' M := fun g' hg' => modularFactsAt_of_levelGood (hL.mono hg')
  obtain ⟨hfin, htr, -, -, hrat⟩ := hF g le_rfl
  exact ⟨exists_thetaCone_of_levelGood Ring.gradedNormalisation Ring.normalCodimTwoRegular
    Ring.codimTwoOfBoundary Ring.regularPairModP hg hL hF, htr, frameAlgebraic_of_modularFinite hfin, hrat⟩

end AbcNumberFields.ThetaHeights
