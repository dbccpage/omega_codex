import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.GaloisRepresentations.DeckOrbit.DeckInGalois
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

theorem or_act {l : ℕ} [Fact l.Prime] (γ : Mx 1 ℤ_[l]) (i j) : act γ e₀ ![i, j] = γ i 0 * γ j 0 + γ i 1 * γ j 1 := by
  change ∑ b : Fin 2 → Fin 2, (∏ s : Fin 2, γ (![i, j] s) (b s)) * ((if b 0 = b 1 then 1 else 0 : ℤ) : ℤ_[l]) = _
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]

theorem orbit_of (G : GenericTorsionTowerProperty) : OrbitProperty := by
  intro l p _ _ Φ z io x L hg hn hx K' le fin f i hf h
  have l0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have : IsIntegral ℚ (ee (1 / (16 * l))) := IsIntegral.of_pow (n := 16 * l) (by have := (Fact.out : l.Prime).pos; omega) (by
    rw [ee, ← exp_nat_mul]
    convert isIntegral_one
    convert exp_two_pi_mul_I using 2
    push_cast; field_simp)
  have := IntermediateField.adjoin.finiteDimensional this
  let K := K' ⊔ IntermediateField.adjoin ℚ {ee (1 / (16 * l))}
  have S : Std Φ K l := ⟨L.fam, le.trans le_sup_left, inferInstance⟩
  choose X _ using G _ _ _ l Φ K S.fam S.le S.fin (le_sup_right (a := K') (IntermediateField.mem_adjoin_simple_self _ _))
  choose ψ hψ using fun ν => val_hom S (X ν) io L.mem hg hn
  obtain ⟨N, N0, d, d'⟩ := L.deck
  refine orDense N N0 f i hf fun a b => ?_
  have := h _ (deck_gal S L.a_eq X io L.mem (algebraicIndependent_unique_type_iff.2 (hx.restrictScalars Int.cast_injective)) ψ
    (fun ν f => (hψ ν f).1) (fun ν i => (hψ ν _).1.trans (value_extendZero_coordinate S.fam io L.mem x i)) le_sup_left (deck_upper_mul_lower_unipotent d d' a b))
  intro u v
  convert this using 3
  funext t; fin_cases t <;> simp [or_act, u, v] <;> ring

end MumfordTateTateForms.LG
