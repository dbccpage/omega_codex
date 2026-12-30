import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.LinearCombination
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.SymbolSubgroup

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem single_letter_mem_weightFiltration {p g : ℕ} (w : ℕ) (a : SL g) :
    (Finsupp.single [a] 1 : IntWordComb (SL g)) ∈ WordWeightFiltration p (fun _ : SL g => w) w := by
  show ∀ l, (p : ℤ) ^ (w - listWeight (fun _ : SL g => w) l) ∣ (Finsupp.single [a] 1 : IntWordComb (SL g)) l
  intro l
  rw [Finsupp.single_apply]
  split_ifs with hl
  · subst hl; simp [listWeight]
  · exact dvd_zero _

theorem exists_sub_toZModPow_val_eq_pow_mul₂ {p : ℕ} [Fact p.Prime] (n : ℕ) (v : ℤ_[p]) :
    ∃ z : ℤ_[p], v - (((PadicInt.toZModPow n v).val : ℕ) : ℤ_[p]) = (p : ℤ_[p]) ^ n * z := by
  have hk : v - (((PadicInt.toZModPow n v).val : ℕ) : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hk
  exact hk

theorem s3genC : SurfaceStepFiltration → AdaptedLetterLifts := by
  intro hG p _ hp g hg F _ _ x hpres ab hcont hab hx κ hκ w r hwr a
  obtain ⟨-, -, -, hanti, -, -, -, honto, hdiv, -⟩ :=
    hG p hp g (by omega) F x hpres ab hcont hab hx w (by omega)
  set v : SL g → ℤ_[p] := κ.symm (Pi.single a 1) with hv
  let c : SL g → ℕ := fun i => (PadicInt.toZModPow (w + r) (v i)).val
  obtain ⟨f0, hf0a, hf0φ⟩ :=
    exists_map_eq_one_add_mk_sum_smul_generator (w := w) (n := w + r) (by omega) x ab hab hx c Finset.univ
  obtain ⟨h, hh⟩ := honto (v - ab f0)
  have hab0 : ab f0 = fun i => (c i : ℤ_[p]) := by
    rw [hf0a]; funext j; simp [Finset.sum_apply, Pi.single_apply]
  choose z hz using fun i => exists_sub_toZModPow_val_eq_pow_mul₂ (w + r) (v i)
  have hmem : h ∈ SurfaceMagnusStep p g w x (w + w) := by
    refine hdiv w le_rfl h ⟨fun i => (p : ℤ_[p]) ^ r * z i, ?_⟩
    rw [hh, hab0]; funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hz i, pow_add, mul_assoc]
  have hmem' : h ∈ SurfaceMagnusStep p g w x (w + r) := hanti (show w + r ≤ w + w by omega) hmem
  refine ⟨f0 * h, ?_, single_letter_mem_rankThreeSymbolSubgroup _ a 1, single_letter_mem_weightFiltration w a, ?_⟩
  · rw [hab, hh, add_sub_cancel, hv, LinearEquiv.apply_symm_apply]
  · intro φ hop hφx
    simp only [SurfaceMagnusStep, Subgroup.mem_iInf, MonoidHom.mem_ker] at hmem'
    rw [map_mul, Units.val_mul, hmem' φ hop hφx, Units.val_one, mul_one, hf0φ φ hφx]
    congr 2
    simp [wordCombToFreeAlgebra, freeAlgebraWord, s3back, padicIntRepresentative, c, v]

end MagnusRankThree
end PadicSections
