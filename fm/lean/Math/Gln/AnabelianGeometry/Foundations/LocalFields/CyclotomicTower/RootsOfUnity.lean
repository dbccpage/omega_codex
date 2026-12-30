import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Embeddings
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_E_cop {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) (n : ℕ) (hn : 0 < n) :
    (PadicInt.toZModPow n (u : ℤ_[l])).val.Coprime l := by
  let c : (ZMod (l ^ n))ˣ := Units.map (PadicInt.toZModPow n : ℤ_[l] →+* ZMod (l ^ n)).toMonoidHom u
  have h := ZMod.val_coe_unit_coprime c
  exact Nat.Coprime.coprime_dvd_right (dvd_pow_self l hn.ne') h

theorem G1_E_mod {l : ℕ} [Fact l.Prime] (u : ℤ_[l]) {m n : ℕ} (h : m ≤ n) :
    (PadicInt.toZModPow n u).val % l ^ m = (PadicInt.toZModPow m u).val := by
  have e := congrArg (fun f : ℤ_[l] →+* ZMod (l ^ m) => f u) (PadicInt.zmod_cast_comp_toZModPow m n h)
  simp only [RingHom.comp_apply, ZMod.castHom_apply] at e
  rw [← ZMod.val_natCast, ZMod.natCast_val, e]

theorem G1_E_pow {l : ℕ} [Fact l.Prime] (u : ℤ_[l]) {m n : ℕ} (h : m ≤ n) {w : ℂ_[l]}
    (hw : w ^ l ^ m = 1) : w ^ (PadicInt.toZModPow n u).val = w ^ (PadicInt.toZModPow m u).val := by
  rw [← G1_E_mod u h]
  conv_lhs => rw [← Nat.div_add_mod (PadicInt.toZModPow n u).val (l ^ m), pow_add, pow_mul, hw, one_pow, one_mul]

theorem G1_E_mono {l : ℕ} [Fact l.Prime] {m n : ℕ} (h : m ≤ n) : PadicCyclotomicLayer l m ≤ PadicCyclotomicLayer l n := by
  apply IntermediateField.adjoin.mono
  intro w hw
  obtain ⟨k, hk⟩ := pow_dvd_pow l h
  show w ^ l ^ n = 1
  rw [hk, pow_mul, show w ^ l ^ m = 1 from hw, one_pow]

theorem mem_cyclotomicLayer_of_pow_eq_one {l : ℕ} [Fact l.Prime] {n : ℕ} {w : ℂ_[l]} (hw : w ^ l ^ n = 1) :
    w ∈ PadicCyclotomicLayer l n := IntermediateField.subset_adjoin _ _ hw

end PadicSections.G.SectionDatumSenTheory
