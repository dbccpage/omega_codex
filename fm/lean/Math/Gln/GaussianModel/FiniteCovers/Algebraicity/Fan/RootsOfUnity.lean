import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Main
import Gln.GaussianModel.Foundations.Motives.EllipticExample.CyclotomicCharacter

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Real
variable {n p q : ℕ} {σ : GalQ}

def cyc (n : ℕ) : GalQ →* (ZMod (2 ^ n))ˣ :=
  (Units.map (PadicInt.toZModPow n).toMonoidHom).comp ((cyclotomicCharacter Qbar 2).comp (MulSemiringAction.toRingAut GalQ Qbar))

theorem val_cyc (σ : GalQ) : (cyc n σ : ZMod (2 ^ n)) = PadicInt.toZModPow n (cyclotomicCharacter Qbar 2 σ.toRingEquiv).1 := rfl

theorem isOpen_ker_cyc (n) : IsOpen ((cyc n).ker : Set GalQ) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  filter_upwards [(Units.continuous_val.comp (cyclotomicCharacter.continuous 2 ℚ Qbar)).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds _ (zpow_pos two_pos (-n : ℤ)))] with σ h
  rw [Set.mem_preimage, mem_closedBall_iff_norm] at h
  have := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ n).1 h
  rw [← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff] at this
  exact Units.ext (this.trans (by simp only [Function.comp, map_one, Units.val_one]))

theorem inertia_le_ker (hp : p.Prime) (ne : p ≠ 2) : inertia p ≤ (cyc n).ker :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun σ ⟨𝔭, _, m, h⟩ => Units.ext <| by
    rw [val_cyc, Example.cyclotomic_eq 2 (n := 1) hp ne m (by simpa using h)]
    simp) (Subgroup.isClosed_of_isOpen _ (isOpen_ker_cyc n))

theorem cyc_frob (hp : p.Prime) (ne : p ≠ 2) (h : IsFrobMod p σ) : (cyc n σ : ZMod (2 ^ n)) = p := by
  obtain ⟨τ, ⟨𝔭, _, m, h⟩, i⟩ := h
  have : cyc n (τ⁻¹ * σ) = 1 := inertia_le_ker hp ne i
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  rw [← this, val_cyc, Example.cyclotomic_eq 2 hp ne m h, map_natCast]

theorem tame_ker {j : ℝ} (l : n + 2 ≤ j) : SlidingFunctions.Tame j (cyc n).ker := by
  obtain ⟨_, g, e⟩ := GalQ.fixedField_spec _ (isOpen_ker_cyc n)
  have n0 := n.cast_nonneg (α := ℝ)
  refine ⟨_, ‹_›, g, e, (genus_le _ {2} fun p m h => e.symm ▸ inertia_le_ker h (by simpa using m)).trans ?_,
    fun p h => inertia_le_ker p.2 fun e => by rw [e] at h; push_cast at h; linarith⟩
  have le : (cyc n).ker.index ≤ 2 ^ n := by
    rw [Subgroup.index_ker]
    exact (Nat.card_le_card_of_injective _ (Units.val_injective.comp Subtype.val_injective)).trans (Nat.card_zmod _).le
  have := log_le_log (x := (cyc n).ker.index) (y := 2 ^ n) (mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (mod_cast le)
  rw [log_pow] at this
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, e, Finset.sum_singleton, Nat.cast_ofNat]
  nlinarith [log_two_lt_d9]

end FiniteCoverTheory.DivisibilityMarkings.Fan
