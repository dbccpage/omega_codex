import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.CharacterCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups

namespace AbsoluteGrothendieck.UniformWeights.TensorInduction₃
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def translateFinsetZMod (c : ZMod p) (S : Finset (ZMod p)) : Finset (ZMod p) := S.map (Equiv.addRight c).toEmbedding

theorem mem_translateFinsetZMod (c a : ZMod p) (S : Finset (ZMod p)) : a ∈ translateFinsetZMod c S ↔ a - c ∈ S := by
  simp only [translateFinsetZMod, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro h; exact ⟨a - c, h, by ring⟩

theorem card_translateFinsetZMod (c : ZMod p) (S : Finset (ZMod p)) : (translateFinsetZMod c S).card = S.card := Finset.card_map _

theorem translateFinsetZMod_zero (S : Finset (ZMod p)) : translateFinsetZMod 0 S = S := by
  ext a; rw [mem_translateFinsetZMod, sub_zero]

theorem translateFinsetZMod_translateFinsetZMod (c d : ZMod p) (S : Finset (ZMod p)) : translateFinsetZMod c (translateFinsetZMod d S) = translateFinsetZMod (d + c) S := by
  ext a; rw [mem_translateFinsetZMod, mem_translateFinsetZMod, mem_translateFinsetZMod, sub_sub, add_comm c d]

theorem sum_range_natCast_eq_sum_zmod {M : Type} [AddCommMonoid M] (f : ZMod p → M) :
    ∑ t ∈ Finset.range p, f (t : ZMod p) = ∑ c : ZMod p, f c := by
  refine Finset.sum_bij' (fun t _ => (t : ZMod p)) (fun c _ => c.val) (by simp) ?_ ?_ ?_ (by simp)
  · intro c _; simpa using ZMod.val_lt c
  · intro t ht; rw [Finset.mem_range] at ht; exact ZMod.val_cast_of_lt ht
  · intro c _; exact ZMod.natCast_zmod_val c

theorem sum_powersetCard_filter_translateFinsetZMod {M : Type} [AddCommMonoid M] (j : ℕ) (f : Finset (ZMod p) → M) (c : ZMod p) :
    ∑ S ∈ (Finset.powersetCard j Finset.univ).filter (fun S => 0 ∈ S), f (translateFinsetZMod c S) =
      ∑ S ∈ (Finset.powersetCard j Finset.univ).filter (fun S => c ∈ S), f S := by
  refine Finset.sum_bij' (fun S _ => translateFinsetZMod c S) (fun S _ => translateFinsetZMod (-c) S) ?_ ?_ ?_ ?_ (by simp)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    exact ⟨by rw [card_translateFinsetZMod, hS.1], by rw [mem_translateFinsetZMod, sub_self]; exact hS.2⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    exact ⟨by rw [card_translateFinsetZMod, hS.1], by rw [mem_translateFinsetZMod, sub_neg_eq_add, zero_add]; exact hS.2⟩
  · intro S _; rw [translateFinsetZMod_translateFinsetZMod, add_neg_cancel, translateFinsetZMod_zero]
  · intro S _; rw [translateFinsetZMod_translateFinsetZMod, neg_add_cancel, translateFinsetZMod_zero]

theorem sum_sum_powersetCard_filter_mem_eq_nsmul {M : Type} [AddCommMonoid M] (j : ℕ) (f : Finset (ZMod p) → M) :
    ∑ c : ZMod p, ∑ S ∈ (Finset.powersetCard j Finset.univ).filter (fun S => c ∈ S), f S =
      ∑ S ∈ Finset.powersetCard j Finset.univ, j • f S := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS.2]

variable {G : Type} [Group G] {U : Subgroup G}

theorem hasE_of {M : Type} [AddCommGroup M] [Module (ZMod p) M] (F : normalisedCyclicCharacter p G U)
    (ρ : Representation (ZMod p) G M) (j : ℕ) (hj0 : 0 < j) (hjp : j < p)
    (P : Finset (ZMod p) → Module.End (ZMod p) M)
    (h1 : ∀ (g : G) (S : Finset (ZMod p)), S.card = j → ρ g * P S = P (translateFinsetZMod (F.χ g) S) * ρ g)
    (h2 : ∑ S ∈ Finset.powersetCard j Finset.univ, P S = 1) : IdIsNormOfEndomorphism p U F.x ρ := by
  have hj : (j : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hj0 h) (by omega)
  have hc : ∀ (g : G) (S : Finset (ZMod p)), S.card = j →
      ρ g * P S * ρ g⁻¹ = P (translateFinsetZMod (F.χ g) S) := by
    intro g S hS
    rw [h1 g S hS, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  let Sj := (Finset.powersetCard j (Finset.univ : Finset (ZMod p))).filter (fun S => 0 ∈ S)
  have hSj : ∀ S ∈ Sj, S.card = j := by
    intro S hS
    simp only [Sj, Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact hS.1.2
  refine ⟨(j : ZMod p)⁻¹ • ∑ S ∈ Sj, P S, ?_, ?_⟩
  · intro u hu
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [h1 u S (hSj S hS), χ_U F u hu, translateFinsetZMod_zero]
  · have e1 : ∀ t : ℕ, ρ (F.x ^ t) * ((j : ZMod p)⁻¹ • ∑ S ∈ Sj, P S) * ρ (F.x ^ t)⁻¹ =
        (j : ZMod p)⁻¹ • ∑ S ∈ Sj, P (translateFinsetZMod (t : ZMod p) S) := by
      intro t
      rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [hc _ S (hSj S hS), cyclicCharacter_pow_generator]
    rw [Finset.sum_congr rfl fun t _ => e1 t, ← Finset.smul_sum,
      sum_range_natCast_eq_sum_zmod (fun c => ∑ S ∈ Sj, P (translateFinsetZMod c S))]
    simp only [Sj, sum_powersetCard_filter_translateFinsetZMod]
    rw [sum_sum_powersetCard_filter_mem_eq_nsmul, ← Finset.smul_sum, h2, ← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul,
      inv_mul_cancel₀ hj, one_smul]

end
end AbsoluteGrothendieck.UniformWeights.TensorInduction₃
