import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.CuspidalFields
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Limits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Purity₂.Mod
open Fam LimitFormBaseChange
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {π π₁ π₂ : ℕ → Z.Form} {f : ℕ} {L N : Subgroup (𝔾 p)} {O : Coef p}

namespace IsCuspidalGenericField
variable [IsIso D.B] (h : IsLim D.B D.basic D.K π D.pR O)
include h

theorem mono (k : IsCuspidalGenericField D π f N) (le : N ≤ L) (r : Reach D.K.toSubgroup L) : IsCuspidalGenericField D π f L :=
  have o := Subgroup.isOpen_mono le k.isOpen
  ⟨o, r, relIndex_eq_prime_pow_of_le le k.relIndexEqPow, k.cusp.elim fun _ u => u.exists_mid (L := ⟨N, k.isOpen⟩) (M := ⟨L, o⟩) h k.reach le r,
    fun w a g b c => (k.keeps w a g b c).imp fun _ k => ⟨k.1, k.2.1, le k.2.2⟩⟩

theorem ext (gen : Generic D.B D.basic D.K π f) (k : IsCuspidalGenericField D π f L) :
    ∃ ρ : Place p → Fin p × Fin p → 𝔾 p → ZMod p, (∀ w i, ∀ a ∈ w.D ⊓ L, ∀ b ∈ w.D ⊓ L, ρ w i (a * b) = ρ w i a + ρ w i b) ∧
    ∀ N : Subgroup (𝔾 p), IsOpen (N : Set (𝔾 p)) → Galois N L → (∃ n, N.relIndex L = p ^ n) → (∃ v ∈ pPlaces p, NonSplit N L v) →
      (∀ u ∈ pPlaces p, ∃ w, u ∈ orb L w ∧ ∀ i, ∀ g ∈ w.D ⊓ L, ∃ x ∈ w.D, x ∈ N ∧ ρ w i x = ρ w i g) → IsCuspidalGenericField D π f N := by
  obtain ⟨L, rfl⟩ : ∃ M : LimitField p, M.toSubgroup = L := ⟨⟨L, k.isOpen⟩, rfl⟩
  have le := k.reach.le
  have := D.isOver (le.trans D.K_le_kF)
  choose ρ hom test using RamificationTests.exists_homs_detecting_total_ramification ((cen D.B D.K π).toMonoidHom.comp (Subgroup.inclusion le)) <|
    let ⟨n, n0, e⟩ := LimitFieldTwists.exists_pow h.isFix_cen.fin
    ((LimitFieldTwists.finite_roots n0).preimage Units.val_injective.injOn).subset (Set.range_subset_iff.2 fun _ => e _)
  refine ⟨ρ, hom, fun N o gal pg ⟨v, hv, ns⟩ H => ?_⟩
  replace test (u hu) := test _ N o gal pg (H u hu).choose_spec.2 u (H u hu).choose_spec.1
  have r := WreathDefect.reach_of_pow hp.1 gal pg le_rfl gal.1
  refine ⟨o, k.reach.trans r, ?_, ?_, fun w a g b c => ?_⟩
  · obtain ⟨a, ea⟩ := k.relIndexEqPow
    obtain ⟨_, e⟩ := pg
    have : (N.subgroupOf L).Normal := ⟨fun x h g => gal.2 g g.2 x h⟩
    have dv := (N.subgroupOf L).relIndex_dvd_index_of_normal ((L.toSubgroup ⊓ D.Kω).subgroupOf L)
    rw [Subgroup.relIndex_subgroupOf inf_le_left] at dv
    obtain ⟨b, -, eb⟩ := (Nat.dvd_prime_pow hp.1).1 (dv.trans e.dvd)
    exact ⟨b + a, by rw [pow_add, ← ea, ← eb, Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left gal.1]⟩
  · obtain ⟨π₁, u⟩ := k.cusp
    refine (exists_up (L := ⟨N, o⟩) (u.isLim h k.reach) r (by have := D.B.seven_le; have := D.N_eq; omega) (u.generic h k.reach gen k.keeps) hv
      fun g m => ?_).imp fun _ => up_trans u
    obtain ⟨n, hn, e⟩ := ns g⁻¹ (inv_mem m)
    obtain ⟨j, a, -, b⟩ := test v hv (g * n) (Place.mem_D.2 (by simp [mul_smul, e])) (mul_mem m (gal.1 hn))
    exact ⟨j, a, (N.mul_mem_cancel_right hn).1 (by rwa [mul_assoc])⟩
  · obtain ⟨j, i, e, m⟩ := k.keeps w a g b c
    obtain ⟨j', i', e', m⟩ := test w a _ (mul_mem (w.I_le_D i) (pow_mem b f)) m
    exact ⟨Subgroup.inclusion le j' * j, w.I.mul_mem i' i, by rw [map_mul, e, mul_one]; exact e', by rwa [← mul_assoc] at m⟩

end IsCuspidalGenericField
end ArtinSoluble.L.Purity₂.Mod
