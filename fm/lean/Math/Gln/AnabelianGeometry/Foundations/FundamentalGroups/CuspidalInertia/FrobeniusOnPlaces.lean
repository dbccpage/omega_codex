import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.VanishingAlgebra

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem frobenius_symm_maps_constants (hk : IsAlgClosed k) (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S)
    (hF : twFrob Q ph) (c : k) :
    ∃ c' : k, ph.symm (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c') := by
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · exfalso
      have := hF.2.2.2.1 0
      rw [h, pow_zero, map_zero, map_zero, map_zero] at this
      exact zero_ne_one this
    · exact h
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
  refine ⟨c', ?_⟩
  rw [RingEquiv.symm_apply_eq, hF.2.2.2.1 c', ← map_pow, ← map_pow, hc']

def frobeniusImagePlace (ph : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ c : k, ∃ c' : k,
      ph.symm (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap ph.symm.toRingHom, by
    refine ⟨fun hW => W.2.1 ?_, fun c => ?_⟩
    · rw [eq_top_iff]
      intro a _
      have h1 : ph a ∈ W.1.comap ph.symm.toRingHom := by rw [hW]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1
    · rw [ValuationSubring.mem_comap]
      obtain ⟨c', hc'⟩ := h c
      show ph.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1
      rw [hc']
      exact W.2.2 c'⟩

theorem mem_twStab_frobeniusImagePlace (ph : twT k L A l S ≃+* twT k L A l S) h (W : towerPlace k L A l S)
    (g g' : towerGaloisGroup₂ k L A l S) (hc : twIsConj ph g g') (hg : g ∈ twStab W) :
    g' ∈ twStab (frobeniusImagePlace ph h W) := by
  intro a
  show ph.symm (g' a) ∈ W.1 ↔ ph.symm a ∈ W.1
  rw [hc a, RingEquiv.symm_apply_apply]
  exact hg _

def unramifiedCharSubgroup₂ (H : Subgroup (towerGaloisGroup₂ k L A l S)) (n : ℕ) :
    Subgroup (H →* Multiplicative (ZMod n)) where
  carrier := {ch | IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch}
  one_mem' := ⟨by rw [MonoidHom.ker_one]; exact isOpen_univ, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, hua⟩ ⟨hb, hub⟩
    refine ⟨?_, fun W g hg => ?_⟩
    · have hle : a.ker ⊓ b.ker ≤ (a * b).ker := by
        rintro g ⟨h1, h2⟩
        rw [MonoidHom.mem_ker] at *
        rw [MonoidHom.mul_apply, h1, h2, mul_one]
      exact Subgroup.isOpen_mono hle (ha.inter hb)
    · rw [MonoidHom.mul_apply, hua W g hg, hub W g hg, mul_one]
  inv_mem' := by
    rintro a ⟨ha, hua⟩
    refine ⟨?_, fun W g hg => ?_⟩
    · have e : (a⁻¹).ker = a.ker := by
        ext g; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
      rw [e]; exact ha
    · rw [MonoidHom.inv_apply, hua W g hg, inv_one]

end G
end PadicSections

end
