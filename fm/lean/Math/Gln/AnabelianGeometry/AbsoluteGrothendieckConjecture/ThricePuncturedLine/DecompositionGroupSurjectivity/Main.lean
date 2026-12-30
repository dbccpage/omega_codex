import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.IndexPrimeInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.IndexPrimeSubgroups

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)

theorem on_main (l : ℕ) [Fact l.Prime] (hU : on_Uni l) : DecompositionGroupSurjects l := by
  intro hR N O hn hc hI hp hO
  have hg : ∀ (k : Type) [Field k] [CharZero k], CompactSpace (AbsGaloisGroup₂ k) := fun k _ _ => inferInstance
  have := hg ℚ
  refine on_top (on_Dcl O) hc fun V v1 v2 v3 => ?_
  obtain ⟨K, _, _, hK⟩ := on_K l
  obtain ⟨a, ha⟩ := hp V v1 v2 v3
  rw [← hK, ← Subgroup.index_comap] at ha
  by_contra hne
  have h1 : (Dec O ⊔ V).comap (on_r K) ≠ ⊤ := fun h => hne (top_le_iff.1 fun σ _ => by
    obtain ⟨τ, t1, t2⟩ := hU O (O.comap (σ : Kb ℚ →+* Kb ℚ)) hO (by
      rw [ValuationSubring.mem_nonunits_iff_or] at hO ⊢
      refine hO.imp_right fun h2 h3 => h2 ?_
      simpa using h3)
    rw [← hK] at t1
    obtain ⟨φ, rfl⟩ := t1
    have h2 : on_r K φ ∈ Dec O ⊔ V := by
      have h3 : φ ∈ (Dec O ⊔ V).comap (on_r K) := by rw [h]; trivial
      exact h3
    have h3 : σ * on_r K φ ∈ Dec O ⊔ V := Subgroup.mem_sup_left t2
    exact (Subgroup.mul_mem_cancel_right _ h2).1 h3)
  have hle : V.comap (on_r K) ≤ (Dec O ⊔ V).comap (on_r K) := Subgroup.comap_mono le_sup_right
  obtain ⟨M, m1, m2, m3⟩ := exists_normal_index_prime_of_index_prime_pow ha hle h1
  obtain ⟨q, O', φ, hq, hq', hφ, hφ'⟩ := exists_inertia_not_mem_of_index_prime hR K M m1
    (Subgroup.isOpen_mono (hle.trans m2) (v2.preimage (on_r_cont K))) m3
  by_cases hql : q = l
  · subst hql
    obtain ⟨τ, t1, t2⟩ := hU O O' hO hq'
    rw [← hK] at t1
    obtain ⟨ψ, rfl⟩ := t1
    have h2 : on_r K (ψ⁻¹ * φ * ψ) ∈ Dec O := fun z => by
      rw [t2 z, hφ'.1, t2 (on_r K (ψ⁻¹ * φ * ψ) z)]
      have e : on_r K ψ (on_r K (ψ⁻¹ * φ * ψ) z) = on_r K φ (on_r K ψ z) := ψ.apply_symm_apply _
      rw [e]
    have h3 := m1.conj_mem _ (m2 (Subgroup.mem_sup_left h2)) ψ
    exact hφ (by simpa [mul_assoc] using h3)
  · exact hφ (m2 (hle (v3 (hI q O' hq hql hq' hφ'))))

end AbsoluteGrothendieck.ThricePuncturedLine
