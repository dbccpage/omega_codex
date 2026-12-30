import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenSkewSymmetry
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

namespace ArtinSoluble.MatRep.Lined
open Matrix Lines Charts
open scoped symmDiff

variable {p : ℕ} [Fact p.Prime] {A κ ι ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] [Fintype ν]
  [DecidableEq ν] {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ} {S Z : Set (Place p)}
  {Q : ι → Marked p} {ℓ e : ι → ν → κ}

theorem exists_relaxed (h : ρ.Lined A E S Z Q ℓ) (hr : ∀ z ∈ Z, localInv ρ.lin z = ⊥) (I : Finset ι) (i : ι) :
    ∃ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, k ∉ LinearMap.range (cobd ρ.lin) ∧
      ∀ j ≠ i, sf K Q ℓ k (sel I j) = 0 := by
  by_contra hn
  refine (h.form_ne_zero_iff hr (fun j => if j ≠ i ∧ j ∈ I then 1 else 0)
    fun j => if j ≠ i ∧ j ∉ I then 1 else 0).2 (fun k hk h0 => ?_) (Finset.sum_eq_zero fun J _ => ?_)
  · by_contra hc
    refine hn ⟨k, hk, hc, fun j hj => ?_⟩
    by_cases hI : j ∈ I <;> simpa [sel, hj, hI] using h0 j
  · by_cases hi : i ∈ J
    · rw [Finset.prod_eq_zero hi] <;> simp
    · rw [Finset.prod_eq_zero (Finset.mem_compl.2 hi)] <;> simp

theorem exchange (h : ρ.Lined A E S Z Q ℓ) (he : ρ.IsDualLines A Q ℓ e) {I : Finset ι} {i q : ι} (hiq : i ≠ q)
    (hq : q ∉ I) (hI : ρ.galVec A S Z Q ℓ (sel I) ≠ 0) (h0 : ρ.galVec A S Z Q ℓ (sel (I ∆ {i})) = 0)
    (h1 : ∃ v ∈ ρ.lineSpace A S Z Q ℓ, (∀ j ≠ i, v (sel I j) = 0) ∧ v (.inr q) ≠ 0)
    (h2 : ∃ v ∈ (ρ.tate A).lineSpace A S (S \ Z) Q e, (∀ j ≠ i, v (sel I j) = 0) ∧ v (.inr q) ≠ 0) :
    ρ.galVec A S Z Q ℓ (sel (I ∆ {i, q})) ≠ 0 := by
  obtain ⟨G, hG, hw⟩ := h.exists_chart hI.isUnit
  have hm (J) : ρ.galVec A S Z Q ℓ (sel (I ∆ J)) = ρ.galVec A S Z Q ℓ (sel I) * pminor G J := by
    rw [← pluckerVector₂_frame_symmDiff I]; exact congrFun hw _
  have hii : G i i = 0 := by simpa [hm, hI] using h0
  have hqi : G q i ≠ 0 := fun hz => by
    obtain ⟨v, hv, hs, hf⟩ := h1
    have := mem_graph'.1 (hG ▸ hv) q
    rw [Fintype.sum_eq_single i fun j hj => by rw [hs j hj, mul_zero]] at this
    exact hf (by simpa [complementCoordinate, hq, hz] using this)
  have hiq' : G i q ≠ 0 := fun hz => by
    obtain ⟨v, hv, hs, hf⟩ := h2
    have := h.reciprocity he (by simp) (hG ▸ frame_mulVec_mem I G (Pi.single q 1)) hv
    rw [Fintype.sum_eq_single q] at this
    · have h3 : v (.inl q) = 0 := by simpa [sel, hq] using hs q hiq.symm
      exact hf (by simpa [frame, hq, h3] using this)
    · intro j hj
      obtain rfl | hji := eq_or_ne j i
      · simp [frame, hz, hj]
      · have h3 := hs j hji
        by_cases hjI : j ∈ I <;> simp only [sel, hjI, if_true, if_false] at h3 <;> simp [frame, hjI, hj, h3]
  rw [hm, principalMinor_eq_det_submatrix G ![i, q] (by rw [← List.nodup_ofFn]; simpa) (by simp [eq_comm]), det_fin_two]
  simp [hI, hii, hqi, hiq']

end ArtinSoluble.MatRep.Lined
