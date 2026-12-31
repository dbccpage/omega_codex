import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.CompactFamilies
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.AtInfinity
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.UltralimitDefect

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule NumberField IsDedekindDomain
  Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K] {ε n κ ρ : Type} [Fintype ε] [Fintype n] [Fintype κ]
  [Fintype ρ]

variable (K) in
structure Trial : Type 1 where
  ρ : Type
  κ : Type
  [fintypeRows : Fintype ρ]
  [fintypeColumns : Fintype κ]
  v : Matrix ρ κ (𝓞 K)
  onto : v.mulVec.Surjective
  p : κ → ProfileWithHeight
  P : Finset (HeightOneSpectrum (𝓞 K))

attribute [instance] Trial.fintypeRows Trial.fintypeColumns

theorem Family.Tame.exists_twists [Nonempty ρ] [Nonempty n] {X : Family K} (tame : X.Tame)
    {M : Matrix ρ κ (𝓞 K)} {e : Matrix n κ (𝓞 K)} (h : (fromRows M e).mulVec.Surjective)
    (eq : card ρ + card n = card κ) (p : κ → ProfileWithHeight) (P₀) :
    ∃ Q R : Family K,
      (∀ τ, card ρ * Q.coord τ + card n * R.coord τ ≤ (card ρ + card n) * X.coord τ) ∧
      (∀ t : Trial K, ∀ B : ℝ,
        (∀ P ℓ, X.defect P (twistRows (0 : Matrix Empty κ (𝓞 K)) M t.v) ℓ ≤ B) →
        card ρ * Q.defect t.P t.v t.p ≤ B - card t.ρ * X.defect P₀ M p) ∧
      ∀ t : Trial K, ∀ B : ℝ, (∀ P ℓ, X.defect P (twistRows M e t.v) ℓ ≤ B) →
        card n * R.defect t.P t.v t.p ≤ B - (card t.κ - card t.ρ) * X.defect P₀ M p := by
  have hM := surjective_of_fromRows_left h
  let 𝒰 : Ultrafilter ℝ≥0 := .of atTop
  obtain ⟨Q, nuQ, JQ, ΔQ, hQ⟩ :=
    tame.exists_twist (surjective_fromRows_empty hM) p 𝒰 (Ultrafilter.of_le _)
  obtain ⟨R, nuR, JR, ΔR, hR⟩ := tame.exists_twist h p 𝒰 (Ultrafilter.of_le _)
  have map (O : Type) [CommRing O] [Algebra (𝓞 K) O] :
      (fromRows (M.mapAlgebraMap O) (e.mapAlgebraMap O)).mulVec.Surjective := by
    simpa only [fromRows_map] using mulVec_surjective_map (algebraMap _ O) h
  have zero (O : Type) [CommRing O] [Algebra (𝓞 K) O] :
      (0 : Matrix Empty κ (𝓞 K)).mapAlgebraMap O = 0 := Subsingleton.elim ..
  refine ⟨Q, R, fun τ => ?_, fun t B hB => ?_, fun t B hB => ?_⟩
  · rcases τ with _ | ⟨v, hv, q⟩ | ⟨𝔭, v, hv, q⟩
    · simp only [Family.coord, nuQ, nuR]
      exact (add_mul ..).ge
    · refine le_of_tendsto' (((JQ hv q).const_mul _).add ((JR hv q).const_mul _)) fun T => ?_
      rw [zero]
      exact twistDegree_add_le X.thin.toIsConvexDegree (map K) eq _ hv q
    · refine le_of_tendsto' (((ΔQ 𝔭 hv q).const_mul _).add ((ΔR 𝔭 hv q).const_mul _)) fun T => ?_
      rw [zero]
      exact twistDegree_add_le (X.convex 𝔭) (map _) eq _ hv q
  · have := hQ t.onto B hB P₀ t.P t.p
    rwa [X.defect_fromRows_empty _ hM, X.defect_eq_zero P₀ (v := (0 : Matrix Empty κ (𝓞 K)))
      (Function.surjective_to_subsingleton _) (.inl Fintype.card_empty), mul_zero, sub_zero] at this
  · have := hR t.onto B hB P₀ t.P t.p
    rwa [X.defect_eq_zero P₀ h (.inr (by simpa using eq)), mul_zero, sub_zero] at this

variable (K) in
theorem repair : Repair K := by
  classical
  intro X₀ ⟨C₀, hC₀⟩ F c hc
  have le (t : Trial K) : (card t.ρ : ℝ) ≤ card t.κ := mod_cast card_le_of_surjective t.onto
  have key := repair_abstract (fun X : Family K => -∑ τ ∈ F, c τ * X.coord τ)
    (fun X (t : Trial K) => X.defect t.P t.v t.p) (fun t => card t.ρ)
    (fun t => card t.κ - card t.ρ) (fun t => size t.v) (fun t => HasUnitColumns t.v)
    (fun t => Nat.cast_nonneg _) (fun t => sub_nonneg.2 (le t))
    (fun t => sum_log_rowNorm_nonneg t.onto) ?_ ?_ ?_ X₀ (l := C₀) (C := C₀)
    (fun t => (hC₀ t.P t.onto t.p).trans_eq (by ring))
  · obtain ⟨Y, hY, good⟩ := key
    exact ⟨Y, fun P ρ κ _ _ _ u p => good ⟨ρ, κ ⊕ ρ, _, u.bordered_mulVec_surjective, p, P⟩
      (hasUnitColumns_bordered u), neg_le_neg_iff.1 hY⟩
  · refine fun X t _ h => (X.defect_eq_zero _ t.onto (h.imp ?_ ?_) _).le
    · exact fun h => mod_cast h
    · exact fun h => mod_cast (sub_eq_zero.1 h).symm
  · intro 𝒰 X
    have := Family.compactSpace (K := K)
    obtain ⟨Y, -, hY⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map X) (by simp)
    have coord (τ) : Continuous fun X : Family K => X.coord τ :=
      Family.continuous_coord_apply τ
    refine ⟨Y, (Continuous.tendsto (f := fun X : Family K => -∑ τ ∈ F, c τ * X.coord τ)
      (by fun_prop) Y).comp hY, fun t => ?_⟩
    exact ((Family.continuous_defect t.P t.onto t.p).tendsto Y).comp hY
  · intro X l C bound m test hρ hr
    have tame : X.Tame := by
      refine ⟨|l| + |C|, fun P ρ κ _ _ v hv p => (bound ⟨ρ, κ, v, hv, p, P⟩).trans ?_⟩
      have h₁ := le ⟨ρ, κ, v, hv, p, P⟩
      have h₂ : (0 : ℝ) ≤ card ρ := Nat.cast_nonneg _
      simp only at h₁ ⊢
      nlinarith [le_abs_self l, le_abs_self C, abs_nonneg l, abs_nonneg C,
        mul_nonneg (sub_nonneg.2 (le_abs_self l)) h₂, mul_nonneg (abs_nonneg C) h₂,
        mul_nonneg (sub_nonneg.2 (le_abs_self C)) (sub_nonneg.2 h₁),
        mul_nonneg (abs_nonneg l) (sub_nonneg.2 h₁)]
    obtain ⟨σ, _, s, onto, eq⟩ := test.exists_selection
    have corank : (card m.κ : ℝ) - card m.ρ = card σ := by simp [← eq]
    simp only [corank] at hr ⊢
    have : Nonempty m.ρ := Fintype.card_pos_iff.1 (mod_cast hρ)
    have : Nonempty σ := Fintype.card_pos_iff.1 (mod_cast hr)
    obtain ⟨Q, R, mean, hQ, hR⟩ := tame.exists_twists onto eq m.p m.P
    refine ⟨Q, R, ?_, fun α a hα ha t ht => ?_, fun t => ?_⟩
    · have := Finset.sum_le_sum fun τ (_ : τ ∈ F) => mul_le_mul_of_nonneg_left (mean τ) (hc τ)
      simp only [mul_add, mul_left_comm (c _), Finset.sum_add_distrib, ← Finset.mul_sum] at this
      linarith
    · have empty := surjective_fromRows_empty m.onto
      have sz : size (twistRows (0 : Matrix Empty m.κ (𝓞 K)) m.v t.v) ≤
          card t.ρ * size m.v + card m.ρ * size t.v := by
        simpa [size] using sum_log_rowNorm_twistRows_le empty t.onto
      have := hQ t (α * (card t.ρ * size m.v + card m.ρ * size t.v) + a * (card m.ρ * card t.ρ))
        fun P ℓ => by
          have := ha ⟨_, _, _, surjective_twistRows empty t.onto, ℓ, P⟩ (test.twistRows ht)
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_empty, zero_mul, zero_add,
            Nat.cast_mul] at this
          linarith [mul_le_mul_of_nonneg_left sz hα]
      refine le_of_mul_le_mul_left (this.trans_eq ?_) hρ
      field_simp
      ring
    · have sz : size (twistRows m.v (selectionMatrix (𝓞 K) s) t.v) ≤
          card t.κ * size m.v + card σ * size t.v := by
        simpa [size, sum_log_rowNorm_selectionMatrix] using sum_log_rowNorm_twistRows_le onto t.onto
      have := hR t (card t.κ * size m.v + card σ * size t.v +
          l * (card m.ρ * card t.κ + card σ * card t.ρ) + C * (card σ * (card t.κ - card t.ρ)))
        fun P ℓ => by
          have := bound ⟨_, _, _, surjective_twistRows onto t.onto, ℓ, P⟩
          simp only [Fintype.card_sum, Fintype.card_prod, ← eq, Nat.cast_mul, Nat.cast_add] at this
          linarith
      refine le_of_mul_le_mul_left (this.trans_eq ?_) hr
      field_simp
      ring

end ExactProducts
