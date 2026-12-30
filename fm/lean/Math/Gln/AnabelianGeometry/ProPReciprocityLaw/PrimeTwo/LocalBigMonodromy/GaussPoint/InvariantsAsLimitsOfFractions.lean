import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaussPoint.GaloisActionOnCompletion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaussPoint.KummerCocycle

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Gauss
open Filter Topology Polynomial IntermediateField Forms.Rigidity.MochizukiProPIsomorphism
open AnabelianReciprocityLaw.DeRham (LocalGroup)

variable {p : ℕ} [Fact p.Prime] {K G : Type} [NormedField K] [Algebra (PadicAlgCl p) K] {t x : K} {ε : ℝ}

theorem norm_coeff_le (hv : IsGaussValuation (PadicAlgCl p) t (NormedField.toAbsoluteValue K)) (P : (PadicAlgCl p)[X])
    (i : ℕ) : ‖P.coeff i‖ ≤ ‖aeval t P‖ :=
  le_trans (by simp) ((AbsoluteValues.le_polynomialNorm one_pos P i).trans (GaussPoint.apply_aeval hv P).ge)

theorem exists_norm_coeff_eq (hv : IsGaussValuation (PadicAlgCl p) t (NormedField.toAbsoluteValue K))
    (P : (PadicAlgCl p)[X]) : ∃ i, ‖aeval t P‖ = ‖P.coeff i‖ :=
  (AbsoluteValues.exists_eq_polynomialNorm one_pos P).imp fun _ h =>
    (GaussPoint.apply_aeval hv P).trans (h.trans (by simp))

variable [NormedAlgebra ℚ_[p] K] [Group G] [TopologicalSpace G] [MulSemiringAction G K]

variable (p G t) in
structure IsGaussAction : Prop extends IsGaloisAction ℚ_[p]⟮t⟯ K G where
  isGauss : IsGaussValuation (PadicAlgCl p) t (NormedField.toAbsoluteValue K)

omit [Algebra (PadicAlgCl p) K] in
theorem isIntegral_root {n : ℕ} (h : x ^ p ^ n = t) : IsIntegral ℚ_[p]⟮t⟯ x :=
  .of_pow (NeZero.pos (p ^ n)) (by rw [h]; exact isIntegral_algebraMap (x := AdjoinSimple.gen ℚ_[p] t))

namespace IsGaussAction
variable (h : IsGaussAction p G t)
include h

theorem smul_t (g : G) : g • t = t := h.smul_algebraMap g (AdjoinSimple.gen _ t)

theorem smul_aeval (g : G) (Q : ℚ_[p][X]) : g • aeval t Q = aeval t Q := by
  simpa using h.smul_algebraMap g (aeval (AdjoinSimple.gen _ t) Q)

theorem ne_zero : t ≠ 0 := fun e => by simpa [e] using GaussPoint.apply_self h.isGauss

variable [IsScalarTower ℚ_[p] (PadicAlgCl p) K]

theorem exists_fraction (A : Subalgebra ℚ_[p] K) (ht : t ∈ A) (hA : ∀ a ∈ A, IsIntegral ℚ_[p]⟮t⟯ a)
    (hx : ∀ g : G, (∀ a ∈ A, g • a = a) → g • x = x) (hε : 0 < ε) :
    ∃ a ∈ A, ∃ (Q : ℚ_[p][X]) (i : ℕ), Q.coeff i = 1 ∧ ‖aeval t Q‖ = 1 ∧ ‖aeval t Q * x - a‖ ≤ ε := by
  have mem (Q : ℚ_[p][X]) : aeval t Q ∈ A := Algebra.adjoin_singleton_le ht (aeval_mem_adjoin_singleton _ t)
  obtain ⟨y, hy, near⟩ := Metric.mem_closure_iff.1 (h.mem_closure (S := A) hA hx) ε hε
  obtain ⟨Q, hQ, hy⟩ : ∃ Q : ℚ_[p][X], aeval t Q ≠ 0 ∧ aeval t Q * y ∈ A := by
    clear near
    induction hy using Algebra.adjoin_induction with
    | mem a ha => exact ⟨1, by simpa⟩
    | algebraMap a =>
      obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 a.2
      by_cases hQ : aeval t Q = 0
      · exact ⟨1, by simp [e, hQ]⟩
      · exact ⟨Q, hQ, by simp [e, mul_div_cancel₀ _ hQ, mem]⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨P, hP, ha⟩, Q, hQ, hb⟩ := ha, hb
      exact ⟨P * Q, by simp [hP, hQ], by
        convert add_mem (mul_mem (mem Q) ha) (mul_mem (mem P) hb) using 1; rw [map_mul]; ring⟩
    | mul a b _ _ ha hb =>
      obtain ⟨⟨P, hP, ha⟩, Q, hQ, hb⟩ := ha, hb
      exact ⟨P * Q, by simp [hP, hQ], by rw [map_mul, mul_mul_mul_comm]; exact mul_mem ha hb⟩
  obtain ⟨i, hi⟩ := exists_norm_coeff_eq h.isGauss (Q.map (algebraMap _ _))
  rw [aeval_map_algebraMap, coeff_map, norm_algebraMap'] at hi
  have h0 : Q.coeff i ≠ 0 := by rwa [← norm_pos_iff, ← hi, norm_pos_iff]
  have one : ‖aeval t ((Q.coeff i)⁻¹ • Q)‖ = 1 := by simp [_root_.norm_smul, hi, h0]
  refine ⟨aeval t ((Q.coeff i)⁻¹ • Q) * y, by simpa using A.smul_mem hy _, _, i, by simp [h0], one, ?_⟩
  simpa only [← mul_sub, norm_mul, one, one_mul, dist_eq_norm] using near.le

omit h in
theorem isIntegral_const (c : PadicAlgCl p) : IsIntegral ℚ_[p]⟮t⟯ (algebraMap _ K c) :=
  (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).algebraMap.tower_top

variable [SMulCommClass G ℚ_[p] K]

theorem exists_geometric_fraction (S : Set K) (ht : t ∈ S) (hS : ∀ a ∈ S, ∃ n, a ^ p ^ n = t)
    (hx : ∀ g : G, res p K g = 1 → (∀ a ∈ S, g • a = a) → g • x = x) (hε : 0 < ε) :
    ∃ a ∈ Algebra.adjoin (PadicAlgCl p) S, ∃ (Q : ℚ_[p][X]) (i : ℕ),
      Q.coeff i = 1 ∧ ‖aeval t Q‖ = 1 ∧ ‖aeval t Q * x - a‖ ≤ ε := by
  have subset := Algebra.subset_adjoin (R := PadicAlgCl p) (s := S)
  refine h.exists_fraction ((Algebra.adjoin (PadicAlgCl p) S).restrictScalars ℚ_[p]) (subset ht)
    (fun a (ha : a ∈ Algebra.adjoin (PadicAlgCl p) S) => ?_)
    (fun g hg => hx g (AlgEquiv.ext fun c => ?_) fun a ha => hg a (subset ha)) hε
  · exact Algebra.adjoin_induction (fun a ha => (hS a ha).elim fun _ => isIntegral_root) isIntegral_const
      (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) ha
  · exact (algebraMap _ K).injective ((smul_const g c).symm.trans (hg _ ((Algebra.adjoin (PadicAlgCl p) S).algebraMap_mem c)))

theorem exists_rational (hx : ∀ g : G, res p K g = 1 → g • x = x) (hε : 0 < ε) :
    ∃ (P : (PadicAlgCl p)[X]) (Q : ℚ_[p][X]) (i : ℕ),
      Q.coeff i = 1 ∧ ‖aeval t Q‖ = 1 ∧ ‖aeval t Q * x - aeval t P‖ ≤ ε := by
  obtain ⟨a, ha, near⟩ := h.exists_geometric_fraction {t} rfl (fun a ha => ⟨0, by simpa⟩) (fun g hg _ => hx g hg) hε
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ t ha
  exact ⟨P, near⟩

variable [IsTopologicalGroup G]

theorem continuous_res : Continuous (res p K : G → _) := by
  refine continuous_of_tendsto_nhds_one _ fun U hU => ?_
  obtain ⟨M, _, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  let b := Field.powerBasisOfFiniteOfSeparable ℚ_[p] M
  refine mem_map.2 <| ((h.isLocallyConstant (isIntegral_const b.gen.1)).eventually_eq 1).mono fun g hg => hM ?_
  rw [one_smul, smul_const] at hg
  exact AlgHom.congr_fun (b.algHom_ext (f := (res p K g).toAlgHom.comp M.val) (g := M.val) ((algebraMap _ K).injective hg))

omit [IsTopologicalGroup G] in
theorem exists_padic_near {c : PadicAlgCl p} (hc : ∀ g : G, res p K g c = c) (hε : 0 < ε) :
    ∃ a, ‖c - algebraMap ℚ_[p] _ a‖ ≤ ε := by
  have integral : Algebra.adjoin ℚ_[p] {t} ≤ (integralClosure ℚ_[p]⟮t⟯ K).restrictScalars ℚ_[p] :=
    Algebra.adjoin_singleton_le (isIntegral_root (p := p) (n := 0) (pow_one t))
  obtain ⟨a, ha, Q, i, hi, -, near⟩ := h.exists_fraction (x := algebraMap _ K c) (Algebra.adjoin ℚ_[p] {t})
    (Algebra.self_mem_adjoin_singleton ℚ_[p] t) (fun _ ha => integral ha) (fun g _ => by rw [smul_const, hc]) hε
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval ℚ_[p] t ha
  have := norm_coeff_le h.isGauss
    (Q.map (algebraMap ℚ_[p] (PadicAlgCl p)) * C c - P.map (algebraMap ℚ_[p] (PadicAlgCl p))) i
  simp only [coeff_sub, coeff_mul_C, coeff_map, hi, map_one, one_mul, map_sub, map_mul, aeval_map_algebraMap,
    aeval_C] at this
  exact ⟨_, this.trans near⟩

omit [IsTopologicalGroup G] in
theorem mem_range_of_fixed {c : PadicAlgCl p} (hc : ∀ g : G, res p K g c = c) :
    c ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p)) := by
  rw [← (algebraMap_isometry ℚ_[p] (PadicAlgCl p)).isClosedEmbedding.isClosed_range.closure_eq,
    Metric.mem_closure_range_iff]
  simp only [dist_eq_norm]
  exact fun ε hε => (h.exists_padic_near hc (half_pos hε)).imp fun _ ha => ha.trans_lt (half_lt_self hε)

variable [CompactSpace G]

theorem surjective_res : Function.Surjective (res p K : G → _) := by
  have bot : fixedField (res p K : G →* _).range = ⊥ :=
    eq_bot_iff.2 fun c hc => IntermediateField.mem_bot.2 (h.mem_range_of_fixed fun g => hc ⟨res p K g, g, rfl⟩)
  have e := InfiniteGalois.fixingSubgroup_fixedField
    ⟨(res p K : G →* _).range, (isCompact_range h.continuous_res).isClosed⟩
  simp only [bot, fixingSubgroup_bot] at e
  exact MonoidHom.range_eq_top.1 e.symm

theorem map_nhds : Filter.map (res p K : G → _) (𝓝 1) = 𝓝 1 := by
  simpa using (MonoidHom.isOpenMap_of_sigmaCompact _ h.surjective_res h.continuous_res).map_nhds_eq
    (h.continuous_res.continuousAt (x := 1))

end IsGaussAction
end MainClauses.AnabelianReciprocity.ProP.Two.Gauss
