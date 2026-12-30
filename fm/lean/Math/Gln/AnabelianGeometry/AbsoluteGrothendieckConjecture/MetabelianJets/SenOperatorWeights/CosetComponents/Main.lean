import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.FractionFieldNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Statements

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Comp
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}

theorem holomorphicBound_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (F : ι → PS m CC) {K : ℝ}
    (hF : ∀ x ∈ s, HLe β r (F x) K) : HLe β r (∑ x ∈ s, F x) K :=
  Finset.sum_induction F (fun f => HLe β r f K) (fun _ _ h1 h2 => by simpa using HLe_add hr h1 h2)
    HLe_zero hF

def boundedHolomorphicSubmodule (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Submodule CC (PS m CC) where
  carrier := HolomorphicFunctions β r
  zero_mem' := ⟨0, HLe_zero⟩
  add_mem' := fun ⟨_, hK⟩ ⟨_, hL⟩ => ⟨_, HLe_add hr hK hL⟩
  smul_mem' := fun c _ ⟨_, hK⟩ => ⟨_, by rw [MvPowerSeries.smul_eq_C_mul]; exact HLe_C_mul hr c hK⟩

theorem holomorphicCosetDecomposition_holds : Multiplicities₂.holomorphicCosetDecomposition p := by
  intro CC _ _ _ _ io h h' β β' r Q hio hl hl' hG hsub hsmall hQ hQu
  classical
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have z : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.eq_zero i
  have hr : ∀ i, 0 < r i := fun i => (hG i).1
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨Ξ, S⟩ := Set_exists (m := 0) (β := β') (r := r) hio (fun i a => by rw [z i]; exact hl' a) hr
  have hβ := beta_add_of_lin (m := 0) (β := β) io (fun i a => by rw [z i]; exact hl a)
  have hβ' := Set_add S
  have E : ∀ f K, HLe β r f K → ∃ u : (Fin h → ℤ_[p]) → PS 0 CC, (∀ q, HLe β' r (u q) K) ∧
      f = ∑ q ∈ Q, ex (fun i => β i q) * u q := by
    rintro f K ⟨T, g, rfl, hg⟩
    choose π hπ π' hπ' using hQ
    refine ⟨fun q => ∑ a ∈ T.filter (fun a => π (a 0) = q), ex (fun i => β' i (π' (a 0))) * g a, fun q =>
      holomorphicBound_sum hr' _ _ fun a ha => HLe_ex (fun _ => π' (a 0)) (hg a (Finset.mem_filter.mp ha).1), ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Q) (g := fun a => π (a 0)) (fun a _ => hπ (a 0))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← mul_assoc, expSeries_mul_expSeries, ← (Finset.mem_filter.mp ha).2]
    congr 2
    funext i
    rw [z i]; exact hπ' (a 0)
  have U : ∀ u : (Fin h → ℤ_[p]) → PS 0 CC, (∀ q ∈ Q, u q ∈ HolomorphicFunctions β' r) →
      ∑ q ∈ Q, ex (fun i => β i q) * u q = 0 → ∀ q ∈ Q, u q = 0 := by
    intro u hu h0
    choose! g hg using fun q hq => Cmp_exists S (hu q hq)
    let y : (Fin h → ℤ_[p]) × (Fin (0 + 1) → Fin h' → ℤ_[p]) → Fin (0 + 1) → CC := fun x i => β i x.1 + β' i (x.2 i)
    have near : ∀ a ∈ Q ×ˢ Fintype.piFinset Ξ, ∀ b ∈ Q ×ˢ Fintype.piFinset Ξ,
        r 0 * ‖y a 0 - y b 0‖ ≤ expConvergenceRadius p → a = b := fun a ha b hb hab => by
      obtain ⟨c, hc⟩ := hsub (a.2 0 - b.2 0)
      have e : y a 0 - y b 0 = β 0 (a.1 - b.1 + c) := by
        rw [hβ, thickLeaf_beta_sub hβ, ← hc, thickLeaf_beta_sub hβ']; simp only [y]; ring
      have hlt : r 0 * ‖y a 0 - y b 0‖ < expConvergenceRadius p := lt_of_le_of_ne hab (by rw [e]; exact (hG 0).2.2 _)
      obtain ⟨c', hc'⟩ := hsmall _ (e ▸ hlt)
      have e1 : a.1 = b.1 := hQu _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp hb).1
        (c' - (a.2 0 - b.2 0)) (by rw [thickLeaf_beta_sub hβ', ← hc', hc, hβ, thickLeaf_beta_sub hβ]; ring)
      refine Prod.ext e1 (funext fun i => ?_)
      rw [z i]
      refine (S.rep 0 (a.2 0)).unique ⟨Fintype.mem_piFinset.mp (Finset.mem_product.mp ha).2 0, ?_⟩
        ⟨Fintype.mem_piFinset.mp (Finset.mem_product.mp hb).2 0, ?_⟩
      · simpa [additiveForm_apply_zero hβ'] using hom
      · rw [thickLeaf_beta_sub hβ']
        simpa [y, e1] using hlt
    have key := eq_zero_of_sum_expSeries_mul_eq_zero (extendsPadicNorm_of_thickLeaf S) hr (Q ×ˢ Fintype.piFinset Ξ) y (fun x => g x.1 x.2)
      (fun a ha => (hg _ (Finset.mem_product.mp ha).1).2 _ (Finset.mem_product.mp ha).2)
      (fun i a ha b hb hne => by
        rw [z i] at hne ⊢
        exact not_le.mp fun hle => hne (by rw [near a ha b hb hle]))
      (fun a ha b hb e => near a ha b hb (by rw [e]; simpa using hom.le))
      (by
        rw [← h0, Finset.sum_product]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [(hg q hq).1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, expSeries_mul_expSeries]; rfl)
    intro q hq
    rw [(hg q hq).1]
    exact Finset.sum_eq_zero fun a ha => by rw [key (q, a) (Finset.mem_product.mpr ⟨hq, ha⟩), mul_zero]
  let Φ : (Q → boundedHolomorphicSubmodule β' r hr') →ₗ[CC] PS 0 CC :=
    { toFun := fun u => ∑ q : Q, ex (fun i => β i q) * (u q : PS 0 CC)
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum] }
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => funext fun q => Subtype.ext ?_
    have := U (fun q => if hq : q ∈ Q then (u ⟨q, hq⟩ : PS 0 CC) else 0)
      (fun q hq => by rw [dif_pos hq]; exact (u ⟨q, hq⟩).2)
      (by rw [← Finset.sum_coe_sort]; refine Eq.trans ?_ hu; simp [Φ]) q.1 q.2
    simpa using this
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ
  let pr : (Fin h → ℤ_[p]) → PS 0 CC →+ PS 0 CC := fun q => if hq : q ∈ Q then
    ((boundedHolomorphicSubmodule β' r hr').subtype ∘ₗ LinearMap.proj (⟨q, hq⟩ : Q) ∘ₗ Ψ).toAddMonoidHom else 0
  have P : ∀ u : (Fin h → ℤ_[p]) → PS 0 CC, (∀ q, u q ∈ HolomorphicFunctions β' r) → ∀ q ∈ Q,
      pr q (∑ q ∈ Q, ex (fun i => β i q) * u q) = u q := fun u hu q hq => by
    have e : ∑ q ∈ Q, ex (fun i => β i q) * u q = Φ fun q => ⟨u q, hu q⟩ := by
      rw [← Finset.sum_coe_sort]; rfl
    have e2 := LinearMap.congr_fun hΨ fun q => ⟨u q, hu q⟩
    rw [LinearMap.comp_apply, LinearMap.id_apply] at e2
    simp [pr, hq, e, e2]
  refine ⟨pr, fun q hq f K hf => ?_, fun f ⟨K, hf⟩ => ?_, fun q hq f ⟨K, hf⟩ v ⟨K', hv⟩ => ?_, U⟩
  · obtain ⟨u, hu, rfl⟩ := E f K hf
    rw [P u (fun q => ⟨K, hu q⟩) q hq]; exact hu q
  · obtain ⟨u, hu, rfl⟩ := E f K hf
    exact Finset.sum_congr rfl fun q hq => by rw [P u (fun q => ⟨K, hu q⟩) q hq]
  · obtain ⟨u, hu, rfl⟩ := E f K hf
    rw [P u (fun q => ⟨K, hu q⟩) q hq, ← P (fun q => v * u q) (fun q => ⟨_, HLe_mul hr' hβ' hv (hu q)⟩) q hq,
      Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Comp
