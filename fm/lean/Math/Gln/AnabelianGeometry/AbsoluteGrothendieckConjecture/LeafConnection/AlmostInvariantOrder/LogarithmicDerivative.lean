import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.UltrametricProjections

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section

set_option maxHeartbeats 1000000 in
theorem exists_subfield_approx_almost_invariant {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (K : Subfield E) (hK : IsClosed (K : Set E)) (hnt : ∃ x ∈ K, 1 < ‖x‖)
    (Φ : Submodule K E) [FiniteDimensional K Φ] (h1 : (1 : E) ∈ Φ)
    {Γ : Type} (F : Filter Γ) (ψ : Γ → E →+* E) (hiso : ∀ σ z, ‖ψ σ z‖ = ‖z‖)
    (hψ : ∀ᶠ σ in F, (∀ z ∈ K, ψ σ z ∈ K) ∧ ∀ z ∈ Φ, ψ σ z ∈ Φ)
    (hc : ∀ z ∈ Φ, Tendsto (fun σ => ψ σ z) F (𝓝 z)) (η : ℝ) (hη : 0 < η) :
    ∃ S ∈ F, ∀ y ∈ Φ, ∃ q ∈ K, ‖q‖ ≤ 2 * ‖y‖ ∧ ∀ σ ∈ S, ∀ c ∈ K, ∀ b ∈ K, ‖c‖ = 1 →
      ‖c * ψ σ q - q + b‖ ≤ max (2 * ‖c * ψ σ y - y + b‖) (η * ‖y‖) := by
  classical
  let : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := by obtain ⟨x, hx, h⟩ := hnt; exact ⟨⟨x, hx⟩, h⟩ }
  have : CompleteSpace K := hK.completeSpace_coe
  let : NormedSpace K E := ⟨fun a x => (norm_mul (a : E) x).le⟩
  have hKΦ : ∀ c ∈ K, c ∈ Φ := fun c hc => by
    have := Φ.smul_mem (⟨c, hc⟩ : K) h1
    rwa [show (⟨c, hc⟩ : K) • (1 : E) = c from mul_one c] at this
  obtain ⟨P, hPW, hPid, hPn⟩ := AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2.r2_proj (K := K) (V := Φ)
    (Submodule.span K {(⟨1, h1⟩ : Φ)}) (c := 2) (by norm_num)
  have hPK : ∀ x : Φ, (P x : E) ∈ K := fun x => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hPW x)
    rw [← ha, show ((a • (⟨1, h1⟩ : Φ) : Φ) : E) = a from mul_one (a : E)]
    exact a.2
  have hPc : ∀ c (hc : c ∈ K), (P ⟨c, hKΦ c hc⟩ : E) = c := fun c hc => by
    rw [hPid _ (Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, Subtype.ext (mul_one c)⟩)]
  let e := Module.finBasis K Φ
  have hco : ∀ i, ∃ M : ℝ, 0 < M ∧ ∀ x : Φ, ‖(e.repr x i : K)‖ ≤ M * ‖x‖ := fun i =>
    (LinearMap.toContinuousLinearMap (e.coord i)).bound
  choose M hM0 hM using hco
  have hev : ∀ᶠ σ in F, ∀ i, ‖ψ σ (e i) - e i‖ < η / (2 * M i) ∧ ‖ψ σ (P (e i)) - P (e i)‖ < η / (2 * M i) := by
    refine eventually_all.2 fun i => ?_
    have hp : 0 < η / (2 * M i) := by have := hM0 i; positivity
    refine Eventually.and ?_ ?_
    · simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hc _ (e i).2) _ hp
    · simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hc _ (P (e i)).2) _ hp
  refine ⟨_, hψ.and hev, fun y hy => ⟨P ⟨y, hy⟩, hPK _, hPn ⟨y, hy⟩, ?_⟩⟩
  rintro σ ⟨⟨hσK, hσΦ⟩, hσ⟩ c hcK b hbK hc1
  have hsum : ∀ x : Φ, (x : E) = ∑ i, ((e.repr x i : K) : E) * (e i : E) := fun x => by
    conv_lhs => rw [← e.sum_repr x]
    rw [Submodule.coe_sum]; rfl
  have key : ‖(P ⟨ψ σ y, hσΦ y hy⟩ : E) - ψ σ (P ⟨y, hy⟩)‖ ≤ η * ‖y‖ := by
    have e1 : (⟨ψ σ y, hσΦ y hy⟩ : Φ) = ∑ i, (⟨ψ σ (e.repr ⟨y, hy⟩ i : K), hσK _ (e.repr ⟨y, hy⟩ i).2⟩ : K) •
        (⟨ψ σ (e i), hσΦ _ (e i).2⟩ : Φ) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change ψ σ y = _
      conv_lhs => rw [show y = _ from hsum ⟨y, hy⟩, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_mul _ _ _
    have e2 : (P ⟨y, hy⟩ : E) = ∑ i, ((e.repr ⟨y, hy⟩ i : K) : E) * (P (e i) : E) := by
      conv_lhs => rw [← e.sum_repr ⟨y, hy⟩, map_sum]
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
    rw [e1, e2, map_sum, map_sum, Submodule.coe_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [map_smul, map_mul]
    change ‖ψ σ (e.repr ⟨y, hy⟩ i : K) * (P ⟨ψ σ (e i), hσΦ _ (e i).2⟩ : E) - _‖ ≤ _
    rw [← mul_sub, norm_mul, hiso]
    have a1 : ‖(P ⟨ψ σ (e i), hσΦ _ (e i).2⟩ : E) - P (e i)‖ ≤ η / M i := by
      have := hPn (⟨ψ σ (e i), hσΦ _ (e i).2⟩ - e i)
      rw [map_sub] at this
      have h2 := (hσ i).1
      have h3 : η / M i = 2 * (η / (2 * M i)) := by have := hM0 i; field_simp
      change ‖(P ⟨ψ σ (e i), hσΦ _ (e i).2⟩ : E) - P (e i)‖ ≤ 2 * ‖ψ σ (e i) - e i‖ at this
      linarith
    have a2 : ‖(P (e i) : E) - ψ σ (P (e i))‖ ≤ η / M i := by
      rw [norm_sub_rev]
      refine (hσ i).2.le.trans (div_le_div_of_nonneg_left hη.le (hM0 i) (by linarith [hM0 i]))
    have a3 : ‖(P ⟨ψ σ (e i), hσΦ _ (e i).2⟩ : E) - ψ σ (P (e i))‖ ≤ η / M i := by
      rw [← sub_add_sub_cancel _ (P (e i) : E)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 a2)
    have a4 : ‖((e.repr ⟨y, hy⟩ i : K) : E)‖ ≤ M i * ‖y‖ := hM i ⟨y, hy⟩
    calc _ ≤ (M i * ‖y‖) * (η / M i) := mul_le_mul a4 a3 (norm_nonneg _) (by have := hM0 i; positivity)
      _ = η * ‖y‖ := by have := hM0 i; field_simp
  have hx := hPn ((⟨c, hcK⟩ : K) • (⟨ψ σ y, hσΦ y hy⟩ : Φ) - ⟨y, hy⟩ + ⟨b, hKΦ b hbK⟩)
  rw [map_add, map_sub, map_smul] at hx
  change ‖c * (P ⟨ψ σ y, hσΦ y hy⟩ : E) - P ⟨y, hy⟩ + P ⟨b, hKΦ b hbK⟩‖ ≤ 2 * ‖c * ψ σ y - y + b‖ at hx
  rw [hPc b hbK] at hx
  have e3 : c * ψ σ (P ⟨y, hy⟩) - P ⟨y, hy⟩ + b = (c * (P ⟨ψ σ y, hσΦ y hy⟩ : E) - P ⟨y, hy⟩ + b) +
      -(c * ((P ⟨ψ σ y, hσΦ y hy⟩ : E) - ψ σ (P ⟨y, hy⟩))) := by ring
  rw [e3]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hx ?_)
  rw [norm_neg, norm_mul, hc1, one_mul]
  exact key

def tendstoIdentitySubfield {E : Type} [NormedField E] {Γ : Type} (F : Filter Γ) (ψ : Γ → E →+* E) : Subfield E where
  carrier := {z | Tendsto (fun σ => ψ σ z) F (𝓝 z)}
  mul_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_mul] using Tendsto.mul ha hb
  add_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_add] using Tendsto.add ha hb
  one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using tendsto_const_nhds
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using tendsto_const_nhds
  neg_mem' := fun {a} ha => by simpa only [Set.mem_ofPred_eq, map_neg] using Tendsto.neg ha
  inv_mem' := fun a ha => by
    by_cases h : a = 0
    · subst h; simpa only [Set.mem_ofPred_eq, inv_zero, map_zero] using tendsto_const_nhds
    · simpa only [Set.mem_ofPred_eq, map_inv₀] using Tendsto.inv₀ ha h

theorem good_closed {E : Type} [NormedField E] {Γ : Type} (F : Filter Γ) (ψ : Γ → E →+* E)
    (hiso : ∀ σ z, ‖ψ σ z‖ = ‖z‖) : IsClosed (tendstoIdentitySubfield F ψ : Set E) := by
  refine isClosed_of_closure_subset fun z hz => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hz (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hx (ε / 3) (by positivity)] with σ hσ
  have h1 : dist (ψ σ z) (ψ σ x) < ε / 3 := by rwa [dist_eq_norm, ← map_sub, hiso, ← dist_eq_norm]
  have h2 := dist_triangle4 (ψ σ z) (ψ σ x) x z
  rw [dist_comm x z] at h2
  linarith

def openSubgroupFilter (Γ : Type) [Group Γ] [TopologicalSpace Γ] : Filter Γ where
  sets := {S | ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ (U : Set Γ) ⊆ S}
  univ_sets := ⟨⊤, isOpen_univ, Set.subset_univ _⟩
  sets_of_superset := fun ⟨U, h1, h2⟩ h => ⟨U, h1, h2.trans h⟩
  inter_sets := fun ⟨U, h1, h2⟩ ⟨V, h3, h4⟩ => ⟨U ⊓ V, h1.inter h3, Set.inter_subset_inter h2 h4⟩

theorem mem_openSubgroupFilter_of_mem_nhds {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (U : Subgroup Γ)
    (hU : (U : Set Γ) ∈ 𝓝 (1 : Γ)) : (U : Set Γ) ∈ openSubgroupFilter Γ :=
  ⟨U, U.isOpen_of_mem_nhds hU, subset_rfl⟩

theorem norm_dlog_sub_le {E : Type} [NormedField E] [IsUltrametricDist E] {u v u' v' du dv du' dv' t c b C : E} {C0 : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hu' : ‖u'‖ = ‖u‖) (hv' : ‖v'‖ = ‖v‖) (ht : ‖t‖ = 1)
    (hC : C = c * du' * t * v + u' * (b * t) * v + u' * t * dv - (du * v' + u * (c * dv')))
    (h1 : ‖C‖ ≤ C0 * ‖u' * t * v - u * v'‖) (h2 : ‖du * v' + u * (c * dv')‖ ≤ C0 * ‖u * v'‖) :
    ‖c * (du' / u' - dv' / v') - (du / u - dv / v) + b‖ ≤ C0 * (‖u' * t * v - u * v'‖ / (‖u‖ * ‖v‖)) := by
  have nu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have nv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu0 : u' ≠ 0 := norm_pos_iff.1 (hu' ▸ nu)
  have hv0 : v' ≠ 0 := norm_pos_iff.1 (hv' ▸ nv)
  have ht0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ one_pos)
  have e : c * (du' / u' - dv' / v') - (du / u - dv / v) + b = C / (u' * t * v) +
      -((u' * t * v - u * v') * ((du * v' + u * (c * dv')) / (u * v')) / (u' * t * v)) := by
    rw [hC]; field_simp; ring
  have hn : ‖u' * t * v‖ = ‖u‖ * ‖v‖ := by rw [norm_mul, norm_mul, hu', ht, mul_one]
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_div, hn, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  · rw [norm_neg, norm_div, hn, norm_mul (u' * t * v - u * v'), ← mul_div_assoc C0, mul_comm C0]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (mul_ne_zero hu hv0))]
    exact h2

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
