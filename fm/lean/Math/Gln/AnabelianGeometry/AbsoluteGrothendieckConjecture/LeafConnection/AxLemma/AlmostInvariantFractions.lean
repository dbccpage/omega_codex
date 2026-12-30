import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.ConstantDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.ResidueClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.FrobeniusPrimePowers

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} {B : LatticeWithFormBasis G m} {Y : Gal G B.H0}
  {r : Fin (m + 1) → ℝ} {ν : PS m G.CC → ℝ}

theorem ax_frob {E : Type} [NormedField E] [IsUltrametricDist E] (hp : ‖(p : E)‖ = (p : ℝ)⁻¹) {q : ℕ} {ε M : ℝ}
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ q → (p : ℝ) ^ (-(padicValNat p (q.choose k) : ℝ)) * ε ^ k ≤ M)
    {z z' : E} {K : ℝ} (hz : ‖z‖ ≤ K) (hd : ‖z' - z‖ ≤ ε * K) : ‖z' ^ q - z ^ q‖ ≤ M * K ^ q := by
  have hK : 0 ≤ K := (norm_nonneg z).trans hz
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨d, rfl⟩ : ∃ d, z' = d + z := ⟨z' - z, by ring⟩
  rw [add_sub_cancel_right] at hd
  rw [add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  have hk' : k + 1 ≤ q := Finset.mem_range.1 hk
  have h1 : ‖(q.choose (k + 1) : E)‖ ≤ (p : ℝ) ^ (-(padicValNat p (q.choose (k + 1)) : ℝ)) := by
    obtain ⟨n, hn⟩ := pow_padicValNat_dvd (p := p) (n := q.choose (k + 1))
    rw [Real.rpow_neg hp0.le, Real.rpow_natCast, ← inv_pow, ← hp, ← norm_pow]
    conv_lhs => rw [hn, Nat.cast_mul, Nat.cast_pow, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one E n)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖d‖ ^ (k + 1) * ‖z‖ ^ (q - (k + 1)) * ‖(q.choose (k + 1) : E)‖
      ≤ (ε * K) ^ (k + 1) * K ^ (q - (k + 1)) * (p : ℝ) ^ (-(padicValNat p (q.choose (k + 1)) : ℝ)) := by gcongr
    _ = ((p : ℝ) ^ (-(padicValNat p (q.choose (k + 1)) : ℝ)) * ε ^ (k + 1)) * K ^ q := by
      conv_rhs => rw [← Nat.add_sub_cancel' hk', pow_add K, Nat.add_sub_cancel' hk']
      rw [mul_pow]; ring
    _ ≤ M * K ^ q := by gcongr; exact hq _ (by omega) hk'

theorem primePowerMultiples_anti {h t k : ℕ} (htk : t ≤ k) : pA p h k ⊆ pA p h t :=
  fun _ ha l => (pow_dvd_pow _ htk).trans (ha l)

namespace axE
variable {hr : Gen B.β r} (X : axE B Y hr ν)
include X

theorem sum_le {ι : Type} (I : Finset ι) {f : ι → PS m G.CC} (hf : ∀ i, f i ∈ exponentialSumSubring B hr) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ I, ν (f i) ≤ M) : ν (∑ i ∈ I, f i) ≤ M := by
  induction I using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, ← X.J_norm (zero_mem _), X.J_zero, norm_zero]
  | insert a I ha ih =>
    have h1 : ∑ i ∈ I, f i ∈ exponentialSumSubring B hr := sum_mem fun i _ => hf i
    rw [Finset.sum_insert ha, ← X.J_norm (add_mem (hf a) h1), X.J_add (hf a) h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [X.J_norm (hf a)]; exact h a (Finset.mem_insert_self _ _)
    · rw [X.J_norm h1]; exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem low {H : Subgroup Y.Γ} {k t : ℕ} (htk : t ≤ k) {CF cR δ : ℝ} (hCF : 0 ≤ CF) (hcR : 0 ≤ cR) (hδ : 0 ≤ δ)
    (hbr : ∀ a, ν (br B.β a) = 1) (hD : componentNormBound B (Y.RestrictionKernelFixedSet H) k ν CF)
    (hR : ∀ a, a ∉ pA p B.h t → ∀ U ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, ∀ V ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ, V ≠ 0 → ∀ ε : ℝ,
      (∀ σ ∈ H, ∀ s, B.ac Y σ a - a = (p : ℤ_[p]) ^ k • s →
        ν (primePowerScalingHom p k (axT B Y σ U * br B.β s * V - U * axT B Y σ V)) ≤ ε * ν (primePowerScalingHom p k V) ^ 2) →
      ν (primePowerScalingHom p k U) ≤ cR * ε * ν (primePowerScalingHom p k V))
    {u v : PS m G.CC} (hu : u ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) (hv : v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) Set.univ) (hv0 : v ≠ 0)
    (hm : ∀ σ ∈ H, ‖X.ψ σ (X.J u / X.J v) - X.J u / X.J v‖ ≤ δ) :
    ∃ u0 ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h t), ∃ v0 ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h t), v0 ≠ 0 ∧
      ‖X.J u / X.J v - X.J u0 / X.J v0‖ ≤ cR * (CF * δ) := by
  obtain ⟨w, hw, hw0, hw1⟩ := ax_den B k hv hv0
  have e : X.J u / X.J v = X.J (u * w) / X.J (v * w) := by
    rw [X.J_mul (mem_exponentialSumSubring_of_mem_groupRing B hr hu) (mem_exponentialSumSubring_of_mem_groupRing B hr hw), X.J_mul (mem_exponentialSumSubring_of_mem_groupRing B hr hv) (mem_exponentialSumSubring_of_mem_groupRing B hr hw),
      mul_div_mul_right _ _ (X.J_ne (mem_exponentialSumSubring_of_mem_groupRing B hr hw) (right_ne_zero_of_mul hw0))]
  rw [e] at hm ⊢
  have hu' := mul_mem hu hw
  generalize u * w = u' at *
  generalize v * w = v' at *
  obtain ⟨T, U, hT, hU, rfl⟩ := ax_split B k hu'
  have hv' := mem_exponentialSumSubring_of_mem_groupRing B hr hw1
  have hvp : 0 < ν v' := X.J_norm hv' ▸ norm_pos_iff.2 (X.J_ne hv' hw0)
  have hbad : ∀ b ∈ T, b ∉ pA p B.h t → ν (U b) ≤ cR * (CF * δ) * ν v' := by
    intro b hb hbt
    obtain ⟨V, hV, rfl⟩ := ax_S_surj B _ k hw1
    obtain ⟨U', hU', e'⟩ := ax_S_surj B _ k (hU b)
    rw [← e']
    refine hR b hbt U' hU' V hV (fun h => hw0 (by rw [h, map_zero])) _ fun σ hσ s hs => ?_
    rw [map_sub, map_mul, map_mul, map_mul, ← galois_primePowerScalingHom_comm, ← galois_primePowerScalingHom_comm, primePowerScalingHom_leafCharacter, e', ← hs]
    refine (ax_comp_move B Y hD hT hU hw1 hσ hb (mem_primePowerMultiples_iff.2 ⟨s, hs⟩)).trans ?_
    rw [X.move σ (mem_exponentialSumSubring_of_mem_groupRing B hr hu') hv' hw0, mul_assoc]
    gcongr
    exact hm σ hσ
  have hUR : ∀ a, br B.β a * U a ∈ exponentialSumSubring B hr := fun a =>
    mul_mem (mem_exponentialSumSubring_of_mem_groupRing B hr (leafCharacter_mem_groupRing B (F := Set.univ) (Set.mem_univ a))) (mem_exponentialSumSubring_of_mem_groupRing B hr (hU a))
  refine ⟨∑ a ∈ T with a ∈ pA p B.h t, br B.β a * U a, sum_mem fun a ha =>
    mul_mem (leafCharacter_mem_groupRing B (Finset.mem_filter.1 ha).2) (groupRing_mono B subset_rfl (primePowerMultiples_anti htk) (hU a)),
    v', groupRing_mono B subset_rfl (primePowerMultiples_anti htk) hw1, hw0, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ pA p B.h t),
    X.J_add (sum_mem fun a _ => hUR a) (sum_mem fun a _ => hUR a), ← sub_div, add_sub_cancel_left, norm_div,
    X.J_norm hv', X.J_norm (sum_mem fun a _ => hUR a), div_le_iff₀ hvp]
  refine X.sum_le _ hUR (by positivity) fun a ha => ?_
  have haR := mem_exponentialSumSubring_of_mem_groupRing B hr (leafCharacter_mem_groupRing B (F := Set.univ) (Set.mem_univ a))
  rw [← X.J_norm (hUR a), X.J_mul haR (mem_exponentialSumSubring_of_mem_groupRing B hr (hU a)), norm_mul, X.J_norm haR, hbr, one_mul,
    X.J_norm (mem_exponentialSumSubring_of_mem_groupRing B hr (hU a))]
  exact hbad a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2

end axE
end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
