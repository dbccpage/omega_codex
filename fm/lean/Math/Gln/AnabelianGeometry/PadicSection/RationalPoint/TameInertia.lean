import Gln.AnabelianGeometry.PadicSection.RationalPoint.TameDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.EigenvectorSubgroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent Matrix Topology Filter
open AbsoluteGrothendieck.L0 (chi)

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n]

theorem smul_padic_smul (σ : padicAbsGaloisGroup p) (a : ℚ_[p]) (x : ℂ_[p]) : σ • a • x = a • σ • x :=
  ProPGrothendieck.SenTheoryCharts.act_smul norm_padicAbsGalois_smul σ a x

def twist (A : Matrix n n ℚ_[p]) (k : ℕ) (σ : padicAbsGaloisGroup p) (v : n → ℂ_[p]) (i : n) : ℂ_[p] :=
  chi p σ ^ k * ∑ j, A i j • σ • v j

theorem fixesTwist_iff {ρ : padicInertiaSubgroup p → Matrix n n ℚ_[p]} {k : ℕ} {σ : padicInertiaSubgroup p} {v : n → ℂ_[p]} :
    FixesTwist ρ k σ v ↔ twist (ρ σ) k σ.1 v = v := by
  refine Eq.congr_left (funext fun i => ?_)
  rw [Pi.smul_apply]
  simp only [twist, mulVec, dotProduct, Matrix.map_apply, Algebra.smul_def, map_pow]
  rfl

theorem twist_mul (A B : Matrix n n ℚ_[p]) (k : ℕ) (σ τ : padicAbsGaloisGroup p) (v : n → ℂ_[p]) :
    twist (A * B) k (σ * τ) v = twist A k σ (twist B k τ v) := by
  have h : σ • chi p τ ^ k = chi p τ ^ k := by simpa only [zpow_natCast] using padicGalois_smul_chi_zpow σ τ k
  have e (j) : σ • twist B k τ v j = chi p τ ^ k * ∑ l, B j l • σ • τ • v l := by
    rw [twist, padicGalois_smul_mul, h]
    exact congrArg _ (Finset.smul_sum.trans (Finset.sum_congr rfl fun _ _ => smul_padic_smul _ _ _))
  funext i
  rw [twist, twist]
  simp only [e, mul_apply, padicGalois_mul_smul₂, padicComplex_chi_mul, Algebra.smul_def, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_twist_le {A : Matrix n n ℚ_[p]} (hA : ∀ i j, ‖A i j‖ ≤ 1) (k : ℕ) (σ : padicAbsGaloisGroup p)
    (v : n → ℂ_[p]) : ‖twist A k σ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [twist, norm_mul, norm_pow, padicComplex_norm_chi, one_pow, one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun j _ => ?_
  rw [norm_smul, norm_padicAbsGalois_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hA i j)).trans (norm_le_pi_norm v j)

variable [DecidableEq n]

theorem twist_one (k : ℕ) (v : n → ℂ_[p]) : twist 1 k 1 v = v := by
  funext i
  simp [twist, padicComplex_chi_one, padicGalois_one_smul, one_apply]

namespace IsRepOn

section
variable {G : Type} [Group G] [TopologicalSpace G] {H K : Subgroup G} {ρ : G → Matrix n n ℚ_[p]}

theorem continuousAt_apply (h : IsRepOn H ρ) {σ : G} (hσ : σ ∈ H) (i j : n) :
    ContinuousAt (fun τ => ρ τ i j) σ :=
  (continuous_id.matrix_elem i j).continuousAt.comp
    (h.continuousOn.continuousAt (h.isOpen.mem_nhds hσ))

theorem of_le (h : IsRepOn H ρ) (hK : IsOpen (K : Set G)) (hle : K ≤ H) : IsRepOn K ρ :=
  ⟨hK, h.continuousOn.mono hle, h.map_one, fun _ a _ b => h.map_mul _ (hle a) _ (hle b)⟩

theorem subgroupOf (h : IsRepOn H ρ) (K : Subgroup G) : IsRepOn (H.subgroupOf K) fun σ => ρ σ :=
  ⟨h.isOpen.preimage continuous_subtype_val,
    h.continuousOn.comp continuous_subtype_val.continuousOn fun _ a => a, h.map_one,
    fun _ a _ b => h.map_mul _ a _ b⟩

theorem eventually_integral (h : IsRepOn H ρ) : ∀ᶠ σ in 𝓝 1, ∀ i j, ‖ρ σ i j‖ ≤ 1 := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  simp only [← mem_closedBall_zero_iff]
  refine (h.continuousAt_apply H.one_mem i j).eventually_mem
    ((IsUltrametricDist.isOpen_closedBall _ one_ne_zero).mem_nhds ?_)
  rw [h.map_one, one_apply]
  split_ifs <;> simp

end

variable {H : Subgroup (padicAbsGaloisGroup p)} {ρ : padicAbsGaloisGroup p → Matrix n n ℚ_[p]}

theorem continuousAt_twist (h : IsRepOn H ρ) {σ : padicAbsGaloisGroup p} (hσ : σ ∈ H) (k : ℕ) (v : n → ℂ_[p]) :
    ContinuousAt (fun τ => twist (ρ τ) k τ v) σ := by
  have hχ : Continuous fun τ => chi p τ ^ k := by simpa only [zpow_natCast] using continuous_chi_zpow (p := p) k
  exact continuousAt_pi.2 fun i => hχ.continuousAt.mul (tendsto_finsetSum _ fun j _ =>
    (h.continuousAt_apply hσ i j).smul (continuous_padicAbsGalois_orbit (v j)).continuousAt)

def twistAction (h : IsRepOn H ρ) (hi : ∀ σ ∈ H, ∀ i j, ‖ρ σ i j‖ ≤ 1) (k : ℕ) :
    semilinearIsometricAction ℂ_[p] (n → ℂ_[p]) H where
  g σ c := σ.1 • c
  a σ := twist (ρ σ) k σ
  g_mul _ _ := padicGalois_mul_smul₂ _ _
  a_mul σ τ v := by rw [Subgroup.coe_mul, h.map_mul _ σ.2 _ τ.2, twist_mul]
  g_norm _ := norm_padicAbsGalois_smul _
  a_add σ v w := funext fun i => by
    simp only [twist, Pi.add_apply, padicGalois_smul_add, smul_add, Finset.sum_add_distrib, mul_add]
  a_smul σ c v := funext fun i => by
    simp only [twist, Pi.smul_apply, smul_eq_mul, padicGalois_smul_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def]; ring
  a_norm σ v := (norm_twist_le (hi _ σ.2) _ _ _).antisymm <| by
    have := norm_twist_le (hi _ (H.inv_mem σ.2)) k σ.1⁻¹ (twist (ρ σ) k σ v)
    rwa [← twist_mul, ← h.map_mul _ (H.inv_mem σ.2) _ σ.2, inv_mul_cancel, h.map_one,
      twist_one] at this
  cont v := continuous_iff_continuousAt.2 fun σ =>
    (h.continuousAt_twist σ.2 k v).comp continuous_subtype_val.continuousAt

theorem mem_closure_fixed (h : IsRepOn H ρ) {k : ℕ} {v : n → ℂ_[p]}
    (hv : ∀ᶠ σ in 𝓝 1, σ ∈ padicInertiaSubgroup p → twist (ρ σ) k σ v = v) :
    v ∈ closure {w | ∀ᶠ σ in 𝓝 1, twist (ρ σ) k σ w = w} := by
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun η hη => ?_
  have hnear : ∀ᶠ σ in 𝓝 1, twist (ρ σ) k σ v ∈ Metric.closedBall v η :=
    (h.continuousAt_twist H.one_mem k v).eventually_mem (by
      rw [h.map_one, twist_one]; exact Metric.closedBall_mem_nhds v hη)
  obtain ⟨K, hK⟩ := ProPGrothendieck.SenTheoryCharts.exists_openNormalSubgroup_of_eventually_nhds_one
    ((h.isOpen.eventually_mem H.one_mem).and (h.eventually_integral.and (hv.and hnear)))
  have := compact_of_open K.toSubgroup K.isOpen
  let A := (h.of_le (K := K.toSubgroup) K.isOpen fun σ hσ => (hK σ hσ).1).twistAction
    (fun σ hσ => (hK σ hσ).2.1) k
  obtain ⟨w, -, hw, hwv⟩ := exists_fixed_norm_sub_le_of_almost_fixed A _ (padicInertiaSubgroup_normal.comap K.toSubgroup.subtype)
    (hasTraceOneAveragingElements_comap_inertia _ continuous_subtype_val A fun _ _ => rfl) ⊤ isClosed_univ (fun _ _ _ => trivial) v trivial
    (fun σ => (hK σ σ.2).2.2.1) η hη fun σ => mem_closedBall_iff_norm.1 (hK σ σ.2).2.2.2
  exact ⟨w, (K.isOpen.eventually_mem K.one_mem).mono fun σ hσ => hw ⟨σ, hσ⟩,
    mem_closedBall_iff_norm.2 hwv⟩

theorem isHodgeTate_iff (h : IsRepOn H ρ) : IsHodgeTate (fun σ : padicInertiaSubgroup p => ρ σ) ↔
    Submodule.span ℂ_[p] {v | ∃ k ≤ 1, ∀ᶠ σ in 𝓝 1, twist (ρ σ) k σ v = v} = ⊤ := by
  simp only [IsHodgeTate, fixesTwist_iff]
  refine Eq.congr_left (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_))
  · rintro v ⟨k, hk, hv⟩
    rw [nhds_subtype, eventually_comap] at hv
    have hcl := h.mem_closure_fixed (k := k) (v := v) (hv.mono fun σ a hσ => a ⟨σ, hσ⟩ rfl)
    refine closure_minimal (fun w hw => Submodule.subset_span ?_)
      (Submodule.closed_of_finiteDimensional _) hcl
    exact ⟨k, hk, hw⟩
  · rintro v ⟨k, hk, hv⟩
    exact ⟨k, hk, (continuous_subtype_val.tendsto (1 : padicInertiaSubgroup p)).eventually hv⟩

end IsRepOn
end MainClauses.AnabelianReciprocity.PadicSection.Point.Tame
