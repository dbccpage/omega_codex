import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Cochains

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open Filter Topology Module

variable {C G B : Type} [NontriviallyNormedField C] [Group G] [NormedCommRing B] [NormedAlgebra C B]
  [MulSemiringAction G B] {U V : Subalgebra C B} {c c' : G → B}

variable (U) in
def IsAlmostCoboundary (c : G → B) : Prop := ∀ δ > 0, ∃ u ∈ U, ∀ γ, ‖γ • u - u - c γ‖ ≤ δ

namespace IsAlmostCoboundary

theorem zero : IsAlmostCoboundary U (0 : G → B) := fun δ hδ => ⟨0, U.zero_mem, by simpa using hδ.le⟩

theorem congr (h : IsAlmostCoboundary U c) (hc : ∀ γ, c γ = c' γ) : IsAlmostCoboundary U c' := funext hc ▸ h

theorem mul (h : IsAlmostCoboundary U c) {w : B} (hU : w ∈ U) (hw : ∀ γ : G, γ • w = w) :
    IsAlmostCoboundary U (w * c ·) := fun δ hδ => by
  obtain ⟨ε, hε, hlt⟩ := exists_pos_mul_lt hδ ‖w‖
  obtain ⟨u, hu, h⟩ := h ε hε
  exact ⟨w * u, mul_mem hU hu, fun γ => by grw [smul_mul', hw, ← mul_sub, ← mul_sub, norm_mul_le, h, hlt.le]⟩

theorem smul [SMulCommClass G C B] (h : IsAlmostCoboundary U c) (a : C) : IsAlmostCoboundary U (a • c) :=
  (h.mul (U.algebraMap_mem a) (smul_algebraMap · a)).congr fun _ => (Algebra.smul_def ..).symm

variable [IsUltrametricDist B]

theorem add (h : IsAlmostCoboundary U c) (h' : IsAlmostCoboundary U c') : IsAlmostCoboundary U (c + c') :=
  fun δ hδ => by
  obtain ⟨u, hu, h⟩ := h δ hδ
  obtain ⟨v, hv, h'⟩ := h' δ hδ
  exact ⟨u + v, add_mem hu hv, fun γ => by simpa [add_sub_add_comm] using norm_add_le_of_le (h γ) (h' γ)⟩

theorem exists_norm_le (h : IsAlmostCoboundary U c) {δ : ℝ} (hδ : 0 < δ) (hc : ∀ γ, ‖c γ - c' γ‖ ≤ δ) :
    ∃ u ∈ U, ∀ γ, ‖γ • u - u - c' γ‖ ≤ δ :=
  (h δ hδ).imp fun _ hu => ⟨hu.1, fun γ => by simpa using norm_add_le_of_le (hu.2 γ) (hc γ)⟩

theorem of_tendsto {f : ℕ → G → B} {ε : ℕ → ℝ} (hf : ∀ n, IsAlmostCoboundary U (f n))
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ n γ, ‖f n γ - c γ‖ ≤ ε n) : IsAlmostCoboundary U c := fun _ hδ =>
  let ⟨n, hn⟩ := (hε.eventually_le_const hδ).exists
  (hf n).exists_norm_le hδ fun γ => (h n γ).trans hn

theorem exists_eq [CompleteSpace B] [IsIsometricSMul G B] (h : IsAlmostCoboundary U c) {K : ℝ}
    (ax : ∀ x : B, ∀ δ > 0, (∀ γ : G, ‖γ • x - x‖ ≤ δ) → ∃ y, (∀ γ : G, γ • y = y) ∧ ‖x - y‖ ≤ K * δ) :
    ∃ x, ∀ γ, γ • x - x = c γ := by
  choose x _ hx using fun n : ℕ => h (2⁻¹ ^ n) (by positivity)
  choose y hy near using fun n => ax (x n - x (n + 1)) (2⁻¹ ^ n) (by positivity) fun γ => by
    convert norm_sub_le_of_le (hx n γ)
      ((hx (n + 1) γ).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ)) using 2
    rw [smul_sub]; ring
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric 2⁻¹ K (by norm_num)
    (f := fun n => x n + ∑ i ∈ .range n, y i) fun n => by
      rw [dist_eq_norm, Finset.sum_range_succ]
      convert near n using 2
      ring
  refine ⟨z, fun γ => tendsto_nhds_unique ((hz.const_smul γ).sub hz) (tendsto_sub_nhds_zero_iff.1 ?_)⟩
  simpa [Finset.smul_sum, hy] using
    squeeze_zero_norm (hx · γ) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end IsAlmostCoboundary

variable (U V) in
structure IsConnectedPair : Prop where
  isClosed_left : IsClosed (U : Set B)
  isClosed_right : IsClosed (V : Set B)
  connected : ∃ K > 0, ∀ u ∈ U, ∀ v ∈ V, ∃ c : C, ‖u - c • 1‖ ≤ K * ‖u - v‖

theorem mem_sup_iff_sub {x : B} : x ∈ U.toSubmodule ⊔ V.toSubmodule ↔ ∃ u ∈ U, u - x ∈ V :=
  Submodule.mem_sup.trans <| exists_congr fun u => and_congr_right' <| by
    simp [← eq_sub_iff_add_eq', sub_mem_comm_iff (a := x)]

theorem exists_tendsto_sub_mem [CompleteSpace C] {E : Type} [NormedAddCommGroup E] [NormedSpace C E]
    {D Z : Submodule C E} (hD : IsClosed (D : Set E)) [FiniteDimensional C Z] (z : ℕ → Z) {y : ℕ → E}
    (hy : Tendsto y atTop (𝓝 0)) (mem : ∀ n, z n + y n ∈ D) :
    ∃ e : ℕ → Z, Tendsto (fun n => (e n).1) atTop (𝓝 0) ∧ ∀ n, z n - e n ∈ D.comap Z.subtype := by
  let f := D.mkQ ∘ₗ Z.subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨fun n => s (f.rangeRestrict (z n)), ?_, fun n =>
    (Submodule.Quotient.eq D).1 (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict (z n)))).symm⟩
  refine ((Z.subtype ∘ₗ s).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).comp (tendsto_subtype_rng.2 ?_)
  exact ((D.continuous_mkQ.tendsto' _ 0 (by simp)).comp hy.neg).congr fun n =>
    ((Submodule.Quotient.eq D).2 (by simpa using mem n)).symm

variable [SMulCommClass G C B]

variable (G U V) in
def splittings : Submodule C (B × (G → C)) where
  carrier := {x | ∃ u ∈ U, u - x.1 ∈ V ∧ ∀ γ, γ • u - u = x.2 γ • 1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨u, hu, hv, h⟩ ⟨u', hu', hv', h'⟩ => ⟨u + u', add_mem hu hu',
    by simpa [add_sub_add_comm] using add_mem hv hv', by simp [add_sub_add_comm, add_smul, h, h']⟩
  smul_mem' := fun a _ ⟨u, hu, hv, h⟩ => ⟨a • u, U.smul_mem hu a, by simpa [smul_sub] using V.smul_mem hv a,
    fun γ => by simp [smul_comm γ a, ← smul_sub, h, mul_smul]⟩

namespace IsConnectedPair
variable (h : IsConnectedPair U V)
include h

theorem exists_constant {x : B} (hU : x ∈ U) (hV : x ∈ V) : ∃ c : C, x = c • 1 := by
  obtain ⟨K, -, h⟩ := h.connected
  simpa [sub_eq_zero] using h x hU x hV

theorem isClosed_sup [CompleteSpace B] : IsClosed ((U.toSubmodule ⊔ V.toSubmodule : Submodule C B) : Set B) := by
  obtain ⟨K, hK, conn⟩ := h.connected
  have : CompleteSpace U := h.1.completeSpace_coe
  have : CompleteSpace V := h.2.completeSpace_coe
  let f : NormedAddGroupHom (U × V) B := ⟨fun x => x.1 - x.2, by simp [add_sub_add_comm], 2, fun x =>
    two_mul ‖x‖ ▸ _root_.norm_sub_le_of_le (norm_fst_le x) (norm_snd_le x)⟩
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rfl, -⟩ := controlled_closure_of_complete (f := f) (K := (U.toSubmodule ⊔ V.toSubmodule).toAddSubgroup)
    (add_pos hK one_pos) one_pos (fun x hx => by
      obtain ⟨u, hu, hv⟩ := mem_sup_iff_sub.1 hx
      obtain ⟨c, hc⟩ := conn u hu _ hv
      refine ⟨(⟨u, hu⟩ - c • 1, ⟨_, hv⟩ - c • 1), show u - c • 1 - (u - x - c • 1) = x by ring,
        max_le (a := ‖u - c • 1‖) (b := ‖u - x - c • 1‖) ?_ ?_⟩
      · grw [hc]; simp [add_mul]
      · grw [sub_right_comm, norm_sub_le, hc]; simp [add_mul]) x hx
  exact Submodule.sub_mem_sup y.1.2 y.2.2

theorem splitting_unique [Nontrivial B] {x : B} {β β' : G → C} (h₁ : (x, β) ∈ splittings G U V)
    (h₂ : (x, β') ∈ splittings G U V) : β = β' := by
  obtain ⟨u, hu, hv, e⟩ := sub_mem h₁ h₂
  obtain ⟨c, rfl⟩ := h.exists_constant hu (by simpa using hv)
  exact funext fun γ => by simpa [smul_comm γ c, sub_eq_zero] using (e γ).symm

variable [CompleteSpace C] [CompleteSpace B] [IsUltrametricDist B] [NormOneClass B] [IsIsometricSMul G B]

theorem exists_splitting (hU : ∀ γ : G, ∀ x ∈ U, γ • x ∈ U) (hV : ∀ γ : G, ∀ x ∈ V, γ • x ∈ V)
    {Z : Submodule C B} [FiniteDimensional C Z] (hZ : ∀ γ : G, ∀ x ∈ Z, γ • x = x) {K : ℝ}
    (ax : ∀ x : B, ∀ δ > 0, (∀ γ : G, ‖γ • x - x‖ ≤ δ) →
      ∃ u ∈ U, ∃ v ∈ V, ∃ z ∈ Z, (∀ γ : G, γ • u = u) ∧ ‖x - (u + v + z)‖ ≤ K * δ)
    {F : Submodule C (G → C)} (hF : ∀ β ∈ F, IsAlmostCoboundary U (β · • 1) ∧ IsAlmostCoboundary V (β · • 1))
    (rank : finrank C Z ≤ finrank C F) :
    ∃ ι : Z →ₗ[C] G → C, ι.range = F ∧ ∀ z : Z, (z.1, ι z) ∈ splittings G U V := by
  obtain ⟨K', -, conn⟩ := h.connected
  obtain ⟨ι, hι⟩ := exists_linear_selection (splittings G U V)
  let Z₀ := (U.toSubmodule ⊔ V.toSubmodule).comap Z.subtype
  have split (z : Z) (hz : z ∈ Z₀) : (z.1, ι z) ∈ splittings G U V := by
    obtain ⟨u, hu, hv⟩ := mem_sup_iff_sub.1 hz
    choose β hβ using fun γ : G => h.exists_constant (sub_mem (hU γ u hu) hu)
      (by simpa [smul_sub, hZ γ _ z.2] using sub_mem (hV γ _ hv) hv)
    exact hι _ β ⟨u, hu, hv, hβ⟩
  have le : F ≤ Z₀.map (ι ∘ₗ Z.subtype) := fun β hβ => by
    obtain ⟨δ, -, hδ, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose u hu h₁ using fun n => (hF β hβ).1 _ (hδ n)
    choose v hv h₂ using fun n => (hF β hβ).2 _ (hδ n)
    choose u' hu' v' hv' z hz inv near using fun n => ax (u n - v n) _ (hδ n) fun γ => by
      convert norm_sub_le_of_le (h₁ n γ) (h₂ n γ) using 2
      rw [smul_sub]; ring
    replace near := squeeze_zero_norm near (mul_zero K ▸ lim.const_mul K)
    obtain ⟨e, he, mem⟩ := exists_tendsto_sub_mem h.isClosed_sup (fun n => ⟨z n, hz n⟩) near fun n =>
      mem_sup_iff_sub.2 ⟨_, sub_mem (hu n) (hu' n), by convert add_mem (hv n) (hv' n) using 1; ring⟩
    refine (Submodule.closed_of_finiteDimensional _).mem_of_tendsto (b := atTop) (f := fun n => ι (z n - e n))
      (tendsto_pi_nhds.2 fun γ => tendsto_sub_nhds_zero_iff.1 ?_) (.of_forall fun n => ⟨_, mem n, rfl⟩)
    refine squeeze_zero_norm (a := fun n => δ n + K' * ‖u n - v n - (u' n + v' n + z n) + e n‖) (fun n => ?_)
      (by simpa using lim.add ((near.add he).norm.const_mul K'))
    obtain ⟨w, hw, hw', eq⟩ := split _ (mem n)
    simp only [Submodule.coe_sub] at hw' eq
    obtain ⟨c, hc⟩ := conn _ (sub_mem (sub_mem (hu n) (hu' n)) hw) _ (sub_mem (add_mem (hv n) (hv' n)) hw')
    rw [← norm_algebraMap' B, Algebra.algebraMap_eq_smul_one, sub_smul, ← eq]
    convert _root_.norm_sub_le_of_le (h₁ n γ) ((norm_conj_sub_le γ _).trans hc) using 2
    · simp only [smul_sub, inv, smul_comm γ c, smul_one]; ring
    · ring_nf
  have top : Z₀ = ⊤ := Submodule.eq_top_of_finrank_eq <| Z₀.finrank_le.antisymm <|
    rank.trans <| (Submodule.finrank_mono le).trans (Submodule.finrank_map_le ..)
  rw [top, Submodule.map_top] at le
  exact ⟨_, (Submodule.eq_of_le_of_finrank_le le ((LinearMap.finrank_range_le _).trans rank)).symm,
    fun z => split z (top ▸ trivial)⟩

end IsConnectedPair

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
