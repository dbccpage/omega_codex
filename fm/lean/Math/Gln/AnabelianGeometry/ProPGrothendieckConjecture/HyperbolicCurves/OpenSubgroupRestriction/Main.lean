import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.GermFilter

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Topology
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {Q : Type} [Group Q] [TopologicalSpace Q] {π : X.Au → Q}
theorem co_one (h : IsUnramifiedContinuousMap X t B J π) : π 1 = 1 := by
  have := h.mul 1 J.one_mem 1 J.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this
theorem co_inv (h : IsUnramifiedContinuousMap X t B J π) {s : X.Au} (hs : s ∈ J) : π s⁻¹ = (π s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h.mul _ (inv_mem hs) _ hs, inv_mul_cancel, co_one h])
def co_sub (h : IsUnramifiedContinuousMap X t B J π) (O : Subgroup Q) : Subgroup X.Au where
  carrier := {s | s ∈ J ∧ π s ∈ O}
  one_mem' := ⟨J.one_mem, by rw [co_one h]; exact O.one_mem⟩
  mul_mem' a b := ⟨J.mul_mem a.1 b.1, by rw [h.mul _ a.1 _ b.1]; exact O.mul_mem a.2 b.2⟩
  inv_mem' a := ⟨J.inv_mem a.1, by rw [co_inv h a.1]; exact O.inv_mem a.2⟩
theorem co_rc0 (h : IsUnramifiedContinuousMap X t B J π) (O : OpenSubgroup Q) : IsUnramifiedContinuousRep X t B (co_sub h O.toSubgroup) (n := 0) 1 :=
  ⟨h.rc.1, h.rc.2.1, fun _ hs => h.rc.2.2.1 hs.1, rfl, fun _ _ _ _ => (mul_one _).symm,
    fun _ _ => gm_mono_germ (gm_and_germ (gm_mem_of_rc h.rc) (h.con O)) fun _ a => ⟨a, fun i => i.elim0⟩, fun V hV s hs e =>
      have a := (h.rc.2.2.2.2.2.2 V hV s hs e).1
      ⟨⟨a, by rw [h.ur V hV s a e]; exact O.toSubgroup.one_mem⟩, rfl⟩⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem co_tend (h : IsUnramifiedContinuousMap X t B J π) (O : OpenSubgroup Q) : Tendsto π (automorphismGermFilter X) (𝓝[O] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨fun U hU => ?_, gm_iff_eventually_germFilter.1 (h.con O)⟩
  obtain ⟨W, hW, o, m⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  exact (gm_iff_eventually_germFilter.1 (h.con N.toOpenSubgroup)).mono fun s hs => hW (hN hs)
theorem co_rc (h : IsUnramifiedContinuousMap X t B J π) (O : OpenSubgroup Q) {n : ℕ} {ρ : Q → Matrix (Fin n) (Fin n) ℂ_[p]} (c : ContinuousOn ρ O) (o : ρ 1 = 1)
    (m : ∀ a ∈ O, ∀ b ∈ O, ρ (a * b) = ρ a * ρ b) : IsUnramifiedContinuousRep X t B (co_sub h O.toSubgroup) (ρ ∘ π) := by
  refine rc_of_mul_tendsto_unramified (co_rc0 h O) (fun s hs s' hs' => ?_) (by simp [co_one h, o]) ?_ fun V hV s hs e => ?_
  · simp only [Function.comp, h.mul _ hs.1 _ hs'.1]
    exact m _ hs.2 _ hs'.2
  · have := Tendsto.comp (c 1 O.toSubgroup.one_mem) (co_tend h O)
    rwa [o] at this
  · simp only [Function.comp, h.ur V hV s (h.rc.2.2.2.2.2.2 V hV s hs e).1 e, o]
theorem co_mp (h : IsUnramifiedContinuousMap X t B J π) (O : OpenSubgroup Q) {R : Type} [Group R] [TopologicalSpace R] {q : Q → R} (c : ContinuousOn q O)
    (m : ∀ a ∈ O, ∀ b ∈ O, q (a * b) = q a * q b) : IsUnramifiedContinuousMap X t B (co_sub h O.toSubgroup) (q ∘ π) := by
  have o : q 1 = 1 := by
    have := m 1 O.toSubgroup.one_mem 1 O.toSubgroup.one_mem
    rw [mul_one] at this
    exact left_eq_mul.1 this
  refine ⟨co_rc0 h O, fun _ hs => h.ft hs.1, h.ne, fun s hs s' hs' => ?_, fun N => ?_, fun V hV s hs e => ?_⟩
  · simp only [Function.comp, h.mul _ hs.1 _ hs'.1]
    exact m _ hs.2 _ hs'.2
  · have := Tendsto.comp (c 1 O.toSubgroup.one_mem) (co_tend h O)
    rw [o] at this
    exact gm_iff_eventually_germFilter.2 (this N.mem_nhds_one)
  · simp only [Function.comp, h.ur V hV s hs.1 e, o]
theorem affine_matrix_cocycle_comp_openSubgroup (h : IsUnramifiedContinuousMap X t B J π) (O : OpenSubgroup Q) {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) :
    IsUnramifiedContinuousRep X t B (co_sub h O.toSubgroup) fun s => !![(ψ ∘ π) s, (c ∘ π) s; 0, 1] := by
  have c1 : c 1 = 0 := by
    have := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
    rw [mul_one, z.2.2.1, one_mul] at this
    exact left_eq_add.1 this
  refine co_rc h O (ρ := fun u => !![ψ u, c u; 0, 1]) ?_ (by simp [z.2.2.1, c1, Matrix.one_fin_two]) fun a ha b hb => ?_
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    exacts [z.1, z.2.1, continuousOn_const, continuousOn_const]
  · simp [(z.2.2.2 a ha b hb).1, (z.2.2.2 a ha b hb).2, add_comm]
end
theorem co_holds : RestrictionCompositionFormRules := by
  intro p _ X hp t B J Q _ _ _ _ _ _ π h O
  refine ⟨⟨co_sub h O.toSubgroup, fun _ => Iff.rfl, fun _ _ => co_rc h O, fun _ _ _ _ => co_mp h O⟩, fun ψ c z => ⟨fun ψ' c' e e' => ?_, fun a c' z' => ?_, ?_, ?_⟩⟩
  · funext V
    exact cr_congr_germ (gm_mono_germ (h.con O) fun s hs => ⟨e hs, e' hs⟩)
  · funext V
    have := cr_linear_combination fieldNaturality_holds hp V.2 (affine_matrix_cocycle_comp_openSubgroup h O z) (affine_matrix_cocycle_comp_openSubgroup h O z') a 1
    simp only [one_mul] at this
    exact this
  · rintro rfl
    obtain ⟨n, a, G, l, e, -⟩ := hv_holds₂ p X hp t B _ (c ∘ π) (affine_matrix_cocycle_comp_openSubgroup h O z) (fun _ hs => h.ft hs.1) h.ne
    exact ⟨n, a, G, fun V => ⟨fun i => (l i).2.1 V V.2, e V V.2⟩⟩
  · intro s hs V W e
    have k := th_conj_smul fieldNaturality_holds hp V.2 (affine_matrix_cocycle_comp_openSubgroup h O z) (h.rc.2.2.1 hs) (mem_Fx_singleton_iff.1 (h.ft hs))
    unfold CocycleForm
    rw [e]
    refine Eq.trans ?_ (congrFun (congrFun k 0) 1)
    refine cr_congr_germ (ψ' := fun g => ψ (π (s⁻¹ * g * s))) (c' := fun g => c (π (s⁻¹ * g * s))) (gm_of_rc_of_forall_mem h.rc fun g hg => ?_)
    simp only [Function.comp, h.mul _ (mul_mem (inv_mem hs) hg) _ hs, h.mul _ (inv_mem hs) _ hg, co_inv h hs, and_self]
end ProPGrothendieck.HyperbolicCurves
