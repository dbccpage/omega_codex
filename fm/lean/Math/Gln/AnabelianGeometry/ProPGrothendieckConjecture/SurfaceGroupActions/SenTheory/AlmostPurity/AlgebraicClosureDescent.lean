import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.TraceTransitivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_algebraic_approx_fixed_by_stabilizer (e : ℂ_[p]) (ε : ℝ) (hε : 0 < ε) : ∃ y : Qb p, (∀ s : padicAbsGaloisGroup p, s • e = e → s y = y) ∧ ‖e - y‖ < ε := by
  let Z : ClosedSubgroup (padicAbsGaloisGroup p) := ⟨MulAction.stabilizer _ e, isClosed_eq (continuous_padicAbsGalois_orbit e) continuous_const⟩
  let F : Subfield ℂ_[p] := (fixedField Z.1).toSubfield.map (algebraMap (Qb p) ℂ_[p])
  have hF : ∀ a ∈ fixedField Z.1, (a : ℂ_[p]) ∈ F.topologicalClosure := fun a ha => Subfield.le_topologicalClosure _ ⟨a, ha, rfl⟩
  have hq : ∀ q, algebraMap ℚ_[p] ℂ_[p] q ∈ F.topologicalClosure := fun q => hF _ (IntermediateField.algebraMap_mem _ q)
  have hd : Dense {s : ℂ_[p] | IsAlgebraic F.topologicalClosure s} := by
    refine UniformSpace.Completion.denseRange_coe.mono ?_
    rintro _ ⟨a, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a).ringHom_of_comp_eq ((algebraMap ℚ_[p] ℂ_[p]).codRestrict _ hq) (algebraMap (Qb p) ℂ_[p])
      (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨y, hy, hn⟩ := AbsoluteGrothendieck.GaussFields.HyodoTheorem.ax_lemma_of_dense_algebraic (p := p) _ (Subfield.isClosed_topologicalClosure F) padicComplex_norm_prime₄ hd e 0 fun σ h1 h2 => by
    let ψ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p] := { σ with commutes' := fun q => h2 _ (hq q) }
    let u : padicAbsGaloisGroup p := ψ.restrictNormal (Qb p)
    have hu : ∀ a : Qb p, ((u a : Qb p) : ℂ_[p]) = σ a := fun a => ψ.restrictNormal_commutes (Qb p) a
    have hm : u ∈ Z.1 := by
      refine (InfiniteGalois.fixingSubgroup_fixedField Z).le ?_
      rw [IntermediateField.mem_fixingSubgroup_iff]
      exact fun a ha => UniformSpace.Completion.coe_injective (PadicAlgCl p) ((hu a).trans (h2 _ (hF a ha)))
    have hall : (fun x : ℂ_[p] => u • x) = σ := UniformSpace.Completion.denseRange_coe.equalizer (galoisExtendCompletion_continuous u)
      (AddMonoidHomClass.isometry_of_norm σ h1).continuous (funext fun a => (padicAbsGalois_smul_coe u a).trans (hu a))
    have he : u • e = e := hm
    rw [← congrFun hall e, he, sub_self, norm_zero]
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hn
  obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hy ε hε
  exact ⟨a, fun s hs => ha ⟨s, hs⟩, by rw [hn, ← dist_eq_norm]; exact h⟩
theorem norm_relativeGroupTrace_le {J N : Subgroup (padicAbsGaloisGroup p)} (x : ℂ_[p]) : ‖relativeGroupTrace J N x‖ ≤ ‖x‖ :=
  relativeGroupTrace_induction (‖·‖ ≤ ‖x‖) (by simp) (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)) fun s _ => (norm_padicAbsGalois_smul s x).le
theorem exists_algebraic_T1_norm_le {J N : Subgroup (padicAbsGaloisGroup p)} {α : ℂ_[p]} (h : T1 J N α) : ∃ x : Qb p, T1 J N x ∧ ‖x‖ ≤ ‖α‖ := by
  have := finiteIndex_of_traceOne h
  obtain ⟨y, hy, hn⟩ := exists_algebraic_approx_fixed_by_stabilizer α 1 one_pos
  have fy : ∀ s ∈ J ⊓ N, s • y = y := fun s hs => hy s (h.1 s hs)
  have e : relativeGroupTrace J N (y : ℂ_[p]) = ((relativeGroupTrace J N y : Qb p) : ℂ_[p]) :=
    relativeGroupTrace_map_comap (MonoidHom.id _) (fun _ h => h) (fun _ _ => Iff.rfl) (fun s hs => ⟨s, hs, by simp⟩) (algebraMap (Qb p) ℂ_[p]).toAddMonoidHom
      (algebraMap (Qb p) ℂ_[p]).injective (fun s _ => (padicAbsGalois_smul_coe s y).symm) fy
  have h1 : relativeGroupTrace J N α = 1 := h.2
  have h2 : ‖(1 : ℂ_[p]) - (relativeGroupTrace J N y : Qb p)‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_one, ← e, ← h1, ← relativeGroupTrace_sub]; exact (norm_relativeGroupTrace_le _).trans_lt hn
  have key : ∀ a b : ℂ_[p], ‖a - b‖ < ‖a‖ → ‖b‖ = ‖a‖ := fun a b hab => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := -(a - b)) (by rw [norm_neg]; exact hab.ne')
    rwa [norm_neg, max_eq_left hab.le, show a + -(a - b) = b by ring] at this
  have h3 : ‖relativeGroupTrace J N y‖ = 1 := by rw [← PadicComplex.norm_extends, key _ _ h2, norm_one]
  have h4 : ‖y‖ = ‖α‖ := by
    rw [← PadicComplex.norm_extends]
    exact key _ _ (hn.trans_le (by simpa [h1] using norm_relativeGroupTrace_le (J := J) (N := N) α))
  have h5 : ∀ s ∈ J, s • (relativeGroupTrace J N y)⁻¹ = (relativeGroupTrace J N y)⁻¹ := fun s hs => by rw [smul_inv'', smul_relativeGroupTrace fy hs]
  refine ⟨(relativeGroupTrace J N y)⁻¹ * y, ⟨fun s hs => by rw [smul_mul', h5 s hs.1, fy s hs], (relativeGroupTrace_mul_left h5 y).trans (inv_mul_cancel₀ fun h0 => ?_)⟩, ?_⟩
  · simp [h0] at h3
  · rw [norm_mul, norm_inv, h3, h4, inv_one, one_mul]
end
open AbsoluteGrothendieck.SenOperatorRankOne.Arch in
theorem gba_holds : GBa := by
  intro p hp h2 J N U M hJ hN hM
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  let i := (padicInertiaSubgroup p).subtype
  have hn : (W.1.1.comap i).Normal := W.2.comap i
  obtain ⟨α, a1, a2, Q, q1, q2, q3⟩ := AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p h3 (Real.logb p M) (Real.logb_pos hp1 hM) (W.1.1.comap i) (J.comap i ⊔ W.1.1.comap i)
    (W.isOpen.preimage continuous_subtype_val) le_sup_right fun g _ h hh => hn.conj_mem h hh g
  rw [Real.rpow_logb (by linarith) hp1.ne' (by linarith)] at a2
  have f1 : ∀ s ∈ ((J.comap i ⊔ W.1.1.comap i) ⊓ cyclotomicCharKer p) ⊓ W.1.1.comap i, s • α = α := fun s hs => a1 s ⟨hs.2, hs.1.2⟩
  have t1 : T1 ((J.comap i ⊔ W.1.1.comap i) ⊓ cyclotomicCharKer p) (W.1.1.comap i) α := ⟨f1, (relativeGroupTrace_eq_finset_sum Q q1 q2 f1).trans q3⟩
  have t2 : T1 (J.comap i) (W.1.1.comap i) α := traceOne_restrict (le_inf le_sup_left fun s hs => (hJ hs).2) (fun s hs => by
    have : s ∈ ((J.comap i ⊔ W.1.1.comap i : Subgroup _) : Set _) := hs.1
    rw [Subgroup.mul_normal] at this
    obtain ⟨j, hj, w, hw, rfl⟩ := this
    exact ⟨j, hj, by simpa using hw⟩) t1
  have f3 : ∀ s ∈ J ⊓ W.1.1, s • α = α := fun s hs => t2.1 ⟨s, (hJ hs.1).1⟩ hs
  have t3 : T1 J W.1.1 α := ⟨f3, (relativeGroupTrace_map i (fun _ h => h) (fun _ _ => Iff.rfl) (fun s hs => ⟨⟨s, (hJ hs).1⟩, hs, by simp [i]⟩) (AddMonoidHom.id _)
    Function.injective_id (fun _ _ => rfl) f3).trans t2.2⟩
  have := finiteIndex_of_traceOne t3
  obtain ⟨x, hx, hx'⟩ := exists_algebraic_T1_norm_le (traceOne_relativeGroupTrace (K := N) (fun s hs => hN ⟨hs.1, hW hs.2⟩) t3)
  exact ⟨x, hx, hx'.trans ((norm_relativeGroupTrace_le α).trans a2)⟩
end ProPGrothendieck.SenTheoryCharts
