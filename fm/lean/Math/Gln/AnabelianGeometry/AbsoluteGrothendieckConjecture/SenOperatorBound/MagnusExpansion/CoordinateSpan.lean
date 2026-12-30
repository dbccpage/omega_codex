import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.SubgroupGenerators
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem isHom_map_one₃ {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {l : F → ℤ_[p]}
    (hl : IsHom p V l) : l 1 = 0 := by
  have := hl.2 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  simpa using this

theorem isHom_map_inv₄ {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {l : F → ℤ_[p]}
    (hl : IsHom p V l) (x : F) (hx : x ∈ V) : l x⁻¹ = -l x := by
  have := hl.2 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, isHom_map_one₃ p hl] at this
  exact eq_neg_of_add_eq_zero_right this.symm

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {N : Subgroup F} [N.Normal] [Fintype (F ⧸ N)] [DecidableEq (F ⧸ N)] {R j : ℕ}
  {b : Fin R → (⊤ : Subgroup N)} {μ : N → List (Fin R) → ℤ_[p]} {ν : F → (F ⧸ N) × W0 R j → ℤ_[p]}

theorem continuous_cosetMagnusCoordinate (hμ : IsMagnusSeries₂ p b μ)
    (hν : ∀ (v : N) (q q' : F ⧸ N) (w : W0 R j), ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0)
    (hNo : IsOpen (N : Set F)) : ∀ i, Continuous fun y => ν y i := by
  rintro ⟨q', w⟩
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  set q0 : F ⧸ N := (QuotientGroup.mk y0 : F ⧸ N)
  set C : Set F := (fun y => y * q0.out⁻¹) ⁻¹' (N : Set F) with hC
  have hCo : IsOpen C := hNo.preimage (continuous_id.mul continuous_const)
  have hy0 : y0 ∈ C := mul_quotient_out_inv_mem₂ N y0
  have hφ : Continuous fun v : N => ν (↑v * q0.out) (q', w) := by
    by_cases h : q0 = q'
    · simp only [hν, h, if_true]; exact hμ.1 _
    · simp only [hν, h, if_false]; exact continuous_const
  refine ContinuousOn.continuousAt ?_ (hCo.mem_nhds hy0)
  rw [continuousOn_iff_continuous_domRestrict]
  have : C.domRestrict (fun y => ν y (q', w)) = (fun v : N => ν (↑v * q0.out) (q', w)) ∘
      (fun y : C => (⟨y.1 * q0.out⁻¹, y.2⟩ : N)) := by
    funext y; simp [Set.domRestrict]
  rw [this]
  exact hφ.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)

theorem dif_cosetMagnusCoordinate_eq_zero (hμ : IsMagnusSeries₂ p b μ)
    (hν : ∀ (v : N) (q q' : F ⧸ N) (w : W0 R j), ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0)
    (i : (F ⧸ N) × W0 R j) (l : List F) (hl : ∀ v ∈ l, v ∈ N) (hlen : l.length = j + 1) (y : F) :
    dif l (fun z => ν (z * y) i) = 0 := by
  obtain ⟨q', w⟩ := i
  obtain ⟨l', rfl, hl'⟩ := exists_list_subtype_map_val_eq l hl
  set q : F ⧸ N := (QuotientGroup.mk y : F ⧸ N)
  set v0 : N := ⟨y * q.out⁻¹, mul_quotient_out_inv_mem₂ N y⟩ with hv0
  rw [dif_map_subtype_val]
  have e : (fun z : N => ν (↑z * y) (q', w)) = fun z : N => if q = q' then μ (z * v0) w.1 else 0 := by
    funext z
    rw [← hν (z * v0) q q' w]
    congr 1
    simp [hv0, mul_assoc]
  rw [e]
  by_cases hq : q = q'
  · simp only [hq, if_true]
    exact denseSubmonoid_low p hμ l' w.1 v0 (by have := w.2; simp at hlen; omega)
  · simp only [hq, if_false]
    exact dif_fun_zero l'

theorem span_range_cosetMagnusCoordinate_eq_top (hμ : IsMagnusSeries₂ p b μ)
    (hν : ∀ (v : N) (q q' : F ⧸ N) (w : W0 R j), ν (v * q.out) (q', w) = if q = q' then μ v w.1 else 0) :
    Submodule.span ℤ_[p] (Set.range ν) = ⊤ := by
  have key : ∀ (q : F ⧸ N) (w : W0 R j), (fun i : (F ⧸ N) × W0 R j => if (q, w) = i then (1 : ℤ_[p]) else 0)
      ∈ Submodule.span ℤ_[p] (Set.range ν) := by
    intro q w
    have hmem := dif_span p (Submodule.span ℤ_[p] (Set.range ν)) ((bw b w.1).map Subtype.val)
      (fun z => ν (z * q.out)) (fun z => Submodule.subset_span ⟨_, rfl⟩)
    convert hmem using 1
    funext ⟨q', w'⟩
    have hev := dif_fun_map (Pi.evalAddMonoidHom (fun _ : (F ⧸ N) × W0 R j => ℤ_[p]) (q', w'))
      ((bw b w.1).map Subtype.val) (fun z => ν (z * q.out))
    simp only [Pi.evalAddMonoidHom_apply] at hev
    rw [← hev, dif_map_subtype_val]
    simp only [hν]
    by_cases hq : q = q'
    · subst hq
      simp only [if_true]
      rw [dif_bw_magnus_coordinate p hμ]
      simp [Prod.ext_iff, Subtype.ext_iff, eq_comm]
    · simp only [hq, if_false, dif_fun_zero]
      simp [Prod.ext_iff, hq]
  rw [eq_top_iff]
  intro x _
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (key i.1 i.2)

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
