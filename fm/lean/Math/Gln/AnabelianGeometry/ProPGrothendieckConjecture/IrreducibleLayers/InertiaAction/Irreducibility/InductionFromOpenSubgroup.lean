import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix

theorem exists_induced_matrix_rep_of_openSubgroup {E R : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Ring R] [Nontrivial R] [TopologicalSpace R] (V : Subgroup E) (o : IsOpen (V : Set E))
    [Fintype (E ⧸ V)] [DecidableEq (E ⧸ V)] (τ : V →* R) (c : Continuous τ) : ∃ σ : E →* Matrix (E ⧸ V) (E ⧸ V) R, Continuous σ ∧ ∀ g, σ g = 1 → ∃ h : g ∈ V, τ ⟨g, h⟩ = 1 := by
  classical
  let f : E → R := fun g => if h : g ∈ V then τ ⟨g, h⟩ else 0
  have f1 : ∀ g (h : g ∈ V), f g = τ ⟨g, h⟩ := fun g h => dif_pos h
  have f0 : ∀ g ∉ V, f g = 0 := fun g h => dif_neg h
  have fm : ∀ g ∈ V, ∀ y, f (g * y) = f g * f y := fun g h y => by
    by_cases k : y ∈ V
    · rw [f1 g h, f1 y k, f1 _ (mul_mem h k), ← map_mul]; rfl
    · rw [f0 y k, f0 _ fun l => k ((V.mul_mem_cancel_left h).1 l), mul_zero]
  have fc : Continuous f := continuous_iff_continuousAt.2 fun g => by
    by_cases h : g ∈ V
    · refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (o.mem_nhds h)
      exact c.congr fun y => (f1 y y.2).symm
    · exact (continuousOn_const.congr fun y k => f0 y k).continuousAt ((V.isClosed_of_isOpen o).isOpen_compl.mem_nhds h)
  refine ⟨⟨⟨fun g => of fun a b => f (a.out⁻¹ * g * b.out), ?_⟩, fun g y => ?_⟩, continuous_matrix fun a b => fc.comp (by fun_prop), fun g h => ?_⟩
  · ext a b
    by_cases e : a = b
    · subst e
      simp only [of_apply, mul_one, inv_mul_cancel, one_apply_eq, f1 1 V.one_mem]
      exact map_one τ
    · rw [of_apply, one_apply_ne e, mul_one]
      exact f0 _ fun h => e (by simpa using QuotientGroup.eq.2 h)
  · ext a b
    have k : ∀ d : E ⧸ V, a.out⁻¹ * g * d.out ∈ V ↔ d = (g⁻¹ * a.out : E) := fun d => by
      rw [eq_comm]
      conv_rhs => rw [← d.out_eq]
      exact (QuotientGroup.eq.trans (by simp)).symm
    simp only [mul_apply, of_apply]
    rw [Finset.sum_eq_single ((g⁻¹ * a.out : E) : E ⧸ V) (fun d _ e => by rw [f0 _ (mt (k d).1 e), zero_mul]) (by simp), ← fm _ ((k _).2 rfl)]
    congr 1
    group
  · have e : f (((1 : E) : E ⧸ V).out⁻¹ * g * ((1 : E) : E ⧸ V).out) = 1 := (congrFun (congrFun h _) _).trans (one_apply_eq _)
    have w : ((1 : E) : E ⧸ V).out ∈ V := by simpa using QuotientGroup.eq.1 ((1 : E) : E ⧸ V).out_eq.symm
    generalize ((1 : E) : E ⧸ V).out = u at e w
    have m : u⁻¹ * g * u ∈ V := by_contra fun n => zero_ne_one ((f0 _ n).symm.trans e)
    have m' : g ∈ V := (V.mul_mem_cancel_left (inv_mem w)).1 ((V.mul_mem_cancel_right w).1 m)
    refine ⟨m', ?_⟩
    rw [show (⟨g, m'⟩ : V) = ⟨u, w⟩ * ⟨_, m⟩ * (⟨u, w⟩ : V)⁻¹ from Subtype.ext (by simp [mul_assoc]), map_mul, map_mul, ← f1 _ m, e, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem inductionFromOpenSubgroup_holds : TA := by
  intro p _ E _ _ _ _ U m τ c
  classical
  let ι : Matrix (Fin m) (Fin m) ℤ_[p] →+* Matrix (Fin m) (Fin m) ℚ_[p] := PadicInt.Coe.ringHom.mapMatrix
  have ij : Function.Injective ι := map_injective Subtype.val_injective
  have ir : ∀ A, A ∈ ι.range ↔ ∀ i j, ‖A i j‖ ≤ 1 := fun A => ⟨by rintro ⟨B, rfl⟩ i j; exact (B i j).2, fun h => ⟨of fun i j => ⟨A i j, h i j⟩, rfl⟩⟩
  have io : IsOpen (ι.range : Set (Matrix (Fin m) (Fin m) ℚ_[p])) := by
    rw [show (ι.range : Set _) = ⋂ i, ⋂ j, (fun A => A i j) ⁻¹' Metric.closedBall (0 : ℚ_[p]) 1 from Set.ext fun A => (ir A).trans (by simp)]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (by fun_prop)
  let W : Subgroup U :=
    { carrier := {u | τ u ∈ ι.range ∧ τ u⁻¹ ∈ ι.range}
      mul_mem' := fun h k => ⟨by rw [map_mul]; exact mul_mem h.1 k.1, by rw [_root_.mul_inv_rev, map_mul]; exact mul_mem k.2 h.2⟩
      one_mem' := ⟨by rw [map_one]; exact one_mem _, by rw [inv_one, map_one]; exact one_mem _⟩
      inv_mem' := fun h => ⟨h.2, by rw [inv_inv]; exact h.1⟩ }
  let V : Subgroup E := W.map U.toSubgroup.subtype
  have o : IsOpen (V : Set E) := U.isOpen.isOpenMap_subtype_val _ ((io.preimage c).inter (io.preimage (c.comp (continuous_inv (G := U.toSubgroup)))))
  have le : ∀ g : V, g.1 ∈ U := by rintro ⟨_, u, _, rfl⟩; exact u.2
  have mi : ∀ g : V, τ ⟨g, le g⟩ ∈ ι.range := by rintro ⟨_, u, h, rfl⟩; exact h.1
  let t : V → Matrix (Fin m) (Fin m) ℤ_[p] := fun g => of fun i j => ⟨τ ⟨g, le g⟩ i j, (ir _).1 (mi g) i j⟩
  have ht : ∀ g, ι (t g) = τ ⟨g, le g⟩ := fun _ => rfl
  have tc : Continuous t := continuous_matrix fun i j => Continuous.subtype_mk ((c.comp (continuous_subtype_val.subtype_mk le)).matrix_elem i j) _
  have := V.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (E ⧸ V)
  obtain ⟨σ, s1, s2⟩ := exists_induced_matrix_rep_of_openSubgroup (R := Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℤ_[p]) V o ⟨⟨fun g => fromBlocks (t g) 0 0 1, by
      rw [show t 1 = 1 from ij (by rw [ht, map_one]; exact map_one τ), fromBlocks_one]⟩, fun g y => by
      change fromBlocks (t _) 0 0 1 = fromBlocks (t _) 0 0 1 * fromBlocks (t _) 0 0 1
      rw [show t (g * y) = t g * t y from ij (by rw [map_mul, ht, ht, ht, ← map_mul]; rfl)]
      simp [fromBlocks_multiply]⟩ (tc.matrix_fromBlocks continuous_const continuous_const continuous_const)
  let φ := (compRingEquiv (E ⧸ V) (Fin m ⊕ Unit) ℤ_[p]).trans (reindexAlgEquiv ℤ_[p] ℤ_[p] (Fintype.equivFin _)).toRingEquiv
  refine ⟨_, φ.toMonoidHom.comp σ, continuous_matrix fun i j => (s1.matrix_elem _ _).matrix_elem _ _, fun g h => ?_⟩
  obtain ⟨k, e⟩ := s2 g (φ.injective (h.trans (map_one φ).symm))
  refine ⟨⟨g, le ⟨g, k⟩⟩, (ht ⟨g, k⟩).symm.trans ?_, rfl⟩
  rw [show t ⟨g, k⟩ = 1 from (fromBlocks_inj.1 (e.trans fromBlocks_one.symm)).1, map_one]
end ProPGrothendieck.IR.LogKillsPowerClasses
