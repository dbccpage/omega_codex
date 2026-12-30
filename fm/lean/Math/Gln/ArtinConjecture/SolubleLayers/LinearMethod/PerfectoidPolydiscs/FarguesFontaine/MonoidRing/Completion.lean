import Mathlib
noncomputable section
open Filter Topology UniformSpace
namespace ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
variable {A I : Type} [CommRing A]

structure SeminormFamilyCompletion (ν : I → RingSeminorm A) where
  B : Type
  [ring : CommRing B]
  [top : TopologicalSpace B]
  [topRing : IsTopologicalRing B]
  [t2 : T2Space B]
  j : A →+* B
  N : I → RingSeminorm B
  N_j : ∀ t x, N t (j x) = ν t x
  na : ∀ t, IsNonarchimedean (N t)
  cont : ∀ t, Continuous (N t)
  dense : DenseRange j
  tendsto : ∀ (x : ℕ → B) w, (∀ t, Tendsto (fun n => N t (w - x n)) atTop (𝓝 0)) → Tendsto x atTop (𝓝 w)
  complete : ∀ x : ℕ → B, (∀ t, Tendsto (fun n => N t (x (n + 1) - x n)) atTop (𝓝 0)) → ∃ w, ∀ t, Tendsto (fun n => N t (w - x n)) atTop (𝓝 0)
  endo : ∀ (f : A →+* A) (s : I → I), (∀ t x, ν t (f x) ≤ ν (s t) x) → ∃ F : B →+* B, Continuous F ∧ ∀ x, F (j x) = j (f x)
  univ : ∀ (D : Type) [NormedCommRing D] [CompleteSpace D] (f : A →+* D) t, (∀ x, ‖f x‖ ≤ ν t x) → ∃ g : B →+* D, (∀ x, g (j x) = f x) ∧ ∀ w, ‖g w‖ ≤ N t w
attribute [instance] SeminormFamilyCompletion.ring SeminormFamilyCompletion.top SeminormFamilyCompletion.topRing SeminormFamilyCompletion.t2

theorem exists_banach (ν : RingSeminorm A) (na : IsNonarchimedean ν) : ∃ (C : Type) (_ : NormedCommRing C) (_ : CompleteSpace C) (_ : IsUltrametricDist C) (j : A →+* C),
    (∀ x, ‖j x‖ = ν x) ∧ ∀ (D : Type) [NormedCommRing D] [CompleteSpace D] (f : A →+* D), (∀ x, ‖f x‖ ≤ ν x) → ∃ g : C →+* D, (∀ x, g (j x) = f x) ∧ ∀ w, ‖g w‖ ≤ ‖w‖ := by
  let _ : SeminormedCommRing A := { ‹CommRing A›, ν.toAddGroupSeminorm.toSeminormedAddCommGroup with norm_mul_le := map_mul_le_mul ν }
  refine ⟨Completion A, inferInstance, inferInstance, IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_, Completion.coeRingHom,
    Completion.norm_coe, fun D _ _ f h => ?_⟩
  · refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => ?_
    simp only [← Completion.coe_add, Completion.norm_coe]; exact na x y
  have c := AddMonoidHomClass.continuous_of_bound f 1 fun x => (h x).trans (one_mul ‖x‖).ge
  exact ⟨Completion.extensionHom f c, Completion.extensionHom_coe f c, fun w => Completion.induction_on w (isClosed_le Completion.continuous_extension.norm continuous_norm)
    fun x => by rw [Completion.extensionHom_coe, Completion.norm_coe]; exact h x⟩

theorem nonempty_completion₂ (ν : I → RingSeminorm A) (na : ∀ t, IsNonarchimedean (ν t)) : Nonempty (SeminormFamilyCompletion ν) := by
  choose C _ _ _ j hj u using fun t => exists_banach _ (na t)
  obtain ⟨B, e⟩ : ∃ B : Subring (∀ t, C t), (B : Set _) = closure (Set.range (RingHom.pi j)) := ⟨(RingHom.pi j).range.topologicalClosure, rfl⟩
  let π := fun t => (Pi.evalRingHom C t).comp B.subtype
  have cπ : ∀ t, Continuous (π t) := fun t => (continuous_apply t).comp continuous_subtype_val
  refine ⟨⟨B, (RingHom.pi j).codRestrict B fun x => e.ge (subset_closure ⟨x, rfl⟩),
    fun t => ⟨⟨fun x => ‖x.1 t‖, norm_zero, fun _ _ => norm_add_le _ _, fun _ => norm_neg _⟩, fun _ _ => norm_mul_le _ _⟩, hj,
    fun t x y => IsUltrametricDist.norm_add_le_max (x.1 t) (y.1 t), fun t => (cπ t).norm, fun x => ?_, fun x w h => ?_, fun x h => ?_, fun f s h => ?_,
    fun D _ _ f t h => (u t D f h).elim fun g h => ⟨g.comp (π t), h.1, fun w => h.2 _⟩⟩⟩
  · rw [closure_subtype, ← Set.range_comp]; exact e.le x.2
  · exact tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ((h t).congr fun n => norm_sub_rev (w.1 t) _))
  · choose w hw using fun t => cauchySeq_tendsto_of_complete (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero (f := fun n => (x n).1 t)
      (tendsto_zero_iff_norm_tendsto_zero.2 (h t)))
    exact ⟨⟨w, e.ge (isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.2 hw) (.of_forall fun n => e.le (x n).2))⟩,
      fun t => (tendsto_iff_norm_sub_tendsto_zero.1 (hw t)).congr fun n => norm_sub_rev _ _⟩
  choose g g1 g2 using fun t => u (s t) (C t) ((j t).comp f) fun x => (hj t _).trans_le (h t x)
  let G := RingHom.pi fun t => (g t).comp (Pi.evalRingHom C (s t))
  have c : Continuous G := continuous_pi fun t => (AddMonoidHomClass.continuous_of_bound (g t) 1 (by simp [g2])).comp (continuous_apply _)
  exact ⟨G.restrict B B fun x hx => e.ge (map_mem_closure c (e.le hx) (by rintro _ ⟨a, rfl⟩; exact ⟨f a, (funext (g1 · a)).symm⟩)),
    (c.comp continuous_subtype_val).subtype_mk _, fun a => Subtype.ext (funext (g1 · a))⟩

end ArtinSoluble.L.BerkovichSpaces.Far.GaussMonoidRing
