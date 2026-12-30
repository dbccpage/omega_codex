import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

section
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

theorem procyclic_mulEquiv_eq_map (f : A ≃* B) (hf : Continuous f) (hg : Continuous f.symm) (a : A) :
    Cyc (f a) = (Cyc a).map f.toMonoidHom := by
  let h : A ≃ₜ B := ⟨f.toEquiv, hf, hg⟩
  apply SetLike.coe_injective
  simp only [Cyc, Subgroup.topologicalClosure_coe, Subgroup.coe_map]
  rw [show f a = f.toMonoidHom a from rfl, ← MonoidHom.map_zpowers f.toMonoidHom a, Subgroup.coe_map]
  exact (h.image_closure _).symm

theorem procyclic_map_le_map_iff (f : A ≃* B) (hf : Continuous f) (hg : Continuous f.symm) (a b : A) :
    Cyc (f a) ≤ Cyc (f b) ↔ Cyc a ≤ Cyc b := by
  rw [procyclic_mulEquiv_eq_map f hf hg, procyclic_mulEquiv_eq_map f hf hg]
  exact Subgroup.map_le_map_iff_of_injective f.injective

theorem procyclic_map_eq_map_iff (f : A ≃* B) (hf : Continuous f) (hg : Continuous f.symm) (a b : A) :
    Cyc (f a) = Cyc (f b) ↔ Cyc a = Cyc b := by
  rw [le_antisymm_iff, le_antisymm_iff, procyclic_map_le_map_iff f hf hg, procyclic_map_le_map_iff f hf hg]

theorem maxProcyclic_map_iff (f : A ≃* B) (hf : Continuous f) (hg : Continuous f.symm) (a : A) :
    MaxCyc (f a) ↔ MaxCyc a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h, map_one]), fun c' h => ?_⟩
    exact (procyclic_map_le_map_iff f hf hg _ _).1 (h2 (f c') ((procyclic_map_le_map_iff f hf hg _ _).2 h))
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (f.injective (by rw [h, map_one])), fun c' h => ?_⟩
    rw [← f.apply_symm_apply c'] at h ⊢
    exact (procyclic_map_le_map_iff f hf hg _ _).2 (h2 _ ((procyclic_map_le_map_iff f hf hg _ _).1 h))

theorem conjProcyclic_map_iff (f : A ≃* B) (hf : Continuous f) (hg : Continuous f.symm) (a b : A) :
    ConjCyc (f a) (f b) ↔ ConjCyc a b := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨f.symm t, (procyclic_map_eq_map_iff f hf hg _ _).1 ?_⟩
    rw [ht]; simp [map_mul, map_inv]
  · rintro ⟨t, ht⟩
    refine ⟨f t, ?_⟩
    rw [show f t * f a * (f t)⁻¹ = f (t * a * t⁻¹) by simp [map_mul, map_inv]]
    exact (procyclic_map_eq_map_iff f hf hg _ _).2 ht

theorem map_mem_cusp_map_iff (f : A ≃* B) (hf : Continuous f) (hg : Continuous f.symm) {n : ℕ} (x : Fin n → A) (a : A) :
    f a ∈ Cusp (fun c => f (x c)) ↔ a ∈ Cusp x := by
  constructor
  · rintro ⟨c, t, ht⟩
    refine ⟨c, f.symm t, ?_⟩
    rw [show t * f (x c) * t⁻¹ = f (f.symm t * x c * (f.symm t)⁻¹) by simp [map_mul, map_inv],
      procyclic_mulEquiv_eq_map f hf hg, Subgroup.mem_map_equiv] at ht
    simpa using ht
  · rintro ⟨c, t, ht⟩
    refine ⟨c, f t, ?_⟩
    rw [show f t * f (x c) * (f t)⁻¹ = f (t * x c * t⁻¹) by simp [map_mul, map_inv], procyclic_mulEquiv_eq_map f hf hg]
    exact Subgroup.mem_map_of_mem _ ht
end

section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem conjProcyclic_refl (a : A) : ConjCyc a a := ⟨1, by simp⟩

theorem procyclic_conj_congr (t a b : A) (h : Cyc a = Cyc b) : Cyc (t * a * t⁻¹) = Cyc (t * b * t⁻¹) :=
  (procyclic_map_eq_map_iff (MulAut.conj t)
    (by rw [show ⇑(MulAut.conj t) = fun x => t * x * t⁻¹ from funext fun x => MulAut.conj_apply t x]; fun_prop)
    (by rw [show ⇑(MulAut.conj t).symm = fun x => t⁻¹ * x * t from funext fun x => MulAut.conj_symm_apply t x]; fun_prop)
    a b).2 h

theorem conjProcyclic_symm {a b : A} (h : ConjCyc a b) : ConjCyc b a := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t⁻¹, ?_⟩
  have := procyclic_conj_congr t⁻¹ _ _ ht
  rw [this]; congr 1; group

theorem conjProcyclic_trans {a b c : A} (h1 : ConjCyc a b) (h2 : ConjCyc b c) : ConjCyc a c := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨u, hu⟩ := h2
  refine ⟨u * t, ?_⟩
  rw [hu, procyclic_conj_congr u _ _ ht]; congr 1; group
end

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {K : Subgroup E} [K.Normal]

theorem continuous_conjNormal₄ (e : E) : Continuous (MulAut.conjNormal e : K ≃* K) := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ (MulAut.conjNormal e : K ≃* K)) = fun h : K => e * (h : E) * e⁻¹ :=
    funext fun h => MulAut.conjNormal_apply e h
  rw [this]; fun_prop

theorem continuous_conjNormal_symm (e : E) : Continuous (MulAut.conjNormal e : K ≃* K).symm := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ (MulAut.conjNormal e : K ≃* K).symm) = fun h : K => e⁻¹ * (h : E) * e :=
    funext fun h => MulAut.conjNormal_symm_apply e h
  rw [this]; fun_prop
end

end
end AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
