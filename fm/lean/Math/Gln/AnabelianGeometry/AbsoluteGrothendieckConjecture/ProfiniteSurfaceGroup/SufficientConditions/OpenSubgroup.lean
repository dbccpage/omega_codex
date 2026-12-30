import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.Main

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
variable (p : ℕ) [Fact p.Prime]

section
variable {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]

omit [T2Space A] [CompactSpace B] in
theorem mulEquiv_mem_procyclic_iff (φ : A ≃* B) (h : Continuous φ) (a z : A) : φ z ∈ Cyc (φ a) ↔ z ∈ Cyc a := by
  have h4 := procyclic_map_of_continuous φ.toMonoidHom h a
  exact ⟨fun hz => by
    obtain ⟨w, hw, k⟩ := h4.ge hz
    rwa [← φ.injective k], fun hz => h4.le ⟨z, hz, rfl⟩⟩

omit [T2Space A] [CompactSpace B] in
theorem procyclic_mulEquiv_le_iff (φ : A ≃* B) (h : Continuous φ) (a c : A) : Cyc (φ a) ≤ Cyc (φ c) ↔ Cyc a ≤ Cyc c := by
  constructor
  · intro k z hz
    exact (mulEquiv_mem_procyclic_iff φ h c z).1 (k ((mulEquiv_mem_procyclic_iff φ h a z).2 hz))
  · intro k z hz
    obtain ⟨w, rfl⟩ := φ.surjective z
    exact (mulEquiv_mem_procyclic_iff φ h c w).2 (k ((mulEquiv_mem_procyclic_iff φ h a w).1 hz))

omit [T2Space A] [CompactSpace B] in
theorem conjProcyclic_map_mulEquiv (φ : A ≃* B) (h : Continuous φ) {z c : A} (k : ConjCyc z c) : ConjCyc (φ z) (φ c) := by
  obtain ⟨t, ht⟩ := k
  refine ⟨φ t, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact le_antisymm ((procyclic_mulEquiv_le_iff φ h _ _).2 ht.le) ((procyclic_mulEquiv_le_iff φ h _ _).2 ht.ge)

omit [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [IsTopologicalGroup B] [CompactSpace B] [T2Space B] in
theorem markedSystem_map_symm (φ : A ≃* B) (h : Continuous φ) (h' : Continuous φ.symm) {g n : ℕ} {α β : Fin g → B} {y : Fin n → B}
    (k : MarkSys p α β y) :
    MarkSys p (fun i => φ.symm (α i)) (fun i => φ.symm (β i)) (fun c => φ.symm (y c)) := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨k1, k2, φ.injective ?_, fun P _ _ hP a b ξ hr => ?_⟩
  · rw [map_one, ← k3]
    simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, ht⟩ := k4 P hP a b ξ hr
    refine ⟨t.comp φ.toMonoidHom, ⟨t1.comp_continuous h, fun i => by simpa using t2 i, fun i => by simpa using t3 i,
      fun i => by simpa using t4 i⟩, fun s hs => ?_⟩
    rw [← ht (s.comp φ.symm.toMonoidHom) ⟨hs.1.comp_continuous h', hs.2.1, hs.2.2.1, hs.2.2.2⟩]
    ext z
    simp
end

variable {Γ1 Γ2 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1]
  [CompactSpace E1] [T2Space E1] [TotallyDisconnectedSpace E1] {E2 : Type} [Group E2] [TopologicalSpace E2]
  [IsTopologicalGroup E2] [T2Space E2] {π1 : E1 →* Γ1} {π2 : E2 →* Γ2} [CompactSpace π1.ker] [CompactSpace π2.ker]
  (j : E2 →* E1) (φ : π2.ker ≃* π1.ker)

theorem we_of_kernel_equiv (hj : Continuous j) (hπ : ∀ e : E2, ((π2 e : Γ2) : padicAbsGaloisGroup p) = π1 (j e)) (h : Continuous φ)
    (h' : Continuous φ.symm) (hφ : ∀ v : π2.ker, ((φ v : π1.ker) : E1) = j v) (k : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π1) : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π2 := by
  intro V hV f hf
  let V1 : Subgroup π1.ker := V.comap φ.symm.toMonoidHom
  let r : V → V1 := fun v => ⟨φ v, by simp [V1]⟩
  let r' : V1 → V := fun v => ⟨φ.symm v, v.2⟩
  have hr : Continuous r := (h.comp continuous_subtype_val).subtype_mk _
  have hr' : Continuous r' := (h'.comp continuous_subtype_val).subtype_mk _
  have h1 := k V1 (hV.preimage h') (f ∘ r') ⟨hf.1.comp hr', fun u v => by
    rw [Function.comp_apply, show r' (u * v) = r' u * r' v from Subtype.ext (map_mul φ.symm _ _), hf.2]; rfl⟩
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] r) h1
  rw [Submodule.map_span] at h2
  have h3 : LinearMap.funLeft ℂ_[p] ℂ_[p] r (f ∘ r') = f := funext fun v => by
    change f (r' (r v)) = f v
    rw [show r' (r v) = v from Subtype.ext (φ.symm_apply_apply _)]
  rw [h3] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨ψ, ⟨p1, κ, U, p2, p3, p4⟩, rfl⟩
  refine ⟨⟨p1.1.comp hr, fun u v => ?_⟩, κ, U.comap j, p2, p3.preimage hj, fun e he u y hy => ?_⟩
  · change ψ (r (u * v)) = ψ (r u) + ψ (r v)
    rw [show r (u * v) = r u * r v from Subtype.ext (map_mul φ _ _), p1.2]
  · obtain ⟨q1, q2⟩ := p4 (j e) he (r u) (φ y) (by
      change _ = j e * ((φ u : π1.ker) : E1) * (j e)⁻¹
      rw [hφ, hφ, hy, map_mul, map_mul, map_inv])
    refine ⟨by simpa [V1] using q1, ?_⟩
    rw [hπ]
    exact q2

theorem noStableNoncuspidalClass_map_symm (ho : IsOpen (j.range : Set E1)) (h : Continuous φ) (h' : Continuous φ.symm)
    (hφ : ∀ v : π2.ker, ((φ v : π1.ker) : E1) = j v) (hj : Function.Injective j) {n : ℕ} {y : Fin n → π1.ker}
    (k : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π1 y) : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π2 fun c => φ.symm (y c) := by
  classical
  rintro c hc hn ⟨S, hS⟩
  refine k (φ c) ⟨fun e => hc.1 (φ.injective (e.trans (map_one φ).symm)), fun c' hc' => ?_⟩ ?_ ?_
  · obtain ⟨d, rfl⟩ := φ.surjective c'
    exact (procyclic_mulEquiv_le_iff φ h _ _).2 (hc.2 d ((procyclic_mulEquiv_le_iff φ h _ _).1 hc'))
  · rintro ⟨b, t, ht⟩
    refine hn ⟨b, φ.symm t, (mulEquiv_mem_procyclic_iff φ h _ _).1 ?_⟩
    simpa using ht
  · have : Finite (E1 ⧸ j.range) := j.range.quotient_finite_of_isOpen ho
    have := Fintype.ofFinite (E1 ⧸ j.range)
    refine ⟨(Finset.univ ×ˢ S).image fun a : (E1 ⧸ j.range) × π2.ker => MulAut.conjNormal a.1.out (φ a.2),
      fun γ c' hc' => ?_⟩
    obtain ⟨⟨_, e, rfl⟩, he⟩ := QuotientGroup.mk_out_eq_mul j.range γ
    obtain ⟨z, hz, hz'⟩ := hS e⁻¹ (MulAut.conjNormal e⁻¹ c) (by simp)
    refine ⟨_, Finset.mem_image.2 ⟨((γ : E1 ⧸ j.range), z), by simp [hz], rfl⟩, ?_⟩
    have h1 := conjProcyclic_map_mulEquiv (MulAut.conjNormal (γ : E1 ⧸ j.range).out : MulAut π1.ker) (TowerChain.as_cont p π1 _)
      (conjProcyclic_map_mulEquiv φ h hz')
    have h2 : MulAut.conjNormal (γ : E1 ⧸ j.range).out (φ (MulAut.conjNormal e⁻¹ c)) = c' := Subtype.ext (by
      rw [MulAut.conjNormal_apply, hφ, MulAut.conjNormal_apply, hc', hφ, he]
      simp [mul_assoc])
    rwa [h2] at h1

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
