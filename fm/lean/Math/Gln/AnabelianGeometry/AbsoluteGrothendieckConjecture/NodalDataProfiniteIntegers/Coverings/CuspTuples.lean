import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.CuspElementsDoubleCosets

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups yG)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_le_of_isClosed₄ self_mem_procyclic procyclic_map_of_continuous)
noncomputable section

theorem mem_cyc_of_zpow_compatible_map {A B C : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [Group C] [TopologicalSpace C] (j : B →* C) (hj : IsInducing j) (θ : A → C)
    (hθ : Continuous θ) (h : ∀ (a : A) (i : ℤ), θ (a ^ i) = θ a ^ i) {Y Z : A} (hY : Y ∈ Cyc Z) {y z : B}
    (hy : j y = θ Y) (hz : j z = θ Z) : y ∈ Cyc z := by
  change y ∈ closure (Subgroup.zpowers z : Set B)
  rw [hj.closure_eq_preimage_closure_image, Set.mem_preimage, hy]
  refine map_mem_closure hθ hY ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨z ^ i, ⟨i, rfl⟩, by rw [map_zpow, hz]; exact (h Z i).symm⟩

variable {F Q : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Q]

theorem exists_conj_mulEquiv_ker_comp_subtype (π : F →* Q) (N D : Subgroup F) (hN : ∀ g : F, g ∈ N ↔ π g = 1) (D' : Subgroup N) (f : F)
    (h : ∀ d : N, d ∈ D' ↔ f⁻¹ * d * f ∈ D) : ∃ κ : (π.comp D.subtype).ker ≃* D', Continuous κ ∧ Continuous κ.symm ∧
      ∀ a : (π.comp D.subtype).ker, ((κ a : N) : F) = f * ((a : D) : F) * f⁻¹ := by
  refine ⟨{ toFun := fun a => ⟨⟨f * ((a : D) : F) * f⁻¹, (hN _).2 ?_⟩, (h _).2 ?_⟩
            invFun := fun d => ⟨⟨f⁻¹ * ((d : N) : F) * f, (h _).1 d.2⟩, ?_⟩
            left_inv := fun a => ?_, right_inv := fun d => ?_, map_mul' := fun a b => ?_ }, ?_, ?_, fun a => rfl⟩
  · have : π ((a : D) : F) = 1 := a.2
    simp [this]
  · simp [mul_assoc]
  · have := (hN _).1 d.1.2
    simp [MonoidHom.mem_ker, this]
  · ext; simp [mul_assoc]
  · ext; simp [mul_assoc]
  · ext; simp [mul_assoc]
  · exact (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).subtype_mk _).subtype_mk _
  · exact (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).subtype_mk _).subtype_mk _

theorem cusp_tuple_mem_procyclic_of_pow {H B : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (i : H →* F) (hi : Continuous i) (j : B →* F) (hj : IsInducing j) {m m' : ℕ}
    (cb : Fin m' → Fin m) (t : Fin m' → F) (o : Fin m' → ℕ) {Y Z : Fin m → H} (h : Y ∈ Cyc Z) {y z : Fin m' → B}
    (hy : ∀ c : Fin m', j (y c) = t c * i (Y (cb c)) ^ o c * (t c)⁻¹)
    (hz : ∀ c : Fin m', j (z c) = t c * i (Z (cb c)) ^ o c * (t c)⁻¹) : y ∈ Cyc z :=
  mem_cyc_of_zpow_compatible_map (j.compLeft (Fin m')) (IsInducing.piMap fun _ => hj)
    (fun (W : Fin m → H) (c : Fin m') => t c * i (W (cb c)) ^ o c * (t c)⁻¹)
    (continuous_pi fun c => (continuous_const.mul ((hi.comp (continuous_apply (cb c))).pow _)).mul continuous_const)
    (fun a n => funext fun c => by
      simp only [Pi.pow_apply, conj_zpow, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm n])
    h (funext hy) (funext hz)

theorem tuple_apply_mem_procyclic {m : ℕ} {Y Z : Fin m → F} (h : Y ∈ Cyc Z) (c : Fin m) : Y c ∈ Cyc (Z c) :=
  map_mem_cyc_of_continuous (Pi.evalMonoidHom (fun _ : Fin m => F) c) (continuous_apply c) h

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
