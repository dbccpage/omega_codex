import Gln.AnabelianGeometry.Foundations.MagnusExpansion.AutomorphismAction

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps LetterRaisingWeights

namespace CharacteristicSteps

theorem lift_comp {F G : Type} [Group F] [Group G] {ι : Type} (u : ι → F) (h : F →* G)
    (r : FreeGroup ι) : FreeGroup.lift (fun i => h (u i)) r = h (FreeGroup.lift u r) :=
  DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun i => h (u i))
    (h.comp (FreeGroup.lift u)) (fun i => by simp)) r

variable (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
  [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (n : ℕ)
  (φ : F →* (SurfaceWordRing p g w n)ˣ) (hφ : Good p g w x n φ) (α : MulAut F)

noncomputable def cc (i : SL g) : SurfaceWordRing p g w n :=
  ((φ (α (x i)) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1

include hF hφ in
theorem cc_mem (i : SL g) : cc p x n φ α i ∈ J p g w n w :=
  img p x hF n φ hφ (α (x i))

noncomputable def theta : SurfaceWordRing p g w n →+* SurfaceWordRing p g w n :=
  sqLift p g w n (cc p x n φ α)
    (fun k e he => by
      refine eq_zero he (mul_mem (?_ : (p : SurfaceWordRing p g w n) ^ k ∈ J p g w n k)
        (list_mem _ (cc_mem p x hF n φ hφ α) e))
      simpa using pow_mem (p_mem p g w n) k)
    (show SatisfiesSurfaceRelator g n (cc p x n φ α) from surfaceRelations_units_sub_one g n (fun i => φ (α (x i))) (by
        have h0 := lift_comp x (φ.comp α.toMonoidHom) (surfaceWord g)
        rw [hF.rel _ (Set.mem_singleton _), map_one] at h0
        exact h0)
      (fun i => J1_pow p (anti hw (cc_mem p x hF n φ hφ α i))))

theorem theta_X (i : SL g) :
    theta p hw x hF n φ hφ α (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) = cc p x n φ α i := by
  unfold theta; rw [sqLift_X]

theorem theta_comp (hα : Continuous α) (f : F) :
    theta p hw x hF n φ hφ α ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) =
      ((φ (α f) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) := by
  have := hF.prop.grp
  let ψ := (Units.map (theta p hw x hF n φ hφ α).toMonoidHom).comp φ
  let χ := φ.comp α.toMonoidHom
  have hψ : IsOpen (ψ.ker : Set F) := Subgroup.isOpen_mono (fun a ha => by
    rw [MonoidHom.mem_ker] at ha ⊢
    rw [MonoidHom.comp_apply, ha, map_one]) hφ.1
  have hχ : IsOpen (χ.ker : Set F) := by
    have : (χ.ker : Set F) = α ⁻¹' (φ.ker : Set F) := Set.ext fun a => Iff.rfl
    rw [this]; exact hφ.1.preimage hα
  have hgen : ∀ i, ψ (x i) = χ (x i) := fun i => Units.ext (by
    show theta p hw x hF n φ hφ α ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) =
      ((φ (α (x i)) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n)
    rw [hφ.2 i, map_add, map_one, theta_X, cc, add_sub_cancel])
  have h := StepBot.eq_of_gen x hF.dense ψ χ hψ hχ hgen f
  exact congrArg Units.val h

include hw hF in
omit φ hφ in
theorem char (α : MulAut F) (hα : Continuous α) (m : ℕ) (f : F)
    (hf : f ∈ SurfaceMagnusStep p g w x m) : α f ∈ SurfaceMagnusStep p g w x m := by
  obtain ⟨φ, hφ⟩ := exists_good p hw x hF m
  rw [step_eq p x hF m φ hφ, MonoidHom.mem_ker] at hf ⊢
  apply Units.ext
  rw [← theta_comp p hw x hF m φ hφ α hα f, hf, Units.val_one, map_one]

end CharacteristicSteps

end MagnusFiltration
end PadicSections
