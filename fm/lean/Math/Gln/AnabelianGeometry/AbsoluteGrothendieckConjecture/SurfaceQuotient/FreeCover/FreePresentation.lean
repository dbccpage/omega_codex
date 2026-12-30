import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.ExtensionSections.Sections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.Zero

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ] [TopologicalSpace Φ] {n : ℕ} (x : Fin n → (⊤ : Subgroup Φ))

def puncturedSphereGenerators : ProPSurfaceGroupDuality.Gen 0 (n + 1) → Φ :=
  Sum.elim (fun i : Fin 0 => i.elim0) (Sum.elim (fun i : Fin 0 => i.elim0)
    (fun c : Fin (n + 1) => Fin.lastCases ((List.ofFn fun i : Fin n => (x i : Φ)).prod)⁻¹
      (fun i : Fin n => (x i : Φ)) c))

theorem zs_gx_castSucc (i : Fin n) : puncturedSphereGenerators x (ProPSurfaceGroupDuality.gx i.castSucc) = (x i : Φ) := by
  simp [puncturedSphereGenerators, ProPSurfaceGroupDuality.gx]

theorem zs_gx_last_eq_prod_inv : puncturedSphereGenerators x (ProPSurfaceGroupDuality.gx (Fin.last n)) = ((List.ofFn fun i : Fin n => (x i : Φ)).prod)⁻¹ := by
  simp [puncturedSphereGenerators, ProPSurfaceGroupDuality.gx]

theorem surfaceRelator_genus_zero_eq_prod {P : Type} [Group P] (σ : ProPSurfaceGroupDuality.Gen 0 (n + 1) → P) :
    ProPSurfaceGroupDuality.surfaceRelator₄ σ = (List.ofFn fun i : Fin n => σ (ProPSurfaceGroupDuality.gx i.castSucc)).prod * σ (ProPSurfaceGroupDuality.gx (Fin.last n)) := by
  simp only [ProPSurfaceGroupDuality.surfaceRelator₄, List.ofFn_zero, List.prod_nil, one_mul]
  rw [List.ofFn_succ', List.prod_concat]

theorem presentation_puncturedSphereGenerators (hF : FreeSys p (⊤ : Subgroup Φ) n x) : ProPSurfaceGroupDuality.Pres p (puncturedSphereGenerators x) := by
  refine ⟨?_, fun P _ _ hPg σ hσ => ?_⟩
  · rw [surfaceRelator_genus_zero_eq_prod]
    simp only [zs_gx_castSucc, zs_gx_last_eq_prod_inv, mul_inv_cancel]
  · obtain ⟨t, ⟨htl, hte⟩, huniq⟩ := hF P hPg (fun i : Fin n => σ (ProPSurfaceGroupDuality.gx i.castSucc))
    let ι0 : Φ →* (⊤ : Subgroup Φ) :=
      { toFun := fun v => ⟨v, Subgroup.mem_top v⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hT : ∀ i : Fin n, (t.comp ι0) (x i : Φ) = σ (ProPSurfaceGroupDuality.gx i.castSucc) := fun i => hte i
    have hlast : σ (ProPSurfaceGroupDuality.gx (Fin.last n)) = ((List.ofFn fun i : Fin n => σ (ProPSurfaceGroupDuality.gx i.castSucc)).prod)⁻¹ := by
      rw [surfaceRelator_genus_zero_eq_prod] at hσ
      exact eq_inv_of_mul_eq_one_right hσ
    refine ⟨t.comp ι0, ⟨htl.comp_continuous (continuous_id.subtype_mk _), ?_⟩, ?_⟩
    · rintro (i | i | c)
      · exact i.elim0
      · exact i.elim0
      · refine Fin.lastCases ?_ (fun i => ?_) c
        · show (t.comp ι0) (puncturedSphereGenerators x (ProPSurfaceGroupDuality.gx (Fin.last n))) = σ (ProPSurfaceGroupDuality.gx (Fin.last n))
          rw [zs_gx_last_eq_prod_inv, map_inv, map_list_prod, List.map_ofFn, hlast]
          exact congrArg (fun f : Fin n → P => ((List.ofFn f).prod)⁻¹) (funext hT)
        · show (t.comp ι0) (puncturedSphereGenerators x (ProPSurfaceGroupDuality.gx i.castSucc)) = σ (ProPSurfaceGroupDuality.gx i.castSucc)
          rw [zs_gx_castSucc]
          exact hT i
    · rintro T ⟨hTl, hTe⟩
      have h := huniq (T.comp (⊤ : Subgroup Φ).subtype)
        ⟨hTl.comp_continuous continuous_subtype_val, fun i => by
          have := hTe (ProPSurfaceGroupDuality.gx i.castSucc)
          rw [zs_gx_castSucc] at this
          exact this⟩
      ext v
      rw [← h]
      rfl
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
