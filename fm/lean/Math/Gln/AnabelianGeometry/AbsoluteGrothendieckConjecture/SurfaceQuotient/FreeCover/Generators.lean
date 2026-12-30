import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.FreeLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.SurfaceGroupPresentation

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_surfaceRelator₆ {A B : Type} [Group A] [Group B] (f : A →* B) {g n : ℕ} (y : ProPSurfaceGroupDuality.Gen g n → A) :
    f (ProPSurfaceGroupDuality.surfaceRelator₄ y) = ProPSurfaceGroupDuality.surfaceRelator₄ (fun j => f (y j)) := by
  simp only [ProPSurfaceGroupDuality.surfaceRelator₄, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

def finTwoMulEquivGenerators (g : ℕ) : Fin (2 * g) ≃ ProPSurfaceGroupDuality.Gen g 0 :=
  (finCongr (two_mul g)).trans (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin g)) (Equiv.sumEmpty (Fin g) (Fin 0)).symm))

theorem universalProperty_of_freeSys_equiv {Φ : Type} [Group Φ] [TopologicalSpace Φ] {n : ℕ} {ι : Type} (e : Fin n ≃ ι) (x : ι → Φ)
    (hF : FreeSys p (⊤ : Subgroup Φ) n (fun i : Fin n => ⟨x (e i), Subgroup.mem_top _⟩)) :
    oneRelatorUniversal p Φ x (1 : FreeGroup ι) := by
  intro P _ _ hPg z _
  obtain ⟨t, ⟨htl, hte⟩, huniq⟩ := hF P hPg (fun i : Fin n => z (e i))
  let ι0 : Φ →* (⊤ : Subgroup Φ) :=
    { toFun := fun v => ⟨v, Subgroup.mem_top v⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  refine ⟨t.comp ι0, ⟨htl.comp_continuous (continuous_id.subtype_mk _), fun k => ?_⟩, ?_⟩
  · have h := hte (e.symm k)
    simp only [Equiv.apply_symm_apply] at h
    exact h
  · rintro T ⟨hTl, hTe⟩
    have h := huniq (T.comp (⊤ : Subgroup Φ).subtype)
      ⟨hTl.comp_continuous continuous_subtype_val, fun j => hTe (e j)⟩
    ext v
    rw [← h]
    rfl

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
  [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] {g : ℕ}
  (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G)

theorem surfaceRelator_eq_one_of_surfaceSystem (hS : UniformWeights.IsProPSurfacePresentation p g (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.ga i), Subgroup.mem_top _⟩)
    (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.gb i), Subgroup.mem_top _⟩)) : ProPSurfaceGroupDuality.surfaceRelator₄ s = 1 := by
  have h := congrArg (Subgroup.subtype (⊤ : Subgroup G)) hS.1
  rw [map_one, map_list_prod, List.map_ofFn] at h
  simp only [ProPSurfaceGroupDuality.surfaceRelator₄, List.ofFn_zero, List.prod_nil, mul_one]
  rw [← h]
  rfl

theorem freeCover_surjective (hPF : ProP p G) (hS : UniformWeights.IsProPSurfacePresentation p g (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.ga i), Subgroup.mem_top _⟩)
    (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.gb i), Subgroup.mem_top _⟩)) (hprc : Continuous pr)
    (hpx : ∀ j : ProPSurfaceGroupDuality.Gen g 0, pr (x j) = s j) : Function.Surjective pr := by
  intro y
  by_contra hy
  have hK : IsClosed ((pr.range : Subgroup G) : Set G) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hprc).isClosed
  have hy' : y ∉ pr.range := fun h => hy (MonoidHom.mem_range.1 h)
  obtain ⟨m, hm, ⟨x0, hx0⟩, hmK⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hPF pr.range hK hy'
  let t : (⊤ : Subgroup G) →* Multiplicative (ZMod p) :=
    { toFun := fun z => Multiplicative.ofAdd (m z)
      map_one' := by
        have h := hm.2 1 1
        rw [mul_one] at h
        have h0 : m 1 = 0 := by simpa using h
        show Multiplicative.ofAdd (m ((1 : (⊤ : Subgroup G)) : G)) = 1
        rw [Subgroup.coe_one, h0]; rfl
      map_mul' := fun z w => by
        show Multiplicative.ofAdd (m ((z * w : (⊤ : Subgroup G)) : G)) = _
        rw [Subgroup.coe_mul, hm.2]; rfl }
  have htl : IsLocallyConstant t :=
    (hm.1.comp Multiplicative.ofAdd).comp_continuous continuous_subtype_val
  have := finite_multiplicative_zmod p
  have hrel : (List.ofFn fun i : Fin g => (1 : Multiplicative (ZMod p)) * 1 * (1)⁻¹ * (1)⁻¹).prod
      = 1 := by simp
  have hu := (hS.2 (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod p) (fun _ => 1) (fun _ => 1) hrel).unique
    (y₁ := t) (y₂ := 1)
    ⟨htl, fun i => by
      show Multiplicative.ofAdd (m (s (ProPSurfaceGroupDuality.ga i))) = 1
      rw [← hpx (ProPSurfaceGroupDuality.ga i), hmK _ ⟨_, rfl⟩]; rfl, fun i => by
      show Multiplicative.ofAdd (m (s (ProPSurfaceGroupDuality.gb i))) = 1
      rw [← hpx (ProPSurfaceGroupDuality.gb i), hmK _ ⟨_, rfl⟩]; rfl⟩
    ⟨IsLocallyConstant.const 1, fun _ => rfl, fun _ => rfl⟩
  have h1 := DFunLike.congr_fun hu ⟨x0, Subgroup.mem_top x0⟩
  exact hx0 (Multiplicative.ofAdd.injective h1)

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
