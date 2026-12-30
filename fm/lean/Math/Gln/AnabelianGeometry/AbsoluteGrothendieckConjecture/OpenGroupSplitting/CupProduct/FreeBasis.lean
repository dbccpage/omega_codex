import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.CupProduct.CocycleOnCommutators

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem cup_free {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g : ℕ}
    (α β : Fin g → V) (y : Fin 1 → V) (hMS : MarkSys p α β y) :
    IsFreeProPBasis p (⊤ : Subgroup V) (g * 2) (surfaceBasisTop (gn α β)) := by
  intro P _ _ hP av
  set aa : Fin g → P := fun i => av (finProdFinEquiv (i, 0)) with haa
  set bb : Fin g → P := fun i => av (finProdFinEquiv (i, 1)) with hbb
  set ξ : Fin 1 → P := fun _ =>
    ((List.ofFn fun i => aa i * bb i * (aa i)⁻¹ * (bb i)⁻¹).prod)⁻¹ with hξ
  have hrel : rel aa bb ξ = 1 := by
    unfold rel
    simp [hξ]
  obtain ⟨t, ⟨htlc, hta, htb, -⟩, htu⟩ := hMS.2.2.2 P hP aa bb ξ hrel
  have hvals : ∀ f : (⊤ : Subgroup V) →* P,
      (∀ i, f (surfaceBasisTop (gn α β) i) = av i) ↔
        ((∀ i, f ⟨α i, Subgroup.mem_top _⟩ = aa i) ∧ (∀ i, f ⟨β i, Subgroup.mem_top _⟩ = bb i)) := by
    intro f
    constructor
    · intro hf
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := hf (finProdFinEquiv (i, 0))
        simpa [surfaceBasisTop, gn, haa] using this
      · have := hf (finProdFinEquiv (i, 1))
        simpa [surfaceBasisTop, gn, hbb] using this
    · rintro ⟨h1, h2⟩ j
      obtain ⟨⟨i0, e0⟩, rfl⟩ := finProdFinEquiv.surjective j
      fin_cases e0
      · simpa [surfaceBasisTop, gn, haa] using h1 i0
      · simpa [surfaceBasisTop, gn, hbb] using h2 i0
  refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨?_, ?_⟩, ?_⟩
  · have h := htlc.comp_continuous (continuous_subtype_val (p := fun v : V => v ∈ (⊤ : Subgroup V)))
    simpa [MonoidHom.coe_comp] using h
  · exact (hvals _).2 ⟨fun i => by simpa using hta i, fun i => by simpa using htb i⟩
  · rintro f ⟨hflc, hfv⟩
    obtain ⟨h1, h2⟩ := (hvals f).1 hfv
    let ι : V →* (⊤ : Subgroup V) :=
      MonoidHom.codRestrict (MonoidHom.id V) ⊤ fun _ => Subgroup.mem_top _
    have hι : ∀ v : V, ι v = ⟨v, Subgroup.mem_top _⟩ := fun _ => rfl
    set t' := f.comp ι with ht'
    have ht'lc : IsLocallyConstant t' := by
      have h := hflc.comp_continuous (continuous_id.subtype_mk
        (fun v : V => Subgroup.mem_top v))
      simpa [ht', MonoidHom.coe_comp, Function.comp_def, hι] using h
    have ht'x : ∀ c, t' (y c) = ξ c := by
      intro c
      obtain rfl : c = 0 := Subsingleton.elim _ _
      have hr := congrArg t' hMS.2.2.1
      rw [AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.map_surface_relator, map_one] at hr
      have hr2 := eq_inv_of_mul_eq_one_right (prod_commutators_mul_eq_one_of_rel _ _ _ hr)
      have hA : (fun i => t' (α i) * t' (β i) * (t' (α i))⁻¹ * (t' (β i))⁻¹) =
          fun i => aa i * bb i * (aa i)⁻¹ * (bb i)⁻¹ := by
        funext i
        simp [ht', hι, h1, h2]
      rw [hr2, hA]
    have heq : t' = t := htu t' ⟨ht'lc, fun i => by simp [ht', hι, h1],
      fun i => by simp [ht', hι, h2], ht'x⟩
    ext u
    have := congrArg (fun s : V →* P => s u.1) heq
    simpa [ht', hι] using this

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CupProductCocycle
