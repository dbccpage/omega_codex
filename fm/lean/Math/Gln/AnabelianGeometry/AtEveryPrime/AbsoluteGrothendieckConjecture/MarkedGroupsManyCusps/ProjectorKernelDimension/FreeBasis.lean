import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements

namespace AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem surface_generators_free_basis_atEveryPrime : AbsoluteGrothendieck.MagnusFoxCusps.Top.SurfaceGeneratorsFreeBasisAtEveryPrime p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hPH
  have hMS : MarkSys p α β x := hPH.2.2.2.1
  intro P _ _ hP av
  set aa : Fin g → P := fun i => av (ab m (finProdFinEquiv (i, 0))) with haa
  set bb : Fin g → P := fun i => av (ab m (finProdFinEquiv (i, 1))) with hbb
  set ξ' : Fin m → P := fun c => av (cu g c) with hξ'
  set ξ : Fin (m + 1) → P := Fin.snoc ξ'
    ((List.ofFn fun i => aa i * bb i * (aa i)⁻¹ * (bb i)⁻¹).prod * (List.ofFn ξ').prod)⁻¹ with hξ
  have hrel : rel aa bb ξ = 1 := by
    unfold rel
    rw [List.ofFn_succ', List.prod_concat]
    simp only [hξ, Fin.snoc_castSucc, Fin.snoc_last]
    group
  obtain ⟨t, ⟨htlc, hta, htb, htx⟩, htu⟩ := hMS.2.2.2 P hP aa bb ξ hrel
  have hvals : ∀ f : (⊤ : Subgroup V) →* P,
      (∀ i, f (bs α β x i) = av i) ↔
        ((∀ i, f ⟨α i, Subgroup.mem_top _⟩ = aa i) ∧ (∀ i, f ⟨β i, Subgroup.mem_top _⟩ = bb i) ∧
          ∀ c : Fin m, f ⟨x c.castSucc, Subgroup.mem_top _⟩ = ξ' c) := by
    intro f
    constructor
    · intro hf
      refine ⟨fun i => ?_, fun i => ?_, fun c => ?_⟩
      · have := hf (ab m (finProdFinEquiv (i, 0)))
        simpa [bs, surfaceBasisTop, gn, haa] using this
      · have := hf (ab m (finProdFinEquiv (i, 1)))
        simpa [bs, surfaceBasisTop, gn, hbb] using this
      · have := hf (cu g c)
        simpa [bs, hξ'] using this
    · rintro ⟨h1, h2, h3⟩ i
      refine Fin.addCases (fun j => ?_) (fun c => ?_) i
      · obtain ⟨⟨i0, e0⟩, rfl⟩ := finProdFinEquiv.surjective j
        fin_cases e0
        · simpa [bs, surfaceBasisTop, gn, haa] using h1 i0
        · simpa [bs, surfaceBasisTop, gn, hbb] using h2 i0
      · simpa [bs, hξ'] using h3 c
  refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨?_, ?_⟩, ?_⟩
  · have h := htlc.comp_continuous (continuous_subtype_val (p := fun v : V => v ∈ (⊤ : Subgroup V)))
    simpa [MonoidHom.coe_comp] using h
  · refine (hvals _).2 ⟨fun i => ?_, fun i => ?_, fun c => ?_⟩
    · simpa using hta i
    · simpa using htb i
    · have := htx c.castSucc
      simpa [hξ] using this
  · rintro f ⟨hflc, hfv⟩
    obtain ⟨h1, h2, h3⟩ := (hvals f).1 hfv
    let ι : V →* (⊤ : Subgroup V) :=
      MonoidHom.codRestrict (MonoidHom.id V) ⊤ fun _ => Subgroup.mem_top _
    have hι : ∀ v : V, ι v = ⟨v, Subgroup.mem_top _⟩ := fun _ => rfl
    set t' := f.comp ι with ht'
    have ht'lc : IsLocallyConstant t' := by
      have h := hflc.comp_continuous (continuous_id.subtype_mk
        (fun v : V => Subgroup.mem_top v))
      simpa [ht', MonoidHom.coe_comp, Function.comp_def, hι] using h
    have ht'x : ∀ c, t' (x c) = ξ c := by
      intro c
      refine Fin.lastCases ?_ (fun c => ?_) c
      · have hr := congrArg t' hMS.2.2.1
        rw [map_surface_relator, map_one] at hr
        have hA : (fun i => t' (α i) * t' (β i) * (t' (α i))⁻¹ * (t' (β i))⁻¹) =
            fun i => aa i * bb i * (aa i)⁻¹ * (bb i)⁻¹ := by
          funext i
          simp [ht', hι, h1, h2]
        have hB : (fun c : Fin m => t' (x c.castSucc)) = ξ' := by
          funext c
          simp [ht', hι, h3]
        rw [last_cusp_eq_inv_of_relator_eq_one _ _ _ hr, hA, hB]
        simp only [hξ, Fin.snoc_last]
      · simp [ht', hι, hξ, h3]
    have heq : t' = t := htu t' ⟨ht'lc, fun i => by simp [ht', hι, h1],
      fun i => by simp [ht', hι, h2], ht'x⟩
    ext u
    have := congrArg (fun s : V →* P => s u.1) heq
    simpa [ht', hι] using this

end

end AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector
