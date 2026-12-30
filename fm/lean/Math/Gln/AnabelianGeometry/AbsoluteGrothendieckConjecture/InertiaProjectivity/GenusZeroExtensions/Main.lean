import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Section
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Ext0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hom_map_surface_relator {G P : Type} [Group G] [Group P] {g n : ℕ} (t : G →* P)
    (α β : Fin g → G) (x : Fin n → G) :
    t (rel α β x) = rel (fun i => t (α i)) (fun i => t (β i)) (fun c => t (x c)) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]

theorem last_cusp_eq_inv_prod_of_relation {P : Type} [Group P] {g m : ℕ} (a b : Fin g → P) (ξ : Fin (m + 1) → P)
    (h : rel a b ξ = 1) :
    ξ (Fin.last m) = ((List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod *
      (List.ofFn fun c : Fin m => ξ c.castSucc).prod)⁻¹ := by
  unfold rel at h
  rw [List.ofFn_succ', List.prod_concat, ← mul_assoc] at h
  exact eq_inv_of_mul_eq_one_right h

theorem freeSys_cusps_castSucc_of_genus_zero {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {m : ℕ}
    (α β : Fin 0 → F) (x : Fin (m + 1) → F) (hM : MarkSys p α β x) :
    FreeSys p (⊤ : Subgroup F) m fun c => ⟨x c.castSucc, Subgroup.mem_top _⟩ := by
  intro P _ _ hP av
  set ξ : Fin (m + 1) → P := Fin.snoc (α := fun _ => P) av ((List.ofFn av).prod)⁻¹ with hξ
  have hrel : rel (fun i : Fin 0 => (i.elim0 : P)) (fun i => i.elim0) ξ = 1 := by
    unfold rel
    rw [List.ofFn_succ', List.prod_concat]
    simp [hξ, Fin.snoc_castSucc, Fin.snoc_last]
  obtain ⟨t, ⟨htlc, -, -, htx⟩, htu⟩ := hM.2.2.2 P hP _ _ ξ hrel
  refine ⟨t.comp (⊤ : Subgroup F).subtype, ⟨?_, fun c => ?_⟩, ?_⟩
  · exact htlc.comp_continuous (continuous_subtype_val (p := fun v : F => v ∈ (⊤ : Subgroup F)))
  · have := htx c.castSucc
    simpa [hξ] using this
  · rintro f ⟨hflc, hfv⟩
    let ι : F →* (⊤ : Subgroup F) :=
      MonoidHom.codRestrict (MonoidHom.id F) ⊤ fun _ => Subgroup.mem_top _
    have hι : ∀ v : F, ι v = ⟨v, Subgroup.mem_top _⟩ := fun _ => rfl
    have ht'lc : IsLocallyConstant (f.comp ι) :=
      hflc.comp_continuous (continuous_id.subtype_mk (fun v : F => Subgroup.mem_top v))
    have h3 : ∀ c : Fin m, (f.comp ι) (x c.castSucc) = av c := fun c => hfv c
    have ht'x : ∀ c, (f.comp ι) (x c) = ξ c := by
      intro c
      refine Fin.lastCases ?_ (fun c => ?_) c
      · have hr := congrArg (f.comp ι) hM.2.2.1
        rw [hom_map_surface_relator, map_one] at hr
        rw [last_cusp_eq_inv_prod_of_relation _ _ _ hr]
        have hB : (fun c : Fin m => (f.comp ι) (x c.castSucc)) = av := funext h3
        rw [hB]
        simp [hξ, Fin.snoc_last]
      · rw [h3]; simp [hξ]
    have heq : f.comp ι = t := htu _ ⟨ht'lc, fun i => i.elim0, fun i => i.elim0, ht'x⟩
    ext u
    exact congrArg (fun s : F →* P => s u.1) heq

theorem freeP_of_genus_zero {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}
    (α β : Fin 0 → F) (x : Fin n → F) (hM : MarkSys p α β x) : IsFreeProP p (⊤ : Subgroup F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  exact ⟨m, _, freeSys_cusps_castSucc_of_genus_zero p α β x hM⟩

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem marked_of_fromExt (π : E →* H0) {n : ℕ} (x : Fin n → π.ker) (hM : MarkedE p π x)
    (ρ : H0 →* MulAut π.ker) (h : FromExt p π ρ) : Marked p ρ x := by
  obtain ⟨s, -, hs, hρ⟩ := h
  intro c
  obtain ⟨e, he, he1, hc⟩ := hM c
  refine ⟨e, he, he1, fun σ => ?_⟩
  obtain ⟨f, hf⟩ := hc (s σ)
  refine ⟨f, Subtype.ext ?_⟩
  rw [hρ, hf, hs]
  simp

theorem exists_fromExt_of_continuous_section (π : E →* H0) (s : H0 →* E) (hsc : Continuous s) (hs : ∀ σ, π (s σ) = σ) :
    ∃ ρ, FromExt p π ρ :=
  ⟨MulAut.conjNormal.comp s, s, hsc, hs, fun _ _ => MulAut.conjNormal_apply _ _⟩

theorem markedHypothesis_conj_section_genus_zero (hp : p ≠ 2) (π : E →* H0) {n : ℕ} (x : Fin n → π.ker)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPk : ProP p π.ker)
    (hS : MarkSys p (Fin.elim0 : Fin 0 → π.ker) Fin.elim0 x) (hM : MarkedE p π x)
    (ρ : H0 →* MulAut π.ker) (h : FromExt p π ρ) (hG : openSubgroupHomologyHodgeTate p H0 π.ker ρ) :
    MarkedGaloisHypotheses p H0 π.ker ρ (Fin.elim0 : Fin 0 → π.ker) Fin.elim0 x :=
  ⟨⟨hp, hH0, hPk, freeP_of_genus_zero p _ _ x hS, AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.act_of_fromExt p π ρ h, hG⟩, hS,
    marked_of_fromExt p π x hM ρ h⟩
end

theorem markedExtensionGenusZero_of_weights (hP : InertiaProjectiveProP p) (hG0 : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStatement p) (hDZ : AbsoluteGrothendieck.MagnusFoxCusps.ConditionDOfWCuspidal p) :
    MarkedExtensionGenusZero p := by
  intro hp H0 E _ _ _ _ _ _ π n x hH0 hπ hsurj hPk hS hM
  have hcl : IsClosed (π.ker : Set E) := isClosed_singleton.preimage hπ
  have : CompactSpace π.ker := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨s, hsc, hs⟩ := hP H0 E π hH0 hπ hsurj hPk
  refine ⟨exists_fromExt_of_continuous_section p π s hsc hs, fun ρ hρ hG => ⟨?_, fun hn c => ?_⟩⟩
  · exact hG0 H0 π.ker ρ 0 n _ _ x (markedHypothesis_conj_section_genus_zero p hp π x hH0 hPk hS hM ρ hρ hG) rfl
  · obtain ⟨ρ', hρ', -, -, hc⟩ :=
      AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.twistedActionsComparison_of_inertiaProjectiveProP p hP H0 E π n x hH0 hπ hsurj hPk hM c
    have hG' : openSubgroupHomologyHodgeTate p H0 π.ker ρ' :=
      (AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.cuspClassesIndependent_holds p H0 E π ρ ρ' hH0 hπ hρ hρ').1 hG
    have hMH := markedHypothesis_conj_section_genus_zero p hp π x hH0 hPk hS hM ρ' hρ' hG'
    exact ⟨ρ', hρ', hc, hDZ H0 π.ker ρ' 0 n _ _ x hMH
      (cuspSupportTripod_holds p H0 π.ker ρ' 0 n _ _ x hMH rfl hn) (hG0 H0 π.ker ρ' 0 n _ _ x hMH rfl) c hc⟩

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Ext0
