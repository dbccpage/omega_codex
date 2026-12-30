import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F]
  {E : Type} [Group E] [TopologicalSpace E] [T2Space E]

theorem g1q_G1 (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E) (hπ : Continuous π)
    (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) (hp : p ≠ 2)
    (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) : openSubgroupHomologyHodgeTate p H0 E ρ' := by
  classical
  intro U' hU'
  have hD0 := diffQuotientLimitZero_of_ne_two hp
  have hUo : IsOpen ((U'.comap π : Subgroup F) : Set F) := hU'.preimage hπ
  obtain ⟨H, hHo, hHH0, hK, hsp⟩ := hG1 (U'.comap π) hUo
  refine ⟨H, hHo, hHH0, keeps_of_keeps_comap ρ ρ' π hs he H U' hK, fun φ hφ => ?_⟩
  have hφ0 : isContinuousHomToCp p (U'.comap π) (fun u => φ ⟨π u, u.2⟩) :=
    ⟨hφ.1.comp ((hπ.comp continuous_subtype_val).subtype_mk _), fun u v => by
      have e : (⟨π ((u * v : U'.comap π) : F), (u * v).2⟩ : U') = ⟨π u, u.2⟩ * ⟨π v, v.2⟩ :=
        Subtype.ext (map_mul π _ _)
      exact (congrArg φ e).trans (hφ.2 _ _)⟩
  obtain ⟨n, c, ψ, k, hψ, hφψ⟩ := hsp _ hφ0
  have hcore := relations_mem_span_fixed_single_weight hD0 H hHo (X := {u : U'.comap π // π u = 1}) k (fun i x => ψ i x.1)
    (by
      intro σ hσ x
      have hu : ρ ⟨σ, hHH0 hσ⟩ (x.1 : F) ∈ U'.comap π := (hK ⟨σ, hHH0 hσ⟩ hσ _).2 x.1.2
      refine ⟨⟨⟨_, hu⟩, ?_⟩, fun i => (hψ i).2 ⟨σ, hHH0 hσ⟩ hσ x.1 hu⟩
      show π (ρ ⟨σ, hHH0 hσ⟩ (x.1 : F)) = 1
      rw [he, x.2, map_one]) _ c le_rfl
    (by
      intro x
      have h1 : φ ⟨π x.1, x.1.2⟩ = ∑ i, c i * ψ i x.1 := congrFun hφψ x.1
      rw [← h1]
      have h2 : (⟨π x.1, x.1.2⟩ : U') = 1 := Subtype.ext x.2
      rw [h2]
      have h3 := hφ.2 1 1
      rw [mul_one] at h3
      exact left_eq_add.1 h3)
  obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hcore
  have hΨ : ∀ j : Fin m, isContinuousHomToCp p (U'.comap π) (fun u => ∑ i, (gg j).1 i * ψ i u) := by
    intro j
    refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hψ i).1.1, fun u v => ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hψ i).1.2, mul_add]
  have hdesc := fun j : Fin m => exists_isHom_descend_of_vanishes_on_ker π hπ hs U' hU' _ (hΨ j)
    (fun u hu => (gg j).2.1 ⟨u, hu⟩)
  choose ψ' hψ'1 hψ'2 using hdesc
  have hk0 := fun j : Fin m => (gg j).2.2
  choose k0 hk01 hk02 using hk0
  refine ⟨m, f, ψ', k0, fun j => ⟨hψ'1 j, ?_⟩, ?_⟩
  · intro σ hσ u' h
    obtain ⟨u, hu⟩ := hs u'
    have huU : u ∈ U'.comap π := by rw [Subgroup.mem_comap, hu]; exact u'.2
    have hρu : ρ σ u ∈ U'.comap π := (hK σ hσ u).2 huU
    have e1 : (⟨ρ' σ (u' : E), h⟩ : U') = ⟨π ((⟨ρ σ u, hρu⟩ : U'.comap π) : F), hρu⟩ :=
      Subtype.ext (by show ρ' σ (u' : E) = π (ρ σ u); rw [he, hu])
    have e2 : u' = ⟨π ((⟨u, huU⟩ : U'.comap π) : F), huU⟩ := Subtype.ext hu.symm
    rw [e1, hψ'2 j ⟨ρ σ u, hρu⟩]
    conv_rhs => rw [e2, hψ'2 j ⟨u, huU⟩]
    rw [padicInertia_smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicInertia_smul_mul, hk02 j σ hσ i, (hψ i).2 σ hσ ⟨u, huU⟩ hρu]
    by_cases hi : (gg j).1 i = 0
    · rw [hi, zero_mul, zero_mul, mul_zero]
    · rw [hk01 j i hi]
      ring
  · funext u'
    obtain ⟨u, hu⟩ := hs u'
    have huU : u ∈ U'.comap π := by rw [Subgroup.mem_comap, hu]; exact u'.2
    have e2 : u' = ⟨π ((⟨u, huU⟩ : U'.comap π) : F), huU⟩ := Subtype.ext hu.symm
    have h1 : φ ⟨π ((⟨u, huU⟩ : U'.comap π) : F), huU⟩ = ∑ i, c i * ψ i ⟨u, huU⟩ :=
      congrFun hφψ ⟨u, huU⟩
    rw [e2, h1]
    have h3 : ∀ i, c i = ∑ j, f j * (gg j).1 i := by
      intro i
      rw [← hsum, Finset.sum_apply]
      rfl
    have h4 : ∀ j, ψ' j ⟨π ((⟨u, huU⟩ : U'.comap π) : F), huU⟩ =
      ∑ i, (gg j).1 i * ψ i ⟨u, huU⟩ := fun j => hψ'2 j ⟨u, huU⟩
    simp only [h3, h4, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space E] in
theorem map_mem_of_equivariant_surjective (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E) (hπ : Continuous π)
    (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) :
    ∀ d ∈ GaloisEigenclassElements p ρ, π d ∈ GaloisEigenclassElements p ρ' := by
  intro d hd V' hV' hdV'
  obtain ⟨H, hHo, hHH0, hK, hu⟩ := hd (V'.comap π) (hV'.preimage hπ) hdV'
  refine ⟨H, hHo, hHH0, keeps_of_keeps_comap ρ ρ' π hs he H V' hK, fun σ hσ => ?_⟩
  obtain ⟨u, hu⟩ := hu σ hσ
  refine ⟨u, fun lam hlam => ?_⟩
  have h1 := hu (lam ∘ π) ⟨hlam.1.comp hπ.continuousOn (fun x hx => hx), fun x hx y hy => by
    simp only [Function.comp, map_mul]
    exact hlam.2 _ hx _ hy⟩
  rw [← he]
  exact h1

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space E] in
theorem weightsZeroOne_of_equivariant_surjective (ρ : H0 →* MulAut F) (ρ' : H0 →* MulAut E) (π : F →* E) (hπ : Continuous π)
    (hs : Function.Surjective π) (he : ∀ σ z, π (ρ σ z) = ρ' σ (π z)) (hW : OnlyWeightsZeroOne p ρ) :
    OnlyWeightsZeroOne p ρ' := by
  intro V' H k φ hV' hH hHH0 hφ0 hφ
  refine hW (V'.comap π) H k (fun u => φ ⟨π u, u.2⟩) (hV'.preimage hπ) hH hHH0 ?_ ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    apply hφ0
    funext u'
    obtain ⟨u, hu⟩ := hs u'
    have huV : u ∈ V'.comap π := by rw [Subgroup.mem_comap, hu]; exact u'.2
    have h1 := congrFun h ⟨u, huV⟩
    have e2 : u' = ⟨π ((⟨u, huV⟩ : V'.comap π) : F), huV⟩ := Subtype.ext hu.symm
    rw [e2]
    exact h1
  · exact hφ.1.1.comp ((hπ.comp continuous_subtype_val).subtype_mk _)
  · intro u v
    have e : (⟨π ((u * v : V'.comap π) : F), (u * v).2⟩ : V') = ⟨π u, u.2⟩ * ⟨π v, v.2⟩ :=
      Subtype.ext (map_mul π _ _)
    exact (congrArg φ e).trans (hφ.1.2 _ _)
  · intro σ hσ u h
    have h0 : ρ' σ (π u) ∈ V' := by rw [← he]; exact h
    have h1 := hφ.2 σ hσ ⟨π u, u.2⟩ h0
    have e : (⟨π (ρ σ (u : F)), h⟩ : V') = ⟨ρ' σ (π u), h0⟩ := Subtype.ext (he σ u)
    exact (congrArg φ e).trans h1

end

theorem g1q_main : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.G1Q_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ E _ _ _ _ _ _ ρ' π hπ hs he hyp
  exact ⟨g1q_G1 ρ ρ' π hπ hs he hyp.1 hyp.2.2.2.2.2, map_mem_of_equivariant_surjective ρ ρ' π hπ hs he,
    weightsZeroOne_of_equivariant_surjective ρ ρ' π hπ hs he⟩

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
