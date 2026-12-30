import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.TwistedTateBound.Representation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.RestrictionKernel.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundStatements

namespace AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.T Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G}

theorem TBi_rep (hp3 : 3 ≤ p) (O : baseLyingOverHodgeTateDatum d e act c up S) (H : Subgroup G)
    (hH : IsOpen (H : Set G)) {i : ℕ} (hi : 1 ≤ i) (r : ℕ)
    (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])))
    (hρ : ∀ v, Continuous fun σ : H => ρ σ v) (hDe : ∀ σ : H, (σ : G) ∈ S.De → ρ σ = 1) :
    ∃ cT : ℝ, ∀ (ν : ℕ) (o : Cp), o ∈ S.C → ∀ ε : ℝ,
      (∀ σ : H, (∀ v j, ‖(ρ σ v - v) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
        ‖(S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
        ‖S.ι (S.chi σ : ℤ_[p]) ^ i * (σ : G) • o - o‖ ≤ ε) →
      ‖o‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε := by
  have := S.G_compact
  set q : H →* H.map O.res := O.res.subgroupMap H with hqdef
  have hq : Function.Surjective q := O.res.subgroupMap_surjective H
  have hker : q.ker ≤ ρ.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    refine hDe σ (mem_De_of_res_eq_one O σ ?_)
    have := congrArg Subtype.val hσ
    exact this
  set ρ' := q.liftOfRightInverse (Function.surjInv hq) (Function.rightInverse_surjInv hq)
    ⟨ρ, hker⟩ with hρ'def
  have hρq : ∀ σ : H, ρ' (q σ) = ρ σ := fun σ =>
    q.liftOfRightInverse_comp_apply _ _ ⟨ρ, hker⟩ σ
  have hqc : Continuous q :=
    (O.res_cont.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen H hH).isCompact
  have hQ : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hq hqc
  have hρ' : ∀ v, Continuous fun σ' : H.map O.res => ρ' σ' v := by
    intro v
    refine hQ.continuous_iff.mpr ?_
    have : ((fun σ' : H.map O.res => ρ' σ' v) ∘ q) = fun σ : H => ρ σ v := by
      funext σ
      simp only [Function.comp_apply, hρq]
    rw [this]
    exact hρ v
  obtain ⟨cT, hcT⟩ := tateBoundTwisted_holds hp3 hi (H.map O.res) (isOpen_map_res_of_isOpen_subgroup O H hH) r ρ' hρ'
  refine ⟨cT, fun ν o ho ε hε => ?_⟩
  obtain ⟨o', rfl⟩ := (O.memIffMemRangeEmbedding o).1 ho
  rw [O.io_norm]
  refine hcT ν o' ε fun σ' hv hχ => ?_
  obtain ⟨σ, rfl⟩ := hq σ'
  rw [hρq] at hv
  have h := hε σ hv (by rw [O.chi_eq]; exact hχ)
  rw [O.chi_eq, O.ι_eq, O.io_equiv, ← map_pow, ← map_mul, ← map_sub, O.io_norm] at h
  exact h

theorem tateBoundPowOfBase_holds : tateBoundPowOfBase := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hp3 hB
  obtain ⟨d, e, act, c, up, ⟨O⟩⟩ := hB.isOver
  intro H hH i hi
  exact TBi_rep hp3 O H hH hi S.h ((AbsoluteGrothendieck.PadicPeriodAnalysis.R.latticeRepresentation S).comp H.subtype)
    (fun v => (AbsoluteGrothendieck.PadicPeriodAnalysis.R.latticeRepresentation_cont S v).comp continuous_subtype_val)
    (fun σ hσ => AbsoluteGrothendieck.PadicPeriodAnalysis.R.latticeRepresentation_eq_one_of_fixes S σ hσ)

end

end AbsoluteGrothendieck.UniformSenBounds.Core.TwistedTateBound
