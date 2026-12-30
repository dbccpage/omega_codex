import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.AdelicData
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SymplecticMatrixDatum
import Gln.Functoriality.SmallRank.RealGroups.WhittakerUniqueness.BigCell
section
open NumberField Matrix Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer EisensteinContinuation.N
open AutomorphicRepresentationsGL (RP CP FiniteAdeles₄ GA Γ1 𝒩 scA aI tG pj Cusp res1 Cen)
open NumberFieldFlath (pjH)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem flI : Fl (MonoidHom.inl (ArchimedeanGL₂ (AutomorphicRepresentationsGL.RP K) (CP K) n) (GL (Fin n) (FiniteAdeles₄ K))) (MonoidHom.inr _ _) where
  c1 := Continuous.prodMk_left 1
  c2 := Continuous.prodMk_right 1
  comm a b := by simp
  surj h := ⟨h.1, h.2, by simp⟩
  lg := NumberFieldFlath.locallyProfinite_GL_finiteAdeles
  nb J hJ := mem_of_superset ((hJ.preimage continuous_snd).mem_nhds J.one_mem) fun h a => ⟨h.1, h.2, a, by simp⟩
theorem meet [NeZero n] (du : WhittakerFunctionalUniqueness₃ (AutomorphicRepresentationsGL.RP K) (CP K) n) {μ : Measure (GG K n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D}
    (hD : IsFundamentalDomain (Γ1 K (Fin n)) D μ) {σ σ'} (h : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ)
    (h' : CuspRep (Γ1 K (Fin n)) (𝒩 K (Fin n)) μ D σ') (I : HS h.1 →L[ℂ] HS h'.1)
    (i1 : ∀ g x, I (π0 h.1 g x) = π0 h'.1 g (I x)) (i2 : Function.Injective I) : σ = σ' := by
  obtain ⟨hf, sm⟩ := reductionTheoryStatement_numberField K n μ D inferInstance hD
  obtain ⟨W, S⟩ := exSt hD
  let E := unitaryPullback (hsURep h hD NumberFieldFlath.Γ1_fin) pjH AutomorphicRepresentationsGL.continuous_normOneProj fun g => ⟨g.1, AutomorphicRepresentationsGL.normOneProj_coe g⟩
  have : IsFiniteMeasureOnCompacts (μ.map (Subtype.val : _ → GA K (Fin n))) := ⟨fun C hC => by
    rw [NumberFieldFlath.me.map_apply]
    exact (AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hC).measure_lt_top⟩
  obtain ⟨⟨E1, hE⟩, k⟩ := unitaryFlathProperty_holds _ _ _ _ flI E _ (NumberFieldFlath.compactApproximateIdentity_ucomp_map_val _ μ (compactApproximateIdentity_of_smoother h.1 hD NumberFieldFlath.Γ1_fin hf sm))
  obtain ⟨ip, P⟩ := k E1 (GlobalFlathSymplectic.hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  borelize (ArchimedeanGL₂ (AutomorphicRepresentationsGL.RP K) (CP K) n)
  let ν : Measure (ArchimedeanGL₂ (AutomorphicRepresentationsGL.RP K) (CP K) n) := Measure.haar
  obtain ⟨ι, m⟩ := S.em ν (E := E) h.1 (.id _ _) (fun _ _ => rfl) fun _ _ => id
  obtain ⟨ι', m'⟩ := S.em ν (E := E) h'.1 I (fun _ _ => i1 _ _) i2
  obtain ⟨φ, a, b, c⟩ := S.main ν (L := glL _ _ n) flI.toGen2 (N1 := IsArchimedeanUnitriangular) (χ1 := genericUnipotentCharacter)
    (fun u hu => by simpa using uni (g := (u, 1)) hu UniT.one) (N2 := UniT) (χ2 := fun u => finiteAdeleAddChar (supA u.val))
    (fun u hu => by simpa [genericUnipotentCharacter] using uni (g := (1, u)) ⟨fun _ => UniT.one, fun _ => UniT.one⟩ hu) (du E1) hE
    (finiteAdelic_whittaker_functional_unique P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩) h.1 h'.1 m m'
  exact eq_of_meet h h' a b c
theorem multiplicityOne_of_whittakerUniqueness (du : ∀ (W W' : Type) [Fintype W] [Fintype W'] n, WhittakerFunctionalUniqueness₃ W W' n) : MultiplicityOne₃ := by
  rintro K _ _ n π π' ⟨U, T, u0, u1, u2, u3, u4⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact cusp_eq_of_rank_zero _ _
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨⟨s, hs⟩, μ, D, hμ, hD, h⟩ := π.2
  obtain ⟨⟨s', hs'⟩, μ', D', hμ', hD', h'⟩ := π'.2
  have := WhittakerFunctionals.right_of_lattice μ hD (reductionTheoryStatement_numberField K n μ D hμ hD).1
  replace h' := cuspRep_change_fundamentalDomain hD hD' h'
  have z : ∀ {V s}, Cen V s → ∀ φ ∈ V, res1 φ = 0 → φ = (0 : GA K (Fin n) → ℂ) := fun hs φ a b => funext fun g => by
    rw [hs.eq a, show φ (pj g).1 = 0 from congrFun b _]; simp
  obtain ⟨φ, p1, p0⟩ := (Submodule.ne_bot_iff _).1 u0
  have r0 : res1 φ ≠ 0 := fun e => p0 (z hs φ (u1 p1) e)
  obtain ⟨I, i1, i2⟩ := ext_iso hD NumberFieldFlath.Γ1_fin h h'.1 (V := U)
    ((res1 ∘ₗ U.subtype).codRestrict _ fun v => ⟨_, u1 v.2, rfl⟩)
    ((res1 ∘ₗ T ∘ₗ U.subtype).codRestrict _ fun v => ⟨_, (u3 _ v.2).1, rfl⟩)
    ⟨⟨φ, p1⟩, fun e => r0 (congrArg Subtype.val e)⟩
    (fun g v => ⟨⟨_, u2 g.1 _ v.2⟩, rfl, congrArg res1 ((u3 _ v.2).2 g.1)⟩) fun v => u4 μ D hμ hD _ v.2
  have e := meet (du (AutomorphicRepresentationsGL.RP K) (CP K) n) hD h h' I i1 i2
  obtain rfl : s = s' := AutomorphicRepresentationsGL.exp_inj fun t => by
    have t0 : T φ ≠ 0 := fun e => r0 (congrArg Subtype.val (EisensteinContinuation.N.hilbertEmbedding_injective h.1 hD (a₁ := ⟨_, φ, u1 p1, rfl⟩) (a₂ := 0) (by
      rw [map_zero, ← norm_eq_zero, norm_hilbertEmbedding, ← u4 μ D hμ hD φ p1, e]; simp)))
    obtain ⟨g, hg⟩ := Function.ne_iff.1 t0
    have := congrFun ((u3 φ p1).2 (scA (aI t))) g
    rw [show rt (scA (aI t)) φ = Complex.exp (s * t) • φ from funext fun x => by
      rw [rt, ← AutomorphicRepresentationsGL.adelicScalar_comm, hs φ (u1 p1)]; rfl, map_smul, rt, ← AutomorphicRepresentationsGL.adelicScalar_comm, hs' _ (u3 φ p1).1] at this
    exact mul_right_cancel₀ hg this
  have k : ∀ {π π' : Cusp K (Fin n)}, Cen π.1 s → Cen π'.1 s → π.1.map res1 ≤ π'.1.map res1 → π.1 ≤ π'.1 :=
    fun a b c φ hφ => by
      obtain ⟨ψ, d, f⟩ := c ⟨φ, hφ, rfl⟩
      rwa [show φ = ψ from funext fun g => by rw [a.eq hφ, b.eq d]; exact congrArg _ (congrFun f _).symm]
  exact Subtype.ext (le_antisymm (k hs hs' e.le) (k hs' hs e.ge))
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
section
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL
theorem strongMultiplicityOne_of_locP_of_isobaric (du : ∀ (W W' : Type) [Fintype W] [Fintype W'] n, StrongMultiplicityOne₂.WhittakerFunctionalUniqueness₃ W W' n) (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (J : JacquetShalikaIsobaricClassification) :
    StrongMultiplicityOne₃ := strongMultiplicityOne_of_isobaric flathAll P.ht (isobaricStrongMultiplicityOne_of_flath W P flathAll (StrongMultiplicityOne₂.lF flathAll) (StrongMultiplicityOne₂.multiplicityOne_of_whittakerUniqueness du) J)
end LocalHarmonicAnalysis
end
section
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL
theorem StrongMultiplicityOne₂.uq : StrongMultiplicityOne₂.MatrixDatumUniqueness := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M μ _ _ _ _ _ a b c d e => M.uniq μ a b c d e
theorem multiplicityOne₄ : MultiplicityOne₃ := StrongMultiplicityOne₂.multiplicityOne_of_whittakerUniqueness (StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq)
theorem strongMultiplicityOne_of_isobaric₃ (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (J : JacquetShalikaIsobaricClassification) : StrongMultiplicityOne₃ := strongMultiplicityOne_of_locP_of_isobaric (StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq) W P J
end LocalHarmonicAnalysis
end
