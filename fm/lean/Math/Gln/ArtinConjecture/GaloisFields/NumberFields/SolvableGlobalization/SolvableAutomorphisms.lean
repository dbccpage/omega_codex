import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.KrasnerGlobalisation
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableGlobalization.LocalExtension
import Gln.ArtinConjecture.GaloisFields.NumberFields.SolvableGlobalization.NormalDecompositionGroup
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.gwSol

theorem conj {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (w w₀ : HeightOneSpectrum (𝓞 L)) (h : w.under (𝓞 F) = w₀.under (𝓞 F)) :
    ∃ c : w.adicCompletion L ≃+* w₀.adicCompletion L, Continuous c ∧
      ∀ a : F, c (algebraMap L _ (algebraMap F L a)) = algebraMap L _ (algebraMap F L a) := by
  obtain ⟨τ, hτ⟩ := SimpleTraceFormula.CompletionExtension₄.exists_placeEquivOfAlgEquiv_eq (F := F) w w₀ h
  have ho : AutomorphicRepresentationsGL.Over τ.toRingEquiv w w₀ := by
    rw [hτ]
    exact AutomorphicRepresentationsGL.over_placeTransport _ _
  obtain ⟨c, hc, hc'⟩ := AutomorphicRepresentationsGL.Over.equiv ho
  refine ⟨c, hc.continuous, fun a => ?_⟩
  have := hc' (algebraMap F L a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at this
  exact this

theorem trans (x z a : Pt) (hz : x.IsLocalExtension z) (ha : x.IsLocalExtension a) (hD : a.D = z.D) :
    ∃ c : a.K ≃+* z.K, Continuous c ∧
      ∀ t : x.k, c (algebraMap a.k a.K (F.inc ha.1 t)) = algebraMap z.k z.K (F.inc hz.1 t) := by
  have fd : FiniteDimensional ℚ (a.k ⊔ z.k : Fld) := by
    have := a.fd; have := z.fd; infer_instance
  let u : Pt := ptP (a.k ⊔ z.k) fd a.P a.max
  have hPz : z.P = a.P := hz.2.symm.trans ha.2
  have hau : a.IsLocalExtension u := ⟨le_sup_left, rfl⟩
  have hzu : z.IsLocalExtension u := ⟨le_sup_right, hPz⟩
  have hG : Gal (a.k ⊔ z.k) = Gal a.k ⊓ Gal z.k := IntermediateField.fixingSubgroup_sup
  have hDa : u.D = a.D := by
    show Dec a.P ⊓ Gal (a.k ⊔ z.k) = Dec a.P ⊓ Gal a.k
    rw [hG]
    have h2 : Dec a.P ⊓ Gal a.k = Dec a.P ⊓ Gal z.k := by
      have := hD
      simp only [Pt.D, AutomorphyLiftingStatement.loc, hPz] at this
      exact this
    rw [← inf_assoc, h2, inf_assoc, inf_idem]
  have hDz : u.D = z.D := hDa.trans hD
  obtain ⟨-, e₁, n₁, -, x₁⟩ := SimpleTraceFormula.Aux.iso a u hau hDa
  obtain ⟨-, e₂, n₂, -, x₂⟩ := SimpleTraceFormula.Aux.iso z u hzu hDz
  have n₂' : ∀ b, ‖e₂.symm b‖ = ‖b‖ := fun b => by
    rw [← n₂ (e₂.symm b), RingEquiv.apply_symm_apply]
  have c₂ : Continuous e₂.symm := (AddMonoidHomClass.isometry_of_norm e₂.symm n₂').continuous
  refine ⟨e₁.trans e₂.symm, c₂.comp x₁.1, fun t => ?_⟩
  have h1 := x₁.2 (F.inc ha.1 t) ⟨(t : Qb), le_sup_left.trans' ha.1 t.2⟩ rfl
  have h2 := x₂.2 (F.inc hz.1 t) ⟨(t : Qb), le_sup_left.trans' ha.1 t.2⟩ rfl
  show e₂.symm (e₁ _) = _
  rw [RingEquiv.symm_apply_eq]
  exact h1.trans h2.symm

theorem glob (x : Pt) (Y : LocalCorrespondence.LF) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf x.v) Y)
    (hG : letI := e.f.toAlgebra; IsGalois x.K Y.K) :
    ∃ z : Pt, ∃ hz : x.IsLocalExtension z, (∀ g ∈ x.D, ∀ h ∈ z.D, g * h * g⁻¹ ∈ z.D) ∧ ∃ c : z.K ≃+* Y.K, Continuous c ∧
      ∀ t : x.k, c (algebraMap z.k z.K (F.inc hz.1 t)) = e.f (algebraMap x.k x.K t) := by
  obtain ⟨z, hz, g, hg, c, hc, hcg, hgal⟩ := exists_point_isExt_ringEquiv x Y e.f e.cont
  have hgz := hgal hG
  refine ⟨z, hz, fun s hs h hh => normD x z hz g hg (by let _ := g.toAlgebra; exact hgz.to_normal) s hs h hh,
    c, hc, fun t => ?_⟩
  rw [← hg.2 t (F.inc hz.1 t) rfl, hcg]

theorem sol_aut {F E : Fld} [NumberField F] [NumberField E] (h : WeilDeligneTheory.B.Sol F E) :
    letI := ClassFieldsTheory.I.alg h.2.1.1; IsGalois F E ∧ Group.IsSolvable (E ≃ₐ[F] E) := by
  obtain ⟨hg, r, rs, -, rk⟩ := ClassFieldsTheory.I.gal_res h.2.1
  refine ⟨hg, ?_⟩
  obtain ⟨n, hn⟩ := h.2.2
  rw [Group.isSolvable_def]
  refine ⟨n, ?_⟩
  rw [← map_derivedSeries_eq rs, Subgroup.map_eq_bot_iff]
  intro g hg'
  exact (rk g).2 (hn g hg')

end ArtinGaloisProofs.gwSol
