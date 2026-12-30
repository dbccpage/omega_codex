import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ArtinSoluble.Z.K (padicEmb Induces)
open ArtinSoluble.X.Katz.MatrixCoordinates₂ (up)
namespace ArtinAllFieldsLemmas.SubfieldPadicEmbedding

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

open AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory in
open scoped Classical in
theorem continuous_Ph₃ : Continuous (FiniteAdeleInclusion₃ k K) := by
  refine continuous_of_continuousAt_zero (FiniteAdeleInclusion₃ k K) (ContinuousOn.continuousAt ?_ (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.mem_nhds (zero_mem _)))
  rw [continuousOn_iff_continuous_domRestrict]
  exact AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ ∅ (fun x w _ => Valued.toNormedField.norm_le_one_iff.2 (ex_le (ex_algebraMap_fu w) (liesOver_placeBelow₂ _ w)
    (Valued.toNormedField.norm_le_one_iff.1 (x.2 _)))) fun w =>
    (ex_algebraMap_fu w).1.comp ((AutomorphicRepresentationsGL.ev_cont _).comp continuous_subtype_val)

theorem up_spec : Continuous (up k K) ∧
    ∀ x : k, up k K (algebraMap k _ x) = algebraMap K _ (algebraMap k K x) := by
  refine Classical.epsilon_spec (p := fun f : ArtinGalois.Z.FiniteAdeles₈ k →+ ArtinGalois.Z.FiniteAdeles₈ K => Continuous f ∧
    ∀ x : k, f (algebraMap k _ x) = algebraMap K _ (algebraMap k K x)) ⟨(UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ k K).toAddMonoidHom, ?_, fun a => ?_⟩
  · exact continuous_Ph₃
  · exact FiniteAdeleRing.ext _ fun u => (UnitaryTraceComparison.CMClassFieldTheory.ex_algebraMap_fu u).2 a

theorem padicEmb_spec' {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) :
    Continuous (padicEmb ι σ) ∧ ∀ x : K, padicEmb ι σ (algebraMap K _ x) = ι (σ x) := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, ec, ea, -, he⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
  refine ⟨(ec.comp (RestrictedProduct.continuous_eval w)).congr fun x => (he x).symm, fun x => ?_⟩
  rw [he]
  exact ea x

end ArtinAllFieldsLemmas.SubfieldPadicEmbedding

open ArtinAllFieldsLemmas.SubfieldPadicEmbedding in
theorem ArtinAllFieldsProofs.Z.X.headPadicUp_holds : ArtinAllFieldsProofs.Z.X.HeadPadicUp := by
  unfold ArtinAllFieldsProofs.Z.X.HeadPadicUp
  intro k K _ _ _ _ _ p _ ι σ x
  obtain ⟨hc, ha⟩ := up_spec (k := k) (K := K)
  obtain ⟨c1, a1⟩ := padicEmb_spec' ι σ
  obtain ⟨c2, a2⟩ := padicEmb_spec' ι (σ.comp (algebraMap k K))
  exact congrFun ((ArtinSoluble.Z.K.Ad.denseRange_algebraMap (k := k)).equalizer (c1.comp hc) c2
    (funext fun y => (congrArg _ (ha y)).trans ((a1 _).trans (a2 y).symm))) x
