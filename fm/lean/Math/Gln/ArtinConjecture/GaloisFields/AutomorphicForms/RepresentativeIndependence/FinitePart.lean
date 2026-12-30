import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.UnconjugatedIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.DiagonalUnits
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerLaws
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section dens
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] {m : ℕ}

theorem ev_cmp (v : Pl E) (g : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (a b : Fin m) :
    AutomorphicRepresentationsGL.ev v ((g : Matrix (Fin m) (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) = (ArithmeticGroupCohomology.localComponentGL v g : Matrix _ _ _) a b := rfl

theorem dens_gl (u : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (H : Submonoid (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (hc : IsClosed (H : Set (GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (h : ∀ v, ArithmeticGroupCohomology.localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v u) ∈ H) : u ∈ H := by
  let P : GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → Finset (Pl E) → GL (Fin m) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun x T =>
    (T.toList.map fun v => ArithmeticGroupCohomology.localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v x)).prod
  have hP : ∀ x T w, ArithmeticGroupCohomology.localComponentGL w (P x T) = if w ∈ T then ArithmeticGroupCohomology.localComponentGL w x else 1 := by
    intro x T w
    have : ∀ l : List (Pl E), l.Nodup → ArithmeticGroupCohomology.localComponentGL w (l.map fun v => ArithmeticGroupCohomology.localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v x)).prod =
        if w ∈ l then ArithmeticGroupCohomology.localComponentGL w x else 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons v l ih =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.prod_cons, map_mul, ih hl.2]
        by_cases e : w = v
        · subst e; simp [hl.1, ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc]
        · simp [e, ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne e]
    simpa [P] using this T.toList T.nodup_toList
  have hinv : ∀ T, (P u T)⁻¹ = P u⁻¹ T := fun T => ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_inj fun w => by
    rw [map_inv, hP, hP]; split_ifs <;> simp
  have hval : ∀ x T a b, (P x T).val a b = (if a = b then (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) else 0) +
      ∑ v ∈ T, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (x.val a b - if a = b then 1 else 0)) := by
    intro x T a b
    refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    rw [ev_cmp, hP, map_add, UnitaryConverseTheorem.ev_sum]
    by_cases h1 : w ∈ T <;> by_cases h2 : a = b <;> simp [h1, h2, ev_cmp]
  have hT : ∀ x, Tendsto (fun T => ((P x T).val)) atTop (nhds x.val) := fun x =>
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => by
      simp only [hval]
      have := (UnitaryConverseTheorem.hasSum_upd_ev (x.val a b - if a = b then (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) else 0)).const_add (b := (if a = b then (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) else 0))
      simpa using this
  have hlim : Tendsto (P u) atTop (nhds u) := by
    rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    refine Tendsto.prodMk_nhds (hT u) ?_
    refine (MulOpposite.continuous_op.tendsto _).comp ?_
    simp only [hinv]
    exact hT u⁻¹
  refine hc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun T => ?_)
  exact Submonoid.list_prod_mem _ fun x hx => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact h v

end dens

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem fin_comp (hI : IsStandardIdentification j M ι) (u : AutomorphicCohomology.GfN D.K M.n) (w : RamanujanSelberg.Pl D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN _ (ArithmeticGroupCohomology.localComponentGL w (adelicFinitePart D (ι (1, u)))) =
      ArithmeticGroupCohomology.localComponentGL w ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv u) := by
  let e := UnitaryTraceFormula.e0 D.K (M.n + 1)
  let φ : GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K) →* GL (Fin (M.n + 1)) (w.adicCompletion D.K) :=
    (ArtinGalois.HarmonicCochainModel.cG M.hN _).comp ((ArithmeticGroupCohomology.localComponentGL w).comp ((adelicFinitePart D).comp (ι.toMonoidHom.comp
      ((MonoidHom.inr (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (AutomorphicCohomology.GfN D.K M.n)).comp e.toMulEquiv.symm.toMonoidHom))))
  have hφc : Continuous fun x => ((φ x).val) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    refine ((AutomorphicRepresentationsGL.ev_cont w).comp ((Units.continuous_val.matrix_elem _ _).comp
      ((Continuous.units_map _ ?_).comp (hI.cont.1.comp (continuous_const.prodMk e.symm.continuous)))))
    exact continuous_matrix fun c d => continuous_snd.comp ((continuous_apply d).comp (continuous_apply c))
  let H : Submonoid (GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) := MonoidHom.eqLocusM φ (ArithmeticGroupCohomology.localComponentGL w)
  have hcl : IsClosed (H : Set (GL (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K))) := by
    have : (H : Set _) = {x | (φ x).val = (ArithmeticGroupCohomology.localComponentGL w x).val} := Set.ext fun x => Units.ext_iff
    rw [this]
    exact isClosed_eq hφc (continuous_matrix fun a b => (AutomorphicRepresentationsGL.ev_cont w).comp
      (Units.continuous_val.matrix_elem a b))
  have hmem := dens_gl (e.toMulEquiv u) H hcl fun v => by
    obtain ⟨t, ht⟩ := (ArtinGaloisProofs.CoefficientsAtInfinityIso.cG_bij M.hN (v.adicCompletion D.K)).2 (ArithmeticGroupCohomology.localComponentGL v (e.toMulEquiv u))
    show φ _ = _
    have hl := hI.loc
    rw [← ht]
    refine Eq.trans (b := ArtinGalois.HarmonicCochainModel.cG M.hN _ (ArithmeticGroupCohomology.localComponentGL w (adelicFinitePart D (ι (1, hwQ M v t))))) rfl ?_
    by_cases e1 : w = v
    · subst e1
      rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc]
      exact congrArg _ (Units.ext ((hl w t).2))
    · rw [ArtinGaloisProofs.CoefficientsAtInfinityIso.cmp_loc_ne e1]
      rw [show ArithmeticGroupCohomology.localComponentGL w (adelicFinitePart D (ι (1, hwQ M v t))) = 1 from Units.ext ((hl v t).1 w e1)]
      exact map_one _
  have := hmem
  change φ _ = _ at this
  simpa [φ, e] using this

end ArtinGaloisProofs.WedgeCentralDirection
