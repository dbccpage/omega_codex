import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Main.Top
open FormsAsCovers.Infinity FormsAsCovers.Infinity.True.ResonantSeries RamanujanBound.Cusp.Spectrum
open InfinitePlace InfinitePlace.Completion
open scoped Classical

theorem s_place : St_place := by
  intro k _ _ _ n h2
  obtain ⟨w⟩ : Nonempty (InfinitePlace k) := inferInstance
  have hw := IsTotallyComplex.isComplex w
  have one (v : InfinitePlace k) : v = w := by
    have h1 : Fintype.card (InfinitePlace k) ≤ 1 := by
      have := IsTotallyComplex.finrank k
      rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
      omega
    exact Fintype.card_le_one_iff.1 h1 v w
  obtain ⟨ι, hι⟩ := Capelli.exists_equiv (n := n) h2 ⟨w, hw⟩
  obtain ⟨P, hP, hτ, hj⟩ := (s_PoincareParseval_St_pcI k w w.embedding (mk_embedding w)).2 (ringEquivComplexOfIsComplex hw)
    (isometry_extensionEmbedding _).continuous fun x => by
      rw [ringEquivComplexOfIsComplex_apply]; simp
  refine ⟨ι, P, w.embedding, fun v g a b => ?_, hP, hτ, fun g => ?_⟩
  · obtain ⟨v, hv⟩ := v
    obtain rfl := one v
    exact hι g a b
  · rw [hj]
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [archGL_apply]
    show _ = (1 : Matrix _ _ (Ad k)) a b + show Ad k from (Pi.single (M := fun w : InfinitePlace k => w.Completion) w ((ringEquivComplexOfIsComplex hw).symm ((g.val - 1) a b)), 0)
    refine Prod.ext ?_ ?_
    · refine (RingEquiv.symm_apply_eq _).2 (Prod.ext (funext fun v => absurd v.2 (not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))) (funext fun v => ?_))
      obtain ⟨v, hv⟩ := v
      obtain rfl := one v
      rw [hι]
      show _ = ringEquivComplexOfIsComplex hw (((1 : Matrix _ _ (Ad k)) a b).1 v + Pi.single (M := fun w : InfinitePlace k => w.Completion) v ((ringEquivComplexOfIsComplex hw).symm ((g.val - 1) a b)) v)
      rw [Pi.single_eq_same, map_add, RingEquiv.apply_symm_apply, Matrix.sub_apply, one_apply, one_apply]
      split_ifs
      · rw [show (1 : Ad k).1 v = 1 from rfl, map_one]; ring
      · rw [show (0 : Ad k).1 v = 0 from rfl, map_zero]; ring
    · exact (add_zero _).symm

end GeneralLinearForms.Link.A
