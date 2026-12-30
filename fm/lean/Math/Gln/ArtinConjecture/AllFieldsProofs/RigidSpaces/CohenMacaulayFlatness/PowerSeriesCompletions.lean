import Gln.ArtinConjecture.AllFieldsProofs.RigidSpaces.CohenMacaulayFlatness.RegularSequenceFlat
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RCm3
open IsLocalRing RingTheory.Sequence

theorem mvPowerSeries_seq {A : Type} [CommRing A] [IsLocalRing A] (σ : Type) [Fintype σ] {l : List A}
    (hm : ∀ a ∈ l, a ∈ maximalIdeal A) (hl : IsWeaklyRegular A l) :
    ∃ L : List (MvPowerSeries σ A), (∀ f ∈ L, f ∈ maximalIdeal (MvPowerSeries σ A)) ∧
      IsWeaklyRegular (MvPowerSeries σ A) L ∧ L.length = Fintype.card σ + l.length := by
  classical
  let v : List σ := Finset.univ.toList
  refine ⟨v.map MvPowerSeries.X ++ l.map MvPowerSeries.C, ?_, ?_, by simp [v]⟩
  · simp only [List.mem_append, List.mem_map]
    rintro f (⟨i, -, rfl⟩ | ⟨a, ha, rfl⟩) <;>
      rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    · simp
    · simpa [mem_maximalIdeal] using hm a ha
  have hspan : ∀ t : List σ, Ideal.ofList (t.map (MvPowerSeries.X : σ → MvPowerSeries σ A)) =
      Ideal.span ((fun j => (MvPowerSeries.X j : MvPowerSeries σ A) ^ 1) '' (t.toFinset : Set σ)) := fun t => by
    unfold Ideal.ofList
    congr 1
    ext; simp
  refine weakly_append ((weakly_iff _).2 fun i hi y hy => ?_) ?_
  · rw [← List.map_take, List.getElem_map, hspan] at hy
    rw [← List.map_take, hspan]
    refine ArtinSoluble.CA.X_pow_regular 1 ?_ y (by simpa using hy)
    rw [List.mem_toFinset, List.mem_take_iff_getElem]
    rintro ⟨j, hj, e⟩
    have := (Finset.nodup_toList (Finset.univ : Finset σ)).getElem_inj_iff.1 e
    omega
  · have hk : Ideal.ofList (v.map (MvPowerSeries.X : σ → MvPowerSeries σ A)) =
        RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := A)) := by
      rw [ArtinSoluble.CA.ker_constantCoeff, hspan]
      simp [v]
    refine weakly_of_map (MvPowerSeries.constantCoeff (σ := σ) (R := A))
      (fun a => ⟨MvPowerSeries.C a, MvPowerSeries.constantCoeff_C a⟩) hk ?_
    have e : (l.map (MvPowerSeries.C (σ := σ) (R := A))).map (MvPowerSeries.constantCoeff (σ := σ) (R := A)) = l := by
      simp [List.map_map, Function.comp_def]
    exact e.symm ▸ hl

theorem completion_local {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    ∃ _ : IsLocalRing (AdicCompletion I A),
      (maximalIdeal A).map (algebraMap A (AdicCompletion I A)) = maximalIdeal (AdicCompletion I A) ∧
        IsLocalHom (algebraMap A (AdicCompletion I A)) := by
  have fg : I.FG := IsNoetherian.noetherian I
  have := AdicCompletion.isAdicComplete_self I fg
  let f := algebraMap A (AdicCompletion I A)
  let M := (maximalIdeal A).map f
  have hIm := le_maximalIdeal hI
  have hne : M ≠ ⊤ := by
    intro h
    let e : AdicCompletion I A →+* A ⧸ I ^ 1 := (AdicCompletion.evalₐ I 1).toRingHom
    have := congrArg (Ideal.map e) h
    rw [Ideal.map_map, Ideal.map_top, show e.comp f = Ideal.Quotient.mk (I ^ 1) by ext a; simp [e, f],
      Ideal.eq_top_iff_one, ← map_one (Ideal.Quotient.mk (I ^ 1)), Ideal.mem_quotient_iff_mem_sup, pow_one,
      sup_eq_left.2 hIm] at this
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have key : ∀ z, z ∈ M ∨ IsUnit z := fun z => by
    obtain ⟨a, ha⟩ := ArtinSoluble.CA.completion_approx fg 1 z
    rw [pow_one] at ha
    by_cases h : a ∈ maximalIdeal A
    · exact .inl (by simpa [M, f] using add_mem (Ideal.mem_map_of_mem f h) (Ideal.map_mono hIm ha))
    · refine .inr ?_
      obtain ⟨u, hu⟩ := (notMem_maximalIdeal.1 h).map f
      have := IsUnit.mul u.isUnit (Ideal.mem_jacobson_bot.1
        (IsAdicComplete.le_jacobson_bot (I.map f) ha) (↑u⁻¹ : AdicCompletion I A))
      have e : (u : AdicCompletion I A) * ((z - algebraMap A _ a) * ↑u⁻¹ + 1) = z := by
        have := u.mul_inv
        linear_combination (z - algebraMap A (AdicCompletion I A) a) * this + hu
      rwa [e] at this
  have : Nontrivial (AdicCompletion I A) := ⟨0, 1, fun h => hne ((Ideal.eq_top_iff_one M).2 (h ▸ zero_mem M))⟩
  have hM : ∀ z, z ∈ M → ¬ IsUnit z := fun z hz hu => hne (M.eq_top_of_isUnit_mem hz hu)
  have hloc : IsLocalRing (AdicCompletion I A) := .of_nonunits_add fun a b ha hb =>
    hM _ (add_mem ((key a).resolve_right ha) ((key b).resolve_right hb))
  refine ⟨hloc, le_antisymm ?_ fun z hz => (key z).resolve_right hz, ⟨fun a ha => ?_⟩⟩
  · exact le_maximalIdeal hne
  · exact by_contra fun h => hM _ (Ideal.mem_map_of_mem f (show a ∈ maximalIdeal A from h)) ha

theorem iwasawa_finite_fibre {A : Type} [CommRing A] [IsLocalRing A] {p : ℕ} (T : Type) [CommGroup T] [TopologicalSpace T]
    [DiscreteTopology T] [Finite T] [ArtinSoluble.IsFiniteZpModule p T] [ArtinSoluble.PComplete p A] :
    IsArtinianRing (ArtinSoluble.Iwasawa A T ⧸ (maximalIdeal A).map (algebraMap A (ArtinSoluble.Iwasawa A T))) := by
  have : Module.Finite A (ArtinSoluble.Iwasawa A T) := Module.Finite.equiv
    (AlgEquiv.ofBijective _ (ArtinSoluble.Iwasawa.toGroupRing_bijective (A := A) (G := T))).symm.toLinearEquiv
  let F := ArtinSoluble.Iwasawa A T ⧸ (maximalIdeal A).map (algebraMap A (ArtinSoluble.Iwasawa A T))
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have : Module.Finite (A ⧸ maximalIdeal A) F := Module.Finite.of_restrictScalars_finite A _ _
  exact IsArtinianRing.of_finite (A ⧸ maximalIdeal A) F

end ArtinAllFieldsProofs.RCm3
