import Gln.AnabelianGeometry.PadicSection.Index.MattuckDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.FromDivisibility

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences AbsoluteGrothendieck.CurvePlaceCharts Filter Topology
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (IsRiemannGenus LL dm)

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
  [IsAlgClosed C] [CharZero C] {X : Cv C} {g : ℕ} {P : Fin g → C → Place C X.F}

structure IsBase (P : Fin g → C → Place C X.F) : Prop where
  genus : IsRiemannGenus C X.F g
  chart : ∀ i, ∃ u y, IsChartAtPlace u y (P i)
  injective : Function.Injective fun i => P i 0
  nonspecial : dm C (LL (∑ i, Finsupp.single (P i 0) (1 : ℤ))) = 1

private theorem exists_isBase (hg : IsRiemannGenus C X.F g) {S : Set (Place C X.F)} (hS : S.Finite) :
    ∃ P : Fin g → C → Place C X.F, IsBase P ∧ ∀ i, P i 0 ∉ S := by
  have := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.infinite_places (k := C) (F := X.F)
  obtain ⟨B, hB, hBS, hd⟩ := existsNonspecialDivisor_holds X g Sᶜ hg hS.infinite_compl
  choose u y huy using fun i => placeIsSimplePointOfPlaneModel_holds X (B i)
  choose P h0 hP using fun i => placeChartsExist_holds X _ _ _ (huy i)
  exact ⟨P, ⟨hg, fun i => ⟨_, _, hP i⟩, by simpa only [h0] using hB, by simpa only [h0] using hd⟩,
    fun i => h0 i ▸ hBS i⟩

private theorem IsBase.reflect (hP : IsBase P) {A : Type} [Fintype A] {Q : A → C → Place C X.F}
    (hQ : ∀ i, ∃ u y, IsChartAtPlace u y (Q i)) (hi : Function.Injective fun i => Q i 0)
    (hd : ∀ i j, Q i 0 ≠ P j 0) : ∃ β, isLocalUniqueSolution C (cs Q) (cs P) β := by
  choose u y h using hP.chart
  choose u' y' h' using hQ
  obtain ⟨β, L, h0, hL, he⟩ := nonspecialDivisorReflection_holds X g A (Fin g) u' y' u y Q P hP.genus (Fintype.card_fin g) h'
    h hi hP.injective hd hP.nonspecial
  exact ⟨β, h0, ⟨L, hL⟩, he⟩

omit [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C] in
private theorem hasChartDeriv_neg {E F G : Type} [NormedAddCommGroup E] [NormedSpace C E]
    [NormedAddCommGroup F] [NormedSpace C F] [AddCommGroup G] {f : F → G} {c : E → G} {β : F → E}
    (h : isLocalUniqueSolution C f c β) : ∃ L : F →L[C] E, HasChartDeriv c (fun x => -f x) L :=
  h.2.1.imp fun _ hL => ⟨β, h.1, hL, (co_ev h).mono fun _ => eq_neg_of_add_eq_zero_right⟩

theorem IsBase.exists_tangent (hP : IsBase P) (u y : X.F) (pl : C → Place C X.F) (h : IsChartAtPlace u y pl) :
    ∃ v, HasTangent (cs P) (fun a => cl (pl a) (pl 0)) v := by
  obtain ⟨Q, hQ, hd⟩ := exists_isBase hP.genus ((Set.finite_range fun i => P i 0).insert (pl 0))
  obtain ⟨β, hβ⟩ := hP.reflect hQ.chart hQ.injective fun i j e => hd i (.inr ⟨j, e.symm⟩)
  obtain ⟨ψ, hψ⟩ := hQ.reflect (Q := fun _ : Unit => pl) (fun _ => ⟨u, y, h⟩) (fun _ _ _ => rfl)
    fun _ j e => hd j (.inl e.symm)
  obtain ⟨L, hL⟩ := hasChartDeriv_neg hβ
  obtain ⟨T, hT⟩ := hψ.2.1
  have key := ((hL.comp hψ.1 hT).congr ((co_ev hψ).mono fun _ => neg_eq_of_add_eq_zero_left)).comp_linear
    (.pi fun _ : Unit => .id C C)
  exact ⟨_, (key.congr (.of_forall fun a => by simp [cs])).hasTangent⟩

theorem IsBase.isGroupChart (hP : IsBase P) : IsGroupChart C (cs P) := by
  obtain ⟨Q, hQ, hdQ⟩ := exists_isBase hP.genus (Set.finite_range fun i => P i 0)
  obtain ⟨R, hR, hdR⟩ := exists_isBase hP.genus
    ((Set.finite_range fun i => P i 0).union (Set.finite_range fun i => Q i 0))
  obtain ⟨φ, hφ⟩ := hQ.reflect hP.chart hP.injective fun i j e => hdQ j ⟨i, e⟩
  obtain ⟨ψ, hψ⟩ := hR.reflect hP.chart hP.injective fun i j e => hdR j (.inl ⟨i, e⟩)
  obtain ⟨φ', hφ'⟩ := hP.reflect hQ.chart hQ.injective fun i j e => hdQ i ⟨j, e.symm⟩
  obtain ⟨β, hβ⟩ := hP.reflect (Q := Sum.elim Q R) (Sum.rec hQ.chart hR.chart)
    (by
      convert hQ.injective.sumElim hR.injective fun i j e => hdR j (.inr ⟨i, e⟩) with i
      cases i <;> rfl)
    (Sum.rec (fun i j e => hdQ i ⟨j, e.symm⟩) fun i j e => hdR i (.inl ⟨j, e.symm⟩))
  obtain ⟨L, hL⟩ := hasChartDeriv_neg hβ
  obtain ⟨T, hT⟩ := hφ.2.1
  obtain ⟨T', hT'⟩ := hψ.2.1
  let e := (ContinuousLinearEquiv.sumPiEquivProdPi C (Fin g) (Fin g) fun _ => C).symm
  have key := ((hL.comp_linear e.toContinuousLinearMap).comp (ψ := Prod.map φ ψ) (Prod.ext hφ.1 hψ.1)
    (HasStrictFDerivAt.prodMap 0 hT hT')).congr (f' := fun q => cs P q.1 + cs P q.2) (by
      filter_upwards [co_fst.eventually (co_ev hφ), co_snd.eventually (co_ev hψ)] with q h1 h2
      rw [co_cs_sum, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, neg_add]
      rfl)
  obtain ⟨s, h0, hs, he⟩ := key
  exact ⟨co_cs_zero P, co_inj hφ hφ', s, h0,
    hs.congr_fderiv (ContinuousLinearMap.ext (strictFDeriv_local_group_law_eq_add (co_cs_zero P) h0 hs he (co_inj hφ hφ'))), he⟩

omit [IsUltrametricDist C] [CompleteSpace C] in
theorem hasTangent_single (P : Fin g → C → Place C X.F) (i : Fin g) :
    HasTangent (cs P) (fun a => cl (P i a) (P i 0)) (Pi.single i 1) :=
  (((hasChartDeriv_self (cs P)).comp_linear (.single C (fun _ => C) i)).congr
    (.of_forall (co_cs_single P i))).hasTangent

end MainClauses.AnabelianReciprocity.PadicSection.Index.MattuckArcs
