import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inr)

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodField₂.Transfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Twisted.AsaiFrobeniusLemmas
variable {F N : Type} [Field F] [NumberField F] [Field N] [NumberField N] [Algebra F N] [IsGalois F N]

theorem satLift {M : GoodFieldModel.Model} (liftingCondition : GoodFieldModel.GoodFieldModelHypotheses M) (gF : Good F) (D : Twisted.Datum F N) (ok : ∀ i, GoodFieldModel.IsGoodFieldOrRankOne (D.δ i)) {m : ℕ} (r : D.L →* ComplexUnitaryGroup₂ m) {Y : RealIsobaricSum F} {γ : Sys F} (hY : Has Y γ) (ex : D.Exact M.fam r γ)
    (max : ∀ Y', Has Y' γ → ∀ v a, Y'.HasIsobaricSatakeParameters v a → Y.HasIsobaricSatakeParameters v a) : D.SatLift r Y := fun Q a G good cls => by
  have A := (liftingCondition.rules F).1.sat Y γ hY
  obtain ⟨Y', hY', s⟩ := GoodFieldModel.s_sat liftingCondition F N D gF ok m r γ A.1 ex
  have back k := max Y' hY' _ _ ((s Q a G good cls _).2 ⟨rfl, k⟩)
  refine fun b => ⟨fun h => ?_, fun ⟨e, k⟩ => e ▸ back k⟩
  obtain ⟨p, t, ht⟩ := (liftingCondition.named N).1 Q
  have unr := liftingCondition.good F Y γ hY (.inl gF) p _ _ b (s_dec F N p t Q ht).1 h
  have zero (g : LG p) (τ) (d : WeilGroup.deg g.1 = 0) (h : ActsAs₂ t g τ) : FunctorialLifts₂.ps 0 b = (r (inr τ)).val.trace := by
    refine (unr g (lies_mem h) 0 (by simpa using d)).symm.trans ((ex p t).2 g _ ((GoodFieldModel.GoodFieldSatakeClasses.bridge liftingCondition F N D gF ok p t Q a 0 g (inr τ) ht good (by simpa using d) h).2
      ⟨(fr_iff s_dec ht τ 0).2 ⟨g, by simpa using d, h⟩, fun i x k e _ he => ?_⟩))
    obtain rfl : e = 0 := by simpa [(one_lt _).ne'] using he.symm
    rw [cycleEntryTrace, ← map_pow, SemidirectProduct.left_inr]
    simp [FunctorialLifts₂.ps, card (good i x)]
  have k (τ : Gal(N/F)) (hτ : IsFr Q 1 τ) : r (inr τ) = 1 := by
    obtain ⟨g, d, hg⟩ := (fr_iff s_dec ht τ 0).1 (by simpa using hτ)
    refine ArtinRepresentations₂.eq_one_of_trace _ ?_
    rw [← zero g τ (by simpa using d) hg, zero 1 1 (by simp) fun y => by simp]
    simp
  exact ⟨(A.2 _ _ h).symm.trans (A.2 _ _ (back k)), k⟩

theorem datum {S : Scene} (g : AllGood S.GroupProperties) (gF : Good F) (D : Twisted.Datum F N) (gE : ∀ i, Good (D.E i)) (P : ∀ i, Isobaric (D.E i)) (ε : N →+* Qbar)
    (hP : ∀ i, (P i).roots = D.δ i) : ∃ l : S.L.sub (ε.comp (algebraMap F N)) →* D.L, (∀ z a, ε ((l z).right a) = S.M.gal z.val (ε a)) ∧
      (∀ z i (x : D.X i), (l z).right • x = x → ((l z).left i x).val.trace = S.chi (ε.comp (D.em i x)) (P i) z.val) ∧
      ∀ (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m), IsContinuousOnDual r → ∃ Q : Isobaric F, D.SatLift r Q.toIsobaricSumUnshifted ∧ ∀ z, (r (l z)).val.trace = S.chi (ε.comp (algebraMap F N)) Q z.val := by
  have ok i : GoodFieldModel.IsGoodFieldOrRankOne (D.δ i) := .inl (gE i)
  obtain ⟨G⟩ := GoodFieldModel.Par.exists_global S.M S.liftingCondition.rules D gF ok
  obtain ⟨y, hy⟩ : ∃ y, S.Carries y ε := ⟨_, GoodFieldModel.LLifts.gal_y S.M ε⟩
  have c₀ : S.Carries (y * G.y₀) (ε.comp (algebraMap F N)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀, hy]; rfl
  have c (i x) : S.Carries (y * G.y i x) (ε.comp (D.em i x)) := fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy, hy]; rfl
  let J : S.L.sub (ε.comp (algebraMap F N)) →* S.M.H F := .mk' (fun z => ⟨_, ((g F gF).mem _ _ z.1 c₀).1 z.2⟩) fun z w => Subtype.ext (by simp [mul_assoc])
  refine ⟨G.P.comp J, fun z a => ?_, fun z i x h => ?_, fun m r cr => ?_⟩
  · rw [← hy, ← hy, ← AlgEquiv.mul_apply (S.M.gal z.1), ← map_mul]
    exact G.gal y z.1 (J z).2 a
  · rw [(g _ (gE i)).eq _ _ _ _ _ (c i x) (hP i ▸ G.tr i)]
    have := G.cy y z.1 (J z).2 i x 1 (by rwa [pow_one])
    rwa [cycleEntryTrace, pow_one, pow_one] at this
  · obtain ⟨φ, γ, tφ, eφ⟩ := G.sys m r cr
    have A := (S.allGoodFieldProperties F gF).sum
    have tQ := ((S.liftingCondition.rules F).2.2.1.congr φ γ _ tφ).2 (A.ex γ ((S.M.aut F γ).2 ⟨φ, tφ⟩).1).symm
    refine ⟨ofRoots γ, satLift S.liftingCondition gF D ok r (A.has _).1 (G.exact wreathRulesAndCycleRepresentatives_holds S.liftingCondition.well r tQ eφ) fun Y hY v a h =>
      (A.sat ..).2 ((A.max _ Y _ hY .rfl).2.2.2 v a h), fun z => ?_⟩
    rw [(g F gF).eq _ _ _ _ _ c₀ tQ]
    exact ((dite_eq_left (J z).2).trans (eφ _)).symm

end GeneralLinearForms.MainStatements₂.GoodField₂.Transfers
