import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.DifferentiableVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.GaloisActionJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ChangeOfSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.ConjugateAction

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js MvPowerSeries Matrix
noncomputable section

def tr_G {A A1 : Type} [CommRing A] [CommRing A1] {R R1 : ℕ} (P : A →+* A1) (Φ : Matrix (Fin R1) (Fin R) A1) :
    (Fin R → A) →ₛₗ[P] (Fin R1 → A1) where
  toFun x := Φ *ᵥ fun r => P (x r)
  map_add' x y := by
    rw [← mulVec_add]
    exact congrArg _ (funext fun r => map_add P _ _)
  map_smul' a x := by
    rw [← mulVec_smul]
    exact congrArg _ (funext fun r => map_mul P _ _)

theorem tr_G_apply {A A1 : Type} [CommRing A] [CommRing A1] {R R1 : ℕ} (P : A →+* A1)
    (Φ : Matrix (Fin R1) (Fin R) A1) (x : Fin R → A) : tr_G P Φ x = Φ *ᵥ fun r => P (x r) := rfl

theorem tr_G_single {A A1 : Type} [CommRing A] [CommRing A1] {R R1 : ℕ} (P : A →+* A1)
    (Φ : Matrix (Fin R1) (Fin R) A1) (r : Fin R) : tr_G P Φ (Pi.single r 1) = fun i => Φ i r := by
  funext i
  simp [tr_G_apply, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite P]

theorem tr_G_sum {A A1 : Type} [CommRing A] [CommRing A1] {R R1 : ℕ} (P : A →+* A1)
    (Φ : Matrix (Fin R1) (Fin R) A1) (x : Fin R → A) : tr_G P Φ x = ∑ r, P (x r) • fun i => Φ i r := by
  funext i
  simp [tr_G_apply, Matrix.mulVec, dotProduct, mul_comm]

variable {p : ℕ} [Fact p.Prime]

def tr_Z {h R n : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h) (k : ℕ) : Submodule (padicComplexPowerSeries p h) (Fin R → padicComplexPowerSeries p h) :=
  Submodule.span _ (Set.range fun f r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r)) ⊔
    Submodule.pi Set.univ fun _ => orderGtIdeal h k

theorem tr_Z_ord {h R n : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h) (k : ℕ) {x : Fin R → padicComplexPowerSeries p h}
    (hx : ∀ r, mvSeriesVanishesToOrder k (x r)) : x ∈ tr_Z W k := Submodule.mem_sup_right fun r _ => hx r

theorem tr_Z_span {h R n : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h) (k : ℕ) {x : Fin R → padicIntMvPowerSeries p h}
    (hx : x ∈ Submodule.span (padicIntMvPowerSeries p h) (Set.range W)) :
    (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (x r)) ∈ tr_Z W k := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  refine Submodule.mem_sup_left ((Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun f => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (a f), funext fun r => ?_⟩)
  simp

theorem tr_Z_stab {h R n : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h) (k : ℕ)
    (F : (Fin R → padicComplexPowerSeries p h) →+ (Fin R → padicComplexPowerSeries p h))
    (h1 : ∀ (g : padicComplexPowerSeries p h) f, ∃ g' : padicComplexPowerSeries p h, F (g • fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r)) =
      g' • fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r))
    (h2 : ∀ x, (∀ r, mvSeriesVanishesToOrder k (x r)) → ∀ r, mvSeriesVanishesToOrder k (F x r)) {x : Fin R → padicComplexPowerSeries p h} (hx : x ∈ tr_Z W k) :
    F x ∈ tr_Z W k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
  rw [map_add, map_sum]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun f _ => ?_) (tr_Z_ord W k (h2 b fun r => hb r trivial))
  obtain ⟨g', e⟩ := h1 (g f) f
  rw [e]
  exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩))

theorem tr_P_Z {h h1 : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h1 → ℤ_[p]) (k : ℕ) {f : padicComplexPowerSeries p h}
    (hf : mvSeriesVanishesToOrder k f) : mvSeriesVanishesToOrder k (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M f) := by
  rw [SenEquivariantTransport.semilinearPushforwardRingHom_apply]
  have hf' : mvSeriesVanishesToOrder k (MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) f) := fun I hI => by
    rw [coeff_map, hf I hI, map_zero]
  rw [mvSeriesVanishesToOrder_iff_le_order] at hf' ⊢
  refine le_trans hf' (le_trans ?_ (le_order_subst (SenEquivariantTransport.hasSubst_transportSubstSeries M) _))
  exact le_mul_of_one_le_left zero_le (le_iInf fun i => one_le_order_of_constantCoeff_eq_zero₃ (SenEquivariantTransport.constantCoeff_transportSubstSeries M i))

theorem tr_Z_mulVec {h R R1 : ℕ} (k : ℕ) (Ω : Matrix (Fin R1) (Fin R) (padicComplexPowerSeries p h)) (x : Fin R → padicComplexPowerSeries p h)
    (hx : ∀ r, mvSeriesVanishesToOrder k (x r)) (r : Fin R1) : mvSeriesVanishesToOrder k ((Ω *ᵥ x) r) := by
  simp only [Matrix.mulVec, dotProduct]
  exact mvSeriesVanishesToOrder_sum k _ _ fun l => mvSeriesVanishesToOrder_mul_left k _ _ (hx l)

theorem tr_G_Z {h h1 R R1 : ℕ} (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h1 → ℤ_[p]) (k : ℕ)
    (Ω : Matrix (Fin R1) (Fin R) (padicComplexPowerSeries p h1)) {x : Fin R → padicComplexPowerSeries p h} (hx : ∀ r, mvSeriesVanishesToOrder k (x r)) (r : Fin R1) :
    mvSeriesVanishesToOrder k (tr_G (SenEquivariantTransport.semilinearPushforwardRingHom σ0 M) Ω x r) :=
  tr_Z_mulVec k Ω _ (fun l => tr_P_Z σ0 M k (hx l)) r

theorem actV_eq_semilinear_matrix {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (x : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act U σ x = tr_G (jetInertiaActionRingHom act σ) ((U σ).map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) x := by
  simp only [semilinearVectorAction₂, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, jetInertiaActionRingHom_apply, tr_G_apply]

theorem actV_map_eq_map_omv {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (x : Fin R → padicIntMvPowerSeries p h) : semilinearVectorAction₂ p act U σ (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (x r)) =
      fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (auxiliaryActionDatum p act U σ x r) := by
  rw [actV_eq_semilinear_matrix]
  funext r
  simp only [tr_G_apply, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, actH_map]

def tr_Y {h R n e : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h) (u : Fin e → padicComplexPowerSeries p h) (k : ℕ) :
    Submodule (padicComplexPowerSeries p h) (Fin R → padicComplexPowerSeries p h) :=
  tr_Z W k ⊔ Submodule.pi Set.univ fun _ => Ideal.span (Set.range u)

theorem tr_Y_Z {h R n e : ℕ} {W : Fin n → Fin R → padicIntMvPowerSeries p h} (u : Fin e → padicComplexPowerSeries p h) {k : ℕ}
    {x : Fin R → padicComplexPowerSeries p h} (hx : x ∈ tr_Z W k) : x ∈ tr_Y W u k := Submodule.mem_sup_left hx

theorem tr_Y_u {h R n e : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h) {u : Fin e → padicComplexPowerSeries p h} (k : ℕ) {f : padicComplexPowerSeries p h}
    (hf : f ∈ Ideal.span (Set.range u)) (x : Fin R → padicComplexPowerSeries p h) : f • x ∈ tr_Y W u k :=
  Submodule.mem_sup_right fun r _ => by
    show f * x r ∈ Ideal.span (Set.range u)
    exact Ideal.mul_mem_right _ _ hf

theorem tr_Y_act {h R n e : ℕ} {act : OpenInertiaAction p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    {W : Fin n → Fin R → padicIntMvPowerSeries p h} {u : Fin e → padicComplexPowerSeries p h} {σ : padicInertiaSubgroup p}
    (h4 : ∀ f, ∃ g : padicIntMvPowerSeries p h, auxiliaryActionDatum p act U σ (W f) = g • W f) (hu : ∀ l, semilinearSeriesAction₂ p act σ (u l) = u l) (k : ℕ)
    {x : Fin R → padicComplexPowerSeries p h} (hx : x ∈ tr_Y W u k) : semilinearVectorAction₂ p act U σ x ∈ tr_Y W u k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [actV_eq_semilinear_matrix, map_add, ← actV_eq_semilinear_matrix]
  refine Submodule.add_mem _ (tr_Y_Z u ?_) (Submodule.mem_sup_right fun r _ => ?_)
  · refine tr_Z_stab W k (AddMonoidHom.ofMapSub (semilinearVectorAction₂ p act U σ) fun a b => (actV_sub act U σ a b).symm)
      (fun g f => ?_) (fun x hx r => Z_actV k act U σ x hx r) ha
    obtain ⟨g', e⟩ := h4 f
    refine ⟨semilinearSeriesAction₂ p act σ g * MvPowerSeries.map (GaussFieldAbelConverse.zc p) g', (vectorAction_smul act U σ g _).trans ?_⟩
    rw [actV_map_eq_map_omv, e, mul_smul]
    exact congrArg _ (funext fun r => map_mul _ _ _)
  · show ∑ i, _ * jetInertiaActionRingHom act σ (b i) ∈ Ideal.span (Set.range u)
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_
    refine (Ideal.span_le (I := (Ideal.span (Set.range u)).comap (jetInertiaActionRingHom act σ))).2 ?_ (hb i trivial)
    rintro _ ⟨l, rfl⟩
    show jetInertiaActionRingHom act σ (u l) ∈ Ideal.span (Set.range u)
    rw [jetInertiaActionRingHom_apply, hu]
    exact Ideal.subset_span ⟨l, rfl⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
