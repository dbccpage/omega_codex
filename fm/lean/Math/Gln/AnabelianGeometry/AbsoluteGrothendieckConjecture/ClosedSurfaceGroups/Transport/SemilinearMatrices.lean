import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.TwistedPureWeight
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ChangeOfSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.ConjugateAction

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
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

theorem vectorAction_eq_semilinearMatrix {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (x : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act U σ x = tr_G (jetInertiaActionRingHom act σ) ((U σ).map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))) x := by
  simp only [semilinearVectorAction₂, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, jetInertiaActionRingHom_apply, tr_G_apply]

theorem vectorAction_map_coefficients {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p)
    (x : Fin R → padicIntMvPowerSeries p h) : semilinearVectorAction₂ p act U σ (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (x r)) =
      fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (auxiliaryActionDatum p act U σ x r) := by
  rw [vectorAction_eq_semilinearMatrix]
  funext r
  simp only [tr_G_apply, auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, actH_map]

theorem tr_Z_both (hp3 : 3 ≤ p) {d e R n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (W : Fin n → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (y : Fin n → padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p])
    (a : Fin n → Fin (d + 1) → ℂ_[p])
    (h4 : ∀ f, ∀ σ ∈ H, auxiliaryActionDatum p act U σ (W f) = (C (inertiaCyclotomicCharVal p σ) * th p (y f σ)) • W f ∧
      ∀ j, c j (toV p (y f σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a f j - a f j) (k : ℕ) :
    (∀ σ ∈ H, ∀ x ∈ tr_Z W k, semilinearVectorAction₂ p act U σ x ∈ tr_Z W k) ∧ ∀ x ∈ tr_Z W k, senThetaOperator c t T x ∈ tr_Z W k := by
  have hV : ∀ f, ∀ σ ∈ H, semilinearVectorAction₂ p act U σ (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r)) =
      (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (1 : ℤ)) * MvPowerSeries.map (rankOneBaseCp p).ι (th p (y f σ))) •
        fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r) := fun f σ hσ => by
    rw [vectorAction_map_coefficients, (h4 f σ hσ).1]
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_C, zpow_one, rankOneBaseCp_iota_eq_zc]
  refine ⟨fun σ hσ x hx => ?_, fun x hx => ?_⟩
  · refine tr_Z_stab W k (AddMonoidHom.ofMapSub (semilinearVectorAction₂ p act U σ) fun a b => (actV_sub act U σ a b).symm)
      (fun g f => ⟨_, (vectorAction_smul act U σ g _).trans (by rw [hV f σ hσ, smul_smul])⟩)
      (fun x hx r => Z_actV k act U σ x hx r) hx
  · refine tr_Z_stab W k (senThetaOperator c t T).toAddMonoidHom
      (fun g f => ⟨senDerivation₂ p d e c t g + g * (C ((1 : ℤ) : ℂ_[p]) + ∑ j, C (a f j) * t j), ?_⟩)
      (fun x hx r => mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_senDerivation hB.1 hL k _ (hx r)) (Z_mulVec k T x hx r)) hx
    funext r
    have h5 : senThetaOperator c t T (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r)) r =
        (C ((1 : ℤ) : ℂ_[p]) + ∑ j, C (a f j) * t j) * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r) :=
      MvPowerSeries.ext fun I => Z_coeff_eq (multiIndexTotalDegree I) (theta_eigenvalue_on_twisted_jets hp3 hB hL (multiIndexTotalDegree I) hH (y f) (a f)
        (fun σ hσ => (h4 f σ hσ).2) 1 _ (fun σ hσ => by rw [hV f σ hσ, sub_self]; exact Submodule.zero_mem _) r)
        le_rfl
    show senThetaOperator c t T _ r = _
    rw [senThetaOperator_smul, h5, Pi.smul_apply, smul_eq_mul]
    ring

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
