import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.HomogeneousPart

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.D
open Module Filter AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck.CharacterVariety ProPGrothendieck.VirtuallySolubleAction Multiplicative Finset MvPowerSeries ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂ twistedCocycle_rel exists_cocycle_with_values₂ onePlusXMulPderiv)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MonodromyTensorLemmas.K (IsSlotTensor ac PreservesLinesSemilinearly od lf wg)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical Matrix
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : Pt p h} {D : CharacterVariety.DerivationFamily p h}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {W : GermWeightData p G} {g : G →* (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] Fin h → ℤ_[p]} {σ : G →* RingAut (padicIntMvPowerSeries p h)} {Y : Type} [Fintype Y] {A : G → Matrix Y Y (padicIntMvPowerSeries p h)} {δ : Y → padicIntMvPowerSeries p h}
theorem isLineMultiplier_of_eq_smul (o : δ ≠ 0) (l : A 1 *ᵥ δ = δ ∧ ∀ e e', A (e * e') *ᵥ (σ (e * e') ∘ δ) = A e *ᵥ (σ e ∘ (A e' *ᵥ (σ e' ∘ δ)))) {c : G → _} (q : ∀ e, A e *ᵥ (σ e ∘ δ) = c e • δ) : IsLineMultiplier σ A δ c :=
  ⟨smul_left_injective _ o (by simpa [l.1] using (q 1).symm), fun e => ⟨q e, fun e' => smul_left_injective _ o (by
    simp only [← q, l.2]; rw [q e', show σ e ∘ (c e' • δ) = σ e (c e') • σ e ∘ δ from funext fun _ => map_mul .., Matrix.mulVec_smul, q, smul_smul, mul_comm])⟩⟩
theorem exists_isLineMultiplier (v : IsPrimitiveVector δ) (l : A 1 *ᵥ δ = δ ∧ ∀ e e', A (e * e') *ᵥ (σ (e * e') ∘ δ) = A e *ᵥ (σ e ∘ (A e' *ᵥ (σ e' ∘ δ)))) (s : ∀ e, ∃ a ≠ (0 : padicIntMvPowerSeries p h), ∃ b : padicIntMvPowerSeries p h, a • A e *ᵥ (σ e ∘ δ) = b • δ) : ∃ c, IsLineMultiplier σ A δ c := by
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := h)
  choose a a0 b s using s
  choose c _ q using fun e => exists_unit_mul_of_primitive v (fun P m => by
    simpa using (v (σ e⁻¹ P) fun y => (dvd_sum (s := univ) fun z _ => (map_dvd (σ e⁻¹) (m z)).mul_left (A e⁻¹ y z)).trans ((congrFun (l.2 e⁻¹ e) y).symm.trans (by simp [l.1])).dvd).map (σ e)) (a0 e) (congrFun (s e))
  exact ⟨c, isLineMultiplier_of_eq_smul (fun o => not_isUnit_zero (v 0 (by simp [o]))) l fun e => funext (q e)⟩
theorem exists_ml_and_order_of_semiinvariant (a : IsWeightOneDiscAction W g σ) (l : IsPointOfLevel ev 0) {f} (o : f ≠ 0) {c : G → _} (q : ∀ e, σ e f = f * c e) : (∃ A, IsLineMultiplier σ A (fun _ : Unit => f) c) ∧ ∃ i : ℕ, i = (MvPowerSeries.map (zC p) f).order ∧ ev ∘ c ∈ W.C i := by
  have m : IsLineMultiplier σ 1 (fun _ : Unit => f) c := isLineMultiplier_of_eq_smul (fun z => o (congrFun z ())) (by simp [Function.comp_def]) fun e => by simp [Function.comp_def, q, funext_iff, mul_comm]
  obtain ⟨D, d, -⟩ := exists_dr_proj_eq_klD (p := p) (h := h)
  obtain ⟨i, r⟩ := ENat.ne_top_iff_exists.1 (mt order_eq_top_iff.1 fun z => o (MvPowerSeries.ext fun e => IR.padicInt_to_padicComplex_injective ((congrArg (coeff e) (show MvPowerSeries.map (zC p) f = 0 from z)).trans (by simp))))
  have j n : HasOrderAlong (fun _ : Unit => f) D ⊥ ev n ↔ n ≤ i := (monodromyOrbit_holds p h _ _ D ev n _ rfl d l).1.trans (by simp [od, ← r])
  exact ⟨⟨_, m⟩, i, r, by simpa using lt_holds p h G W g σ D a d _ _ _ c ⊥ ev i 0 m saturated_bot₂ (by simp) ⟨0, l⟩ (fun _ _ _ _ _ => by simpa using GermWeightData.sm _ W.ok.1) ((j _).2 le_rfl) (by simp [j])⟩
theorem count_by_orders (a : IsWeightOneDiscAction W g σ) (d : CharacterVariety.IsInvariantDerivation D) {c w} {k : ℕ} (h2 : 2 ≤ h) (m : IsLineMultiplier σ A δ c) (v : IsPrimitiveVector δ) {φ} (e : φ = MvPowerSeries.map (zC p)) (o : k ≤ od φ δ) (H : ∀ ev, Tq ev → Lw W A δ D ev (w - (if IsPointOfLevel ev 0 then k else 0 : ℕ))) : od φ δ = k ∧
    (∀ ev, Tq ev → ev ∘ c ∈ W.C w ∧ (¬ IsPointOfLevel ev 0 → ev ∘ δ ≠ 0)) ∧ ∀ B ≠ ⊤, IsPSaturated B → (∀ e, ∀ b ∈ B, g e b ∈ B) → ∃ ξ : Fin h → ℤ_[p], (∀ b ∈ B, ξ ⬝ᵥ b = 0) ∧ lf φ k (zC p ∘ ξ) ∘ δ ≠ 0 := by
  have j ev i := monodromyOrbit_holds p h _ δ D ev i φ e d
  have C := cc_holds p h G W g σ D a d _ A δ c w k _ h2 m v (fun _ => rfl) fun ev t => ⟨H ev t, by split_ifs with l; exacts [(j ev k l).1.2 o, fun _ _ _ => nofun]⟩
  have l := (level_zero_iff_constantCoeff (p := p) (h := h)).2 rfl
  exact ⟨o.antisymm' ((ENat.lt_add_one_iff (ENat.natCast_ne_top k)).1 (not_le.1 (mt (j _ (k + 1) l).1.2 (by simpa only [l, if_true] using (C _ ⟨0, l⟩).2.1)))), fun ev t => ⟨(C ev t).1, fun n z => (C ev t).2.1 fun u y _ r => by
    rw [if_neg n, zero_add, Nat.lt_one_iff, List.length_eq_zero_iff] at r; exact r ▸ congrFun z y⟩, fun B n s st => (j _ k l).2 o B ((C _ ⟨0, l⟩).2.2 l B n s st)⟩
theorem monodromy_lemma_of_finitelyGenerated (dg : K.ChainDegreesNonneg) : ZeroLocusAndDegreeAtOne := fun p _ G _ _ _ W X m y δ n sl v s => by
  obtain ⟨D, d, -⟩ := exists_dr_proj_eq_klD (p := p) (h := X.h)
  obtain ⟨w, l⟩ := sl_holds p G W X m y δ D n sl d
  obtain ⟨c, o⟩ := exists_isLineMultiplier v l s
  obtain ⟨a, b, e⟩ := count_by_orders X.ad d n.1 o v rfl (X.ak dg n m y δ sl) w
  refine ⟨a, c, o, b, e, fun f f0 q q0 r => ?_⟩
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := X.h)
  obtain ⟨f, q, g, k, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors f f0 q
  have g0 := left_ne_zero_of_mul f0
  replace r e : c e * X.σ e f * q = f * X.σ e q := mul_left_cancel₀ (mul_ne_zero g0 ((map_ne_zero_iff _ (X.σ e).injective).2 g0)) (by have := r e; simp only [map_mul] at this; linear_combination this)
  choose u hu using fun e => (o.un e).dvd_mul_left.1 (k.dvd_of_dvd_mul_right ⟨_, r e⟩)
  have z := (level_zero_iff_constantCoeff (p := p) (h := X.h)).2 rfl
  obtain ⟨-, i, i1, i2⟩ := exists_ml_and_order_of_semiinvariant X.ad z (right_ne_zero_of_mul f0) hu
  obtain ⟨⟨A, t⟩, j, j1, j2⟩ := exists_ml_and_order_of_semiinvariant X.ad z (right_ne_zero_of_mul q0) (c := c * u) fun e => mul_left_cancel₀ (right_ne_zero_of_mul f0) (by rw [← r, hu, Pi.mul_apply]; ring)
  obtain ⟨x, x1⟩ := ENat.ne_top_iff_exists.1 (mt order_eq_top_iff.1 fun z => g0 (MvPowerSeries.ext fun e => IR.padicInt_to_padicComplex_injective ((congrArg (coeff e) (show X.φ g = 0 from z)).trans (by simp))))
  have := t.uq X.ad z j2 (GermWeightData.cg (GermWeightData.mul (b _ ⟨0, z⟩).1 i2) (.of_forall fun _ => (map_mul ..).symm))
  simp only [map_mul, order_mul, ← i1, ← j1, ← x1, ← Nat.cast_add, ENat.toNat_natCast]; omega
theorem monodromy_lemma_holds : ZeroLocusAndDegreeAtOne := monodromy_lemma_of_finitelyGenerated K.chainDegreesNonneg_holds
end ProPGrothendieck.MonodromyTensorLemmas.D
