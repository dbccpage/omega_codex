import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.JointGeometricMonodromy
import Gln.Functoriality.SmallRank.NumberFields.SolubleExtensions.TotallyRealLocalConditions
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.InertPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (Pt IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen IsOpenKernelHom SplC Tate md act pm)
open MoretBaillyTheory (IsTorsionBasis₂ Eqv SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion
open TotallyRealModularity.P (cv)
open PolarisedDeformation (kp Spl)
open ModularityOverCMFields.U
noncomputable section
namespace ModularityOverCMFields.ConjugateLocalCurves
variable {l : ℕ} [Fact l.Prime]

lemma tg (g : G) : g ∈ Gal ⊥ := by
  show g ∈ (⊥ : Fld).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

lemma reg_conj {g : GL (Fin 2) (ZMod l)} (u : GL (Fin 2) (ZMod l)) (h : Reg g) : Reg (u * g * u⁻¹) := by
  have t : (u * g * u⁻¹).val.trace = g.val.trace := Matrix.trace_units_conj u g.val
  have d : (u * g * u⁻¹).val.det = g.val.det := Matrix.det_units_conj u g.val
  unfold Reg
  rw [t, d]
  exact h

lemma ovr_bot_cv {a : ℚ × ℚ} (h : (cv (a.1 : Qb) a.2).Δ ≠ 0) : IsEllipticCurveOver ⊥ (cv (a.1 : Qb) a.2) :=
  ⟨inferInstance, zero_mem _, SubfieldClass.ratCast_mem _ _, zero_mem _, SubfieldClass.ratCast_mem _ _, zero_mem _, h⟩

section
variable {W : WeierstrassCurve Qb} (hW : IsEllipticCurveOver ⊥ W) {p : ℕ}
include hW

def galoisActionOnPoints (x : G) : Pt W →+ Pt W := AddMonoidHom.mk' (act W x) ((MoretBaillyTheory.tateModuleExistence_holds ⊥ W hW).1 x (tg x))

omit hW in
lemma galoisActionOnPoints_apply (h : IsEllipticCurveOver ⊥ W) (x : G) (P : Pt W) : galoisActionOnPoints h x P = act W x P := rfl

lemma act_mul (x y : G) (P : Pt W) : act W (x * y) P = act W x (act W y P) :=
  (MoretBaillyTheory.tateModuleExistence_holds ⊥ W hW).2.1 x (tg x) y (tg y) P

lemma act_inv (x : G) (P : Pt W) : act W x⁻¹ (act W x P) = P := by
  rw [← act_mul hW, inv_mul_cancel]
  exact (MoretBaillyTheory.tateModuleExistence_holds ⊥ W hW).2.2.1 P

lemma act_inv' (x : G) (P : Pt W) : act W x (act W x⁻¹ P) = P := by
  rw [← act_mul hW, mul_inv_cancel]
  exact (MoretBaillyTheory.tateModuleExistence_holds ⊥ W hW).2.2.1 P

lemma eqv_x (x : G) {β : (Fin 2 → ZMod p) →+ Pt W} {φ : G} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : Eqv W β 1 φ M) : Eqv W ((galoisActionOnPoints hW x).comp β) 1 (⇑(x * φ * x⁻¹ : G)) M := by
  intro m
  have e := h m
  show act W x (β (1 *ᵥ (M *ᵥ m))) = act W (x * φ * x⁻¹) (act W x (β (1 *ᵥ m)))
  rw [e]
  change act W x (act W φ _) = _
  rw [← act_mul hW, ← act_mul hW, inv_mul_cancel_right]

lemma isTorsionBasis_galoisAction_comp (x : G) {β : (Fin 2 → ZMod p) →+ Pt W} (h : IsTorsionBasis₂ W p β) : IsTorsionBasis₂ W p ((galoisActionOnPoints hW x).comp β) := by
  refine ⟨fun a b e => h.1 ?_, fun P hP => ?_⟩
  · have := congrArg (act W x⁻¹) e
    simpa only [AddMonoidHom.comp_apply, galoisActionOnPoints_apply, act_inv hW] using this
  · have h0 : p • galoisActionOnPoints hW x⁻¹ P = 0 := by rw [← map_nsmul, hP, map_zero]
    obtain ⟨m, hm⟩ := h.2 _ h0
    exact ⟨m, by simp [hm, galoisActionOnPoints_apply, act_inv' hW]⟩
end

lemma val_one (O : ValuationSubring Qb) {c : Qb} (hc : c ≠ 0) : O.valuation c = 1 ↔ c ∈ O ∧ c⁻¹ ∈ O := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < O.valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  rw [inv_le_one₀ h0]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

lemma hasLocalFrobeniusTorsionAction_smul {a : ℚ × ℚ} {P : Ideal Zb} {φ : G} {g : GL (Fin 2) (ZMod l)} {irr : Prop} (hP : P.IsMaximal)
    (x : G) (h : HasLocalFrobeniusTorsionAction a P φ g irr) : HasLocalFrobeniusTorsionAction a (x • P) (x * φ * x⁻¹) g irr := by
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  have hΔ : (cv (a.1 : Qb) a.2).Δ ≠ 0 := fun e => by
    have := (h.1 O hO).2.2
    rw [e, map_zero] at this
    exact zero_ne_one this
  have hW := ovr_bot_cv hΔ
  refine ⟨fun O' hO' => ?_, ?_, fun hi β' hβ' M hM c => ?_⟩
  · have key : ∀ c : Qb, x c = c → (c ∈ O' ↔ c ∈ O) := fun c hc => by
      have := EllipticTateModule.GoodReductionValuationRing.smul_mem_valuationSubring_iff (g := x) (x := c) hP hO hO'
      rwa [hc] at this
    have f1 : x (a.1 : Qb) = a.1 := apply_eq_self_of_mem_gal₂ (tg x) (SubfieldClass.ratCast_mem _ _)
    have f2 : x (a.2 : Qb) = a.2 := apply_eq_self_of_mem_gal₂ (tg x) (SubfieldClass.ratCast_mem _ _)
    have f3 : x (cv (a.1 : Qb) a.2).Δ = (cv (a.1 : Qb) a.2).Δ := by
      have e := congrArg WeierstrassCurve.Δ (map_fix (tg x) hW)
      rwa [WeierstrassCurve.map_Δ] at e
    obtain ⟨h1, h2, h3⟩ := h.1 O hO
    rw [ValuationSubring.valuation_le_one_iff] at h1 h2
    rw [val_one _ hΔ] at h3
    refine ⟨(ValuationSubring.valuation_le_one_iff _ _).2 ((key _ f1).2 h1),
      (ValuationSubring.valuation_le_one_iff _ _).2 ((key _ f2).2 h2), (val_one _ hΔ).2
        ⟨(key _ f3).2 h3.1, (key _ (by rw [map_inv₀, f3])).2 h3.2⟩⟩
  · obtain ⟨β, hβ, hE⟩ := h.2.1
    exact ⟨_, isTorsionBasis_galoisAction_comp hW x hβ, eqv_x hW x hE⟩
  · have e := eqv_x hW x⁻¹ hM
    rw [show x⁻¹ * (x * φ * x⁻¹) * x⁻¹⁻¹ = φ by group] at e
    exact h.2.2 hi _ (isTorsionBasis_galoisAction_comp hW x⁻¹ hβ') M e c

def gl (u : GL (Fin 2) (ZMod l)) : (Fin 2 → ZMod l) →+ (Fin 2 → ZMod l) := (Matrix.mulVecLin u.val).toAddMonoidHom

lemma gl_apply (u : GL (Fin 2) (ZMod l)) (m : Fin 2 → ZMod l) : gl u m = u.val *ᵥ m := rfl

lemma gl_inv (u : GL (Fin 2) (ZMod l)) (m : Fin 2 → ZMod l) : u.val *ᵥ ((u⁻¹).val *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

lemma gl_inv' (u : GL (Fin 2) (ZMod l)) (m : Fin 2 → ZMod l) : (u⁻¹).val *ᵥ (u.val *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

lemma hasLocalFrobeniusTorsionAction_conj {a : ℚ × ℚ} {P : Ideal Zb} {φ : G} {g : GL (Fin 2) (ZMod l)} {irr : Prop}
    (u : GL (Fin 2) (ZMod l)) (h : HasLocalFrobeniusTorsionAction a P φ g irr) : HasLocalFrobeniusTorsionAction a P φ (u * g * u⁻¹) irr := by
  refine ⟨h.1, ?_, h.2.2⟩
  obtain ⟨β, hβ, hE⟩ := h.2.1
  refine ⟨β.comp (gl u⁻¹), ⟨fun x y e => ?_, fun Q hQ => ?_⟩, fun m => ?_⟩
  · have := congrArg (fun z => u.val *ᵥ z) (hβ.1 e)
    simpa only [gl_apply, gl_inv] using this
  · obtain ⟨m, rfl⟩ := hβ.2 Q hQ
    exact ⟨u.val *ᵥ m, by rw [AddMonoidHom.comp_apply, gl_apply, gl_inv']⟩
  · have e := hE ((u⁻¹).val *ᵥ m)
    simp only [Matrix.one_mulVec] at e
    simp only [Matrix.one_mulVec, AddMonoidHom.comp_apply, gl_apply, Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [gl_inv', e]

lemma rep_of {F : Fld} {E : WeierstrassCurve Qb} (hE : IsEllipticCurveOver F E) {β : (Fin 2 → ZMod l) →+ Pt E} (hβ : IsTorsionBasis₂ E l β) :
    ∃ R : Rep 2 (ZMod l), IsHom (Gal F) R ∧ (∀ σ ∈ Gal F, Eqv E β 1 σ (R σ).val) ∧
      ∀ σ ∈ Gal F, (R σ).val.det = TotallyRealModularity.eb l σ := by
  obtain ⟨h1, -, -, -, h5⟩ := MoretBaillyTheory.tateModuleExistence_holds F E hE
  obtain ⟨⟨e, ρ, hT⟩, h6⟩ := h5 l
  obtain ⟨α, hα, hαE⟩ := tate_basis hT h1
  obtain ⟨Y, hY⟩ := ((MoretBaillyTheory.torsionBasisReduction_holds.1 Qb E l Fact.out hE.ne).2.2 β hβ).1 α hα
  have hm := ModularityOverCMFields.MoretBaillyTwistedModularLemmas.isHom_reduction (h6 e ρ hT).1
  refine ⟨fun σ => Y * md ρ σ * Y⁻¹, fun a ha b hb => ?_, fun σ hσ m => ?_, fun σ hσ => ?_⟩
  · show Y * md ρ (a * b) * Y⁻¹ = Y * md ρ a * Y⁻¹ * (Y * md ρ b * Y⁻¹)
    rw [hm a ha b hb]
    group
  · have h3 := hαE σ hσ ((Y⁻¹).val *ᵥ m)
    rw [Matrix.one_mulVec, Matrix.one_mulVec, hY, hY] at h3
    rw [Matrix.one_mulVec, Matrix.one_mulVec, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  · have d : (Y * md ρ σ * Y⁻¹).val.det = (md ρ σ).val.det := Matrix.det_units_conj Y _
    show (Y * md ρ σ * Y⁻¹).val.det = _
    rw [d, det_reduction_eq_toZMod_det, MoretBaillyTheory.elTdet l F E e ρ hE hT σ hσ]
    rfl

lemma seq_smul {F : Fld} {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E} {r : Rep 2 (ZMod l)}
    {P : Ideal Zb} {g : G} (hE : IsEllipticCurveOver F E) (hβ : IsTorsionBasis₂ E l β) (hr : IsHom (Gal F) r)
    (hd : ∀ σ ∈ Gal F, (r σ).val.det = TotallyRealModularity.eb l σ) (hg : g ∈ Gal F) (h : SEq E β (AutomorphyLiftingStatement.loc F P) r) :
    SEq E β (AutomorphyLiftingStatement.loc F (g • P)) r := by
  obtain ⟨R, hR, hRE, hRd⟩ := rep_of hE hβ
  obtain ⟨c, hc, hs⟩ := h
  have key : ∀ σ ∈ AutomorphyLiftingStatement.loc F P, c * (r σ).val = (R σ).val * c := fun σ hσ => mat_ext fun m => hβ.1 (by
    have a := hs σ hσ m
    have b := hRE σ hσ.2 (c *ᵥ m)
    simp only [Matrix.one_mulVec] at b
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, a, b])
  refine ⟨(R g).val * c * ((r g)⁻¹).val, ?_, fun σ hσ m => ?_⟩
  · have e : (r g).val.det * ((r g)⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, hc, mul_one, hRd g hg, ← hd g hg, e]
  · have hτ := ModularityOverCMFields.MoretBaillyTwistedModularLemmas.conj_mem_localGroup_of_smul hg hσ
    have e1 := ModularityOverCMFields.MoretBaillyTwistedModularLemmas.hom_eq_conj_map_conj hr hg hσ.2
    have e2 := ModularityOverCMFields.MoretBaillyTwistedModularLemmas.hom_eq_conj_map_conj hR hg hσ.2
    have k := key _ hτ
    have k' : ((R g).val * c * ((r g)⁻¹).val) * (r σ).val = (R σ).val * ((R g).val * c * ((r g)⁻¹).val) := by
      rw [e1, e2]
      simp only [Units.val_mul]
      have u1 : ((r g)⁻¹).val * (r g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have u2 : ((R g)⁻¹).val * (R g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc _ = (R g).val * (c * (((r g)⁻¹).val * (r g).val) * (r (g⁻¹ * σ * g)).val) * ((r g)⁻¹).val := by
            simp only [mul_assoc]
        _ = (R g).val * (c * (r (g⁻¹ * σ * g)).val) * ((r g)⁻¹).val := by rw [u1, mul_one]
        _ = (R g).val * ((R (g⁻¹ * σ * g)).val * c) * ((r g)⁻¹).val := by rw [k]
        _ = (R g).val * (R (g⁻¹ * σ * g)).val * (((R g)⁻¹).val * (R g).val) * c * ((r g)⁻¹).val := by
            rw [u2]; simp only [mul_assoc, mul_one]
        _ = _ := by simp only [mul_assoc]
    have b := hRE σ hσ.2 (((R g).val * c * ((r g)⁻¹).val) *ᵥ m)
    simp only [Matrix.one_mulVec] at b
    rw [Matrix.mulVec_mulVec, k', ← Matrix.mulVec_mulVec, b]

lemma cop_not {P : Ideal Zb} (hP : P.IsMaximal) {a b : ℕ} (h : a.Coprime b) (ha : (a : Zb) ∈ P) (hb : (b : Zb) ∈ P) :
    False := by
  obtain ⟨u, v, e⟩ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 h
  have : ((u : Zb) * a + (v : Zb) * b) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hb)))

lemma nat_smul (y : G) {P : Ideal Zb} {s : ℕ} (h : (s : Zb) ∈ P) : (s : Zb) ∈ y • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : y⁻¹ • (s : Zb) = s := map_natCast (MulSemiringAction.toRingHom G Zb y⁻¹) s
  rwa [this]

structure IsRepTrivialOnGaloisExtension (k Y : Fld) (r : Rep 2 (ZMod l)) : Prop where
  hom : IsHom (Gal k) r
  ker : ∀ g ∈ Gal k, g ∈ Gal Y → r g = 1
  le : k ≤ Y
  gal : GalOver ⊥ Y
  fd : FiniteDimensional ℚ Y

lemma IsRepTrivialOnGaloisExtension.eq {k Y : Fld} {r : Rep 2 (ZMod l)} (h : IsRepTrivialOnGaloisExtension k Y r) {a b : G} (ha : a ∈ Gal k) (hab : a⁻¹ * b ∈ Gal Y) :
    r b = r a := by
  have e := h.hom a ha _ (Gal_anti h.le hab)
  rwa [mul_inv_cancel_left, h.ker _ (Gal_anti h.le hab) hab, mul_one] at e

lemma IsRepTrivialOnGaloisExtension.cj {k Y : Fld} {r : Rep 2 (ZMod l)} (h : IsRepTrivialOnGaloisExtension k Y r) (x : G) {g : G} (hg : g ∈ Gal Y) : x * g * x⁻¹ ∈ Gal Y :=
  h.gal.2 x (tg x) g hg

structure PrescribedPrimeDatum (k Y : Fld) (r : Rep 2 (ZMod l)) (T : Ideal Zb) : Prop where
  mx : T.IsMaximal
  off : ((6 * l : ℕ) : Zb) ∉ T
  dec : Dec T ≤ Gal k
  ine : Ine T ≤ Gal Y
  ex : ∃ φ a, IsFrob ⊥ T φ ∧ Reg (r φ) ∧ HasLocalFrobeniusTorsionAction a T φ (r φ) True

lemma localCurveData_smul_of_frobenius {k Y : Fld} {r : Rep 2 (ZMod l)} (hB : IsRepTrivialOnGaloisExtension k Y r) {P : Ideal Zb} {φ y : G} {a : ℚ × ℚ}
    {m u : GL (Fin 2) (ZMod l)} {s : ℕ} (hP : P.IsMaximal) (hs : s.Prime) (h6 : 6 * l < s) (hsP : (s : Zb) ∈ P)
    (hu : UnramIn s Y) (hf : IsFrob ⊥ P φ) (hA : HasLocalFrobeniusTorsionAction a P φ m True) (hm : Reg m) (hk : y * φ * y⁻¹ ∈ Gal k)
    (hr : r (y * φ * y⁻¹) = u * m * u⁻¹) : PrescribedPrimeDatum k Y r (y • P) := by
  have hT : (y • P).IsMaximal := WeilDeligneTheory.smul_max hP y
  have hsT := nat_smul y hsP
  have lp : 0 < l := (Fact.out : l.Prime).pos
  have hf' : IsFrob ⊥ (y • P) (y * φ * y⁻¹) := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (tg y) hf
  refine ⟨hT, fun h => cop_not hT ((Nat.Prime.coprime_iff_not_dvd hs).2
    (Nat.not_dvd_of_pos_of_lt (by omega) h6)).symm h hsT, fun x hx => ?_, hu _ hT hsT,
    _, a, hf', by rw [hr]; exact reg_conj u hm, by rw [hr]; exact hasLocalFrobeniusTorsionAction_conj u (hasLocalFrobeniusTorsionAction_smul hP y hA)⟩
  obtain ⟨n, i, h, hi, hh, e⟩ := (EllipticTateModule.ine.2.2.2 ⊥ Y _ _ inferInstance hB.fd hT hf').2 x ⟨hx, tg x⟩
  rw [e]
  exact mul_mem (mul_mem (pow_mem hk n) (Gal_anti hB.le (hu _ hT hsT hi.1))) (Gal_anti hB.le hh)

lemma unram_and_centralizer_of_localCurveData {k Y F : Fld} {r : Rep 2 (ZMod l)} {T : Ideal Zb} (hB : IsRepTrivialOnGaloisExtension k Y r)
    (ht : ∀ (F : Fld) (P : Ideal Zb) (φ : G) (r : Rep 2 (ZMod l)), FiniteDimensional ℚ F → P.IsMaximal → IsFrob F P φ →
      IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) r → Unram F P r → Reg (r φ) → Cen (AutomorphyLiftingStatement.loc F P) r)
    (fF : FiniteDimensional ℚ F) (kF : k ≤ F) (d : PrescribedPrimeDatum k Y r T) (dF : Dec T ≤ Gal F) :
    Unram F T r ∧ Cen (AutomorphyLiftingStatement.loc F T) r := by
  obtain ⟨φ, a, hf, hg, -⟩ := d.ex
  have hu : Unram F T r := fun g hg => hB.ker g (Gal_anti kF hg.2) (d.ine hg.1)
  have hφ := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ T φ inferInstance inferInstance d.mx hf).1.1
  refine ⟨hu, ht F T φ r fF d.mx (DworkFamily.M.MonodromyResidueSums.frob_down F T d.mx φ (dF hφ) hf).2 ⟨fun a ha b hb =>
    hB.hom a (Gal_anti kF ha.2) b (Gal_anti kF hb.2), Y, hB.fd, fun g hg =>
      hB.ker g (Gal_anti kF hg.1.2) hg.2⟩ hu hg⟩

end ModularityOverCMFields.ConjugateLocalCurves
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (Pt IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen IsOpenKernelHom SplC Tate md act pm IsQuadraticExtensionFld)
open MoretBaillyTheory (IsTorsionBasis₂ Eqv SEq)
open PolarisedDeformation (kp Spl)
open ModularityOverCMFields.U
noncomputable section
namespace ModularityOverCMFields.ConjugateLocalCurves
variable {l : ℕ} [Fact l.Prime]

lemma frob_ord {F L : Fld} (fF : FiniteDimensional ℚ F) {Q : Ideal Zb} {p : ℕ} {φ : G} (hp : p.Prime)
    (hQ : Q.IsMaximal) (hpQ : (p : Zb) ∈ Q) (hf : IsFrob ⊥ Q φ) (hI : Ine Q ≤ Gal F)
    (hL : AutomorphyLiftingStatement.loc F Q = Dec Q ⊓ Gal L) : ∃ n, GaloisComparison.qq F Q = p ^ n ∧ ∀ j, φ ^ j ∈ Gal L ↔ n ∣ j := by
  have : NumberField F := { to_finiteDimensional := fF }
  have := hQ
  obtain ⟨n, e⟩ : ∃ n, EllipticTateModule.normOfPlaceUnder F Q = EllipticTateModule.normOfPlaceUnder ⊥ Q ^ n := ⟨_, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qP_eq_qP_pow_fd (K := ⊥) (L := F) bot_le Q hQ⟩
  have cb : EllipticTateModule.normOfPlaceUnder ⊥ Q = p := AutomorphyLiftingStatement.card_bot hp hQ hpQ
  have q0 : 1 < EllipticTateModule.normOfPlaceUnder ⊥ Q := cb ▸ hp.one_lt
  have q1 : 1 < EllipticTateModule.normOfPlaceUnder F Q := WeilDeligneTheory.one_lt_residueCard₁₃ F Q
  have n0 : 0 < n := Nat.pos_of_ne_zero fun z => by
    rw [z, pow_zero] at e
    omega
  have U : Ine Q ⊓ Gal ⊥ ≤ Gal F := fun x hx => hI hx.1
  have fu := AbelianSurfaceModularity.ModularSumsAndInduction.frob_up bot_le hf U e
  have hd : φ ∈ Dec Q := (EllipticTateModule.ine.2.2.2 ⊥ ⊥ Q φ inferInstance inferInstance hQ hf).1.1
  refine ⟨n, by rw [← cb]; exact e, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : φ ^ j ∈ AutomorphyLiftingStatement.loc F Q := by rw [hL]; exact ⟨pow_mem hd j, h⟩
    exact AbelianSurfaceModularity.ModularSumsAndInduction.dvd_of_mem bot_le hf U e n0 q0 this.2
  · obtain ⟨c, rfl⟩ := h
    have : φ ^ n ∈ AutomorphyLiftingStatement.loc F Q := ⟨pow_mem hd n, fu.1⟩
    rw [hL] at this
    rw [pow_mul]
    exact pow_mem this.2 c

lemma qq_eq_of_loc_eq_inf {F L : Fld} (fF : FiniteDimensional ℚ F) (gL : GalOver ⊥ L) {P P' : Ideal Zb} {p : ℕ} (hp : p.Prime)
    (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : (p : Zb) ∈ P) (h' : (p : Zb) ∈ P') (hI : Ine P ≤ Gal F)
    (hI' : Ine P' ≤ Gal F) (hL : AutomorphyLiftingStatement.loc F P = Dec P ⊓ Gal L) (hL' : AutomorphyLiftingStatement.loc F P' = Dec P' ⊓ Gal L) :
    GaloisComparison.qq F P = GaloisComparison.qq F P' := by
  obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot hp hP hP' h h'
  obtain ⟨φ, f⟩ := EllipticTateModule.ine.2.2.1 ⊥ P inferInstance hP
  have f' : IsFrob ⊥ (g • P) (g * φ * g⁻¹) := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (tg g) f
  obtain ⟨n, e, c⟩ := frob_ord fF hp hP h f hI hL
  obtain ⟨n', e', c'⟩ := frob_ord fF hp hP' h' f' hI' hL'
  have key : ∀ j, φ ^ j ∈ Gal L ↔ (g * φ * g⁻¹) ^ j ∈ Gal L := fun j => by
    have : (g * φ * g⁻¹) ^ j = g * φ ^ j * g⁻¹ := by
      have := conj_pow (a := g) (b := φ) (i := j)
      exact this
    rw [this]
    refine ⟨fun a => gL.2 g (tg g) _ a, fun a => ?_⟩
    have := gL.2 g⁻¹ (tg _) _ a
    simpa [mul_assoc] using this
  have : n = n' := Nat.dvd_antisymm ((c n').1 ((key n').2 ((c' n').2 dvd_rfl))) ((c' n).1 ((key n).1 ((c n).2 dvd_rfl)))
  rw [e, e', this]

lemma ex_cl {N : Fld} (fN : FiniteDimensional ℚ N) (hN : UnramIn l N) :
    ∃ L : Fld, N ≤ L ∧ FiniteDimensional ℚ L ∧ GalOver ⊥ L ∧ UnramIn l L := by
  obtain ⟨L₀, h1, f0, g0⟩ := (have := fN; PolarisedDeformation.kb.gal_closure N)
  have sub : Gal L₀ ≤ TotallyRealModularity.PotentialModularityFields₂.nc ⊥ N := fun g hg => TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => by
    have := g0.2 x⁻¹ (tg _) g hg
    rw [inv_inv] at this
    exact Gal_anti h1 this
  obtain ⟨K, fK, e⟩ := fld_of_sub (TotallyRealModularity.PotentialModularityFields₂.nc ⊥ N) f0 sub
  refine ⟨K, TotallyRealModularity.PotentialModularityFields₂.le_of_gal (e ▸ fun g hg => by simpa using TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hg 1 (one_mem _)), fK,
    ⟨bot_le, fun g _ h hh => ?_⟩, fun P hP hl g hg => ?_⟩
  · rw [e] at hh ⊢
    refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => ?_
    have := TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.1 hh (g⁻¹ * x) (tg _)
    rwa [show (g⁻¹ * x)⁻¹ * h * (g⁻¹ * x) = x⁻¹ * (g * h * g⁻¹) * x by group] at this
  · show g ∈ Gal K
    rw [e]
    refine TotallyRealModularity.PotentialModularityFields₂.mem_normalCore_gal_iff.2 fun x _ => ?_
    have a := EllipticTateModule.BigImagePersistence.conj_mem_inertia_smul₉ x⁻¹ hg
    rw [inv_inv] at a
    exact hN _ (WeilDeligneTheory.smul_max hP x⁻¹) (ModularityOverCMFields.ConjugateLocalCurves.nat_smul _ hl) a

theorem exists_totallyReal_field_local_groups (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) {k L : Fld} (hk : TR (kp k)) (fL : FiniteDimensional ℚ L) (gL : GalOver ⊥ L)
    (sp : SplC l k) (hkl : Gal k ≤ Gal (kp k)) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (hl : l ∈ B) :
    ∃ F₀ : Fld, TR F₀ ∧ kp k ≤ F₀ ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc F₀ P = Dec P ⊓ Gal L) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → Dec P ≤ Gal (kp k) → Dec P ≤ Gal F₀ := by
  have : NumberField (kp k) := { to_finiteDimensional := hk.1 }
  have gX : GalOver (kp k) (kp k ⊔ L) := ⟨le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hh).1) (inv_mem hg), gL.2 g (tg g) h (mem_Gal_sup.1 hh).2⟩⟩
  have gF : GalOver (kp k) (kp k) := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  obtain ⟨K, s, t, h⟩ := ModularityOverCMFields.AuxiliaryFieldExistence.exists_soluble_three_local_conditions h21 hk (AutomorphyLiftingStatement.fd_sup hk.1 fL) gX hk.1 gF
    {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} ∅ B hB
    (fun P hP g _ => ⟨WeilDeligneTheory.smul_max hP.1 g, nat_smul g hP.2⟩) (by simp)
  refine ⟨K, t, s.1, fun P hP hl' => ?_, fun P hP o hlP d x hx => ?_⟩
  · rw [(h P hP fun o => o l hl Fact.out hl').1 ⟨hP, hl'⟩]
    ext x
    exact ⟨fun a => ⟨a.1, (mem_Gal_sup.1 a.2).2⟩, fun a => ⟨a.1, mem_Gal_sup.2 ⟨hkl (sp P hP hl' a.1), a.2⟩⟩⟩
  · have e := (h P hP o).2.2 (fun c => hlP c.2) (by simp)
    have : x ∈ AutomorphyLiftingStatement.loc (kp k) P := ⟨hx, d hx⟩
    rw [← e] at this
    exact this.2

lemma pick {Y : Fld} (fY : FiniteDimensional ℚ Y) (Good : G → Prop) (R : G → Ideal Zb → Prop)
    (h : ∀ τ, Good τ → ∃ P, R τ P) : ∃ Z : Finset (Ideal Zb), (∀ P ∈ Z, ∃ τ, Good τ ∧ R τ P) ∧
      ∀ τ, Good τ → ∃ τ', Good τ' ∧ τ⁻¹ * τ' ∈ Gal Y ∧ ∃ P ∈ Z, R τ' P := by
  have : Finite (G ⧸ Gal Y) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal Y)
  have := Fintype.ofFinite (G ⧸ Gal Y)
  have h1 : ∀ c : G ⧸ Gal Y, ∃ τ : G, (∃ τ' : G, Good τ' ∧ (τ' : G ⧸ Gal Y) = c) → Good τ ∧ (τ : G ⧸ Gal Y) = c := by
    intro c
    by_cases e : ∃ τ' : G, Good τ' ∧ (τ' : G ⧸ Gal Y) = c
    · obtain ⟨τ, a⟩ := e
      exact ⟨τ, fun _ => a⟩
    · exact ⟨1, fun a => absurd a e⟩
  choose t ht using h1
  have h2 : ∀ c, ∃ P, Good (t c) → R (t c) P := by
    intro c
    by_cases e : Good (t c)
    · obtain ⟨P, a⟩ := h _ e
      exact ⟨P, fun _ => a⟩
    · exact ⟨⊥, fun a => absurd a e⟩
  choose f hf using h2
  refine ⟨(Finset.univ.filter fun c => Good (t c)).image f, fun P hP => ?_, fun τ hτ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hP
    have g := (Finset.mem_filter.1 hc).2
    exact ⟨_, g, hf c g⟩
  · obtain ⟨g, e⟩ := ht τ ⟨τ, hτ, rfl⟩
    exact ⟨_, g, QuotientGroup.eq.1 e.symm, f τ, Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, g⟩, rfl⟩, hf _ g⟩

lemma eb_conj₂ (s a : G) : TotallyRealModularity.eb l (s * a * s⁻¹) = TotallyRealModularity.eb l a := by
  have m : ∀ a b : G, EllipticTateModule.ez l (a * b) = EllipticTateModule.ez l a * EllipticTateModule.ez l b := fun a b =>
    map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv
  have o : EllipticTateModule.ez l (1 : G) = 1 := map_one (cyclotomicCharacter Qb l)
  have : EllipticTateModule.ez l (s * a * s⁻¹) = EllipticTateModule.ez l a := by
    rw [m, m, mul_comm (EllipticTateModule.ez l s), mul_assoc, ← m, mul_inv_cancel, o, mul_one]
  rw [TotallyRealModularity.eb, this, TotallyRealModularity.eb]

lemma hcj {F : Fld} {M : Type} [Group M] {r : G → M} (hr : IsHom (Gal F) r) {g x : G} (hg : g ∈ Gal F)
    (hx : x ∈ Gal F) : r (g * x * g⁻¹) = r g * r x * (r g)⁻¹ := by
  have := ModularityOverCMFields.MoretBaillyTwistedModularLemmas.hom_eq_conj_map_conj hr hg (x := g * x * g⁻¹) (mul_mem (mul_mem hg hx) (inv_mem hg))
  rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at this

def AuxiliaryPrimeData₂ (Y : Fld) (r : Rep 2 (ZMod l)) (s₀ : G) (b : ℕ) (τ : G) (P : Ideal Zb) : Prop :=
  ∃ (s : ℕ) (φ : G) (a₀ a₁ : ℚ × ℚ), s.Prime ∧ b < s ∧ P.IsMaximal ∧ (s : Zb) ∈ P ∧ UnramIn s Y ∧ IsFrob ⊥ P φ ∧
    τ⁻¹ * φ ∈ Gal Y ∧ HasLocalFrobeniusTorsionAction a₀ P φ (r τ) True ∧ HasLocalFrobeniusTorsionAction a₁ P φ (r (s₀ * τ * s₀⁻¹)) True

lemma z_ex (hC : PrimeWithFrobeniusMatrices) {Y : Fld} {r : Rep 2 (ZMod l)} {s₀ τ : G} {b : ℕ} (h5 : 5 ≤ l) (fY : FiniteDimensional ℚ Y)
    (gY : GalOver ⊥ Y) (cY : cyc l ≤ Y) (d0 : (r τ).val.det = TotallyRealModularity.eb l τ)
    (d1 : (r (s₀ * τ * s₀⁻¹)).val.det = TotallyRealModularity.eb l τ) : ∃ P, AuxiliaryPrimeData₂ Y r s₀ b τ P := by
  obtain ⟨s, P, φ, a, hs, hb, hP, hsP, hu, hf, hy, hl⟩ := hC l Y τ (Fin 2) ![r τ, r (s₀ * τ * s₀⁻¹)] b h5 fY gY cY
    (MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of (Q := fun i => ((![r τ, r (s₀ * τ * s₀⁻¹)] : Fin 2 → GL (Fin 2) (ZMod l)) i).val.det = TotallyRealModularity.eb l τ) d0 d1)
  exact ⟨P, s, φ, a 0, a 1, hs, hb, hP, hsP, hu, hf, hy, hl 0, hl 1⟩

lemma localCurveData_smul_of_auxiliaryPrime {k Y : Fld} {r : Rep 2 (ZMod l)} {s₀ τ g : G} {b : ℕ} {P : Ideal Zb} (hB : IsRepTrivialOnGaloisExtension k Y r) (hb : 6 * l ≤ b)
    (hQ : IsQuadraticExtensionFld (kp k) k) (hn : ∀ s ∈ Gal (kp k), ∀ g ∈ Gal k, s * g * s⁻¹ ∈ Gal k) (hs₀ : InducesComplexConjugation k s₀) (hτ : τ ∈ Gal k)
    (r0 : Reg (r τ)) (r1 : Reg (r (s₀ * τ * s₀⁻¹))) (hZ : AuxiliaryPrimeData₂ Y r s₀ b τ P) (hg : g ∈ Gal (kp k)) :
    PrescribedPrimeDatum k Y r (g • P) := by
  obtain ⟨s, φ, a₀, a₁, hs, hbs, hP, hsP, hu, hf, hy, A0, A1⟩ := hZ
  have h6 : 6 * l < s := by omega
  have hφ : φ ∈ Gal k := by
    have := mul_mem hτ (Gal_anti hB.le hy)
    rwa [mul_inv_cancel_left] at this
  by_cases gk : g ∈ Gal k
  · refine localCurveData_smul_of_frobenius hB (u := r g) hP hs h6 hsP hu hf A0 r0 (mul_mem (mul_mem gk hφ) (inv_mem gk)) ?_
    rw [hcj hB.hom gk hφ, hB.eq hτ hy]
  · have hw : g * s₀⁻¹ ∈ Gal k := hQ.two g hg s₀⁻¹ (inv_mem hs₀.1) gk fun c => hs₀.2 (by simpa using inv_mem c)
    have e : g * φ * g⁻¹ = (g * s₀⁻¹) * (s₀ * φ * s₀⁻¹) * (g * s₀⁻¹)⁻¹ := by group
    have hx := hn s₀ hs₀.1 φ hφ
    refine localCurveData_smul_of_frobenius hB (u := r (g * s₀⁻¹)) hP hs h6 hsP hu hf A1 r1 ?_ ?_
    · rw [e]
      exact mul_mem (mul_mem hw hx) (inv_mem hw)
    · rw [e, hcj hB.hom hw hx, hB.eq (hn s₀ hs₀.1 τ hτ) (a := s₀ * τ * s₀⁻¹) (b := s₀ * φ * s₀⁻¹) ?_]
      rw [show (s₀ * τ * s₀⁻¹)⁻¹ * (s₀ * φ * s₀⁻¹) = s₀ * (τ⁻¹ * φ) * s₀⁻¹ by group]
      exact hB.cj s₀ hy

lemma q_ex (hC : PrimeWithFrobeniusMatrices) {k Y : Fld} {r : Rep 2 (ZMod l)} {σ : G} {b : ℕ} (hB : IsRepTrivialOnGaloisExtension k Y r) (h5 : 5 ≤ l) (hb : 6 * l ≤ b)
    (cY : cyc l ≤ Y) (hd : ∀ g ∈ Gal k, (r g).val.det = TotallyRealModularity.eb l g) (hσ : RegAt k r σ) :
    ∃ (s : ℕ) (Q : Ideal Zb) (φ : G), s.Prime ∧ b < s ∧ Q.IsMaximal ∧ (s : Zb) ∈ Q ∧ IsFrob ⊥ Q φ ∧ σ⁻¹ * φ ∈ Gal Y ∧
      ∀ y : G, PrescribedPrimeDatum k Y r (y • Q) := by
  have := hB.fd
  have : Finite (G ⧸ Gal Y) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal Y)
  let o : G ⧸ Gal Y → G := Quotient.out
  obtain ⟨s, Q, φ, a, hs, hbs, hQ, hsQ, hu, hf, hy, hl⟩ := hC l Y σ (G ⧸ Gal Y) (fun c => r (o c * σ * (o c)⁻¹)) b h5 hB.fd
    hB.gal cY (fun c => by rw [hd _ (hσ _).1, eb_conj₂])
  refine ⟨s, Q, φ, hs, hbs, hQ, hsQ, hf, hy, fun y => ?_⟩
  have h6 : 6 * l < s := by omega
  let c : G ⧸ Gal Y := (y : G ⧸ Gal Y)
  have hw : (o c)⁻¹ * y ∈ Gal Y := QuotientGroup.eq.1 (QuotientGroup.out_eq' c)
  have e : (o c * σ * (o c)⁻¹)⁻¹ * (y * φ * y⁻¹) =
      o c * (σ⁻¹ * ((o c)⁻¹ * y) * σ * (σ⁻¹ * φ) * ((o c)⁻¹ * y)⁻¹) * (o c)⁻¹ := by group
  have hc : (o c * σ * (o c)⁻¹)⁻¹ * (y * φ * y⁻¹) ∈ Gal Y := by
    rw [e]
    refine hB.cj _ (mul_mem (mul_mem ?_ hy) (inv_mem hw))
    have := hB.cj σ⁻¹ hw
    rwa [inv_inv] at this
  have hk : y * φ * y⁻¹ ∈ Gal k := by
    have := mul_mem (hσ (o c)).1 (Gal_anti hB.le hc)
    rwa [mul_inv_cancel_left] at this
  refine localCurveData_smul_of_frobenius hB (u := 1) hQ hs h6 hsQ hu hf (hl c) (hσ _).2 hk ?_
  rw [hB.eq (hσ _).1 hc]
  simp

end ModularityOverCMFields.ConjugateLocalCurves
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (Pt IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen IsOpenKernelHom SplC Tate md act pm IsQuadraticExtensionFld)
open MoretBaillyTheory (IsTorsionBasis₂ Eqv SEq)
open PolarisedDeformation (kp Spl)
open ModularityOverCMFields.U
noncomputable section
namespace ModularityOverCMFields.ConjugateLocalCurves
variable {l : ℕ} [Fact l.Prime]

structure PrimesWithCurves (k X Y : Fld) (r : Rep 2 (ZMod l)) (σ : G) (b : ℕ) (Z : Finset (Ideal Zb)) (q : ℕ) : Prop where
  hB : IsRepTrivialOnGaloisExtension k Y r
  zs : ∀ P ∈ Z, ∃ s : ℕ, s.Prime ∧ b < s ∧ (s : Zb) ∈ P
  zm : ∀ P ∈ Z, P.IsMaximal
  zd : ∀ P ∈ Z, ∀ g ∈ Gal (kp k), PrescribedPrimeDatum k Y r (g • P)
  gen : ∀ g ∈ Gal k, ∃ P ∈ Z, ∃ P' ∈ Z, ∃ a ∈ Dec P, ∃ c ∈ Dec P', (a * c)⁻¹ * g ∈ Gal X
  irr : ∃ P ∈ Z, ∃ φ ∈ Dec P, ¬ IsSquare ((r φ).val.trace ^ 2 - 4 * (r φ).val.det)
  qp : q.Prime
  qb : b < q
  qf : ∃ Q φ, Q.IsMaximal ∧ (q : Zb) ∈ Q ∧ IsFrob ⊥ Q φ ∧ σ⁻¹ * φ ∈ Gal X
  qd : ∀ Q : Ideal Zb, Q.IsMaximal → (q : Zb) ∈ Q → PrescribedPrimeDatum k Y r Q

theorem stage1 (hC : PrimeWithFrobeniusMatrices) {k X : Fld} {r : Rep 2 (ZMod l)} {σ : G} {b : ℕ} (h5 : 5 ≤ l) (hb : 6 * l ≤ b) (cm : IsCMNumberField₃ k)
    (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (fX : FiniteDimensional ℚ X) (reg : RegAt k r σ)
    (t1 : ∀ s : G, InducesComplexConjugation k s → (∀ g ∈ Gal k, ∃ a ∈ Gal k, ∃ b ∈ Gal k, g = a * b ∧ Reg (r a) ∧ Reg (r (s * a * s⁻¹)) ∧
      Reg (r b) ∧ Reg (r (s * b * s⁻¹))) ∧
      ∃ a ∈ Gal k, ¬ IsSquare ((r a).val.trace ^ 2 - 4 * (r a).val.det) ∧ Reg (r (s * a * s⁻¹))) :
    ∃ (Y : Fld) (Z : Finset (Ideal Zb)) (q : ℕ), PrimesWithCurves k X Y r σ b Z q := by
  obtain ⟨tk, Q, -, hn, -, -, -⟩ := ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 k cm
  obtain ⟨s₀, h1, h2⟩ := Q.ne
  have hs₀ : InducesComplexConjugation k s₀ := ⟨h1, h2⟩
  obtain ⟨M, fM, hM⟩ := res.fz.2
  have lq : 0 < l := (Fact.out : l.Prime).pos
  have fk := Q.fd
  have f0 : FiniteDimensional ℚ ↥(k ⊔ X ⊔ cyc l ⊔ M) :=
    AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fk fX) (by have : NeZero l := ⟨lq.ne'⟩; exact inferInstance)) fM
  obtain ⟨Y, hY, fY, gY⟩ := PolarisedDeformation.kb.gal_closure (k ⊔ X ⊔ cyc l ⊔ M)
  have kY : k ≤ Y := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans hY
  have XY : X ≤ Y := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans hY
  have cY : cyc l ≤ Y := (le_sup_right.trans le_sup_left).trans hY
  have MY : M ≤ Y := le_sup_right.trans hY
  have hB : IsRepTrivialOnGaloisExtension k Y r := ⟨res.fz.1, fun g hg hy => hM g ⟨hg, Gal_anti MY hy⟩, kY, gY, fY⟩
  let Good : G → Prop := fun τ => τ ∈ Gal k ∧ Reg (r τ) ∧ Reg (r (s₀ * τ * s₀⁻¹))
  have hex : ∀ τ, Good τ → ∃ P, AuxiliaryPrimeData₂ Y r s₀ b τ P := fun τ hτ => z_ex hC h5 fY gY cY (res.det τ hτ.1)
    (by rw [res.det _ (hn s₀ h1 τ hτ.1), eb_conj₂])
  obtain ⟨Z, z1, z2⟩ := pick fY Good (AuxiliaryPrimeData₂ Y r s₀ b) hex
  obtain ⟨q, Q₀, φ₀, hq, hbq, hQ, hqQ, hf, hy, hd⟩ := q_ex hC hB h5 hb cY res.det reg
  have cl : ∀ τ, Good τ → ∃ P ∈ Z, ∃ φ ∈ Dec P, τ⁻¹ * φ ∈ Gal Y := fun τ hτ => by
    obtain ⟨τ', -, e, P, hP, s, φ, a₀, a₁, -, -, hm, -, -, f, y, -⟩ := z2 τ hτ
    refine ⟨P, hP, φ, (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hm f).1.1, ?_⟩
    have := mul_mem e y
    simpa [mul_assoc] using this
  obtain ⟨hg, a, ha, hns, hra⟩ := t1 s₀ hs₀
  refine ⟨Y, Z, q, hB, fun P hP => ?_, fun P hP => ?_, fun P hP g hg => ?_, fun g hgk => ?_, ?_, hq, hbq,
    ⟨Q₀, φ₀, hQ, hqQ, hf, Gal_anti XY hy⟩, fun P hP h => ?_⟩
  · obtain ⟨τ, -, s, φ, a₀, a₁, hs, hbs, -, hsP, -⟩ := z1 P hP
    exact ⟨s, hs, hbs, hsP⟩
  · obtain ⟨τ, -, s, φ, a₀, a₁, -, -, hm, -⟩ := z1 P hP
    exact hm
  · obtain ⟨τ, hτ, hZ⟩ := z1 P hP
    exact localCurveData_smul_of_auxiliaryPrime hB hb Q hn hs₀ hτ.1 hτ.2.1 hτ.2.2 hZ hg
  · obtain ⟨u, hu, v, hv, e, r1, r2, r3, r4⟩ := hg g hgk
    obtain ⟨P, hP, x, hx, hxy⟩ := cl u ⟨hu, r1, r2⟩
    obtain ⟨P', hP', y, hyd, hyy⟩ := cl v ⟨hv, r3, r4⟩
    refine ⟨P, hP, P', hP', x, hx, y, hyd, Gal_anti XY ?_⟩
    have e' : (x * y)⁻¹ * g = (v⁻¹ * y)⁻¹ * (v⁻¹ * (u⁻¹ * x)⁻¹ * v⁻¹⁻¹) := by rw [e]; group
    rw [e']
    exact mul_mem (inv_mem hyy) (hB.cj _ (inv_mem hxy))
  · have r1 : Reg (r a) := fun z => hns (by rw [z]; exact IsSquare.zero)
    obtain ⟨P, hP, φ, hφ, hy'⟩ := cl a ⟨ha, r1, hra⟩
    exact ⟨P, hP, φ, hφ, by rw [hB.eq ha hy']; exact hns⟩
  · obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot hq hQ hP hqQ h
    exact hd g

lemma sq_of {p : ℕ} [Fact p.Prime] {M : Matrix (Fin 2) (Fin 2) (ZMod p)} {w : Fin 2 → ZMod p} {c : ZMod p} (hw : w ≠ 0)
    (h : M *ᵥ w = c • w) : IsSquare (M.trace ^ 2 - 4 * M.det) := by
  have e : (M - c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) *ᵥ w = 0 := by
    rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have d := Matrix.exists_mulVec_eq_zero_iff.1 ⟨w, hw, e⟩
  rw [Matrix.det_fin_two] at d
  simp at d
  refine ⟨M.trace - 2 * c, ?_⟩
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  linear_combination (-4) * d

lemma irreducible_of_not_isSquare_disc {F : Fld} {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E} {r : Rep 2 (ZMod l)} {φ : G}
    (hφ : φ ∈ Gal F) {c : Matrix (Fin 2) (Fin 2) (ZMod l)} (hc : c.det = 1) (hs : Eqv E β c φ (r φ).val)
    (hn : ¬ IsSquare ((r φ).val.trace ^ 2 - 4 * (r φ).val.det)) : Y.Irb F E β := by
  intro w hw
  let u : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mk'' c (by rw [hc]; exact isUnit_one)
  have uv : u.val = c := rfl
  refine ⟨φ, hφ, (u * r φ * u⁻¹).val, fun m => ?_, fun a e => hn ?_⟩
  · have := hs ((u⁻¹).val *ᵥ m)
    simp only [Matrix.one_mulVec]
    rw [← uv, gl_inv] at this
    rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← this]
  · have t : (u * r φ * u⁻¹).val.trace = (r φ).val.trace := Matrix.trace_units_conj u (r φ).val
    have d : (u * r φ * u⁻¹).val.det = (r φ).val.det := Matrix.det_units_conj u (r φ).val
    rw [← t, ← d]
    exact sq_of hw e

end ModularityOverCMFields.ConjugateLocalCurves
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (Pt IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen IsOpenKernelHom SplC Tate md act pm IsQuadraticExtensionFld tf E₁)
open MoretBaillyTheory (IsTorsionBasis₂ Eqv SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion
open PolarisedDeformation (kp Spl)
open ModularityOverCMFields.U
noncomputable section
namespace ModularityOverCMFields.ConjugateLocalCurves
variable {l : ℕ} [Fact l.Prime]

lemma off_l {T : Ideal Zb} (h : ((6 * l : ℕ) : Zb) ∉ T) : (l : Zb) ∉ T := fun c => h (by
  push_cast
  exact T.mul_mem_left _ c)

lemma ex_over : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P := by
  have hl : (l : Zb) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hn : ¬ IsUnit (l : Zb) := fun ⟨u, hu⟩ => by
    have h1 : IsIntegral ℤ (((u⁻¹ : Zbˣ) : Zb) : Qb) := ((u⁻¹ : Zbˣ) : Zb).2
    have h2 : (((u⁻¹ : Zbˣ) : Zb) : Qb) * (l : Qb) = 1 := by
      have : ((u⁻¹ : Zbˣ) : Zb) * (l : Zb) = 1 := by rw [← hu]; simp
      exact_mod_cast congrArg (fun z : Zb => (z : Qb)) this
    have h3 : (((u⁻¹ : Zbˣ) : Zb) : Qb) = algebraMap ℚ Qb (1 / (l : ℚ)) := by
      have l0 : (l : Qb) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
      simp only [map_div₀, map_one, map_natCast]
      field_simp
      exact h2
    rw [h3, CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective] at h1
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
    have h4 : (z : ℚ) * l = 1 := by
      rw [show ((algebraMap ℤ ℚ) z) = (z : ℚ) by simp] at hz
      rw [hz]
      have : (l : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
      field_simp
    have h5 : z * (l : ℤ) = 1 := by exact_mod_cast h4
    have h6 : IsUnit (l : ℤ) := IsUnit.of_mul_eq_one z (by rw [mul_comm]; exact h5)
    have h7 := Int.isUnit_iff.1 h6
    have := (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨P, hP, h⟩ := Ideal.exists_le_maximal (Ideal.span {(l : Zb)}) (by
    rwa [Ne, Ideal.span_singleton_eq_top])
  exact ⟨P, hP, h (Ideal.mem_span_singleton_self _)⟩

theorem stage2 (hGlob : CurveWithLocalConditions) (hSh : TotallyRealModularity.ShapeF) (hYq : Y.YQc) (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions)
    (ht : ∀ (F : Fld) (P : Ideal Zb) (φ : G) (r : Rep 2 (ZMod l)), FiniteDimensional ℚ F → P.IsMaximal → IsFrob F P φ →
      IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) r → Unram F P r → Reg (r φ) → Cen (AutomorphyLiftingStatement.loc F P) r)
    {k X Yf : Fld} {r : Rep 2 (ZMod l)} {σ : G} {b b₀ : ℕ} {Z : Finset (Ideal Zb)} {q : ℕ} (h6 : 5 < l)
    (hbl : 6 * l ≤ b) (hbb : b₀ ≤ b) (cm : IsCMNumberField₃ k) (sp : SplC l k) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r)
    (flat : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsFlatOnInertia P r) (pk : PrimesWithCurves k X Yf r σ b Z q) :
    ∃ (F : Fld) (A : WeierstrassCurve Qb), k ≤ F ∧ IsCMNumberField₃ F ∧
    IsEllipticCurveOver F A ∧ TorIso F (Gal F) A r ∧ UnramIn l F ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl F P ∧ ∃ a, GoodAt F A P a) ∧
    (∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → (l : Zb) ∈ P → (l : Zb) ∈ P' → GaloisComparison.qq F P = GaloisComparison.qq F P') ∧
    Far k F X Z ∧ (∀ P ∈ Z, (∀ p : ℕ, p.Prime → (p : Zb) ∈ P → b₀ < p) ∧ ∀ g ∈ Gal (kp k), ∃ a, GoodAt F A (g • P) a) ∧
    SplC q F ∧ ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → ∃ a, GoodAt F A P a := by
  have lp : l.Prime := Fact.out
  obtain ⟨tk, Qk, -, -, -, -, hsup⟩ := ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 k cm
  have hkl : Gal k ≤ Gal (kp k) := Gal_anti Qk.le
  have fk := Qk.fd
  obtain ⟨N, fN, uN, hN⟩ := hGlob l (by omega)
  have uk : UnramIn l k := fun P hP hl g hg => sp P hP hl (Ine_le_Dec P hg)
  obtain ⟨Nr, fNr, uNr, hNr⟩ := hSh l k r (by omega) fk uk res.fz res.det flat
  obtain ⟨L, NL, fL, gL, uL⟩ := ex_cl (AutomorphyLiftingStatement.fd_sup fNr fN) (l := l) (fun P hP hl g hg =>
    mem_Gal_sup.2 ⟨uNr P hP hl hg, uN P hP hl hg⟩)
  have gLr : Gal L ≤ Gal Nr := Gal_anti (le_sup_left.trans NL)
  have gLn : Gal L ≤ Gal N := Gal_anti (le_sup_right.trans NL)
  choose! sf hs1 hs2 hs3 using pk.zs
  let B : Finset ℕ := insert l (insert q (Z.image sf))
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => by
    simp only [B, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | rfl | ⟨P, hP, rfl⟩
    · exact lp
    · exact pk.qp
    · exact hs1 P hP
  obtain ⟨F₀, t0, kF0, lF0, dF0⟩ := exists_totallyReal_field_local_groups h21 tk fL gL sp hkl B hBp (by simp [B])
  have fF0 := t0.1
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, F₁ = k ⊔ F₀ := ⟨_, rfl⟩
  have fF1 : FiniteDimensional ℚ F₁ := hF₁ ▸ AutomorphyLiftingStatement.fd_sup fk fF0
  have kF1 : k ≤ F₁ := hF₁ ▸ le_sup_left
  have m1 : ∀ {x : G}, x ∈ Gal F₁ ↔ x ∈ Gal k ∧ x ∈ Gal F₀ := fun {x} => by rw [hF₁]; exact mem_Gal_sup
  obtain ⟨cm1, kp1⟩ := hsup F₀ t0 kF0
  rw [← hF₁] at cm1 kp1
  obtain ⟨-, Q1, cc1, -⟩ := ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 F₁ cm1
  rw [kp1] at Q1
  let A : Ideal Zb → Prop := fun P => (∃ P₀ ∈ Z, ∃ g ∈ Gal (kp k), P = g • P₀) ∨ (P.IsMaximal ∧ (q : Zb) ∈ P) ∨
    (P.IsMaximal ∧ (l : Zb) ∈ P)
  have Acase : ∀ P, A P → (P.IsMaximal ∧ (l : Zb) ∈ P) ∨ PrescribedPrimeDatum k Yf r P := fun P h => by
    rcases h with ⟨P₀, h, g, hg, rfl⟩ | h | h
    · exact .inr (pk.zd P₀ h g hg)
    · exact .inr (pk.qd P h.1 h.2)
    · exact .inl h
  have Amax : ∀ P, A P → P.IsMaximal := fun P h => (Acase P h).elim (·.1) (·.mx)
  have Aoff : ∀ P, A P → P.IsMaximal ∧ ¬ Off B P := fun P h => ⟨Amax P h, by
    rcases h with ⟨P₀, h, g, hg, rfl⟩ | h | h
    · exact fun o => o (sf P₀) (by simp only [B, Finset.mem_insert, Finset.mem_image]; exact .inr (.inr ⟨P₀, h, rfl⟩))
        (hs1 P₀ h) (nat_smul g (hs3 P₀ h))
    · exact fun o => o q (by simp [B]) pk.qp h.2
    · exact fun o => o l (by simp [B]) lp h.2⟩
  have Ainv : ∀ P, A P → ∀ g ∈ Gal F₀, A (g • P) := fun P h g hg => by
    have hg' : g ∈ Gal (kp k) := Gal_anti kF0 hg
    rcases h with ⟨P₀, h, g', hg'', rfl⟩ | h | h
    · exact .inl ⟨P₀, h, g * g', mul_mem hg' hg'', by rw [mul_smul]⟩
    · exact .inr (.inl ⟨WeilDeligneTheory.smul_max h.1 g, nat_smul g h.2⟩)
    · exact .inr (.inr ⟨WeilDeligneTheory.smul_max h.1 g, nat_smul g h.2⟩)
  have Adec : ∀ P, A P → Dec P ≤ Gal k := fun P h => (Acase P h).elim (fun a => sp P a.1 a.2) (·.dec)
  have A0 : ∀ P, A P → (l : Zb) ∉ P → Dec P ≤ Gal F₀ := fun P h n =>
    dF0 P (Amax P h) (Aoff P h).2 n ((Adec P h).trans hkl)
  have ineF0 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F₀ := fun P hP hl g hg => by
    have : g ∈ Dec P ⊓ Gal L := ⟨Ine_le_Dec P hg, uL P hP hl hg⟩
    rw [← lF0 P hP hl] at this
    exact this.2
  have uF1 : UnramIn l F₁ := fun P hP hl g hg => m1.2 ⟨uk P hP hl hg, ineF0 P hP hl hg⟩
  have hom1 : IsHom (Gal F₁) r := fun a ha c hc => res.fz.1 a (Gal_anti kF1 ha) c (Gal_anti kF1 hc)
  have fz1 : IsOpenKernelHom (Gal F₁) r := by
    obtain ⟨M, fM, hM⟩ := res.fz.2
    exact ⟨hom1, M, fM, fun g hg => hM g ⟨Gal_anti kF1 hg.1, hg.2⟩⟩
  have det1 : ∀ g ∈ Gal F₁, (r g).val.det = TotallyRealModularity.eb l g := fun g hg => res.det g (Gal_anti kF1 hg)
  obtain ⟨S', s1, s2, s3⟩ := AutomorphyLiftingStatement.reps fF1 A B Aoff
  obtain ⟨Pl, hPl, lPl⟩ := ex_over (l := l)
  obtain ⟨Q₀, φ₀, hQ₀, qQ₀, -⟩ := pk.qf
  have ql : q ≠ l := fun e => by
    have := pk.qb
    omega
  have e1 : ∃ P ∈ S', (l : Zb) ∈ P := by
    obtain ⟨P', h, g, hg, e⟩ := s3 Pl (.inr (.inr ⟨hPl, lPl⟩))
    refine ⟨P', h, ?_⟩
    have := nat_smul g⁻¹ lPl
    rwa [e, inv_smul_smul] at this
  have e2 : ∃ P ∈ S', (l : Zb) ∉ P := by
    obtain ⟨P', h, g, hg, e⟩ := s3 Q₀ (.inr (.inl ⟨hQ₀, qQ₀⟩))
    refine ⟨P', h, fun c => ?_⟩
    have := nat_smul g⁻¹ qQ₀
    rw [e, inv_smul_smul] at this
    exact cop_not (Amax _ (s1 _ h)) ((Nat.coprime_primes pk.qp lp).2 ql) this c
  have locL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc F₁ P ≤ Gal L := fun P hP hl x hx => by
    have : x ∈ AutomorphyLiftingStatement.loc F₀ P := ⟨hx.1, (m1.1 hx.2).2⟩
    rw [lF0 P hP hl] at this
    exact this.2
  obtain ⟨E, β, oE, a1, a3, bE, irr3, hE⟩ := hN F₁ r S' fF1 uF1 fz1 det1 s2 e1 e2 fun P hP => by
    have hA := s1 P hP
    refine ⟨Amax P hA, ?_⟩
    by_cases h : (l : Zb) ∈ P
    · exact .inl ⟨h, (locL P (Amax P hA) h).trans gLn, hNr P (Amax P hA) h F₁ kF1 fF1 (fun g hg => m1.2
        ⟨uk P (Amax P hA) h hg, ineF0 P (Amax P hA) h hg⟩) ((locL P (Amax P hA) h).trans gLr)⟩
    · have d := (Acase P hA).resolve_left fun c => h c.2
      have dF : Dec P ≤ Gal F₁ := fun x hx => m1.2 ⟨d.dec hx, A0 P hA h hx⟩
      obtain ⟨hu, hc⟩ := unram_and_centralizer_of_localCurveData pk.hB ht fF1 kF1 d dF
      obtain ⟨φ, a, hf, -, hA'⟩ := d.ex
      exact .inr ⟨d.off, dF, hu, hc, φ, a, hf, hA'⟩
  have seqA : ∀ T, A T → (∃ a, GoodAt F₁ E T a) ∧ SEq E β (AutomorphyLiftingStatement.loc F₁ T) r := fun T h => by
    obtain ⟨P', hP', g, hg, rfl⟩ := s3 T h
    obtain ⟨⟨a, ga⟩, sq⟩ := hE P' hP'
    exact ⟨EllipticTateModule.GoodReductionValuationRing.conj oE (Amax _ (s1 _ hP')) ga hg, seq_smul oE bE hom1 det1 hg sq⟩
  obtain ⟨h1, -, -, htf, h5⟩ := MoretBaillyTheory.tateModuleExistence_holds F₁ E oE
  obtain ⟨⟨e3, ρ3, hT3⟩, h6'⟩ := h5 3
  obtain ⟨β3, hβ3, hβ3E⟩ := tate_basis hT3 h1
  obtain ⟨hρhom, -, hρtf, -⟩ := h6' e3 ρ3 hT3
  have hmdz : IsOpenKernelHom (Gal F₁) (md ρ3) := ⟨ModularityOverCMFields.MoretBaillyTwistedModularLemmas.isHom_reduction hρhom, tf F₁ E 3, (htf 3 (by norm_num)).1,
    fun g hg => md_eq_one_of_dvd_sub_one₂ ρ3 g ((hρtf 1 g hg.1).1 (by rw [pow_one]; exact hg.2))⟩
  have d0 : ∀ g ∈ Gal F₁, ∀ M, Eqv E β 1 g M → M.det = (r g).val.det := fun g hg M hM => by
    obtain ⟨R, -, hRE, hRd⟩ := rep_of oE bE
    rw [eqv_unique bE.1 hM (hRE g hg), hRd g hg, det1 g hg]
  have d1 : ∀ g ∈ Gal F₁, ∀ M, Eqv E β3 1 g M → M.det = (md ρ3 g).val.det := fun g hg M hM => by
    rw [eqv_unique hβ3.1 hM (hβ3E g hg)]
  have irbl : Y.Irb F₁ E β := by
    obtain ⟨P, hP, φ, hφ, hns⟩ := pk.irr
    have hA : A P := .inl ⟨P, hP, 1, one_mem _, by simp⟩
    have dz : PrescribedPrimeDatum k Yf r P := by simpa using pk.zd P hP 1 (one_mem _)
    have nl := off_l dz.off
    have hφ1 : φ ∈ AutomorphyLiftingStatement.loc F₁ P := ⟨hφ, m1.2 ⟨dz.dec hφ, A0 P hA nl hφ⟩⟩
    obtain ⟨c, hc, hs⟩ := (seqA P hA).2
    exact irreducible_of_not_isSquare_disc hφ1.2 hc (hs φ hφ1) hns
  have oE₁ : IsEllipticCurveOver F₁ E₁ := ⟨fF1, zero_mem _, zero_mem _, zero_mem _, neg_mem (one_mem _), zero_mem _, by
    simp [E₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]⟩
  obtain ⟨S₀, t1, t2, t3⟩ := AutomorphyLiftingStatement.reps fF0 A B Aoff
  have l3 : l ≠ 3 := by omega
  have l2 : l ≠ 2 := by omega
  obtain ⟨N', A', hle, hTR, hOv, hloc, hα⟩ := hYq F₀ F₁ ![l, 3]
    (MoretBaillyTheory.AbsoluteGaloisTransfer.pr (T := fun n => Rep 2 (ZMod n)) r (md ρ3)) E E₁
    (MoretBaillyTheory.AbsoluteGaloisTransfer.pr (T := fun n => (Fin 2 → ZMod n) →+ Pt E) β β3) S₀
    ⟨t0, Q1, fun c hc => (cc1 c hc).2⟩
    ⟨fF1, MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of ⟨lp, l2⟩ ⟨Nat.prime_three, by norm_num⟩, l3, MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of fz1 hmdz⟩
    oE oE₁ a1 a3 rfl rfl (MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of ⟨bE, irbl⟩ ⟨hβ3, irr3 β3 hβ3⟩) (MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of d0 d1) t2
    (fun P hP => ⟨Amax P (t1 P hP), fun x hx => m1.2 ⟨Adec P (t1 P hP) hx.1, hx.2⟩, .inl fun s hs =>
      ⟨(seqA _ (Ainv P (t1 P hP) s hs)).1, MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of (seqA _ (Ainv P (t1 P hP) s hs)).2
        ⟨1, Matrix.det_one, fun σ hσ => hβ3E σ ((inf_le_right : AutomorphyLiftingStatement.loc F₁ (s • P) ≤ Gal F₁) hσ)⟩⟩⟩)
  have eF : F₁ ⊔ N' = k ⊔ N' := by rw [hF₁, sup_assoc, sup_eq_right.2 hle]
  simp only [eF] at hOv hloc hα
  obtain ⟨cmF, kpF⟩ := hsup N' hTR (kF0.trans hle)
  have fullA : ∀ T, A T → AutomorphyLiftingStatement.loc F₀ T ≤ Gal N' ∧ ∃ a, GoodAt (k ⊔ N') A' T a := fun T h => by
    obtain ⟨P', hP', g, hg, rfl⟩ := t3 T h
    exact hloc P' hP' g hg
  have lF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc (k ⊔ N') P = Dec P ⊓ Gal L := fun P hP hl => by
    rw [← lF0 P hP hl]
    refine le_antisymm (fun x hx => ⟨hx.1, Gal_anti hle (mem_Gal_sup.1 hx.2).2⟩) fun x hx => ⟨hx.1, mem_Gal_sup.2
      ⟨sp P hP hl hx.1, (fullA P (.inr (.inr ⟨hP, hl⟩))).1 hx⟩⟩
  have iF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal (k ⊔ N') := fun P hP hl g hg =>
    mem_Gal_sup.2 ⟨uk P hP hl hg, (fullA P (.inr (.inr ⟨hP, hl⟩))).1 ⟨Ine_le_Dec P hg, ineF0 P hP hl hg⟩⟩
  have decF : ∀ T, A T → (l : Zb) ∉ T → Dec T ≤ Gal (k ⊔ N') := fun T h n x hx =>
    mem_Gal_sup.2 ⟨Adec T h hx, (fullA T h).1 ⟨hx, A0 T h n hx⟩⟩
  have α0 : ∃ α, IsTorsionBasis₂ A' l α ∧ ∀ σ ∈ Gal (k ⊔ N'), Eqv A' α 1 σ (r σ).val := hα 0
  have fF : FiniteDimensional ℚ ↥(k ⊔ N') := hOv.fd
  have Zl : ∀ P ∈ Z, ∀ g ∈ Gal (kp k), (A (g • P)) ∧ (l : Zb) ∉ g • P := fun P hP g hg =>
    ⟨.inl ⟨P, hP, g, hg, rfl⟩, off_l (pk.zd P hP g hg).off⟩
  refine ⟨k ⊔ N', A', le_sup_left, cmF, hOv, torIso_of MoretBaillyTheory.torsionBasisReduction_holds hOv (MoretBaillyTheory.tateModuleExistence_holds _ _ hOv).1 α0, iF,
    fun P hP hl => ⟨?_, (fullA P (.inr (.inr ⟨hP, hl⟩))).2⟩, fun P P' hP hP' h h' =>
      qq_eq_of_loc_eq_inf fF gL lp hP hP' h h' (iF P hP h) (iF P' hP' h') (lF P hP h) (lF P' hP' h'),
    ⟨fun P hP => ⟨pk.zm P hP, fun g hg => decF _ (Zl P hP g hg).1 (Zl P hP g hg).2⟩, pk.gen⟩,
    fun P hP => ⟨fun p hp c => ?_, fun g hg => (fullA _ (Zl P hP g hg).1).2⟩,
    fun P hP h => decF P (.inr (.inl ⟨hP, h⟩)) (off_l (pk.qd P hP h).off),
    fun P hP h => (fullA P (.inr (.inl ⟨hP, h⟩))).2⟩
  · show AutomorphyLiftingStatement.loc (kp (k ⊔ N')) P ≤ Gal (k ⊔ N')
    rw [kpF]
    exact fun x hx => mem_Gal_sup.2 ⟨sp P hP hl hx.1, hx.2⟩
  · by_cases e : p = sf P
    · have := hs2 P hP
      omega
    · exact (cop_not (pk.zm P hP) ((Nat.coprime_primes hp (hs1 P hP)).2 e) c (hs3 P hP)).elim

end ModularityOverCMFields.ConjugateLocalCurves

namespace ModularityOverCMFields.U

theorem curveCOf : CurveCOf := by
  intro hLoc hGlob hT hSh hYq h21
  obtain ⟨C, hC⟩ := hT
  refine ⟨C + 6, fun l _ k X r σ b hl hk sp res flat fX gX reg => ?_⟩
  have h6 : 5 < l := by omega
  obtain ⟨t1, t2⟩ := hC l (by omega)
  obtain ⟨Y, Z, q, pk⟩ := ModularityOverCMFields.ConjugateLocalCurves.stage1 hLoc (b := b + 6 * l) (by omega) (by omega) hk res fX reg
    fun s hs => t1 k r s hk res hs
  obtain ⟨F, A, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ModularityOverCMFields.ConjugateLocalCurves.stage2 hGlob hSh hYq h21 t2 (b₀ := b) h6 (by omega)
    (by omega) hk sp res flat pk
  exact ⟨F, A, Z, q, a1, a2, a3, a4, a5, a6, a7, a8, a9, pk.qp, by have := pk.qb; omega, a10, pk.qf, a11⟩

end ModularityOverCMFields.U

end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (Pt IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen IsOpenKernelHom SplC Tate md act pm IsQuadraticExtensionFld tf E₁)
open MoretBaillyTheory (IsTorsionBasis₂ Eqv SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion
open PolarisedDeformation (kp Spl)
open ModularityOverCMFields.U
open ModularityOverCMFields.ConjugateLocalCurves
noncomputable section
namespace ModularityOverCMFields.TotallyRealFieldChoice
variable {l : ℕ} [Fact l.Prime]

theorem exists_totallyReal_field_of_realSubfield_le (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) {k L : Fld} (hk : TR (kp k)) (fL : FiniteDimensional ℚ L) (gL : GalOver ⊥ L)
    (kL : kp k ≤ L) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (hl : l ∈ B) :
    ∃ F₀ : Fld, TR F₀ ∧ kp k ≤ F₀ ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc F₀ P = Dec P ⊓ Gal L) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → (l : Zb) ∉ P → Dec P ≤ Gal (kp k) → Dec P ≤ Gal F₀ := by
  have : NumberField (kp k) := { to_finiteDimensional := hk.1 }
  have gX : GalOver (kp k) (kp k ⊔ L) := ⟨le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hh).1) (inv_mem hg), gL.2 g (tg g) h (mem_Gal_sup.1 hh).2⟩⟩
  have gF : GalOver (kp k) (kp k) := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  obtain ⟨K, s, t, h⟩ := ModularityOverCMFields.AuxiliaryFieldExistence.exists_soluble_three_local_conditions h21 hk (AutomorphyLiftingStatement.fd_sup hk.1 fL) gX hk.1 gF
    {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} ∅ B hB
    (fun P hP g _ => ⟨WeilDeligneTheory.smul_max hP.1 g, nat_smul g hP.2⟩) (by simp)
  refine ⟨K, t, s.1, fun P hP hl' => ?_, fun P hP o hlP d x hx => ?_⟩
  · rw [(h P hP fun o => o l hl Fact.out hl').1 ⟨hP, hl'⟩]
    ext x
    exact ⟨fun a => ⟨a.1, (mem_Gal_sup.1 a.2).2⟩, fun a => ⟨a.1, mem_Gal_sup.2 ⟨Gal_anti kL a.2, a.2⟩⟩⟩
  · have e := (h P hP o).2.2 (fun c => hlP c.2) (by simp)
    have : x ∈ AutomorphyLiftingStatement.loc (kp k) P := ⟨hx, d hx⟩
    rw [← e] at this
    exact this.2

theorem stage2 (hGlob : CurveWithLocalConditions) (hSh : TotallyRealModularity.ShapeF) (hYq : Y.YQc) (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions)
    (ht : ∀ (F : Fld) (P : Ideal Zb) (φ : G) (r : Rep 2 (ZMod l)), FiniteDimensional ℚ F → P.IsMaximal → IsFrob F P φ →
      IsOpenKernelHom (AutomorphyLiftingStatement.loc F P) r → Unram F P r → Reg (r φ) → Cen (AutomorphyLiftingStatement.loc F P) r)
    {k X Yf : Fld} {r : Rep 2 (ZMod l)} {σ : G} {b b₀ : ℕ} {Z : Finset (Ideal Zb)} {q : ℕ} (h6 : 5 < l)
    (hbl : 6 * l ≤ b) (hbb : b₀ ≤ b) (cm : IsCMNumberField₃ k) (uk : UnramIn l k) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r)
    (flat : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsFlatOnInertia P r) (pk : PrimesWithCurves k X Yf r σ b Z q) :
    ∃ (F : Fld) (A : WeierstrassCurve Qb), k ≤ F ∧ IsCMNumberField₃ F ∧
    IsEllipticCurveOver F A ∧ TorIso F (Gal F) A r ∧ UnramIn l F ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl F P ∧ ∃ a, GoodAt F A P a) ∧
    (∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → (l : Zb) ∈ P → (l : Zb) ∈ P' → GaloisComparison.qq F P = GaloisComparison.qq F P') ∧
    Far k F X Z ∧ (∀ P ∈ Z, (∀ p : ℕ, p.Prime → (p : Zb) ∈ P → b₀ < p) ∧ ∀ g ∈ Gal (kp k), ∃ a, GoodAt F A (g • P) a) ∧
    SplC q F ∧ ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → ∃ a, GoodAt F A P a := by
  have lp : l.Prime := Fact.out
  obtain ⟨tk, Qk, -, -, -, -, hsup⟩ := ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 k cm
  have hkl : Gal k ≤ Gal (kp k) := Gal_anti Qk.le
  have fk := Qk.fd
  obtain ⟨N, fN, uN, hN⟩ := hGlob l (by omega)
  obtain ⟨Nr, fNr, uNr, hNr⟩ := hSh l k r (by omega) fk uk res.fz res.det flat
  obtain ⟨L, NL, fL, gL, uL⟩ := ex_cl (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fNr fN) fk) (l := l) (fun P hP hl g hg =>
    mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨uNr P hP hl hg, uN P hP hl hg⟩, uk P hP hl hg⟩)
  have gLr : Gal L ≤ Gal Nr := Gal_anti ((le_sup_left.trans le_sup_left).trans NL)
  have gLn : Gal L ≤ Gal N := Gal_anti ((le_sup_right.trans le_sup_left).trans NL)
  have kL : k ≤ L := le_sup_right.trans NL
  choose! sf hs1 hs2 hs3 using pk.zs
  let B : Finset ℕ := insert l (insert q (Z.image sf))
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => by
    simp only [B, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | rfl | ⟨P, hP, rfl⟩
    · exact lp
    · exact pk.qp
    · exact hs1 P hP
  obtain ⟨F₀, t0, kF0, lF0, dF0⟩ := exists_totallyReal_field_of_realSubfield_le (l := l) h21 tk fL gL (Qk.le.trans kL) B hBp (by simp [B])
  have fF0 := t0.1
  obtain ⟨F₁, hF₁⟩ : ∃ F₁, F₁ = k ⊔ F₀ := ⟨_, rfl⟩
  have fF1 : FiniteDimensional ℚ F₁ := hF₁ ▸ AutomorphyLiftingStatement.fd_sup fk fF0
  have kF1 : k ≤ F₁ := hF₁ ▸ le_sup_left
  have m1 : ∀ {x : G}, x ∈ Gal F₁ ↔ x ∈ Gal k ∧ x ∈ Gal F₀ := fun {x} => by rw [hF₁]; exact mem_Gal_sup
  obtain ⟨cm1, kp1⟩ := hsup F₀ t0 kF0
  rw [← hF₁] at cm1 kp1
  obtain ⟨-, Q1, cc1, -⟩ := ModularityOverCMFields.FrobeniusEigenvalueRoots.p3 F₁ cm1
  rw [kp1] at Q1
  let A : Ideal Zb → Prop := fun P => (∃ P₀ ∈ Z, ∃ g ∈ Gal (kp k), P = g • P₀) ∨ (P.IsMaximal ∧ (q : Zb) ∈ P) ∨
    (P.IsMaximal ∧ (l : Zb) ∈ P)
  have Acase : ∀ P, A P → (P.IsMaximal ∧ (l : Zb) ∈ P) ∨ PrescribedPrimeDatum k Yf r P := fun P h => by
    rcases h with ⟨P₀, h, g, hg, rfl⟩ | h | h
    · exact .inr (pk.zd P₀ h g hg)
    · exact .inr (pk.qd P h.1 h.2)
    · exact .inl h
  have Amax : ∀ P, A P → P.IsMaximal := fun P h => (Acase P h).elim (·.1) (·.mx)
  have Aoff : ∀ P, A P → P.IsMaximal ∧ ¬ Off B P := fun P h => ⟨Amax P h, by
    rcases h with ⟨P₀, h, g, hg, rfl⟩ | h | h
    · exact fun o => o (sf P₀) (by simp only [B, Finset.mem_insert, Finset.mem_image]; exact .inr (.inr ⟨P₀, h, rfl⟩))
        (hs1 P₀ h) (nat_smul g (hs3 P₀ h))
    · exact fun o => o q (by simp [B]) pk.qp h.2
    · exact fun o => o l (by simp [B]) lp h.2⟩
  have Ainv : ∀ P, A P → ∀ g ∈ Gal F₀, A (g • P) := fun P h g hg => by
    have hg' : g ∈ Gal (kp k) := Gal_anti kF0 hg
    rcases h with ⟨P₀, h, g', hg'', rfl⟩ | h | h
    · exact .inl ⟨P₀, h, g * g', mul_mem hg' hg'', by rw [mul_smul]⟩
    · exact .inr (.inl ⟨WeilDeligneTheory.smul_max h.1 g, nat_smul g h.2⟩)
    · exact .inr (.inr ⟨WeilDeligneTheory.smul_max h.1 g, nat_smul g h.2⟩)
  have A0 : ∀ P, A P → (l : Zb) ∉ P → Dec P ≤ Gal F₀ := fun P h n =>
    dF0 P (Amax P h) (Aoff P h).2 n (((Acase P h).resolve_left fun c => n c.2).dec.trans hkl)
  have locK : ∀ P, A P → AutomorphyLiftingStatement.loc F₀ P ≤ Gal k := fun P h x hx => (Acase P h).elim
    (fun a => Gal_anti kL ((lF0 P a.1 a.2).le hx).2) fun d => d.dec hx.1
  have ineF0 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F₀ := fun P hP hl g hg => by
    have : g ∈ Dec P ⊓ Gal L := ⟨Ine_le_Dec P hg, uL P hP hl hg⟩
    rw [← lF0 P hP hl] at this
    exact this.2
  have uF1 : UnramIn l F₁ := fun P hP hl g hg => m1.2 ⟨uk P hP hl hg, ineF0 P hP hl hg⟩
  have hom1 : IsHom (Gal F₁) r := fun a ha c hc => res.fz.1 a (Gal_anti kF1 ha) c (Gal_anti kF1 hc)
  have fz1 : IsOpenKernelHom (Gal F₁) r := by
    obtain ⟨M, fM, hM⟩ := res.fz.2
    exact ⟨hom1, M, fM, fun g hg => hM g ⟨Gal_anti kF1 hg.1, hg.2⟩⟩
  have det1 : ∀ g ∈ Gal F₁, (r g).val.det = TotallyRealModularity.eb l g := fun g hg => res.det g (Gal_anti kF1 hg)
  obtain ⟨S', s1, s2, s3⟩ := AutomorphyLiftingStatement.reps fF1 A B Aoff
  obtain ⟨Pl, hPl, lPl⟩ := ex_over (l := l)
  obtain ⟨Q₀, φ₀, hQ₀, qQ₀, -⟩ := pk.qf
  have ql : q ≠ l := fun e => by
    have := pk.qb
    omega
  have e1 : ∃ P ∈ S', (l : Zb) ∈ P := by
    obtain ⟨P', h, g, hg, e⟩ := s3 Pl (.inr (.inr ⟨hPl, lPl⟩))
    refine ⟨P', h, ?_⟩
    have := nat_smul g⁻¹ lPl
    rwa [e, inv_smul_smul] at this
  have e2 : ∃ P ∈ S', (l : Zb) ∉ P := by
    obtain ⟨P', h, g, hg, e⟩ := s3 Q₀ (.inr (.inl ⟨hQ₀, qQ₀⟩))
    refine ⟨P', h, fun c => ?_⟩
    have := nat_smul g⁻¹ qQ₀
    rw [e, inv_smul_smul] at this
    exact cop_not (Amax _ (s1 _ h)) ((Nat.coprime_primes pk.qp lp).2 ql) this c
  have locL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc F₁ P ≤ Gal L := fun P hP hl x hx => by
    have : x ∈ AutomorphyLiftingStatement.loc F₀ P := ⟨hx.1, (m1.1 hx.2).2⟩
    rw [lF0 P hP hl] at this
    exact this.2
  obtain ⟨E, β, oE, a1, a3, bE, irr3, hE⟩ := hN F₁ r S' fF1 uF1 fz1 det1 s2 e1 e2 fun P hP => by
    have hA := s1 P hP
    refine ⟨Amax P hA, ?_⟩
    by_cases h : (l : Zb) ∈ P
    · exact .inl ⟨h, (locL P (Amax P hA) h).trans gLn, hNr P (Amax P hA) h F₁ kF1 fF1 (fun g hg => m1.2
        ⟨uk P (Amax P hA) h hg, ineF0 P (Amax P hA) h hg⟩) ((locL P (Amax P hA) h).trans gLr)⟩
    · have d := (Acase P hA).resolve_left fun c => h c.2
      have dF : Dec P ≤ Gal F₁ := fun x hx => m1.2 ⟨d.dec hx, A0 P hA h hx⟩
      obtain ⟨hu, hc⟩ := unram_and_centralizer_of_localCurveData pk.hB ht fF1 kF1 d dF
      obtain ⟨φ, a, hf, -, hA'⟩ := d.ex
      exact .inr ⟨d.off, dF, hu, hc, φ, a, hf, hA'⟩
  have seqA : ∀ T, A T → (∃ a, GoodAt F₁ E T a) ∧ SEq E β (AutomorphyLiftingStatement.loc F₁ T) r := fun T h => by
    obtain ⟨P', hP', g, hg, rfl⟩ := s3 T h
    obtain ⟨⟨a, ga⟩, sq⟩ := hE P' hP'
    exact ⟨EllipticTateModule.GoodReductionValuationRing.conj oE (Amax _ (s1 _ hP')) ga hg, seq_smul oE bE hom1 det1 hg sq⟩
  obtain ⟨h1, -, -, htf, h5⟩ := MoretBaillyTheory.tateModuleExistence_holds F₁ E oE
  obtain ⟨⟨e3, ρ3, hT3⟩, h6'⟩ := h5 3
  obtain ⟨β3, hβ3, hβ3E⟩ := tate_basis hT3 h1
  obtain ⟨hρhom, -, hρtf, -⟩ := h6' e3 ρ3 hT3
  have hmdz : IsOpenKernelHom (Gal F₁) (md ρ3) := ⟨ModularityOverCMFields.MoretBaillyTwistedModularLemmas.isHom_reduction hρhom, tf F₁ E 3, (htf 3 (by norm_num)).1,
    fun g hg => md_eq_one_of_dvd_sub_one₂ ρ3 g ((hρtf 1 g hg.1).1 (by rw [pow_one]; exact hg.2))⟩
  have d0 : ∀ g ∈ Gal F₁, ∀ M, Eqv E β 1 g M → M.det = (r g).val.det := fun g hg M hM => by
    obtain ⟨R, -, hRE, hRd⟩ := rep_of oE bE
    rw [eqv_unique bE.1 hM (hRE g hg), hRd g hg, det1 g hg]
  have d1 : ∀ g ∈ Gal F₁, ∀ M, Eqv E β3 1 g M → M.det = (md ρ3 g).val.det := fun g hg M hM => by
    rw [eqv_unique hβ3.1 hM (hβ3E g hg)]
  have irbl : Y.Irb F₁ E β := by
    obtain ⟨P, hP, φ, hφ, hns⟩ := pk.irr
    have hA : A P := .inl ⟨P, hP, 1, one_mem _, by simp⟩
    have dz : PrescribedPrimeDatum k Yf r P := by simpa using pk.zd P hP 1 (one_mem _)
    have nl := off_l dz.off
    have hφ1 : φ ∈ AutomorphyLiftingStatement.loc F₁ P := ⟨hφ, m1.2 ⟨dz.dec hφ, A0 P hA nl hφ⟩⟩
    obtain ⟨c, hc, hs⟩ := (seqA P hA).2
    exact irreducible_of_not_isSquare_disc hφ1.2 hc (hs φ hφ1) hns
  have oE₁ : IsEllipticCurveOver F₁ E₁ := ⟨fF1, zero_mem _, zero_mem _, zero_mem _, neg_mem (one_mem _), zero_mem _, by
    simp [E₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]⟩
  obtain ⟨S₀, t1, t2, t3⟩ := AutomorphyLiftingStatement.reps fF0 A B Aoff
  have l3 : l ≠ 3 := by omega
  have l2 : l ≠ 2 := by omega
  obtain ⟨N', A', hle, hTR, hOv, hloc, hα⟩ := hYq F₀ F₁ ![l, 3]
    (MoretBaillyTheory.AbsoluteGaloisTransfer.pr (T := fun n => Rep 2 (ZMod n)) r (md ρ3)) E E₁
    (MoretBaillyTheory.AbsoluteGaloisTransfer.pr (T := fun n => (Fin 2 → ZMod n) →+ Pt E) β β3) S₀
    ⟨t0, Q1, fun c hc => (cc1 c hc).2⟩
    ⟨fF1, MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of ⟨lp, l2⟩ ⟨Nat.prime_three, by norm_num⟩, l3, MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of fz1 hmdz⟩
    oE oE₁ a1 a3 rfl rfl (MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of ⟨bE, irbl⟩ ⟨hβ3, irr3 β3 hβ3⟩) (MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of d0 d1) t2
    (fun P hP => ⟨Amax P (t1 P hP), fun x hx => m1.2 ⟨locK P (t1 P hP) hx, hx.2⟩, .inl fun s hs =>
      ⟨(seqA _ (Ainv P (t1 P hP) s hs)).1, MoretBaillyTheory.AbsoluteGaloisTransfer.forall_fin_two_of (seqA _ (Ainv P (t1 P hP) s hs)).2
        ⟨1, Matrix.det_one, fun σ hσ => hβ3E σ ((inf_le_right : AutomorphyLiftingStatement.loc F₁ (s • P) ≤ Gal F₁) hσ)⟩⟩⟩)
  have eF : F₁ ⊔ N' = k ⊔ N' := by rw [hF₁, sup_assoc, sup_eq_right.2 hle]
  simp only [eF] at hOv hloc hα
  obtain ⟨cmF, kpF⟩ := hsup N' hTR (kF0.trans hle)
  have fullA : ∀ T, A T → AutomorphyLiftingStatement.loc F₀ T ≤ Gal N' ∧ ∃ a, GoodAt (k ⊔ N') A' T a := fun T h => by
    obtain ⟨P', hP', g, hg, rfl⟩ := t3 T h
    exact hloc P' hP' g hg
  have lF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc (k ⊔ N') P = Dec P ⊓ Gal L := fun P hP hl => by
    rw [← lF0 P hP hl]
    refine le_antisymm (fun x hx => ⟨hx.1, Gal_anti hle (mem_Gal_sup.1 hx.2).2⟩) fun x hx => ⟨hx.1, mem_Gal_sup.2
      ⟨locK P (.inr (.inr ⟨hP, hl⟩)) hx, (fullA P (.inr (.inr ⟨hP, hl⟩))).1 hx⟩⟩
  have iF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal (k ⊔ N') := fun P hP hl g hg =>
    mem_Gal_sup.2 ⟨uk P hP hl hg, (fullA P (.inr (.inr ⟨hP, hl⟩))).1 ⟨Ine_le_Dec P hg, ineF0 P hP hl hg⟩⟩
  have decF : ∀ T, A T → (l : Zb) ∉ T → Dec T ≤ Gal (k ⊔ N') := fun T h n x hx =>
    mem_Gal_sup.2 ⟨((Acase T h).resolve_left fun c => n c.2).dec hx, (fullA T h).1 ⟨hx, A0 T h n hx⟩⟩
  have α0 : ∃ α, IsTorsionBasis₂ A' l α ∧ ∀ σ ∈ Gal (k ⊔ N'), Eqv A' α 1 σ (r σ).val := hα 0
  have fF : FiniteDimensional ℚ ↥(k ⊔ N') := hOv.fd
  have Zl : ∀ P ∈ Z, ∀ g ∈ Gal (kp k), (A (g • P)) ∧ (l : Zb) ∉ g • P := fun P hP g hg =>
    ⟨.inl ⟨P, hP, g, hg, rfl⟩, off_l (pk.zd P hP g hg).off⟩
  refine ⟨k ⊔ N', A', le_sup_left, cmF, hOv, torIso_of MoretBaillyTheory.torsionBasisReduction_holds hOv (MoretBaillyTheory.tateModuleExistence_holds _ _ hOv).1 α0, iF,
    fun P hP hl => ⟨?_, (fullA P (.inr (.inr ⟨hP, hl⟩))).2⟩, fun P P' hP hP' h h' =>
      qq_eq_of_loc_eq_inf fF gL lp hP hP' h h' (iF P hP h) (iF P' hP' h') (lF P hP h) (lF P' hP' h'),
    ⟨fun P hP => ⟨pk.zm P hP, fun g hg => decF _ (Zl P hP g hg).1 (Zl P hP g hg).2⟩, pk.gen⟩,
    fun P hP => ⟨fun p hp c => ?_, fun g hg => (fullA _ (Zl P hP g hg).1).2⟩,
    fun P hP h => decF P (.inr (.inl ⟨hP, h⟩)) (off_l (pk.qd P hP h).off),
    fun P hP h => (fullA P (.inr (.inl ⟨hP, h⟩))).2⟩
  · show AutomorphyLiftingStatement.loc (kp (k ⊔ N')) P ≤ Gal (k ⊔ N')
    rw [kpF]
    exact fun x hx => mem_Gal_sup.2 ⟨locK P (.inr (.inr ⟨hP, hl⟩)) ⟨hx.1, Gal_anti hle hx.2⟩, hx.2⟩
  · by_cases e : p = sf P
    · have := hs2 P hP
      omega
    · exact (cop_not (pk.zm P hP) ((Nat.coprime_primes hp (hs1 P hP)).2 e) c (hs3 P hP)).elim

end ModularityOverCMFields.TotallyRealFieldChoice

namespace ModularityOverCMFields.U

theorem curveVOf : CurveVOf := by
  intro hLoc hGlob hT hSh hYq h21
  obtain ⟨C, hC⟩ := hT
  refine ⟨C + 6, fun l _ k X r σ b hl hk uk res flat fX gX reg => ?_⟩
  have h6 : 5 < l := by omega
  obtain ⟨t1, t2⟩ := hC l (by omega)
  obtain ⟨Y, Z, q, pk⟩ := ModularityOverCMFields.ConjugateLocalCurves.stage1 hLoc (b := b + 6 * l) (by omega) (by omega) hk res fX reg
    fun s hs => t1 k r s hk res hs
  obtain ⟨F, A, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ModularityOverCMFields.TotallyRealFieldChoice.stage2 hGlob hSh hYq h21 t2 (b₀ := b) h6 (by omega)
    (by omega) hk uk res flat pk
  exact ⟨F, A, Z, q, a1, a2, a3, a4, a5, a6, a7, a8, a9, pk.qp, by have := pk.qb; omega, a10, pk.qf, a11⟩

end ModularityOverCMFields.U

end
end
