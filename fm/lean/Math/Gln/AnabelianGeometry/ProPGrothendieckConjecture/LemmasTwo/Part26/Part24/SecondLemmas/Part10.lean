import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (dm)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {H : Subgroup X.P} {s : X.P}
variable (X s) in
def elementAsConstantAlgEquiv : X.T.KK ≃ₐ[Qb p] X.T.KK := AlgEquiv.ofRingEquiv (f := X.T.af s) (X.T.lin.1 s)
theorem elementAsConstantAlgEquiv_pow_apply (j : ℕ) (a : X.T.KK) : (elementAsConstantAlgEquiv X s ^ j) a = X.T.af (s ^ j) a := by
  induction j generalizing a with
  | zero => rw [pow_zero, pow_zero, map_one]; rfl
  | succ j ih => rw [pow_succ, pow_succ, map_mul]; exact ih _
theorem o3_st (hs : s ∈ Subgroup.normalizer (H : Set X.P)) {a : X.T.KK} (h : a ∈ fx (Qb p) X.T.af H) : X.T.af s a ∈ fx (Qb p) X.T.af H := (tower_mem_fixedField_iff X.T _ _).2 fun d m => by
  have j : s⁻¹ * d * s ∈ H := (Subgroup.mem_normalizer_iff''.1 hs d).1 m
  rw [← af_mul_apply, show d * s = s * (s⁻¹ * d * s) by group, af_mul_apply, (tower_mem_fixedField_iff X.T _ _).1 h _ j]
theorem o3_lp {l : ℕ} (V : OpenNormalSubgroup X.P) (n : ¬ p ∣ V.toSubgroup.index) (le : V.toSubgroup ≤ H) (sl : s ^ l ∈ H) (ns : s ∉ H) : l ≠ p := by
  rintro rfl
  have := V.isNormal'
  exact n (Int.natCast_dvd_natCast.1 (prime_dvd_of_zpow_mem H s hp.1 sl ns _ (by rw [zpow_natCast]; exact le (V.toSubgroup.pow_index_mem s))))
theorem add_index_mul_genus_add_one_eq {l m i i' g : ℕ} (l0 : 0 < l) (ix : l * i' = i) (dim : l * m = (l - 1) * (i * g)) : m + (i' * g + 1) = i * g + 1 := by
  subst ix
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, (Nat.succ_pred_eq_of_pos l0).symm⟩
  rw [Nat.add_sub_cancel] at dim
  rw [Nat.eq_of_mul_eq_mul_left l0 (dim.trans (show l * ((l + 1) * i' * g) = (l + 1) * (l * (i' * g)) by ring))]
  ring
def lineReductionProperty (X : Fr p) (H : Subgroup X.P) (s : X.P) (l : ℕ) {k : Type} [Field k] (Y : CurvesPositiveChar.Fn k) (d : Derivation k Y.F Y.F) (r : X.T.KK → Y.F) (K : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k Y.F) (γ : Y.F ≃ₐ[k] Y.F) : Prop :=
  (∀ f, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l f → r (X.D f / f) ∈ CurvesPositiveChar.TraceZeroRegularForms K γ l ∩ CurvesPositiveChar.RegularLogarithmicForms d K ∧ (X.v (X.D f / f) < 1 ↔ CurvesPositiveChar.IsUnramifiedClassAt X.v (fx (Qb p) X.T.af H) f)) ∧
  (∀ n (f : Fin n → X.T.KK), (∀ i, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (f i) ∧ CurvesPositiveChar.IsUnramifiedClassAt X.v (fx (Qb p) X.T.af H) (f i)) → CurvesPositiveChar.IsIndependentFamily (fx (Qb p) X.T.af H) f → n ≤ dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l)) ∧
  (∀ f : Fin (2 * dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l)) → X.T.KK, (∀ i, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (f i)) → CurvesPositiveChar.IsIndependentFamily (fx (Qb p) X.T.af H) f →
    CurvesPositiveChar.TraceZeroRegularForms K γ l ⊆ Submodule.span k {m | ∃ f, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l f ∧ m = r (X.D f / f)} ∧
    ∃ e : Fin (dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l)) → X.T.KK, (∀ i, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (e i) ∧ CurvesPositiveChar.IsUnramifiedClassAt X.v (fx (Qb p) X.T.af H) (e i)) ∧ CurvesPositiveChar.IsIndependentFamily (fx (Qb p) X.T.af H) e) ∧
  (CurvesPositiveChar.TraceZeroRegularForms K γ l ⊆ Submodule.span k {m | ∃ f, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l f ∧ m = r (X.D f / f)} → ∀ (m : ℕ) (y : X.T.KK), CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af H) (p ^ (m + 1)) (y ^ p ^ (m + 1)) →
    ∏ j ∈ Finset.range l, (elementAsConstantAlgEquiv X s ^ j) y ∈ fx (Qb p) X.T.af H → (∀ δ : X.T.KK ≃ₐ[fx (Qb p) X.T.af H] X.T.KK, (∀ a, X.v a ≤ 1 → X.v (δ a - a) < 1) → δ (y ^ p) = y ^ p) →
    ∃ z, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (z ^ p) ∧ ∀ δ : X.T.KK ≃ₐ[fx (Qb p) X.T.af H] X.T.KK, (∀ a, X.v a ≤ 1 → X.v (δ a - a) < 1) → δ (y / z) = y / z)
theorem reduction_towerAction_pow_of_mem_decomposition (hs : s ∈ Subgroup.normalizer (H : Set X.P)) (sD : s ∈ X.DecompositionSet₂ X.v) {k : Type} [Field k] {Y : CurvesPositiveChar.Fn k} {r : X.T.KK → Y.F} {γ : Y.F ≃ₐ[k] Y.F}
    (hγ : ∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → γ (r a) = r (X.T.af s a)) (j : ℕ) {a : X.T.KK} (aL : a ∈ fx (Qb p) X.T.af H) (a1 : X.v a ≤ 1) :
    X.T.af (s ^ j) a ∈ fx (Qb p) X.T.af H ∧ X.v (X.T.af (s ^ j) a) ≤ 1 ∧ (γ ^ j) (r a) = r (X.T.af (s ^ j) a) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, map_one]; exact ⟨aL, a1, rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', af_mul_apply]
    exact ⟨o3_st hs ih.1, (sD _).trans_le ih.2.1, (congrArg γ ih.2.2).trans (hγ _ ih.1 ih.2.1)⟩
theorem o3_fix (hs : s ∈ Subgroup.normalizer (H : Set X.P)) (sD : s ∈ X.DecompositionSet₂ X.v) {l : ℕ} (lp : ¬ p ∣ l) (sl : s ^ l ∈ H) {k : Type} [Field k] {ρ : Qb p → k} {Y Z : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {r : X.T.KK → Y.F}
    {d' : Derivation k Z.F Z.F} {r' : X.T.KK → Z.F} (re : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx (Qb p) X.T.af H) ρ d r) (re' : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx (Qb p) X.T.af (subgroupGeneratedWithElement hs)) ρ d' r') {γ : Y.F ≃ₐ[k] Y.F}
    (hγ : ∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → γ (r a) = r (X.T.af s a)) {φ : Z.F →ₐ[k] Y.F} (hφ : ∀ a ∈ fx (Qb p) X.T.af (subgroupGeneratedWithElement hs), X.v a ≤ 1 → φ (r' a) = r a) (b : Y.F) : γ b = b ↔ b ∈ φ.range := by
  have na := X.gd.1
  constructor
  · intro e
    obtain ⟨a, aL, a1, rfl⟩ := re.2.2 b
    have sg := fun j => reduction_towerAction_pow_of_mem_decomposition hs sD hγ j aL a1
    have vl : X.v (l : X.T.KK) = 1 := ProPGrothendieck.MotivicMarkedExtensions.T1.Z.th_cop na hp.1 (T1.H.val_prime_pos_and_lt_one (Gs_v_x X).1).2 lp
    have l0 : (l : X.T.KK) ≠ 0 := fun q => by simp [q] at vl
    let A : ℕ → CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H) := fun j => ⟨X.T.af (s ^ j) a, (sg j).1, (sg j).2.1⟩
    let c : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H) := ⟨(l : X.T.KK)⁻¹, inv_mem (IntermediateField.natCast_mem _ l), by rw [map_inv₀, vl, inv_one]⟩
    have cl : c * (l : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)) = 1 := Subtype.ext (by
      show (l : X.T.KK)⁻¹ * ((l : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)) : X.T.KK) = 1
      rw [show ((l : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)) : X.T.KK) = l from map_natCast (CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)).subtype l, inv_mul_cancel₀ l0])
    have gj : ∀ j : ℕ, (γ ^ j) (r a) = r a := fun j => j.rec rfl fun j ih => by rw [pow_succ]; exact (congrArg _ e).trans ih
    have Ra : CurvesPositiveChar.absValueResidueHom na re (c * ∑ j ∈ Finset.range l, A j) = r a := by
      rw [map_mul, map_sum, Finset.sum_congr rfl fun j _ => show CurvesPositiveChar.absValueResidueHom na re (A j) = r a from (sg j).2.2.symm.trans (gj j), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, ← map_natCast (CurvesPositiveChar.absValueResidueHom na re), ← map_mul, cl, map_one, one_mul]
    have val : ((c * ∑ j ∈ Finset.range l, A j : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)) : X.T.KK) = (l : X.T.KK)⁻¹ * ∑ j ∈ Finset.range l, X.T.af (s ^ j) a := by
      show (l : X.T.KK)⁻¹ * ((∑ j ∈ Finset.range l, A j : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)) : X.T.KK) = _
      rw [show ((∑ j ∈ Finset.range l, A j : CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)) : X.T.KK) = _ from map_sum (CurvesPositiveChar.absValueIntegerSubring X.v na (fx (Qb p) X.T.af H)).subtype _ _]; rfl
    have fs : X.T.af s ((l : X.T.KK)⁻¹ * ∑ j ∈ Finset.range l, X.T.af (s ^ j) a) = (l : X.T.KK)⁻¹ * ∑ j ∈ Finset.range l, X.T.af (s ^ j) a := by
      rw [map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 := Finset.sum_range_succ' (fun j => X.T.af (s ^ j) a) l
      rw [Finset.sum_range_succ, (tower_mem_fixedField_iff X.T _ _).1 aL _ sl, pow_zero, map_one] at h1
      rw [add_right_cancel h1]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', af_mul_apply]
    have mL' : (l : X.T.KK)⁻¹ * ∑ j ∈ Finset.range l, X.T.af (s ^ j) a ∈ fx (Qb p) X.T.af (subgroupGeneratedWithElement hs) := (tower_mem_fixedField_iff X.T _ _).2 fun x hx => by
      obtain ⟨d, n, rfl⟩ := (o3_mem hs).1 hx
      have st : s ^ n ∈ (MulAction.stabilizer (RingAut X.T.KK) ((l : X.T.KK)⁻¹ * ∑ j ∈ Finset.range l, X.T.af (s ^ j) a)).comap X.T.af := Subgroup.zpow_mem _ fs n
      rw [af_mul_apply, show X.T.af (s ^ n) _ = _ from st]
      exact (tower_mem_fixedField_iff X.T _ _).1 (val ▸ (c * ∑ j ∈ Finset.range l, A j).2.1) d d.2
    exact ⟨r' _, (hφ _ mL' (val ▸ (c * ∑ j ∈ Finset.range l, A j).2.2)).trans ((congrArg r val.symm).trans Ra)⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, aL, a1, rfl⟩ := re'.2.2 z
    have aH : a ∈ fx (Qb p) X.T.af H := (tower_mem_fixedField_iff X.T _ _).2 fun d m => (tower_mem_fixedField_iff X.T _ _).1 aL d (o3_le hs m)
    show γ (φ (r' a)) = φ (r' a)
    rw [hφ a aL a1, hγ a aH a1, (tower_mem_fixedField_iff X.T _ _).1 aL s (o3_s hs)]
theorem o3_set (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hS : CurvesPositiveChar.HS) (rd : CurvesPositiveChar.ReductionDivisorsAndGenus) (op : CurvesPositiveChar.NewOrdinaryPart) (o2 : O2) {ζ : Qb p} (V : OpenNormalSubgroup X.P) (z : IsPrimitiveRoot ζ p) (n : ¬ p ∣ V.toSubgroup.index)
    {k : Type} [Field k] {ρ : Qb p → k} (hρ : CurvesPositiveChar.IsConstantResidueMap ρ) (le : V.toSubgroup ≤ H) {l : ℕ} (hl : l.Prime) (sD : s ∈ X.DecompositionSet₂ X.v) (hs : s ∈ Subgroup.normalizer (H : Set X.P)) (ns : s ∉ H) (sl : s ^ l ∈ H)
    {Y : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {r : X.T.KK → Y.F} {K : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k Y.F} (re : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx (Qb p) X.T.af H) ρ d r) (kn : CurvesPositiveChar.IsDivisorOfDualForm d K) {γ : Y.F ≃ₐ[k] Y.F}
    (hγ : ∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → γ (r a) = r (X.T.af s a)) (ex : ∀ a, d a ∈ CurvesPositiveChar.TraceZeroRegularForms K γ l → d a = 0) (dim : l * dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l) = (l - 1) * (H.index * (X.g - 1))) :
    dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l) + ((subgroupGeneratedWithElement hs).index * (X.g - 1) + 1) = H.index * (X.g - 1) + 1 ∧ lineReductionProperty X H s l Y d r K γ := by
  have oH := Subgroup.isOpen_mono le V.isOpen
  have oH' := Subgroup.isOpen_mono (o3_le hs) oH
  obtain ⟨-, tl⟩ := tl p X ζ V z n
  obtain ⟨gd, -⟩ := tl H le
  obtain ⟨gd', -⟩ := tl (subgroupGeneratedWithElement hs) (le.trans (o3_le hs))
  obtain ⟨-, -, gn, ga, -⟩ := km p X ⟨H, oH⟩ _ rfl
  obtain ⟨-, -, gn', ga', -⟩ := km p X ⟨subgroupGeneratedWithElement hs, oH'⟩ _ rfl
  obtain ⟨ac, cp, -⟩ := (rc p).2 k ρ hρ
  obtain ⟨na, vc, Dx, -⟩ := X.gd
  have lp := o3_lp V n le sl ns
  have npl : ¬ p ∣ l := fun q => lp ((Nat.prime_dvd_prime_iff_eq hp.1 hl).1 q).symm
  obtain ⟨Z, d', r', re'⟩ := rf p _ X.v X.D (fx (Qb p) X.T.af (subgroupGeneratedWithElement hs)) X.odd na vc _ X.x gn' Dx gd'.1 k ρ hρ
  have x1 := gd'.1.1
  have dx' : d' (r' X.x) = 1 := by rw [(re'.1 _ x1.1 _ x1.1 x1.2.1 x1.2.1).2.2.2, Dx]; exact (CurvesPositiveChar.absValueResidueHom na re').map_one
  obtain ⟨K', kn'⟩ := (hS p k Z d' _ dx').2.1
  have isG := (rd p _ X.v X.D _ X.odd na vc _ X.x gn' ga' Dx gd' k ρ Z d' r' K' hρ re' kn').1
  obtain ⟨φ, hφ⟩ := CurvesPositiveChar.exists_algHom_residueField_induced na vc hρ re' re (RingHom.id _) (fun a h => ⟨(tower_mem_fixedField_iff X.T _ _).2 fun d m => (tower_mem_fixedField_iff X.T _ _).1 h d (o3_le hs m), rfl⟩) fun _ => rfl
  have de := add_index_mul_genus_add_one_eq hl.pos (by rw [← relIndex_subgroupGeneratedWithElement hs hl sl ns]; exact Subgroup.relIndex_mul_index (o3_le hs)) dim
  have σx : elementAsConstantAlgEquiv X s X.x = X.x := (tower_mem_fixedField_iff X.T _ _).1 x1.1 s (o3_s hs)
  have roots : ∀ f, CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af H) p f → ∃ y, y ^ p = f := fun f h => (((ly p X ⟨H, oH⟩ p _ hp.1.ne_zero rfl).2.2.2.1 f).1 h).2.2
  have sl' : ∀ a ∈ fx (Qb p) X.T.af H, (elementAsConstantAlgEquiv X s ^ l) a = a := fun a h => (elementAsConstantAlgEquiv_pow_apply l a).trans ((tower_mem_fixedField_iff X.T _ _).1 h _ sl)
  obtain ⟨q1, q2, q3⟩ := op p _ X.v X.D (fx (Qb p) X.T.af H) X.odd na vc _ X.x gn ga Dx gd k ρ Y d r K hρ re kn (elementAsConstantAlgEquiv X s) γ l _ _ Z φ isG (o3_fix hs sD npl sl re re' hγ hφ) de npl σx
    (fun a h => ⟨o3_st hs h, sD a, sl' a h, hγ a h⟩) roots rfl ex
  exact ⟨de, q1, q2, q3, fun sp m y du nm ir => o2 p _ X.v X.D (fx (Qb p) X.T.af H) X.odd na vc _ X.x gn ga Dx gd k ρ Y d r K hρ re kn (elementAsConstantAlgEquiv X s) γ l m _ _ y σx sD
    (fun a h => ⟨o3_st hs h, sl' a h, hγ a h⟩) roots rfl ex sp rfl du nm ir⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
