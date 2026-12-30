import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.CommutingKernels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootOrbits.SaturatedImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.TorsionFreeLayer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.RootDifferences
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C ProPGrothendieck.SO.F Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
theorem exists_mem_mul_conj_pow_eq {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {κ : MulAut Y.Q} {U : Subgroup Y.Q} (e : IsOpenInvariant κ U) {c} (m : c ∈ U) (a : ℕ) : ∃ d ∈ U, (κ * conj c) ^ a = κ ^ a * conj d := a.rec ⟨1, one_mem U, by simp⟩ fun a ⟨d, n, o⟩ =>
  ⟨κ⁻¹ d * c, mul_mem ((e.inv.2 d).2 n) m, by rw [pow_succ, o, pow_succ, map_mul, mul_assoc, mul_assoc, ← mul_assoc κ, mul_conj_eq_conj_mul κ (κ⁻¹ d), MulAut.apply_inv_self, mul_assoc]⟩
theorem rootsMovedToRoots_of_rootTower (tx : RootTowerProperties) : RootsMovedToRoots := by
  rintro p _ Y τ s q₀ u₀ a b c d k bk O σ Γ u π dp - ⟨⟨n, n0, g, -, eu⟩, ku, un, ⟨m, -, eσ, -, η, mη, eη, υ, cυ, υ1, e⟩, hπ, sπ, -, I, pa, md⟩
  obtain ⟨tw, -, ks, -⟩ := tx p Y τ s q₀ u₀ a b c d k bk
  have bn := fun U o y => mem_saturated_image_iff_log_kernel_forms_vanish a b c d (U := U) o (y := y)
  replace a := a.2.2.2.2
  replace bk := fun U o l h => (bk.2.2.2 U o l h).1
  generalize τ (ofAdd 1) = t at *
  generalize ImageRootWeightZeroSubgroup t s = X at *
  have oV := SO.U.t0_op (X := X) dp.1
  have lo : ∀ i, FrattiniTowerStep X O i ≤ O := fun i => antitone_nat_of_succ_le frattiniTowerStep_succ_le i.zero_le
  have hV : ∀ i, FrattiniTowerIntersection X O ≤ FrattiniTowerStep X O i := iInf_le _
  have ke : ∀ i, IsOpenInvariant u (FrattiniTowerStep X O i) := fun i => ⟨oV i, fun y => ⟨fun m => inv_mem_iff.1 ((mul_mem_cancel_left m).1 (hV i ((ku.2 y).2 ((ku.2 y).1.1 (lo i m))))), fun m => (mul_mem_cancel_right (inv_mem m)).1 (hV i ((ku.2 y).2 (lo i m)))⟩⟩
  have ch : ∀ i l, IsZeroExtendedHom (FrattiniTowerStep X O i) l → (lg t l = 0 ↔ pb u l = l) ∧ ((pb u - 1) ^ (k + 1)) l = 0 := fun i => by
    obtain ⟨N, hN⟩ := un i
    obtain ⟨M, M0, e, y, yU, hM⟩ := t1_P (oV i) c.1 n g one_ne_zero
    rw [pow_one, ← eu] at hM
    have e0 : (e : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun z => a (n * M) (mul_ne_zero n0 M0) (by
      obtain ⟨w', o⟩ := t1_c1 (t ^ n) ((t ^ n) g) M
      rw [← mul_conj_eq_conj_mul, ← eu, hM, z, pow_zero, one_mul, ← pow_mul] at o
      exact ⟨w'⁻¹ * y, by rw [map_mul, o, map_inv, inv_mul_cancel_left]⟩)
    have f : ∀ l, IsZeroExtendedHom (FrattiniTowerStep X O i) l → lg t l = (((e : ℂ_[p])⁻¹ * M) • N) l := fun l h => by
      rw [LinearMap.smul_apply, mul_smul, Nat.cast_smul_eq_nsmul, ← SO.P.log_pow_form_eq_smul hN M h, eq_inv_smul_iff₀ e0, eq_comm]
      obtain ⟨C, le, cr⟩ := exists_cr_le_of_isOpen (oV i)
      refine funext fun x => Filter.Tendsto.limUnder_eq ((((tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero c cr 2).choose_spec l (VirtuallySolubleAction.logarithmCondition_mono (VirtuallySolubleAction.matrixLog_ho h) le le_rfl)).2.1 e x).congr fun j => ?_)
      obtain ⟨z, o, w⟩ := exists_mem_mul_conj_pow_eq ((ke i).pow M) (inv_mem yU) (p ^ j)
      rw [eq_mul_inv_of_mul_eq hM.symm, ← map_inv, w]
      exact congrArg (fun a => _ * (a - _)) (congrFun (form_comp_conj (isForm_comp_of_isOpenInvariant h (continuous_coe_pow (continuous_coe_pow ku.1 M) _) (((ke i).pow M).pow _)) o) x)
    have f1 : ∀ l, IsZeroExtendedHom (FrattiniTowerStep X O i) l → (lg t l = 0 ↔ pb u l = l) := fun l h => by
      rw [f l h, LinearMap.smul_apply, smul_eq_zero_iff_right (mul_ne_zero (inv_ne_zero e0) (Nat.cast_ne_zero.2 M0))]
      refine ⟨fun z => funext (form_apply_eq_of_log_eq_zero ⟨N, hN⟩ h (by simpa [z] using SO.P.log_pow_form_eq_smul hN 1 h)), fun z => ?_⟩
      obtain ⟨_, -, rfl⟩ := hN
      simp [pow_succ, z]
    refine fun l h => ⟨f1 l h, (pow_ker_le_pow_ker_of_commute (N := ((e : ℂ_[p])⁻¹ * M) • N) (hN.choose_spec.2 ▸ (Commute.sum_left _ _ _ fun _ _ => ((Commute.refl _).pow_left _).smul_left _).smul_left _) (formsOnSubgroup _) (fun z o => ⟨f z o ▸ log_form_isForm c (oV i) o,
      sub_mem (t1_st ku.1 (ke i) z o) o, fun w => sub_eq_zero.2 ((f1 z o).1 ((f z o).trans w))⟩) _ l h).2 (Eq.trans ?_ (bk _ (oV i) l h))⟩
    induction k + 1 generalizing l with
    | zero => rfl
    | succ j o => rw [pow_succ, Module.End.mul_apply, ← f l h, o _ (log_form_isForm c (oV i) h)]; rfl
  have p1 : π 1 = 0 := by simpa using hπ.2 1 (one_mem _) 1 (one_mem _)
  refine ⟨fun x ⟨xH, xr⟩ => ?_, fun x xH x' xH' E => ?_⟩
  · have cs := continuous_coe_pow b.1 m
    have kS : ∀ i, IsOpenInvariant (s ^ m) (FrattiniTowerStep X O i) := fun i => preserves_of_map_eq (oV i) (t0_mp dp.1 cs (preservesSubgroupFamily_pow b.1 ks m) (le_antisymm (by rintro _ ⟨y, o, rfl⟩; exact Set.mem_of_eq_of_mem (eσ ⟨y, o⟩).symm (σ _).2)
      fun y o => ⟨_, (σ⁻¹ ⟨y, o⟩).2, (eσ _).symm.trans (by simp)⟩) i)
    have sH : (s ^ m) x ∈ FrattiniTowerIntersection X O := Subgroup.mem_iInf.2 fun i => ((kS i).2 x).2 (hV i xH)
    have : MeasureValuedCocycles.Pf Y.Q := {}
    obtain ⟨Z, z1⟩ := ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 _ Y.pro ((s ^ m) x * η)).exists
    have zH : ∀ z, Z z ∈ FrattiniTowerIntersection X O := fun z => Subgroup.mem_iInf.2 fun i => OrbifoldSurfaceGroup.padicHom_mem_of_isClosed_of_one_mem Z _ ((FrattiniTowerStep X O i).isClosed_of_isOpen (oV i)) (z1 ▸ hV i (mul_mem sH mη)) z.toAdd
    have ln : ∀ {A : Type} [AddCommGroup A] [TopologicalSpace A] [T2Space A] (φ : Y.Q → A) (F : ℤ_[p] →+ A), AbsoluteGrothendieck.SurfaceGroupFreeCover.IsContinuousHomOn (FrattiniTowerIntersection X O) φ → Continuous F → F 1 = φ (Z (ofAdd Γ.q⁻¹.1)) → φ ((s ^ m) x) + φ η = F Γ.q := fun {A} _ _ t2 φ F h cF o => by
      have : T2Space (Multiplicative A) := t2
      have := VirtuallySolubleAction.map_ofAdd_mul_eq_of_eq (f := .mk' (fun z => ofAdd (φ (Z z))) fun y z => by rw [map_mul, h.2 _ (zH y) _ (zH z)]; rfl) (g := F.toMultiplicative) (b := 1) (continuous_ofAdd.comp (h.1.comp_continuous Z.continuous zH)) cF (congrArg ofAdd o.symm) Γ.q.1
      rw [Units.mul_inv, mul_one, MonoidHom.mk'_apply, z1, h.2 _ sH _ mη] at this
      exact this
    refine ⟨_, ⟨zH (ofAdd Γ.q⁻¹.1), fun i r y R ne => ?_⟩, by
      rw [FloorPairingModule.PowerKillsAffineDifference, (md ⟨x, lo 0 (hV 0 xH)⟩ xH).2.1, eσ, ← eη, ln π (LinearMap.toSpanSingleton ℤ_[p] _ _).toAddMonoidHom hπ (continuous_id.smul continuous_const) (one_smul _ _)]
      exact (congrArg _ (sub_self _)).trans (map_zero _)⟩
    obtain ⟨j, o⟩ := xr i r y R ne
    have sB : ∀ w ∈ saturatedLogImage X O t i, (s ^ m) w ∈ saturatedLogImage X O t i := fun w o => (bn _ (oV i) _).2 ⟨((kS i).2 w).2 ((bn _ (oV i) _).1 o).1, fun l h z => ((bn _ (oV i) _).1 o).2 _ (isForm_comp_of_isOpenInvariant h cs (kS i)) ((ch i _ (isForm_comp_of_isOpenInvariant h cs (kS i))).1.2 (funext fun y => by
      refine (congrArg l (DFunLike.congr_fun e y)).trans ((congrFun (form_comp_conj h (hV i mη)) _).trans (PadicInt.denseRange_natCast.induction_on (p := fun z => l (υ (ofAdd z) _) = l _) _
        (isClosed_eq (h.1.comp (cυ.comp (continuous_ofAdd.prodMk continuous_const))) continuous_const) fun a => ?_))
      rw [← nsmul_one, ofAdd_nsmul, map_pow, υ1]
      exact congrFun (show pb (u ^ a) l = l by simpa [pullback_pow₂] using pow_apply_of_eigenvector₃ (pb u) (a := 1) (by simpa using (ch i l h).1.1 z) a) _))⟩
    obtain ⟨i', w⟩ := permutes_roots_up_to_factor (oV i) rk_st ne cυ υ1 cs (kS i) sB (hV i mη) (mul_inv_eq_of_eq_mul e) ⟨ku.1, fun y => ⟨(ke i).2 y, fun o => (bn _ (oV i) _).2 ⟨hV i ((ku.2 y).2 (lo i o)), fun l h z => by
      rw [h.2.2 _ (((ke i).2 y).2 o) _ (inv_mem o), form_apply_inv h o]; exact add_neg_eq_zero.2 (congrFun ((ch i l h).1.1 z) y)⟩⟩⟩ R j
    refine ⟨i', (rk_st _).2 ⟨mul_mem (y i').2 (hV i (zH _)), fun l h z => mul_left_cancel₀ ((map_ne_zero_iff _ zC_injective).2 Γ.q.ne_zero) ?_⟩⟩
    have v := z _ (sB _ o)
    rw [map_mul, h.2.2 _ (((kS i).2 _).2 (y j).2) _ (hV i sH), w l h z] at v
    have := ln l ((AddMonoidHom.mulRight _).comp (zC p).toAddMonoidHom) ⟨h.1.continuousOn, fun a o b o' => h.2.2 a (hV i o) b (hV i o')⟩ (SurfaceActionWeightCriterion.continuous_zC.mul continuous_const) ((congrArg (· * _) (map_one (zC p))).trans (one_mul _))
    rw [h.2.2 _ (y i').2 _ (hV i (zH _))]
    change _ = zC p Γ.q * l _ at this
    linear_combination v - this
  have it : ∀ j : ℕ, ∀ w ∈ FrattiniTowerIntersection X O, ∃ v ∈ FrattiniTowerIntersection X O, (Γ.D ^ j) (π w) = π v ∧ ∀ i l, IsZeroExtendedHom (FrattiniTowerStep X O i) l → l v = ((pb u - 1) ^ j) l w := Nat.rec (fun w o => ⟨w, o, rfl, fun _ _ _ => rfl⟩) fun j ih w o => by
    obtain ⟨v, o, a, b⟩ := ih w o
    have uv := (ku.2 v).2 (lo 0 (hV 0 o))
    refine ⟨_, uv, by
      have := hπ.2 _ uv v o
      rw [inv_mul_cancel_right, ← (md ⟨v, lo 0 (hV 0 o)⟩ o).1, add_comm] at this
      rw [pow_succ', Module.End.mul_apply, a, add_right_cancel this], fun i l h => ?_⟩
    rw [pow_succ, Module.End.mul_apply, ← b i ((pb u - 1) l) ((formsOnSubgroup _).sub_mem (t1_st ku.1 (ke i) l h) h), h.2.2 _ (((ke i).2 v).2 (hV i o)) _ (inv_mem (hV i o)), form_apply_inv h (hV i o), ← sub_eq_add_neg]; rfl
  obtain ⟨v, o, a, b⟩ := it k _ (mul_mem (inv_mem xH') xH)
  rw [sub_eq_of_eq_add' (mul_inv_cancel_left x' x ▸ hπ.2 _ xH' _ (mul_mem (inv_mem xH') xH) :), a]
  refine Γ.iv.2.2 _ fun i => LinearMap.ext fun y => ?_
  obtain ⟨y, n, rfl⟩ := sπ.ge (Set.mem_univ y)
  have h := isForm_padicComplex_comp (((pa _ (oV i)).1 _).2 ⟨y, hV i n, rfl⟩)
  have h' := t1_in _ (t1_st ku.1 (ke i)) k _ h
  rw [((md ⟨y, lo 0 (hV 0 n)⟩ n).2.2 ⟨v, lo 0 (hV 0 o)⟩).2 o i, (pa _ (oV i)).2.1]
  exact neg_eq_zero.2 ((map_eq_zero_iff _ zC_injective).1 ((b i _ h).trans (((bn _ (oV i) _).1 (by simpa using inv_mem (E i))).2 _ h' ((ch i _ h').1.2 (sub_eq_zero.1 (pow_succ' (pb u - 1) k ▸ (ch i _ h).2 :))))))
end ProPGrothendieck.SO.A.B
