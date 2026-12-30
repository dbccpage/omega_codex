import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.EulerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.GaussProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages
open scoped IntermediateField

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem mem_FF0_of_mem_gaussRationalFunctionField (S : gaussFieldSetting p CC) : ∀ a ∈ gaussRationalFunctionField S, a ∈ S.FF0 := by
  intro a ha
  have : a ∈ (S.FF0 : Set CC) := by rw [S.FF0_eq]; exact subset_closure ha
  exact this

theorem isClosed_FF0 (S : gaussFieldSetting p CC) : IsClosed (S.FF0 : Set CC) := by
  rw [S.FF0_eq]; exact isClosed_closure

theorem mem_FF_of_mem_FF0 (S : gaussFieldSetting p CC) : ∀ a ∈ S.FF0, a ∈ S.FF := by
  intro a ha; rw [S.FF_eq]; exact Subfield.subset_closure (Or.inl ha)

theorem mem_adjoin_x_of_mem_FF (S : gaussFieldSetting p CC) : ∀ a ∈ S.FF, a ∈ S.FF0⟮S.x⟯ := by
  intro a ha
  rw [S.FF_eq] at ha
  have hle : Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) ≤ (S.FF0⟮S.x⟯).toSubfield := by
    rw [Subfield.closure_le]
    rintro w (hw | hw)
    · exact IntermediateField.algebraMap_mem _ (⟨w, hw⟩ : S.FF0)
    · rw [Set.mem_singleton_iff.1 hw]; exact IntermediateField.mem_adjoin_simple_self _ _
  exact hle ha

theorem mem_FF_of_mem_adjoin_x (S : gaussFieldSetting p CC) : ∀ a ∈ S.FF0⟮S.x⟯, a ∈ S.FF := by
  intro a ha
  have ha' : a ∈ (S.FF0⟮S.x⟯).toSubfield := ha
  rw [IntermediateField.adjoin_toSubfield] at ha'
  have hle : Subfield.closure (Set.range (algebraMap S.FF0 CC) ∪ {S.x}) ≤ S.FF := by
    rw [Subfield.closure_le]
    rintro w (⟨k, rfl⟩ | hw)
    · exact mem_FF_of_mem_FF0 S _ k.2
    · rw [Set.mem_singleton_iff.1 hw, S.FF_eq]; exact Subfield.subset_closure (Or.inr rfl)
  exact hle ha'

theorem gaussRationalFunctionField_exists_eq_eval_div (S : gaussFieldSetting p CC) {a : CC} (ha : a ∈ gaussRationalFunctionField S) :
    ∃ P Q : MvPolynomial (Fin S.g) S.C', MvPolynomial.eval₂ S.C'.subtype S.y Q ≠ 0 ∧
      a = MvPolynomial.eval₂ S.C'.subtype S.y P / MvPolynomial.eval₂ S.C'.subtype S.y Q := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (Subfield.mem_closure_iff).1 ha
  have hle : Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤
      (MvPolynomial.eval₂Hom S.C'.subtype S.y).range := by
    rw [Subring.closure_le]
    rintro w (hw | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨w, hw⟩, by simp⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨P, rfl⟩ := hle hu
  obtain ⟨Q, rfl⟩ := hle hv
  by_cases hQ : MvPolynomial.eval₂Hom S.C'.subtype S.y Q = 0
  · exact ⟨0, 1, by simp, by rw [hQ]; simp⟩
  · exact ⟨P, Q, hQ, rfl⟩

theorem exists_constant_norm_eval_eq (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C')
    (hP : MvPolynomial.eval₂ S.C'.subtype S.y P ≠ 0) :
    ∃ c ∈ S.C', ‖MvPolynomial.eval₂ S.C'.subtype S.y P‖ = ‖c‖ := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.2 hP0)
    (fun m => ‖((P.coeff m : S.C') : CC)‖₊)
  refine ⟨((P.coeff e : S.C') : CC), (P.coeff e).2, ?_⟩
  rw [S.gauss P, mvPolynomialGaussNorm, he]
  rfl

theorem gaussRationalFunctionField_exists_norm_eq_constant (S : gaussFieldSetting p CC) {a : CC} (ha : a ∈ gaussRationalFunctionField S) (ha0 : a ≠ 0) :
    ∃ l ∈ S.C', ‖a‖ = ‖l‖ := by
  obtain ⟨P, Q, hQ, rfl⟩ := gaussRationalFunctionField_exists_eq_eval_div S ha
  have hP : MvPolynomial.eval₂ S.C'.subtype S.y P ≠ 0 := by
    intro h; rw [h, zero_div] at ha0; exact ha0 rfl
  obtain ⟨c1, hc1, h1⟩ := exists_constant_norm_eval_eq S P hP
  obtain ⟨c2, hc2, h2⟩ := exists_constant_norm_eval_eq S Q hQ
  exact ⟨c1 / c2, div_mem hc1 hc2, by rw [norm_div, norm_div, h1, h2]⟩

theorem exists_norm_eq_constant_of_mem_FF0 [IsUltrametricDist CC] (S : gaussFieldSetting p CC) {a : CC} (ha : a ∈ S.FF0)
    (ha0 : a ≠ 0) : ∃ l ∈ S.C', ‖a‖ = ‖l‖ := by
  have ha' : a ∈ closure (gaussRationalFunctionField S : Set CC) := by
    have : a ∈ (S.FF0 : Set CC) := ha
    rw [S.FF0_eq] at this; exact this
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1 ha' ‖a‖ (norm_pos_iff.2 ha0)
  rw [dist_eq_norm] at hab
  have hba : ‖b‖ = ‖a‖ := by
    have h1 : ‖b - a‖ ≠ ‖a‖ := by rw [norm_sub_rev]; exact hab.ne
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
    rw [sub_add_cancel, max_eq_right (by rw [norm_sub_rev]; exact hab.le)] at this
    exact this
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hba; exact ha0 (norm_eq_zero.1 hba.symm)
  obtain ⟨l, hl, hl'⟩ := gaussRationalFunctionField_exists_norm_eq_constant S hb hb0
  exact ⟨l, hl, hba ▸ hl'⟩

theorem exists_norm_eq_of_mem_adjoin_simple [IsUltrametricDist CC] [CompleteSpace CC] (K : Subfield CC)
    (hK : IsClosed (K : Set CC)) (hnt : ∃ k ∈ K, 1 < ‖k‖) (x : CC) (hx : IsIntegral K x)
    (C : Subfield CC) (hC : IsAlgClosed C) (hval : ∀ a ∈ K, a ≠ 0 → ∃ c ∈ C, ‖a‖ = ‖c‖) :
    ∀ w ∈ K⟮x⟯, w ≠ 0 → ∃ c ∈ C, ‖w‖ = ‖c‖ := by
  obtain ⟨k0, hk0, hk1⟩ := hnt
  let _ : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with non_trivial := ⟨⟨k0, hk0⟩, hk1⟩ }
  have : CompleteSpace K := hK.completeSpace_coe
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have := hC
  intro w hw hw0
  set w' : K⟮x⟯ := ⟨w, hw⟩
  have hint : IsIntegral K w' := Algebra.IsIntegral.isIntegral w'
  have hw'0 : w' ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  have h0 := minpoly.coeff_zero_ne_zero hint hw'0
  obtain ⟨c, hcC, hc⟩ := hval _ ((minpoly K w').coeff 0).2 (fun h => h0 (Subtype.ext h))
  have hn : 0 < (minpoly K w').natDegree := minpoly.natDegree_pos hint
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hcC⟩ : C) hn
  refine ⟨c', c'.2, ?_⟩
  let f : AbsoluteValue K⟮x⟯ ℝ :=
    { toFun := fun b => ‖(b : CC)‖
      map_mul' := fun a b => by simp
      nonneg' := fun a => norm_nonneg _
      eq_zero' := fun a => by simp
      add_le' := fun a b => by simpa using norm_add_le (a : CC) b }
  have hsn : spectralNorm K K⟮x⟯ w' = ‖(w' : CC)‖ :=
    (spectralNorm_unique_field_norm_ext (K := K) (L := K⟮x⟯) (f := f) (fun k => rfl) w').symm
  change ‖(w' : CC)‖ = _
  rw [← hsn, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := K⟮x⟯) w']
  change ‖(((minpoly K w').coeff 0 : K) : CC)‖ ^ _ = _
  rw [hc]
  have hcc : c = (c' : CC) ^ (minpoly K w').natDegree := by
    have := congrArg Subtype.val hc'
    simpa using this.symm
  rw [hcc, norm_pow, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']

theorem exists_monic_map_eq_F (S : gaussFieldSetting p CC) : ∃ FK : S.FF0[X], FK.map (algebraMap S.FF0 CC) = S.F ∧
    FK.natDegree = S.F.natDegree ∧ FK.Monic := by
  have hFl : S.F ∈ Polynomial.lifts S.FF0.subtype :=
    (lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (S.F_coeff j).1⟩, rfl⟩
  exact lifts_and_natDegree_eq_and_monic hFl S.F_monic

theorem exists_mem_FF0_one_lt_norm (S : gaussFieldSetting p CC) : ∃ k ∈ S.FF0, 1 < ‖k‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨((p : CC))⁻¹, inv_mem (natCast_mem _ p), ?_⟩
  rw [norm_inv, S.norm_p, inv_inv]; exact hp1

theorem valueGroupEqConstantsAt_holds [IsUltrametricDist CC] [CompleteSpace CC] (S : gaussFieldSetting p CC) :
    valueGroupEqConstantsAt S := by
  intro f hf hf0
  obtain ⟨FK, hmapF, -, hFKm⟩ := exists_monic_map_eq_F S
  have hxK : IsIntegral S.FF0 S.x := ⟨FK, hFKm, by rw [← eval_map, hmapF]; exact S.F_root⟩
  exact exists_norm_eq_of_mem_adjoin_simple S.FF0 (isClosed_FF0 S) (exists_mem_FF0_one_lt_norm S) S.x hxK S.C' S.C'_algClosed
    (fun a ha ha0 => exists_norm_eq_constant_of_mem_FF0 S ha ha0) f (mem_adjoin_x_of_mem_FF S f hf) hf0

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
