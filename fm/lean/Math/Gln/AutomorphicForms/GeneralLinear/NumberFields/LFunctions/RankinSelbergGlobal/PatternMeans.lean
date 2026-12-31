import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PatternGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Defs

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs.Patterns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top GeneralLinearForms.Growth.RootExchange₄

def pt (m j a b : ℕ) : Prop := m ≤ a ∧ a < b ∨ b < m ∧ m ≤ a ∧ a < j ∨ a < m ∧ j < b
variable {n m j : ℕ}
theorem isEntryPattern_pattern (h : m ≤ j) : IsEntryPattern (pt m j) := ⟨fun _ _ _ => by unfold pt; omega, fun a => if a < m then j else a, fun _ _ => by simp only [pt]; split_ifs <;> omega⟩

section
variable {R : Type} [CommRing R] {w u : GL (Fin (n + 1)) R}
theorem zs_iff_mem_patternGroup : IsUnipotentTrivialColumns₂ (m + 1) u ↔ u ∈ grp R _ (pt m m) := by
  refine ⟨fun h => to_grp fun a b c => ?_, fun h => ?_⟩
  · rw [Matrix.sub_apply, one_apply, sub_eq_zero]
    by_cases e : b ≤ a
    · exact h.1 a b e
    · rw [h.2 a b (by unfold pt at c; omega) (by omega), if_neg (by omega)]
  · have := fun a b c => (sub_eq_zero.1 ((isEntryPattern_pattern le_rfl).mem h a b c)).trans one_apply
    exact ⟨fun a b c => this a b (by unfold pt; omega), fun a b c d => (this a b (by unfold pt; omega)).trans (if_neg d)⟩
def flip (m : ℕ) (i : Fin (n + 1)) : Fin (n + 1) := ⟨if i.val < m then i else n + m - i, by split_ifs <;> omega⟩
theorem flip_flip (i : Fin (n + 1)) : flip m (flip m i) = i := Fin.ext (by simp only [flip]; split_ifs <;> omega)
theorem weyl_ap (i k : Fin (n + 1)) : partialLongWeylElement R _ m i k = if k = flip m i then 1 else 0 :=
  if_congr (by simp only [flip, Fin.ext_iff]; split_ifs <;> omega) rfl rfl
theorem weyl_ap' (i k : Fin (n + 1)) : partialLongWeylElement R _ m i k = if i = flip m k then 1 else 0 :=
  if_congr (by simp only [flip, Fin.ext_iff]; split_ifs <;> omega) rfl rfl
theorem partialLongWeylElement_conj_apply (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i k) : (partialLongWeylElement R (n + 1) m * X * partialLongWeylElement R (n + 1) m) i k = X (flip m i) (flip m k) := by
  rw [mul_apply]; simp only [weyl_ap' _ k]; simp [mul_apply, weyl_ap i]
theorem tmul (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := Units.ext (transpose_mul h.inv g.inv)
variable (hw : w.val = partialLongWeylElement R _ m)
include hw
theorem ww : w * w = 1 := Units.ext (Matrix.ext fun i k => by
  rw [Units.val_mul, hw, ← mul_one (partialLongWeylElement R _ m), mul_assoc, one_mul, ← mul_assoc, mul_one, mul_apply]
  simp only [weyl_ap' _ k]; simp [weyl_ap, one_apply, (Function.LeftInverse.injective flip_flip).eq_iff, eq_comm])
theorem tw : transposeInverse₃ w = w := Units.ext (Matrix.ext fun i k => by
  show w⁻¹.val k i = _
  rw [inv_eq_of_mul_eq_one_right (ww hw), hw, weyl_ap, weyl_ap'])
theorem dual_ap (i k) : ((w * transposeInverse₃ u * w).val - 1) i k = (u⁻¹.val - 1) (flip m k) (flip m i) := by
  simp only [Matrix.sub_apply, Units.val_mul, hw, partialLongWeylElement_conj_apply, one_apply, (Function.LeftInverse.injective flip_flip).eq_iff, eq_comm]; rfl
theorem dual_mem {E E'} (p : IsEntryPattern E) (h : ∀ a b : Fin (n + 1), E (flip m b) (flip m a) → E' a b) (hu : u ∈ grp R _ E) : w * transposeInverse₃ u * w ∈ grp R _ E' :=
  to_grp fun a b c => (dual_ap hw a b).trans (p.mem (inv_mem hu) _ _ fun d => c (h a b d))
theorem dual_sup (h : m ≤ j) (hu : u ∈ grp R _ (pt m j)) : sup m (w * transposeInverse₃ u * w) = -sup m u := by
  have := (isEntryPattern_pattern h).sup_mul (m := m) (fun _ _ => by unfold pt; omega) (inv_mem hu) hu
  rw [inv_mul_cancel, sup_eq, Units.val_one, sub_self] at this
  simp only [Matrix.zero_apply, ite_self, Finset.sum_const_zero] at this
  rw [← eq_neg_of_add_eq_zero_left this.symm, sup_eq, sup_eq, Finset.sum_comm]
  have b := Function.Involutive.bijective (flip_flip (m := m) (n := n))
  refine Fintype.sum_bijective _ b _ _ fun x => Fintype.sum_bijective _ b _ _ fun y => if_congr ?_ (dual_ap hw _ _) rfl
  simp only [flip]; split_ifs <;> omega
end

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]
def chi (c : k) (m : ℕ) (u : G k n) : ℂ := psi (algebraMap k _ c * sup m u)
omit [AdeleTopologyProperties k] in
theorem isUnitaryCharacterOn_patternGroup (c : k) (h : m ≤ j) : IsUnitaryCharacterOn₂ (grp _ n (pt m j)) (chi c m) := by
  have P := adelic_analysis_additive_character k
  refine ⟨P.2.2.1.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)), fun _ => P.2.1 _, fun u a v b => ?_⟩
  · split_ifs
    exacts [Units.continuous_val.matrix_elem a b, continuous_const]
  · rw [chi, (isEntryPattern_pattern h).sup_mul (fun _ _ => by unfold pt; omega) a b, mul_add, P.1]; rfl
omit [AdeleTopologyProperties k] in
theorem chi_rat (c : k) (γ : GL (Fin n) k) : chi c m (rat γ) = 1 := by
  rw [chi, rat, (((reductionTheory_matrix_holds k n).map _ (algebraMap k (Ad k))).2.2.2 γ).2.1, ← map_mul, (adelic_analysis_additive_character k).2.2.2.1]
omit [AdeleTopologyProperties k] in
theorem chi_one {D Z} (e : IsSquareZeroPattern D) (s : HasEntriesSupportedIn D Z) (o : ∀ c, m ≤ c → ¬D c (c + 1)) : chi 1 m (el Z : G k n) = 1 := by
  rw [chi, superdiagonalSum_patternElement_eq_zero e s o, mul_zero, ← map_zero (algebraMap k (Ad k)), (adelic_analysis_additive_character k).2.2.2.1]
theorem co_mean (c : k) (φ : AdelicBoundedContinuous k (n + 1)) : Mean (grp _ _ (pt m m)) (chi c m) φ (co c m φ) := by
  suffices ∀ i ≤ n - m, Mean (grp _ _ (pt m m)) (chi c m) φ (coF c φ i) from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact .refl (isUnitaryCharacterOn_patternGroup c le_rfl)
  | succ i ih =>
    have C := fun x => (reductionTheory_matrix_holds (Ad k) (n + 1)).col (n - i) x x
    refine (ih (by omega)).trans (isUnitaryCharacterOn_patternGroup c le_rfl) ⟨cube _ (FourierCoefficientOneStep.cont_col (n - i)), fun x => zs_iff_mem_patternGroup.1 ⟨(C x).1.1, fun a b e => (C x).1.2 a b (by omega)⟩, funext fun g => ?_⟩
    simp only [cube_app, chi, (C _).2.2, if_pos (show m < n - i ∧ n - i < n + 1 by omega)]
    rfl
theorem co_eqv (c : k) {φ : AdelicBoundedContinuous k (n + 1)} (i : IsInvariantRationalUnipotentFromRow (n + 1) φ) : Eqv (grp _ _ (pt m m)) (chi c m) (co c m φ) := fun u hu g =>
  (s_Rw_St_co2 k _ c φ i m).2.1 u g (zs_iff_mem_patternGroup.2 hu)
theorem dual (h : m ≤ n) {w : GL (Fin (n + 1)) k} (hw : w.val = partialLongWeylElement k _ m) {φ : AdelicBoundedContinuous k (n + 1)} (i : IsInvariantRationalUnipotentFromRow (n + 1) φ) :
    Mean (grp _ _ (pt m n)) (chi 1 m) φ (dualMean m w φ) ∧ Eqv (grp _ _ (pt m n)) (chi 1 m) (dualMean m w φ) := by
  have hW : (rat w).val = partialLongWeylElement (Ad k) _ m := Matrix.ext fun a b => by
    show algebraMap k _ (w.val a b) = _
    rw [hw, weyl_ap, weyl_ap]; split_ifs <;> simp
  have ct := (everyPlace_unim_holds k (n + 1)).2.1
  have iv := fun γ g => i γ g ((reductionTheory_matrix_holds k _).z0 γ).2.2.2.2.1
  let φ' : AdelicBoundedContinuous k (n + 1) := φ.compContinuous ⟨fun x => transposeInverse₃ x * rat w, ct.mul_const _⟩
  have i' : IsInvariantRationalUnipotentFromRow (n + 1) φ' := fun γ g _ => by
    show φ (transposeInverse₃ (_ * _) * _) = φ _
    rw [tmul, mul_assoc]; exact iv (transposeInverse₃ γ) _
  have cc : ∀ x, rat w * (rat w * x) = x := fun x => by rw [← mul_assoc, ww hW, one_mul]
  constructor
  · obtain ⟨T, t, e⟩ := co_mean (m := m) (-1) φ'
    refine ⟨{ T with a := fun x => rat w * transposeInverse₃ (T.a x) * rat w, ha := ((continuous_const.mul ct).mul continuous_const).measurable.comp T.ha },
      fun x => dual_mem hW (isEntryPattern_pattern le_rfl) (fun a b => by simp only [flip, pt]; split_ifs <;> omega) (t x), funext fun g => (congrFun e _).trans ?_⟩
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [chi, dual_sup hW le_rfl (t x), map_neg, map_one, neg_mul, mul_neg]
    congr 1
    show φ (transposeInverse₃ (_ * _) * _) = _
    simp only [tmul, tw hW, mul_assoc, ww hW, mul_one, iv]; rfl
  · intro u hu g
    have := co_eqv (-1) i' _ (dual_mem hW (isEntryPattern_pattern h) (E' := pt m m) (fun a b => by simp only [flip, pt]; split_ifs <;> omega) hu) (rat w * transposeInverse₃ g * rat w)
    simp only [chi, dual_sup hW h hu, map_neg, neg_mul_neg] at this
    refine Eq.trans (congrArg (co (-1) m φ') ?_) this
    simp only [tmul, mul_assoc, cc]

theorem along {F D : ℕ → ℕ → Prop} {A B : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n} (h : m ≤ j) (i : IsPatternIdeal (pt m j) F) (hA : Good (grp _ n (pt m j)) (grp _ n (pt m j)) (chi 1 m) A)
    (hB : Good (grp _ n F) (grp _ n F) (chi 1 m) B) (e : IsSquareZeroPattern D) (le : ∀ a b, D a b → pt m j a b) (c : ∀ a b, pt m j a b → F a b ∨ D a b) (o : ∀ c, m ≤ c → ¬D c (c + 1))
    {a : (Fin m → Ad k) → Matrix (Fin n) (Fin n) (Ad k)} (s : ∀ x, HasEntriesSupportedIn D (a x)) (ca : Continuous fun x => el (a x)) (add : ∀ x y, el (a (x + y)) = el (a x) * el (a y))
    (sj : ∀ y, ∃ x, maskedMatrix D y = a x) (r : ∀ ξ, ∃ γ, el (a (ra ξ)) = rat γ) {φ : AdelicBoundedContinuous k n} (hφ : IsInvariantRationalUnipotentFromRow n φ) :
    (∀ ξ g, B φ (el (a (ra ξ)) * g) = B φ g) ∧ ∀ g, A φ g = avg fun x => B φ (el (a x) * g) := by
  have C := isUnitaryCharacterOn_patternGroup (n := n) (1 : k) h
  have FE : grp (Ad k) n F ≤ _ := grp_mono fun _ _ => i.le _ _
  obtain ⟨B', hB'⟩ := exists_good (isEntryPattern_pattern h) i C (chi_rat 1)
  have aE := fun x => patternElement_mem_patternGroup e (s x) le
  have p : ∀ ξ g, B φ (el (a (ra ξ)) * g) = B φ g := fun ξ g => by
    obtain ⟨γ, e⟩ := r ξ
    rw [← hB.eq (C.mono FE) hφ (hB'.mean φ) (hB'.eqv φ hφ), e, hB'.fix φ hφ _ _ (e ▸ aE _)]
  refine ⟨p, fun g => ?_⟩
  rw [← hA.eq C hφ (((hB.mean φ).mono FE).trans C ⟨cube _ ca, aE, rfl⟩) ((hB.eqv φ hφ).step C (B φ).continuous ca FE ((isEntryPattern_pattern h).normal i) aE add (fun u hu => ?_)
    fun ξ => ⟨chi_one e (s _) o, p ξ⟩), cube_app]
  · simp only [chi_one e (s _) o, map_one, mul_one]
  · obtain ⟨y, hy⟩ := (isEntryPattern_pattern h).gen i e le c hu
    obtain ⟨x, hx⟩ := sj y
    exact ⟨x, hx ▸ hy⟩

end Patterns
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top GeneralLinearForms.Growth.RootExchange₄ Patterns

theorem s_patterns (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_patterns K := by
  intro n m w _ h hw
  let F := fun j a b => pt m j a b ∧ pt m (j + 1) a b
  have i1 : ∀ j, m ≤ j → IsPatternIdeal (pt m j) (F j) := fun j _ => by constructor <;> (simp only [F, pt]; omega)
  have i2 : ∀ j, m ≤ j → IsPatternIdeal (pt m (j + 1)) (F j) := fun j _ => by constructor <;> (simp only [F, pt]; omega)
  choose! A hA using fun j (e : m ≤ j) => exists_good (M := n + 1) (isEntryPattern_pattern e) (isEntryPattern_pattern e).self (isUnitaryCharacterOn_patternGroup (1 : K) e) (chi_rat 1)
  choose! B hB using fun j (e : m ≤ j) => exists_good (M := n + 1) ((isEntryPattern_pattern e).of_ideal₂ (i1 j e)) ((isEntryPattern_pattern e).of_ideal₂ (i1 j e)).self
    ((isUnitaryCharacterOn_patternGroup (1 : K) e).mono (grp_mono fun _ _ x => x.1)) (chi_rat 1)
  have c := fun j (e : j ∈ Set.Ico m n) (φ : AdelicBoundedContinuous K (n + 1)) => along (φ := φ) e.1 (i1 j e.1) (hA j e.1) (hB j e.1) (ab_cl (e.1.trans j.le_succ)) (fun _ _ => by unfold pt; omega)
    (fun _ _ => by simp only [F, pt]; omega) (fun _ => by omega) (supported_columnMatrix (j + 1)) (cl_cont (e.1.trans j.le_succ)) (cl_add (e.1.trans j.le_succ))
    (fun y => ⟨fun i => y (⟨i, by omega⟩, ⟨j + 1, by have := e.2; omega⟩), Matrix.ext fun a b => by
      simp only [maskedMatrix, of_apply, cl_ap]; split_ifs with x; exacts [congrArg y (Prod.ext rfl (Fin.ext x.1)), rfl]⟩)
    fun ξ => ⟨_, (congrArg el (cl_map (algebraMap K (Ad K)) _ ξ)).symm.trans (el_map_algebraMap_eq_rat (cl_sq (e.1.trans j.le_succ) ξ))⟩
  have r := fun j (e : j ∈ Set.Ico m n) (φ : AdelicBoundedContinuous K (n + 1)) => along (φ := φ) (e.1.trans j.le_succ) (i2 j e.1) (hA _ (e.1.trans j.le_succ)) (hB j e.1) (ab_rw e.1)
    (fun _ _ => by have := e.1; unfold pt; omega)
    (fun _ _ => by simp only [F, pt]; omega) (fun _ => by omega) (supported_rowMatrix j) (rw_cont e.1) (rw_add e.1)
    (fun y => ⟨fun i => y (⟨j, by have := e.2; omega⟩, ⟨i, by omega⟩), Matrix.ext fun a b => by
      simp only [maskedMatrix, of_apply, rw_ap]; split_ifs with x; exacts [by simp only [← x.1], rfl]⟩)
    fun ξ => ⟨_, (congrArg el (rw_map (algebraMap K (Ad K)) _ ξ)).symm.trans (el_map_algebraMap_eq_rat (rw_sq e.1 ξ))⟩
  refine ⟨A, B, fun j e => ⟨⟨(hB j e.1).nrm, (hB j e.1).rt, fun φ i => (r j e φ i).1⟩, fun φ i => (c j e φ i).1, fun φ i x z g => ?_⟩, fun φ g i =>
    ⟨(congrFun ((hA m le_rfl).eq (isUnitaryCharacterOn_patternGroup 1 le_rfl) i (co_mean 1 φ) (co_eqv 1 i)) g).symm, (congrFun ((hA n h).eq (isUnitaryCharacterOn_patternGroup 1 h) i (dual h hw i).1 (dual h hw i).2) g).symm,
      fun j e => ⟨(c j e φ i).2 g, (r j e φ i).2 g⟩⟩⟩
  obtain ⟨e1, e2⟩ := e
  have ab : IsSquareZeroPattern fun a b => a = j ∧ b = j + 1 := fun _ _ _ => by omega
  have s : HasEntriesSupportedIn (M := n + 1) (fun a b => a = j ∧ b = j + 1) (rw j x * cl (j + 1) z) := (supported_rowMatrix j x).mul (supported_columnMatrix _ z) fun _ _ _ => by omega
  have := mul_el_eq_el_mul_el_mul (E := fun a b => a ≤ j ∧ b = j + 1) (el (rw (M := n + 1) j x)) (fun _ _ _ => by omega) ((supported_columnMatrix (j + 1) z).mono fun _ _ => by omega)
  rw [onePlus_val (rw_sq e1 x), add_sub_cancel_left] at this
  rw [← mul_assoc, this (s.mono fun _ _ => by omega) ((supported_columnMatrix _ z).zero (supported_rowMatrix j x) fun _ _ _ => by omega), mul_assoc, mul_assoc,
    (hB j e1).eqv φ i _ (patternElement_mem_patternGroup ab s fun _ _ => by simp only [F, pt]; omega), chi, superdiagonalSum_patternElement_eq_entry ab s ⟨j, by omega⟩ ⟨j + 1, by omega⟩ ⟨e1, rfl⟩ fun _ _ e => e.1, map_one, one_mul]
  exact congrArg (psi · * _) (rw_cl (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩) (by omega) x z)

end GeneralLinearForms.Pairs
