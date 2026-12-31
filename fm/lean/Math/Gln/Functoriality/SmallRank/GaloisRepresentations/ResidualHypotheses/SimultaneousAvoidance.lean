import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Gln.Functoriality.SmallRank.Statements.CMFields.OrdinaryFontaineMazur
import Gln.Functoriality.SmallRank.EllipticCurves.AuxiliaryCurves.NodalMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Gln.Functoriality.SmallRank.Statements.CMFields.WithoutRamanujanBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.Statements
import Gln.Functoriality.SmallRank.Statements.CMFields.UnramifiedFontaineMazur
import Gln.Functoriality.SmallRank.Statements.CMFields.WithoutGenericity
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
section
noncomputable section
namespace ModularityOverCMFields.GroupElementAvoidance
variable {Γ W ι : Type*} [Group Γ] [Group W]

structure Dat (Z P : Subgroup W) (ρ : ι → Γ →* W) (A : Subgroup Γ) : Prop where
  nz : Z.Normal
  nA : A.Normal
  cz : ∀ z ∈ Z, ∀ w, z * w = w * z
  hA : ∀ i, A.map (ρ i) = P
  perf : P ≤ ⁅P, P⁆
  di : ∀ N : Subgroup W, N ≤ P → (∀ s ∈ P, ∀ h ∈ N, s * h * s⁻¹ ∈ N) → N ≤ Z ∨ P ≤ N
  nt : ¬ P ≤ Z
  cen : ∀ w, (∀ s ∈ P, w * s * w⁻¹ * s⁻¹ ∈ Z) → w ∈ Z

variable {Z P : Subgroup W} {ρ : ι → Γ →* W} {A : Subgroup Γ}

def CentralPreimage (Z : Subgroup W) (ρ : ι → Γ →* W) (i : ι) : Subgroup Γ := Z.comap (ρ i)

lemma mem_centralPreimage {i : ι} {g : Γ} : g ∈ CentralPreimage Z ρ i ↔ ρ i g ∈ Z := Iff.rfl

lemma nKr (D : Dat Z P ρ A) (i : ι) : (CentralPreimage Z ρ i).Normal := by
  have := D.nz; exact Subgroup.Normal.comap ‹_› _

lemma map_le_center_or_le_map (D : Dat Z P ρ A) {M : Subgroup Γ} (nM : M.Normal) (hM : M ≤ A) (j : ι) :
    M.map (ρ j) ≤ Z ∨ P ≤ M.map (ρ j) := by
  refine D.di _ (D.hA j ▸ Subgroup.map_mono hM) ?_
  intro s hs h hh
  rw [← D.hA j] at hs
  obtain ⟨a, -, rfl⟩ := hs
  obtain ⟨n, hn, rfl⟩ := hh
  exact ⟨a * n * a⁻¹, nM.conj_mem n hn a, by simp⟩

lemma meet (D : Dat Z P ρ A) (j : ι) (S : Finset ι) (h : ∀ i ∈ S, P ≤ (CentralPreimage Z ρ i ⊓ A).map (ρ j)) :
    ∃ M : Subgroup Γ, M.Normal ∧ M ≤ A ∧ (∀ i ∈ S, M ≤ CentralPreimage Z ρ i) ∧ P ≤ M.map (ρ j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨A, D.nA, le_rfl, by simp, (D.hA j).ge⟩
  | insert i S hi ih =>
    obtain ⟨M, nM, MA, MK, MP⟩ := ih fun i' h' => h i' (Finset.mem_insert_of_mem h')
    have := nM
    have := D.nA
    have := nKr D i
    have hN : (CentralPreimage Z ρ i ⊓ A).Normal := inferInstance
    refine ⟨M ⊓ (CentralPreimage Z ρ i ⊓ A), inferInstance, inf_le_left.trans MA, ?_, ?_⟩
    · intro i' h'
      rcases Finset.mem_insert.1 h' with rfl | h'
      · exact inf_le_right.trans inf_le_left
      · exact inf_le_left.trans (MK i' h')
    · calc P ≤ ⁅P, P⁆ := D.perf
        _ ≤ ⁅M.map (ρ j), (CentralPreimage Z ρ i ⊓ A).map (ρ j)⁆ := Subgroup.commutator_mono MP (h i (Finset.mem_insert_self _ _))
        _ = (⁅M, CentralPreimage Z ρ i ⊓ A⁆).map (ρ j) := (Subgroup.map_commutator _ _ _).symm
        _ ≤ _ := Subgroup.map_mono (Subgroup.commutator_le_inf _ _)

lemma sym (D : Dat Z P ρ A) {i j : ι} (h : CentralPreimage Z ρ i ⊓ A ≤ CentralPreimage Z ρ j) : CentralPreimage Z ρ j ⊓ A ≤ CentralPreimage Z ρ i := by
  have := D.nA
  have := nKr D j
  rcases map_le_center_or_le_map D (M := CentralPreimage Z ρ j ⊓ A) inferInstance inf_le_right i with h1 | h1
  · exact fun g hg => h1 ⟨g, hg, rfl⟩
  · exfalso
    refine D.nt ?_
    rw [← D.hA j]
    rintro _ ⟨a, ha, rfl⟩
    have : ρ i a ∈ P := D.hA i ▸ ⟨a, ha, rfl⟩
    obtain ⟨n, hn, e⟩ := h1 this
    have hk : n⁻¹ * a ∈ CentralPreimage Z ρ i ⊓ A := by
      refine ⟨?_, A.mul_mem (A.inv_mem hn.2) ha⟩
      show ρ i (n⁻¹ * a) ∈ Z
      rw [map_mul, map_inv, e, inv_mul_cancel]; exact Z.one_mem
    have := (CentralPreimage Z ρ j).mul_mem hn.1 (h hk)
    rwa [mul_inv_cancel_left] at this

lemma up (D : Dat Z P ρ A) {i j : ι} (h : CentralPreimage Z ρ j ⊓ A ≤ CentralPreimage Z ρ i) : CentralPreimage Z ρ j ≤ CentralPreimage Z ρ i := by
  intro g hg
  refine D.cen _ fun s hs => ?_
  rw [← D.hA i] at hs
  obtain ⟨a, ha, rfl⟩ := hs
  have := D.nA
  have := nKr D j
  have : g * a * g⁻¹ * a⁻¹ ∈ CentralPreimage Z ρ j ⊓ A := by
    refine ⟨?_, A.mul_mem (Subgroup.Normal.conj_mem ‹_› a ha g) (A.inv_mem ha)⟩
    have e : g * a * g⁻¹ * a⁻¹ = g * (a * g⁻¹ * a⁻¹) := by group
    rw [e]
    exact (CentralPreimage Z ρ j).mul_mem hg (Subgroup.Normal.conj_mem ‹_› _ ((CentralPreimage Z ρ j).inv_mem hg) a)
  have e2 : ρ i (g * a * g⁻¹ * a⁻¹) ∈ Z := h this
  simpa using e2

theorem pick (D : Dat Z P ρ A) (n : ℕ) (c : Γ)
    (hE : ∀ j, ∀ a ∈ A, ∃ s ∈ P, (s * ρ j (a * c)) ^ n ∉ Z) (S : Finset ι) :
    ∃ a ∈ A, ∀ i ∈ S, (ρ i (a * c)) ^ n ∉ Z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, by simp⟩
  | insert j S hj ih =>
    obtain ⟨a, ha, h⟩ := ih
    by_cases hc : ∃ i ∈ S, ¬ P ≤ (CentralPreimage Z ρ i ⊓ A).map (ρ j)
    · obtain ⟨i, hi, hn⟩ := hc
      have := D.nA
      have := nKr D i
      have h1 := (map_le_center_or_le_map D (M := CentralPreimage Z ρ i ⊓ A) inferInstance inf_le_right j).resolve_right hn
      have h2 : CentralPreimage Z ρ i ⊓ A ≤ CentralPreimage Z ρ j := fun g hg => h1 ⟨g, hg, rfl⟩
      have h3 := up D (sym D h2)
      refine ⟨a, ha, fun i' h' => ?_⟩
      rcases Finset.mem_insert.1 h' with rfl | h'
      · intro e
        refine h i hi ?_
        have : (a * c) ^ n ∈ CentralPreimage Z ρ i' := by rw [mem_centralPreimage, map_pow]; exact e
        have := h3 this
        rwa [mem_centralPreimage, map_pow] at this
      · exact h i' h'
    · push Not at hc
      obtain ⟨M, -, MA, MK, MP⟩ := meet D j S hc
      obtain ⟨s, hs, hsn⟩ := hE j a ha
      obtain ⟨m, hm, rfl⟩ := MP hs
      have key : ∀ i, ρ i m ∈ Z → ∀ w : Γ, (ρ i (m * w)) ^ n ∈ Z → (ρ i w) ^ n ∈ Z := by
        intro i hz w hw
        rw [map_mul, (show Commute (ρ i m) (ρ i w) from D.cz _ hz _).mul_pow] at hw
        have := Z.mul_mem (Z.inv_mem (Z.pow_mem hz n)) hw
        rwa [inv_mul_cancel_left] at this
      refine ⟨m * a, A.mul_mem (MA hm) ha, fun i' h' => ?_⟩
      rw [mul_assoc]
      rcases Finset.mem_insert.1 h' with rfl | h'
      · rw [map_mul]; exact hsn
      · exact fun e => h i' h' (key i' (MK i' h' hm) _ e)
end ModularityOverCMFields.GroupElementAvoidance
end
end
section
open scoped Matrix
open Polynomial TotallyRealModularity.SLTwoPerfect EllipticTateModule.Se
noncomputable section
namespace ModularityOverCMFields.GroupElementAvoidance
variable {l : ℕ} [Fact l.Prime]

abbrev ScalarSubgroupGLTwo (l : ℕ) [Fact l.Prime] : Subgroup (GL (Fin 2) (ZMod l)) := Subgroup.center _

lemma mem_scalarSubgroupGLTwo {h : GL (Fin 2) (ZMod l)} : h ∈ ScalarSubgroupGLTwo l ↔ ∃ c : ZMod l, h.val = c • 1 := by
  rw [ScalarSubgroupGLTwo, Matrix.GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]
  · rintro ⟨c, e⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      have := h.isUnit
      rw [e] at this
      simp at this
    refine ⟨Units.mk0 c c0, Units.ext ?_⟩
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.scalar]

lemma two_ne (hl : 5 ≤ l) : (2 : ZMod l) ≠ 0 := fun e => by
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast e)); omega

def uu (l : ℕ) [Fact l.Prime] : GL (Fin 2) (ZMod l) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
def vv (l : ℕ) [Fact l.Prime] : GL (Fin 2) (ZMod l) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])

lemma comm_of (hl : 5 ≤ l) {w s : GL (Fin 2) (ZMod l)} (hs : s.val.trace = 2) (hz : w * s * w⁻¹ * s⁻¹ ∈ ScalarSubgroupGLTwo l) :
    w.val * s.val = s.val * w.val := by
  obtain ⟨c, e⟩ := mem_scalarSubgroupGLTwo.1 hz
  have e1 : (w * s * w⁻¹).val = c • s.val := by
    have : w * s * w⁻¹ = (w * s * w⁻¹ * s⁻¹) * s := by group
    rw [this, Units.val_mul, e]; simp
  have t := congrArg Matrix.trace e1
  rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj, Matrix.trace_smul, hs, smul_eq_mul] at t
  have c1 : c = 1 := by
    have := two_ne hl
    have h : (c - 1) * 2 = 0 := by linear_combination -t
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h this
  rw [c1, one_smul] at e1
  have : w * s * w⁻¹ = s := Units.ext e1
  have h3 : w * s = s * w := by
    calc w * s = (w * s * w⁻¹) * w := by group
      _ = s * w := by rw [this]
  exact congrArg Units.val h3

theorem dat (hl : 5 ≤ l) {Γ ι : Type*} [Group Γ] (ρ : ι → Γ →* GL (Fin 2) (ZMod l)) (A : Subgroup Γ) (nA : A.Normal)
    (hA : ∀ i, A.map (ρ i) = Sg l) : Dat (ScalarSubgroupGLTwo l) (Sg l) ρ A where
  nz := inferInstance
  nA := nA
  cz := fun z hz w => (Subgroup.mem_center_iff.1 hz w).symm
  hA := hA
  perf := perf hl
  di := fun N hN h => by
    by_cases hz : N ≤ ScalarSubgroupGLTwo l
    · exact Or.inl hz
    · right
      obtain ⟨x, hx, xz⟩ := SetLike.not_le_iff_exists.1 hz
      have := d2 hl (H := N) (fun s hs y hy => h s (mem_SL2Subgroup.2 hs) y hy) hx
        (fun c e => xz (mem_scalarSubgroupGLTwo.2 ⟨c, e⟩))
      exact fun s hs => this s (mem_SL2Subgroup.1 hs)
  nt := fun h => by
    have : uu l ∈ Sg l := mem_SL2Subgroup.2 (by simp [uu, Matrix.det_fin_two])
    obtain ⟨c, e⟩ := mem_scalarSubgroupGLTwo.1 (h this)
    have := congrFun (congrFun e 0) 1
    simp [uu] at this
  cen := fun w h => by
    have h1 := comm_of hl (w := w) (s := uu l) (by
      simp [uu, Matrix.trace_fin_two]; norm_num) (h _ (mem_SL2Subgroup.2 (by simp [uu, Matrix.det_fin_two])))
    have h2 := comm_of hl (w := w) (s := vv l) (by
      simp [vv, Matrix.trace_fin_two]; norm_num) (h _ (mem_SL2Subgroup.2 (by simp [vv, Matrix.det_fin_two])))
    have a00 := congrFun (congrFun h1 0) 0
    have a01 := congrFun (congrFun h1 0) 1
    have b00 := congrFun (congrFun h2 0) 0
    simp [uu, vv, Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 b00
    have a11 : w.val 1 1 = w.val 0 0 := by linear_combination -a01
    refine mem_scalarSubgroupGLTwo.2 ⟨w.val 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a00, b00, a11]

theorem pow_one_of_sq (hl : 5 ≤ l) (t : GL (Fin 2) (ZMod l)) (hd : ¬ IsSquare t.val.det)
    (hs : IsSquare (t.val.trace ^ 2 - 4 * t.val.det)) : t ^ (l - 1) = 1 := by
  obtain ⟨e, he⟩ := hs
  set M := t.val with hM
  set u := M.trace
  set d := M.det
  have h2 := two_ne hl
  have ch : M * M = u • M - d • 1 := by
    simp only [u, d, Matrix.trace_fin_two, Matrix.det_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  obtain ⟨a, b, ab, hab⟩ : ∃ a b : ZMod l, a + b = u ∧ a * b = d :=
    ⟨(u + e) / 2, (u - e) / 2, by field_simp; ring, by field_simp; linear_combination he⟩
  have d0 : d ≠ 0 := fun h => hd (h ▸ IsSquare.zero)
  have a0 : a ≠ 0 := fun h => d0 (by rw [← hab, h, zero_mul])
  have b0 : b ≠ 0 := fun h => d0 (by rw [← hab, h, mul_zero])
  have ne : a - b ≠ 0 := fun h => hd ⟨a, by
    show d = a * a
    rw [← hab, sub_eq_zero.1 h]⟩
  have mX : M * (M - b • 1) = a • (M - b • 1) := by
    rw [mul_sub, ch, mul_smul_comm, mul_one, ← ab, ← hab]
    module
  have mY : M * (M - a • 1) = b • (M - a • 1) := by
    rw [mul_sub, ch, mul_smul_comm, mul_one, ← ab, ← hab]
    module
  have key : ∀ n : ℕ, (a - b) • M ^ n = a ^ n • (M - b • 1) - b ^ n • (M - a • 1) := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_smul]; module
    | succ n ih =>
      rw [pow_succ' M, ← mul_smul_comm, ih, mul_sub, mul_smul_comm, mul_smul_comm, mX, mY, pow_succ, pow_succ,
        mul_smul, mul_smul]
  have k := key (l - 1)
  rw [ZMod.pow_card_sub_one_eq_one a0, ZMod.pow_card_sub_one_eq_one b0] at k
  have k2 : (a - b) • M ^ (l - 1) = (a - b) • (1 : Matrix (Fin 2) (Fin 2) (ZMod l)) := by rw [k]; module
  have k3 := smul_right_injective _ ne k2
  exact Units.ext (by simpa [hM] using k3)

def CompanionPowerPolynomial (d : ZMod l) : ℕ → (ZMod l)[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => X * CompanionPowerPolynomial d (n + 1) - C d * CompanionPowerPolynomial d n

lemma Lp_deg (d : ZMod l) (n : ℕ) : ((CompanionPowerPolynomial d (n + 1)).Monic ∧ (CompanionPowerPolynomial d (n + 1)).natDegree = n) ∧
    ((CompanionPowerPolynomial d (n + 2)).Monic ∧ (CompanionPowerPolynomial d (n + 2)).natDegree = n + 1) := by
  induction n with
  | zero => simp [CompanionPowerPolynomial]
  | succ n ih =>
    obtain ⟨⟨m1, d1⟩, m2, d2⟩ := ih
    refine ⟨⟨m2, d2⟩, ?_⟩
    have hX : (X * CompanionPowerPolynomial d (n + 2)).natDegree = n + 2 := by rw [natDegree_X_mul m2.ne_zero, d2]
    have hC : (C d * CompanionPowerPolynomial d (n + 1)).natDegree < (X * CompanionPowerPolynomial d (n + 2)).natDegree := by
      rw [hX]; exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    show (X * CompanionPowerPolynomial d (n + 2) - C d * CompanionPowerPolynomial d (n + 1)).Monic ∧ (X * CompanionPowerPolynomial d (n + 2) - C d * CompanionPowerPolynomial d (n + 1)).natDegree = n + 2
    exact ⟨(monic_X.mul m2).sub_of_left (degree_lt_degree hC), by
      rw [natDegree_sub_eq_left_of_natDegree_lt hC, hX]⟩

def Tm (d u : ZMod l) (d0 : d ≠ 0) : GL (Fin 2) (ZMod l) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, u] (by simpa [Matrix.det_fin_two] using d0)

lemma Tm_pow_second_row (d u : ZMod l) (d0 : d ≠ 0) (n : ℕ) : ((Tm d u d0) ^ n).val 1 0 = (CompanionPowerPolynomial d n).eval u ∧
    ((Tm d u d0) ^ n).val 1 1 = (CompanionPowerPolynomial d (n + 1)).eval u := by
  induction n with
  | zero => simp [CompanionPowerPolynomial]
  | succ n ih =>
    rw [pow_succ, Units.val_mul]
    have e : (Tm d u d0).val = !![0, -d; 1, u] := rfl
    simp only [e, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
    simp [CompanionPowerPolynomial]
    ring

theorem exists_t (hl : 5 ≤ l) {d : ZMod l} (d0 : d ≠ 0) :
    ∃ t : GL (Fin 2) (ZMod l), t.val.det = d ∧ t ^ (l - 1) ∉ ScalarSubgroupGLTwo l := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hd := (Lp_deg d m).1
  obtain ⟨u, hu⟩ : ∃ u, (CompanionPowerPolynomial d (m + 1)).eval u ≠ 0 := by
    by_contra h
    push Not at h
    refine hd.1.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : ZMod (m + 2) => x)
      (fun _ _ e => e) (fun i => h i) ?_)
    rw [hd.2, Fintype.card_eq_nat_card, Nat.card_zmod]; omega
  refine ⟨Tm d u d0, by simp [Tm, Matrix.det_fin_two], fun h => hu ?_⟩
  obtain ⟨c, e⟩ := mem_scalarSubgroupGLTwo.1 h
  have := (Tm_pow_second_row d u d0 (m + 1)).1
  rw [show m + 2 - 1 = m + 1 by omega] at e
  rw [e] at this
  simpa using this.symm
end ModularityOverCMFields.GroupElementAvoidance
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (Pt IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen IsOpenKernelHom SplC Tate md)
open MoretBaillyTheory (IsTorsionBasis₂ Eqv SEq)
open TotallyRealModularity.P (cv)
open PolarisedDeformation (kp Spl)
noncomputable section
namespace ModularityOverCMFields.U
def CurveWithJointlyFullTorsion : Prop := ∀ (l : ℕ) (Y : Fld), l.Prime → 5 ≤ l → FiniteDimensional ℚ Y → ∃ a₂ a₄ : ℚ,
  (cv (a₂ : Qb) a₄).Δ ≠ 0 ∧ ∀ β β', IsTorsionBasis₂ (cv (a₂ : Qb) a₄) l β → IsTorsionBasis₂ (cv (a₂ : Qb) a₄) 3 β' →
    ∀ (s : Matrix (Fin 2) (Fin 2) (ZMod l)) (s' : Matrix (Fin 2) (Fin 2) (ZMod 3)), s.det = 1 → s'.det = 1 →
      ∃ g ∈ Gal Y, Eqv _ β 1 g s ∧ Eqv _ β' 1 g s'
def ManyCOf : Prop := DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → CurveWithJointlyFullTorsion
def HasLocalFrobeniusTorsionAction {l : ℕ} (a : ℚ × ℚ) (P : Ideal Zb) (φ : G) (g : GL (Fin 2) (ZMod l)) (irr : Prop) : Prop :=
  (∀ O, IsValuationRingOf O P → O.valuation (a.1 : Qb) ≤ 1 ∧ O.valuation (a.2 : Qb) ≤ 1 ∧ O.valuation (cv (a.1 : Qb) a.2).Δ = 1) ∧
  (∃ β, IsTorsionBasis₂ (cv (a.1 : Qb) a.2) l β ∧ Eqv _ β 1 φ g.val) ∧
  (irr → ∀ β', IsTorsionBasis₂ (cv (a.1 : Qb) a.2) 3 β' → ∀ M, Eqv _ β' 1 φ M → ∀ c : ZMod 3, ¬ M.charpoly.IsRoot c)
def PrimeWithFrobeniusMatrices : Prop := ∀ (l : ℕ) [Fact l.Prime] (Y : Fld) (σ : G) (I : Type) [Finite I] (g : I → GL (Fin 2) (ZMod l)) (b : ℕ),
  5 ≤ l → FiniteDimensional ℚ Y → GalOver ⊥ Y → cyc l ≤ Y → (∀ i, (g i).val.det = TotallyRealModularity.eb l σ) →
  ∃ (s : ℕ) (P : Ideal Zb) (φ : G) (a : I → ℚ × ℚ), s.Prime ∧ b < s ∧ P.IsMaximal ∧ (s : Zb) ∈ P ∧ UnramIn s Y ∧
    IsFrob ⊥ P φ ∧ σ⁻¹ * φ ∈ Gal Y ∧ ∀ i, HasLocalFrobeniusTorsionAction (a i) P φ (g i) True
def LocCOf : Prop := CurveWithJointlyFullTorsion → PrimeWithFrobeniusMatrices
def CongruentCurveTorsion : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) O (φ : G) (a : ℚ × ℚ) (a₂ a₄ : Qb)
  (r : Rep 2 (ZMod l)), 5 ≤ l → FiniteDimensional ℚ F → P.IsMaximal → ((6 * l : ℕ) : Zb) ∉ P → IsValuationRingOf O P → Dec P ≤ Gal F →
  IsFrob ⊥ P φ → a₂ ∈ F → a₄ ∈ F → O.valuation (a₂ - a.1) < 1 → O.valuation (a₄ - a.2) < 1 → IsOpenKernelHom (loc F P) r →
  Unram F P r → Cen (loc F P) r → ∀ irr, HasLocalFrobeniusTorsionAction a P φ (r φ) irr →
  (∃ t, GoodAt F (cv a₂ a₄) P t) ∧ (∀ β, IsTorsionBasis₂ (cv a₂ a₄) l β → SEq (cv a₂ a₄) β (loc F P) r) ∧
    (irr → ∀ β', IsTorsionBasis₂ (cv a₂ a₄) 3 β' → Y.Irb F (cv a₂ a₄) β')
def CurveWithLocalConditions : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), FiniteDimensional ℚ F → UnramIn l F → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = TotallyRealModularity.eb l g) → (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') → (∃ P ∈ S, (l : Zb) ∈ P) →
  (∃ P ∈ S, (l : Zb) ∉ P) → (∀ P ∈ S, P.IsMaximal ∧ (((l : Zb) ∈ P ∧ loc F P ≤ Gal N ∧ TotallyRealModularity.Fl F P r) ∨
    (((6 * l : ℕ) : Zb) ∉ P ∧ Dec P ≤ Gal F ∧ Unram F P r ∧ Cen (loc F P) r ∧
      ∃ φ a, IsFrob ⊥ P φ ∧ HasLocalFrobeniusTorsionAction a P φ (r φ) True))) →
  ∃ (E : WeierstrassCurve Qb) (β : (Fin 2 → ZMod l) →+ Pt E), IsEllipticCurveOver F E ∧ E.a₁ = 0 ∧ E.a₃ = 0 ∧ IsTorsionBasis₂ E l β ∧
    (∀ β', IsTorsionBasis₂ E 3 β' → Y.Irb F E β') ∧ ∀ P ∈ S, (∃ a, GoodAt F E P a) ∧ SEq E β (loc F P) r
def Glob3Of : Prop := CongruentCurveTorsion → CurveWithLocalConditions
def Reg {l : ℕ} (g : GL (Fin 2) (ZMod l)) : Prop := g.val.trace ^ 2 - 4 * g.val.det ≠ 0
def RegularElementsGenerate : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime], C < l →
  (∀ (k : Fld) (r : Rep 2 (ZMod l)) (s : G), IsCMNumberField₃ k → TotallyRealModularity.IsBigResidualCyclotomicDet k r → InducesComplexConjugation k s →
    (∀ g ∈ Gal k, ∃ a ∈ Gal k, ∃ b ∈ Gal k, g = a * b ∧ Reg (r a) ∧ Reg (r (s * a * s⁻¹)) ∧ Reg (r b) ∧
      Reg (r (s * b * s⁻¹))) ∧
    ∃ a ∈ Gal k, ¬ IsSquare ((r a).val.trace ^ 2 - 4 * (r a).val.det) ∧ Reg (r (s * a * s⁻¹))) ∧
  ∀ (F : Fld) (P : Ideal Zb) (φ : G) (r : Rep 2 (ZMod l)), FiniteDimensional ℚ F → P.IsMaximal → IsFrob F P φ →
    IsOpenKernelHom (loc F P) r → Unram F P r → Reg (r φ) → Cen (loc F P) r
def RegAt {l : ℕ} (k : Fld) (r : Rep 2 (ZMod l)) (σ : G) : Prop :=
  ∀ x : G, x * σ * x⁻¹ ∈ Gal k ∧ Reg (r (x * σ * x⁻¹))
structure Far (k F X : Fld) (Z : Finset (Ideal Zb)) : Prop where
  spl : ∀ P ∈ Z, P.IsMaximal ∧ ∀ g ∈ Gal (kp k), Dec (g • P) ≤ Gal F
  gen : ∀ g ∈ Gal k, ∃ P ∈ Z, ∃ P' ∈ Z, ∃ a ∈ Dec P, ∃ b ∈ Dec P', (a * b)⁻¹ * g ∈ Gal X
def CurveC : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k X : Fld) (r : Rep 2 (ZMod l)) (σ : G) (b : ℕ), C < l → IsCMNumberField₃ k →
  SplC l k → TotallyRealModularity.IsBigResidualCyclotomicDet k r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsFlatOnInertia P r) → FiniteDimensional ℚ X →
  GalOver ⊥ X → RegAt k r σ → ∃ (F : Fld) (A : WeierstrassCurve Qb) (Z : Finset (Ideal Zb)) (q : ℕ), k ≤ F ∧ IsCMNumberField₃ F ∧
    IsEllipticCurveOver F A ∧ TorIso F (Gal F) A r ∧ UnramIn l F ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl F P ∧ ∃ a, GoodAt F A P a) ∧
    (∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → (l : Zb) ∈ P → (l : Zb) ∈ P' → GaloisComparison.qq F P = GaloisComparison.qq F P') ∧
    Far k F X Z ∧ (∀ P ∈ Z, (∀ p : ℕ, p.Prime → (p : Zb) ∈ P → b < p) ∧ ∀ g ∈ Gal (kp k), ∃ a, GoodAt F A (g • P) a) ∧
    q.Prime ∧ b < q ∧ SplC q F ∧ (∃ Q φ, Q.IsMaximal ∧ (q : Zb) ∈ Q ∧ IsFrob ⊥ Q φ ∧ σ⁻¹ * φ ∈ Gal X) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → ∃ a, GoodAt F A P a
def CurveCOf : Prop := PrimeWithFrobeniusMatrices → CurveWithLocalConditions → RegularElementsGenerate → TotallyRealModularity.ShapeF → Y.YQc → WeilDeligneTheory.SolvableExtPrescribedCompletions → CurveC
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
def SplitLiftingStep (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → Lrg C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → SatisfiesRamanujanBound π' → (b → HasseBoundAtOnePlace ι F B U R) →
  ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def UnramifiedLiftingStep₂ (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π' : Cusp F (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleCMField F → LargeUnramifiedSplitPrime C l F → IsAuxiliaryLevelPlaceSet l F U → IsLiftingTarget F U R → Lev U π' →
  HeckeCongruentResidual ι B U π' (red R) → SatisfiesRamanujanBound π' → (b → HasseBoundAtOnePlace ι F B U R) →
  ∃ π : Cusp F (Fin 2), Lev U π ∧ ∀ P hP, Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
variable {l : ℕ} [Fact l.Prime]
structure HypQ (b : Prop) (k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (q : ℕ) : Prop where
  rep : IsRep (Gal k) R
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R
  det : ∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R
  img : ImA k (red R)
  gq : L.IsDecomposedGenericPrime k (red R) q
  pure : b → ∀ B : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ∀ φ, IsFrob k P φ →
    ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq k P : ℝ)
def IsAttachedToWeightZeroForm (k : Fld) [NumberField k] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop :=
  ∃ π : Cusp k (Fin 2), W0 π ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)
def ModularityLiftingOverBase (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (q : ℕ) (π' : Cusp k (Fin 2)), C < l → EllipticTateModule.SplC l k → HypQ b k ι R q → L.KnownFormCongruenceHypotheses ι R π' → IsAttachedToWeightZeroForm k ι R
def ModularityLiftingOverBaseImplication : Prop := ∀ b, SplitLiftingStep b → WeightZeroTempered → L.QuasiUnipotentInertia → L.SplitCMExtensionExists → L.GenOf → L.BcL → Z.LocalParameterDetOne₂ → L.DecomposedGenericPrimeAvoidsFinite → PotentialModularityGaloisCMField → EGc → ImIrr → ModularityLiftingOverBase b
def UnramifiedSplitFieldExists : Prop := ∀ (C l : ℕ) [Fact l.Prime] (k K : Fld) [NumberField K] [IsCMField K] (S : Finset ℕ) (Z : Finset (Ideal Zb))
  (X N : Fld) (q n : ℕ), FiniteDimensional ℚ X → GalOver ⊥ X → FiniteDimensional ℚ N → GalOver ⊥ N → C < l → UnramIn l K →
  IsCMNumberField₃ k → k ≤ K → EllipticTateModule.SplC l k →
  (∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → (l : Zb) ∈ P → (l : Zb) ∈ P' → GaloisComparison.qq K P = GaloisComparison.qq K P') →
  q.Prime → EllipticTateModule.SplC q K → n.Prime → 50 < n → n ≠ l → l ∉ S → n ∉ S → q ∉ S → q ≠ l →
  (∀ P ∈ Z, P.IsMaximal ∧ Off S P ∧ (l : Zb) ∉ P) →
  ∃ (F : Fld) (S' : Finset ℕ), K ≤ F ∧ IsCMNumberField₃ F ∧ IsAdmissibleCMField F ∧ LargeUnramifiedSplitPrime C l F ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc K P ≤ Gal F) ∧ EllipticTateModule.SplC q F ∧ S ⊆ S' ∧ l ∉ S' ∧ q ∉ S' ∧
    IsAuxiliaryLevelPlaceSet l F {P | P.IsMaximal ∧ ¬ Off S' P} ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S' P → AutomorphyLiftingStatement.loc F P ≤ Gal X ∧ Ine P ⊓ Gal F ≤ Gal N) ∧
    ∀ P ∈ Z, Off S' P ∧ ∀ g ∈ Gal (kp K), AutomorphyLiftingStatement.loc K (g • P) ≤ Gal F ∧ Spl F (g • P)
structure ResidualDataPrimeField (k : Fld) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q : ℕ) : Prop where
  res : TotallyRealModularity.IsBigResidualCyclotomicDet k r
  dual : TotallyRealModularity.DualRed (Gal k) R r
  reg : ∀ (Q : Ideal Zb) (φ : G), Q.IsMaximal → (q : Zb) ∈ Q → IsFrob ⊥ Q φ → Reg (r φ)
def MtD {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π : Cusp K (Fin 2)) : Prop := W0 π ∧
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Dec P ≤ Gal K → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def PotentialModularityCM (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k X : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q₀ : ℕ), C < l → EllipticTateModule.SplC l k → HypQ b k ι R q₀ → ResidualDataPrimeField k R r q₀ →
  FiniteDimensional ℚ X → GalOver ⊥ X → ∃ (F : Fld) (_ : NumberField F) (_ : IsCMField F) (π : Cusp F (Fin 2))
    (Z : Finset (Ideal Zb)) (q : ℕ), k ≤ F ∧ UnramIn l F ∧ Far k F X Z ∧ L.IsDecomposedGenericPrime k (red R) q ∧ EllipticTateModule.SplC q F ∧ MtD ι R π
def PotentialModularityImplication₂ : Prop := ∀ b, UnramifiedLiftingStep₂ b → CurveC → UnramifiedSplitFieldExists → IsobaricModularityOverCMFields → WeightZeroTempered → L.QuasiUnipotentInertia → L.GenOf → L.BcL → Z.LocalParameterDetOne₂ → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo →
  TotallyRealModularity.CrystallineReductionFlat → ImIrr → PotentialModularityCM b
def PotentialModularityGaloisDisjoint (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k X : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q₀ : ℕ), C < l → EllipticTateModule.SplC l k → HypQ b k ι R q₀ → ResidualDataPrimeField k R r q₀ →
  FiniteDimensional ℚ X → GalOver ⊥ X → ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (π : Cusp K (Fin 2)) (q : ℕ),
    GalOver k K ∧ UnramIn l K ∧ LinearlyDisjointFromGalois k K X ∧ L.IsDecomposedGenericPrime k (red R) q ∧ EllipticTateModule.SplC q K ∧ MtD ι R π
def PotentialModularityImplication : Prop := ∀ b, PotentialModularityCM b → TotallyRealModularity.CuspCM → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ImIrr → PotentialModularityGaloisDisjoint b
structure Two (l : ℕ) (k K₁ K₂ : Fld) : Prop where
  g₁ : GalOver k K₁
  g₂ : GalOver k K₂
  cm : IsCMNumberField₃ K₁ ∧ IsCMNumberField₃ K₂
  dj : LinearlyDisjointFromGalois k K₂ K₁
  ur : UnramIn l K₁ ∧ UnramIn l K₂
def MatchesAtDegreeOnePlaces {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (K₁ K₂ : Fld) (ρ : Cusp k (Fin 2)) : Prop := W0 ρ ∧
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph ρ P) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph ρ P ∧
    (Dec P ≤ Gal K₁ ∨ Dec P ≤ Gal K₂ → UnramifiedWithFrobeniusCharpoly ι k P R (hp2 ρ P hP))
def Desc : Prop := ∀ (l : ℕ) [Fact l.Prime] (k K₁ K₂ : Fld) [NumberField k] [IsCMField k] [NumberField K₁] [NumberField K₂]
  (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2)), Two l k K₁ K₂ → IsRep (Gal k) R →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R) →
  (∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1) → MtD ι R π₁ → MtD ι R π₂ → ∃ ρ : Cusp k (Fin 2), MatchesAtDegreeOnePlaces ι R K₁ K₂ ρ
def DescOf : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TotallyRealModularity.TrEq → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealModularity.CentralCharacterFromSatake → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → Z.LocalParameterDetOne₂ →
  Z.InertiaTrivialSphericalOrSteinberg → Desc
def CgK : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k K₁ K₂ : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q : ℕ) (ρ : Cusp k (Fin 2)), C < l → EllipticTateModule.SplC l k → HypQ False k ι R q →
  TotallyRealModularity.IsBigResidualCyclotomicDet k r → TotallyRealModularity.DualRed (Gal k) R r → Two l k K₁ K₂ → EllipticTateModule.SplC q K₁ → MatchesAtDegreeOnePlaces ι R K₁ K₂ ρ → L.KnownFormCongruenceHypotheses ι R ρ
def FontaineMazurCrystalline₂ (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q : ℕ), C < l → EllipticTateModule.SplC l k → HypQ b k ι R q → ResidualDataPrimeField k R r q → IsAttachedToWeightZeroForm k ι R
def FontaineMazurImplication : Prop := ∀ b, PotentialModularityGaloisDisjoint b → Desc → CgK → ModularityLiftingOverBase b → FontaineMazurCrystalline₂ b
def TrU : Prop := (FontaineMazurCrystalline₂ True → FontaineMazurOrdinaryCMField) ∧ (FontaineMazurCrystalline₂ False → FontaineMazurWithoutRamanujan) ∧ (ModularityLiftingOverBase False → ModularityLiftingWithoutRamanujan)
def LiftOf : Prop := (ModularityLiftingOnePlaceBound → SplitLiftingStep True) ∧ (Lift → SplitLiftingStep False) ∧ (Lift1U → UnramifiedLiftingStep₂ True) ∧ (Lift0U → UnramifiedLiftingStep₂ False)
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt hs)
noncomputable section
namespace ModularityOverCMFields
namespace PotentialModularityOverBase
variable {l : ℕ} [Fact l.Prime]

theorem max_over {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem ex_off (T : Finset ℕ) : ∃ P : Ideal Zb, P.IsMaximal ∧ Off T P := by
  obtain ⟨p, h1, hp⟩ := Nat.exists_infinite_primes (T.sup id + 1)
  obtain ⟨P, hP, m⟩ := max_over hp
  refine ⟨P, hP, by_contra fun n => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  refine LiftingHypothesesRestriction.not_mem (l := p) (S := T) (fun h => ?_) hP n m
  have h2 : id p ≤ T.sup id := Finset.le_sup h
  simp only [id] at h2
  omega

theorem ex_pure {b : Prop} {k : Fld} {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {q : ℕ} (h : U.HypQ b k ι R q) (T : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off T P ∧ (b → ∀ φ, IsFrob k P φ →
      ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq k P : ℝ)) := by
  by_cases hb : b
  · obtain ⟨P, m, o, p⟩ := h.pure hb T
    exact ⟨P, m, o, fun _ => p⟩
  · obtain ⟨P, m, o⟩ := ex_off T
    exact ⟨P, m, o, fun h' => absurd h' hb⟩
end PotentialModularityOverBase

namespace U
theorem tgB (hG : L.GenOf) {b : Prop} (l : ℕ) [Fact l.Prime] (K F X N : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (q : ℕ)
    (S : Finset ℕ) (hKF : K ≤ F) (hR : HypQ b K ι R q) (hl : l ∉ S)
    (hun : ∀ P : Ideal Zb, P.IsMaximal → Off S P → (l : Zb) ∉ P → Unram K P R) (hX : ∀ g ∈ Gal X, red R g = 1)
    (hI : ImA F (red R)) (hbox : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R) (hsq : EllipticTateModule.SplC q F)
    (huN : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, ((R g).val - 1) ^ 2 = 0)
    (hPX : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → AutomorphyLiftingStatement.loc F P ≤ Gal X ∧ Ine P ⊓ Gal F ≤ Gal N) :
    IsLiftingTarget F {P | P.IsMaximal ∧ ¬ Off S P} R := by
  have hg := LiftingHypothesesRestriction.gal_antitone hKF
  have hoff : ∀ P : Ideal Zb, P.IsMaximal → P ∉ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S P} → Off S P :=
    fun P hP hU => by_contra fun hn => hU ⟨hP, hn⟩
  exact
    { rep := ⟨fun a ha b hb => hR.rep.1 a (hg ha) b (hg hb), hR.rep.2.mono hg⟩
      det := fun g h => hR.det g (hg h)
      unr := fun P hP hU hlP g h => hun P hP (hoff P hP hU) hlP g ⟨h.1, hg h.2⟩
      box := hbox
      img := Or.inl hI
      gen := hG l K F (red R) q hKF hR.gq hsq
      triv := fun P hP g h => (hX g ((hPX P hP.1 hP.2).1 h))
      uni := fun P hP g h => huN P hP.1 hP.2 (LiftingHypothesesRestriction.not_mem hl hP.1 hP.2) g ⟨⟨h.1, hg h.2⟩, (hPX P hP.1 hP.2).2 h⟩ }

theorem tgQ (hG : L.GenOf) {b : Prop} (l : ℕ) [Fact l.Prime] (K F X N : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (q : ℕ)
    (S : Finset ℕ) (hKF : K ≤ F) (hF : FiniteDimensional ℚ F) (hR : HypQ b K ι R q) (hl : l ∉ S)
    (hun : ∀ P : Ideal Zb, P.IsMaximal → Off S P → (l : Zb) ∉ P → Unram K P R) (hX : ∀ g ∈ Gal X, red R g = 1)
    (hI : ImA F (red R)) (hsl : EllipticTateModule.SplC l F) (hsq : EllipticTateModule.SplC q F)
    (huN : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, ((R g).val - 1) ^ 2 = 0)
    (hPX : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → AutomorphyLiftingStatement.loc F P ≤ Gal X ∧ Ine P ⊓ Gal F ≤ Gal N) :
    IsLiftingTarget F {P | P.IsMaximal ∧ ¬ Off S P} R :=
  tgB hG l K F X N ι R q S hKF hR hl hun hX hI (fun P hP hlP =>
    LiftingHypothesesRestriction.box_of hF ((hsl P hP hlP).trans (LiftingHypothesesRestriction.gal_antitone hKF)) (hsl P hP hlP) (hR.box P hP hlP)) hsq huN hPX
end U
end ModularityOverCMFields
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
def CgD {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ) (U : Set (Ideal Zb)) (N : Fld)
    (π : Cusp F (Fin 2)) (ρb : Rep 2 (kl l)) : Prop :=
  ∀ P hP, Cmp l F B U P → Dec P ≤ Gal N → ∀ φ, IsFrob F P φ → ∃ H : (Ol l)[X],
    (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly
def CgAllD : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N₁ N₂ : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ)
  (B : Finset ℕ) (U : Set (Ideal Zb)) (π : Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), IsAdmissibleCMField F → LargeUnramifiedSplitPrime C l F → IsAuxiliaryLevelPlaceSet l F U →
  IsHom (Gal F) ρb → LocalLiftingRing.Sm (Gal F) ρb → (∀ g ∈ Gal F, eb l g * (ρb g).val.det = 1) →
  (∀ E : Cf l, FiniteDimensional ℚ_[l] E → Over E (Gal F) ρb → LocalGlobalTorsion.Res F E ρb) →
  FiniteDimensional ℚ N₁ ∧ F ≤ N₁ ∧ GalOver (kp F) N₁ → FiniteDimensional ℚ N₂ ∧ F ≤ N₂ ∧ GalOver (kp F) N₂ →
  (∀ g ∈ Gal F, ∃ a ∈ Gal N₁, ∃ b ∈ Gal N₂, g = a * b) → ImA (N₁ ⊔ N₂) ρb → IsGenericWithConjugatesIn F N₁ ρb → Lev U π →
  CgD ι B U N₁ π ρb → CgD ι B U N₂ π ρb → HeckeCongruentResidual ι B U π ρb
def BcW : Prop := ∀ (l : ℕ) [Fact l.Prime] (k F K₁ N₀ : Fld) [NumberField k] [IsCMField k] [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π : Cusp k (Fin 2)) (S : Finset ℕ), k ≤ F → FiniteDimensional ℚ K₁ → k ≤ K₁ → W0 π →
  Z.InertiaTrivialOver π N₀ → IsRep (Gal k) R → Irr (Gal (F ⊔ K₁)) (red R) →
  (∃ B : Finset ℕ, ∀ P hP, Off B P → Dec P ≤ Gal K₁ → UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)) →
  (∀ P : Ideal Zb, P.IsMaximal → Off S P → Sph π P) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Ine P ⊓ Gal F ≤ Gal N₀) →
  ∃ π' : Cusp F (Fin 2), Lev {P | P.IsMaximal ∧ ¬ Off S P} π' ∧
    ∀ P hP, Off S P → AutomorphyLiftingStatement.loc k P ≤ Gal F → hp2 π' P hP = hp2 π P hP
def CgKOf : Prop := CgAllD → BcW → L.SplitCMExtensionExists → L.GenOf → L.DecomposedGenericPrimeAvoidsFinite → ResOf → Z.LocalParameterDetOne₂ → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ImIrr → CgK
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace ModularityOverCMFields.U
def DescentCompositeIrreducible : Prop := ∀ (l : ℕ) [Fact l.Prime] (k K₁ K₂ : Fld) [NumberField k] [IsCMField k] [NumberField K₁] [NumberField K₂]
  (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2)), Two l k K₁ K₂ → IsRep (Gal k) R →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R) →
  (∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1) → Irr (Gal (K₁ ⊔ K₂)) (red R) → MtD ι R π₁ → MtD ι R π₂ →
  ∃ ρ : Cusp k (Fin 2), MatchesAtDegreeOnePlaces ι R K₁ K₂ ρ
def FontaineMazurImplicationIrred : Prop := ∀ b, PotentialModularityGaloisDisjoint b → DescentCompositeIrreducible → CgK → ModularityLiftingOverBase b → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ImIrr → FontaineMazurCrystalline₂ b
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
def FontaineLaffailleInertialCharsUnram : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F → IsRep (loc F P) R → EllipticTateModule.IsOpenKernelHom (loc F P) r →
  (∀ g ∈ loc F P, eps l g * (gen R g).val.det = 1) → (∀ g ∈ loc F P, (r g).val.det = TotallyRealModularity.eb l g) →
  TotallyRealModularity.DualRed (loc F P) R r → TameTaylorWilesSystems.Box 2 1 F P R → TotallyRealModularity.IsFlatOnInertia P r
def CurveV : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k X : Fld) (r : Rep 2 (ZMod l)) (σ : G) (b : ℕ), C < l → IsCMNumberField₃ k →
  UnramIn l k → TotallyRealModularity.IsBigResidualCyclotomicDet k r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsFlatOnInertia P r) → FiniteDimensional ℚ X →
  GalOver ⊥ X → RegAt k r σ → ∃ (F : Fld) (A : WeierstrassCurve Qb) (Z : Finset (Ideal Zb)) (q : ℕ), k ≤ F ∧ IsCMNumberField₃ F ∧
    EllipticTateModule.IsEllipticCurveOver F A ∧ EllipticTateModule.TorIso F (Gal F) A r ∧ UnramIn l F ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl F P ∧ ∃ a, EllipticTateModule.GoodAt F A P a) ∧
    (∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal → (l : Zb) ∈ P → (l : Zb) ∈ P' → GaloisComparison.qq F P = GaloisComparison.qq F P') ∧
    Far k F X Z ∧ (∀ P ∈ Z, (∀ p : ℕ, p.Prime → (p : Zb) ∈ P → b < p) ∧ ∀ g ∈ Gal (kp k), ∃ a, EllipticTateModule.GoodAt F A (g • P) a) ∧
    q.Prime ∧ b < q ∧ EllipticTateModule.SplC q F ∧ (∃ Q φ, Q.IsMaximal ∧ (q : Zb) ∈ Q ∧ IsFrob ⊥ Q φ ∧ σ⁻¹ * φ ∈ Gal X) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → ∃ a, EllipticTateModule.GoodAt F A P a
def CurveVOf : Prop := PrimeWithFrobeniusMatrices → CurveWithLocalConditions → RegularElementsGenerate → TotallyRealModularity.ShapeF → Y.YQc → WeilDeligneTheory.SolvableExtPrescribedCompletions → CurveV
def EqualResidueDegreeFieldExists : Prop := ∀ (C l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (S : Finset ℕ) (Z : Finset (Ideal Zb))
  (X N Y : Fld) (q n : ℕ), FiniteDimensional ℚ X → GalOver ⊥ X → FiniteDimensional ℚ N → GalOver ⊥ N →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → C < l → UnramIn l K → q.Prime → EllipticTateModule.SplC q K → n.Prime → 50 < n → n ≠ l →
  l ∉ S → n ∉ S → q ∉ S → q ≠ l → (∀ P ∈ Z, P.IsMaximal ∧ Off S P ∧ (l : Zb) ∉ P) →
  ∃ (F : Fld) (S' : Finset ℕ), K ≤ F ∧ IsCMNumberField₃ F ∧ IsAdmissibleCMField F ∧ LargeUnramifiedSplitPrime C l F ∧ EllipticTateModule.SplC q F ∧ S ⊆ S' ∧ l ∉ S' ∧ q ∉ S' ∧
    IsAuxiliaryLevelPlaceSet l F {P | P.IsMaximal ∧ ¬ Off S' P} ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S' P → AutomorphyLiftingStatement.loc F P ≤ Gal X ∧ Ine P ⊓ Gal F ≤ Gal N) ∧ LinearlyDisjointFromGalois K F Y ∧
    ∀ P ∈ Z, Off S' P ∧ ∀ g ∈ Gal (kp K), AutomorphyLiftingStatement.loc K (g • P) ≤ Gal F ∧ Spl F (g • P)
def ModularityLiftingUnram (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (q : ℕ) (π' : Cusp k (Fin 2)), C < l → UnramIn l k → HypQ b k ι R q → L.KnownFormCongruenceHypotheses ι R π' → IsAttachedToWeightZeroForm k ι R
def ModularityLiftingUnramImplication : Prop := ∀ b, UnramifiedLiftingStep₂ b → WeightZeroTempered → L.QuasiUnipotentInertia → EqualResidueDegreeFieldExists → L.GenOf → L.BcL → Z.LocalParameterDetOne₂ → L.DecomposedGenericPrimeAvoidsFinite → PotentialModularityGaloisCMField → EGc → ImIrr → ModularityLiftingUnram b
def PotentialModularityUnram (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k X : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q₀ : ℕ), C < l → UnramIn l k → HypQ b k ι R q₀ → ResidualDataPrimeField k R r q₀ →
  FiniteDimensional ℚ X → GalOver ⊥ X → ∃ (F : Fld) (_ : NumberField F) (_ : IsCMField F) (π : Cusp F (Fin 2))
    (Z : Finset (Ideal Zb)) (q : ℕ), k ≤ F ∧ UnramIn l F ∧ Far k F X Z ∧ L.IsDecomposedGenericPrime k (red R) q ∧ EllipticTateModule.SplC q F ∧ MtD ι R π
def PotentialModularityUnramImplication : Prop := ∀ b, UnramifiedLiftingStep₂ b → CurveV → EqualResidueDegreeFieldExists → IsobaricModularityOverCMFields → WeightZeroTempered → L.QuasiUnipotentInertia → L.GenOf → L.BcL → Z.LocalParameterDetOne₂ → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo →
  FontaineLaffailleInertialCharsUnram → ImIrr → PotentialModularityUnram b
def GaloisPotentialModularityUnram (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k X : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q₀ : ℕ), C < l → UnramIn l k → HypQ b k ι R q₀ → ResidualDataPrimeField k R r q₀ →
  FiniteDimensional ℚ X → GalOver ⊥ X → ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (π : Cusp K (Fin 2)) (q : ℕ),
    GalOver k K ∧ UnramIn l K ∧ LinearlyDisjointFromGalois k K X ∧ L.IsDecomposedGenericPrime k (red R) q ∧ EllipticTateModule.SplC q K ∧ MtD ι R π
def GaloisPotentialModularityUnramImpl : Prop := ∀ b, PotentialModularityUnram b → TotallyRealModularity.CuspCM → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ImIrr → GaloisPotentialModularityUnram b
def CongruenceCMFieldUnram : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k K₁ K₂ : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q : ℕ) (ρ : Cusp k (Fin 2)), C < l → UnramIn l k → HypQ False k ι R q →
  TotallyRealModularity.IsBigResidualCyclotomicDet k r → TotallyRealModularity.DualRed (Gal k) R r → Two l k K₁ K₂ → EllipticTateModule.SplC q K₁ → MatchesAtDegreeOnePlaces ι R K₁ K₂ ρ → L.KnownFormCongruenceHypotheses ι R ρ
def CongruenceCMFieldUnramImplication : Prop := CgAllD → BcW → EqualResidueDegreeFieldExists → L.GenOf → L.DecomposedGenericPrimeAvoidsFinite → ResOfU → Z.LocalParameterDetOne₂ → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ImIrr → CongruenceCMFieldUnram
def FontaineMazurUnram (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) (q : ℕ), C < l → UnramIn l k → HypQ b k ι R q → ResidualDataPrimeField k R r q → IsAttachedToWeightZeroForm k ι R
def FontaineMazurUnramImplication : Prop := ∀ b, GaloisPotentialModularityUnram b → DescentCompositeIrreducible → CongruenceCMFieldUnram → ModularityLiftingUnram b → TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ImIrr → FontaineMazurUnram b
def TrV : Prop := (FontaineMazurUnram False → WithoutGenericity.FontaineMazurGL2CMUnramified) ∧ (FontaineMazurUnram True → WithoutGenericity.FontaineMazurGL2CMOfRamanujan)
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace ModularityOverCMFields.U
def ExistsNonsplitTorusElement : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (r : Rep 2 (ZMod l)), C < l → FiniteDimensional ℚ k →
  UnramIn l k → TotallyRealModularity.IsBigResidualCyclotomicDet k r → ∃ σ : G, orderOf (TotallyRealModularity.eb l σ) = l - 1 ∧ ∀ x : G, x * σ * x⁻¹ ∈ Gal k ∧
    ¬ IsSquare ((r (x * σ * x⁻¹)).val.trace ^ 2 - 4 * (r (x * σ * x⁻¹)).val.det)
def NonsplitTorusElementImplication : Prop := TotallyRealModularity.UnramifiedExtensionKeepsSLTwo → ExistsNonsplitTorusElement
def GenAuto : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)), C < l →
  FiniteDimensional ℚ k → UnramIn l k → IsRep (Gal k) R → TotallyRealModularity.IsBigResidualCyclotomicDet k r → TotallyRealModularity.DualRed (Gal k) R r →
  (∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1) → ∃ q, L.IsDecomposedGenericPrime k (red R) q ∧ ResidualDataPrimeField k R r q
def GenFree : Prop := ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)), C < p → TotallyRealModularity.Splits K p → TotallyRealModularity.Large r →
  (∀ (σ : TotallyRealModularity.Γ K) (ζ : AlgebraicClosure K), ζ ^ p = 1 → σ ζ = ζ ^ (r σ).val.det.val) → Generic' r ∧ Generic r
def GenAutoOf : Prop := ExistsNonsplitTorusElement → GenAuto
def GenFreeOf : Prop := ExistsNonsplitTorusElement → TotallyRealModularity.NumberFieldModelExists → GenFree
def FreeOf : Prop := (GenAuto → FontaineMazurUnram False → WithoutGenericity.FontaineMazurCrystallineCMNoGenericity) ∧ (GenFree → (FontaineMazurWithoutRamanujan → FontaineMazurOrdinaryCMNoGenericity) ∧ (ModularityLiftingWithoutRamanujan → ModularityLiftingOrdinaryNoGenericity) ∧ (GaloisRepWeightZeroCMField → WeightZeroGaloisRepCM))
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TotallyRealModularity.SLTwoPerfect EllipticTateModule.BigImagePersistence
noncomputable section
namespace ModularityOverCMFields.GroupElementAvoidance
variable {l : ℕ} [Fact l.Prime]

abbrev NormalClosureRat₂ (k : Fld) : Fld := IntermediateField.normalClosure ℚ k Qb

lemma conj_mem_gal_of_mem_normalClosure (k : Fld) (s g : G) (hg : g ∈ Gal (NormalClosureRat₂ k)) : s * g * s⁻¹ ∈ Gal k := by
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  have : s⁻¹ x ∈ NormalClosureRat₂ k :=
    AlgHom.fieldRange_le_normalClosure (((s⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp k.val) ⟨⟨x, hx⟩, rfl⟩
  have e := CharactersWithLocalConditions.mem_Gal.1 hg _ this
  show s (g (s⁻¹ x)) = x
  rw [e]; exact s.apply_symm_apply x

lemma conj_mem_gal_normalClosure₂ (k : Fld) (s g : G) (hg : g ∈ Gal (NormalClosureRat₂ k)) : s * g * s⁻¹ ∈ Gal (NormalClosureRat₂ k) := by
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  have hle : NormalClosureRat₂ k ≤ (NormalClosureRat₂ k).comap ((s⁻¹ : G) : Qb →ₐ[ℚ] Qb) := normalClosure_le_iff.2 fun f => by
    rintro _ ⟨y, rfl⟩
    exact AlgHom.fieldRange_le_normalClosure (((s⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp f) ⟨y, rfl⟩
  have : s⁻¹ x ∈ NormalClosureRat₂ k := hle hx
  have e := CharactersWithLocalConditions.mem_Gal.1 hg _ this
  show s (g (s⁻¹ x)) = x
  rw [e]; exact s.apply_symm_apply x

lemma mem_gal_normalClosure_of_forall_conj (k : Fld) (g : G) (h : ∀ s : G, s * g * s⁻¹ ∈ Gal k) : g ∈ Gal (NormalClosureRat₂ k) := by
  refine CharactersWithLocalConditions.mem_Gal.2 fun y hy => ?_
  have hle : NormalClosureRat₂ k ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    refine normalClosure_le_iff.2 fun f => ?_
    rintro _ ⟨x, rfl⟩
    let φ : Qb →ₐ[ℚ] Qb := f.liftNormal Qb
    let s : G := AlgEquiv.ofBijective φ (φ.normal_bijective ℚ Qb Qb)
    have hs : s (x : Qb) = f x := f.liftNormal_commutes Qb x
    intro h'
    have key : g (f x) = f x := by
      have e := CharactersWithLocalConditions.mem_Gal.1 (h s⁻¹) x x.2
      rw [← hs]
      have e' : s⁻¹ (g (s (x : Qb))) = x := by simpa [mul_assoc, AlgEquiv.mul_apply] using e
      have := congrArg s e'
      simpa using this
    exact (Subgroup.zpowers_le.2 (show g ∈ MulAction.stabilizer G (f x) from key)) h'.2
  have := hle hy
  exact this ⟨g, Subgroup.mem_zpowers g⟩

lemma unramIn_normalClosure {k : Fld} (un : UnramIn l k) : UnramIn l (NormalClosureRat₂ k) := fun P hP lP g hg =>
  mem_gal_normalClosure_of_forall_conj k g fun s => un (s • P) (EllipticTateModule.BigImagePersistence.max_smul hP s) ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem s l).2 lP) (EllipticTateModule.TeichmullerQuadraticTwisting.conj_mem_inertia_smul_of_mem s hg)

lemma modCyclotomicCharacter_conj (x g : G) : modCyclotomicCharacter l (x * g * x⁻¹) = modCyclotomicCharacter l g := by
  simp [map_mul]

def ConjugatedRestrictionRep {k : Fld} (r : Rep 2 (ZMod l)) (hm : IsHom (Gal k) r) (x : G) : Gal (NormalClosureRat₂ k) →* GL (Fin 2) (ZMod l) where
  toFun g := r (x * g.1 * x⁻¹)
  map_one' := by
    have h1 : (1 : G) ∈ Gal k := (Gal k).one_mem
    have := hm 1 h1 1 h1
    simpa using this
  map_mul' a b := by
    have e : x * (a * b : Gal (NormalClosureRat₂ k)).1 * x⁻¹ = (x * a.1 * x⁻¹) * (x * b.1 * x⁻¹) := by
      simp [mul_assoc]
    rw [e]
    exact hm _ (conj_mem_gal_of_mem_normalClosure k x _ a.2) _ (conj_mem_gal_of_mem_normalClosure k x _ b.2)

lemma Rh_mul_of_mem_Gal_Nc {k N : Fld} {r : Rep 2 (ZMod l)} (hm : IsHom (Gal k) r) (hN : ∀ g ∈ Gal k ⊓ Gal N, r g = 1) (x y : G)
    (hy : y ∈ Gal (NormalClosureRat₂ N)) : ConjugatedRestrictionRep r hm (x * y) = ConjugatedRestrictionRep r hm x := by
  ext1 g
  show r (x * y * g.1 * (x * y)⁻¹) = r (x * g.1 * x⁻¹)
  set b := x * g.1 * x⁻¹
  have hb : b ∈ Gal k := conj_mem_gal_of_mem_normalClosure k x _ g.2
  have ha : x * y * g.1 * (x * y)⁻¹ ∈ Gal k := conj_mem_gal_of_mem_normalClosure k _ _ g.2
  have hc : (x * y * g.1 * (x * y)⁻¹) * b⁻¹ ∈ Gal k ⊓ Gal N := by
    refine ⟨(Gal k).mul_mem ha ((Gal k).inv_mem hb), ?_⟩
    have e : (x * y * g.1 * (x * y)⁻¹) * b⁻¹ = x * (y * (g.1 * y⁻¹ * g.1⁻¹)) * x⁻¹ := by
      simp only [b]; group
    rw [e]
    exact conj_mem_gal_of_mem_normalClosure N x _ ((Gal (NormalClosureRat₂ N)).mul_mem hy (conj_mem_gal_normalClosure₂ N _ _ ((Gal (NormalClosureRat₂ N)).inv_mem hy)))
  have := hm _ ((Gal k).mul_mem ha ((Gal k).inv_mem hb)) _ hb
  rw [inv_mul_cancel_right, hN _ hc, one_mul] at this
  exact this

lemma not_isSquare_of_orderOf_eq_sub_one (hl : 5 ≤ l) {u : (ZMod l)ˣ} (hu : orderOf u = l - 1) : ¬ IsSquare (u : ZMod l) := by
  rintro ⟨e, he⟩
  have e0 : e ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simp at he)
  have hodd : 2 ∣ l - 1 := by
    rcases (Fact.out : l.Prime).eq_two_or_odd with h | h <;> omega
  obtain ⟨m, hm⟩ := hodd
  have : u ^ m = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, he, Units.val_one, ← pow_two, ← pow_mul, ← hm, ZMod.pow_card_sub_one_eq_one e0])
  have := Nat.le_of_dvd (by omega) (hu ▸ orderOf_dvd_of_pow_eq_one this)
  omega
end ModularityOverCMFields.GroupElementAvoidance
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TotallyRealModularity.SLTwoPerfect EllipticTateModule.BigImagePersistence ModularityOverCMFields.GroupElementAvoidance
noncomputable section
namespace ModularityOverCMFields.U

theorem torElOf : NonsplitTorusElementImplication := by
  intro keep
  refine ⟨4, fun l _ k r hC hk un res => ?_⟩
  have hl : 5 ≤ l := hC
  have hm := res.fz.1
  obtain ⟨N, fN, hN⟩ := res.fz.2
  have gal : GalOver k (NormalClosureRat₂ k) := ⟨IntermediateField.le_normalClosure k, fun g _ h hh => conj_mem_gal_normalClosure₂ k g h hh⟩
  have hsl := (keep l k (NormalClosureRat₂ k) r hl inferInstance gal (unramIn_normalClosure un) res).2.1
  have inK : ∀ g ∈ Gal (NormalClosureRat₂ k), g ∈ Gal k := fun g hg => by simpa using conj_mem_gal_of_mem_normalClosure k 1 g hg
  have dt : ∀ (x : G) (h : Gal (NormalClosureRat₂ k)), (ConjugatedRestrictionRep r hm x h).val.det = (modCyclotomicCharacter l h.1 : ZMod l) := fun x h => by
    have := res.det _ (conj_mem_gal_of_mem_normalClosure k x _ h.2)
    rw [TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter, modCyclotomicCharacter_conj] at this
    exact this
  let A : Subgroup (Gal (NormalClosureRat₂ k)) := ((modCyclotomicCharacter l).comp (Gal (NormalClosureRat₂ k)).subtype).ker
  have nA : A.Normal := MonoidHom.normal_ker _
  have memA : ∀ a : Gal (NormalClosureRat₂ k), a ∈ A ↔ modCyclotomicCharacter l a.1 = 1 := fun a => Iff.rfl
  have hA : ∀ x, A.map (ConjugatedRestrictionRep r hm x) = TotallyRealModularity.SLTwoPerfect.Sg l := fun x => by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      refine TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.2 ?_
      rw [dt, (memA a).1 ha]; rfl
    · intro s hs
      obtain ⟨g, hg, e⟩ := hsl s (TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.1 hs)
      have hd : modCyclotomicCharacter l g = 1 := by
        have := res.det g (inK g hg.1)
        rw [e, TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.1 hs, TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter] at this
        exact Units.ext this.symm
      have hgx : x⁻¹ * g * x ∈ Gal (NormalClosureRat₂ k) := by simpa using conj_mem_gal_normalClosure₂ k x⁻¹ g hg.1
      refine ⟨⟨_, hgx⟩, ?_, ?_⟩
      · refine (memA _).2 ?_
        have := modCyclotomicCharacter_conj (l := l) x⁻¹ g
        rw [inv_inv] at this
        rw [this, hd]
      · show r (x * (x⁻¹ * g * x) * x⁻¹) = s
        rw [← e]; congr 1; group
  have : FiniteDimensional ℚ (NormalClosureRat₂ N) := inferInstance
  have : Finite (G ⧸ Gal (NormalClosureRat₂ N)) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal (NormalClosureRat₂ N))
  have : Fintype (G ⧸ Gal (NormalClosureRat₂ N)) := Fintype.ofFinite _
  let ρ : G ⧸ Gal (NormalClosureRat₂ N) → Gal (NormalClosureRat₂ k) →* GL (Fin 2) (ZMod l) := fun q => ConjugatedRestrictionRep r hm q.out
  have cong : ∀ x, ∃ q, ConjugatedRestrictionRep r hm x = ρ q := fun x => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (Gal (NormalClosureRat₂ N)) x
    exact ⟨(x : G ⧸ Gal (NormalClosureRat₂ N)), by
      show _ = ConjugatedRestrictionRep r hm _
      rw [hy, Rh_mul_of_mem_Gal_Nc hm hN x _ y.2]⟩
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have oγ : orderOf γ = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out]
  obtain ⟨u, hu⟩ := unitsToZMod_surjective γ
  obtain ⟨σ₀, hI, hσ⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP u
  have hσH : σ₀ ∈ Gal (NormalClosureRat₂ k) := unramIn_normalClosure un P hP lP hI
  have eσ : modCyclotomicCharacter l σ₀ = γ := by rw [← um_ez_eq_modCyclotomicCharacter, hσ, hu]
  let c : Gal (NormalClosureRat₂ k) := ⟨σ₀, hσH⟩
  have ac : ∀ a ∈ A, modCyclotomicCharacter l (a * c).1 = γ := fun a ha => by
    show modCyclotomicCharacter l (a.1 * σ₀) = γ
    rw [map_mul, (memA a).1 ha, one_mul, eσ]
  have D := dat hl ρ A nA (fun q => hA _)
  obtain ⟨a, ha, hS⟩ := pick D (l - 1) c (fun j a ha => by
    obtain ⟨t, td, tz⟩ := exists_t hl γ.ne_zero
    refine ⟨t * (ρ j (a * c))⁻¹, TotallyRealModularity.SLTwoPerfect.mem_SL2Subgroup.2 ?_, by rwa [inv_mul_cancel_right]⟩
    have e1 : (ρ j (a * c)).val.det = γ := by rw [dt, ac a ha]
    have e3 : (t * (ρ j (a * c))⁻¹) * ρ j (a * c) = t := inv_mul_cancel_right t _
    have e2 : (t * (ρ j (a * c))⁻¹).val.det * (ρ j (a * c)).val.det = t.val.det := by
      rw [← Matrix.det_mul, ← Units.val_mul, e3]
    rw [e1, td] at e2
    exact mul_right_cancel₀ γ.ne_zero (e2.trans (one_mul _).symm)) Finset.univ
  refine ⟨(a * c).1, ?_, fun x => ⟨conj_mem_gal_of_mem_normalClosure k x _ (a * c).2, fun hs => ?_⟩⟩
  · rw [TotallyRealModularity.SLTwoPerfect.eb_eq_modCyclotomicCharacter, ac a ha, orderOf_units, oγ]
  · obtain ⟨q, hq⟩ := cong x
    have nsq : ¬ IsSquare (ConjugatedRestrictionRep r hm x (a * c)).val.det := by
      rw [dt, ac a ha]; exact not_isSquare_of_orderOf_eq_sub_one hl oγ
    have e := pow_one_of_sq hl (ConjugatedRestrictionRep r hm x (a * c)) nsq hs
    refine hS q (Finset.mem_univ _) ?_
    rw [← hq, e]; exact one_mem _
end ModularityOverCMFields.U
end
end
