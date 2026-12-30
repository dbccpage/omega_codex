import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.LocalRoots
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def aL (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k) : List (ℂ × Bool × Fin m) :=
  (atoms T π w).toList
def atomBases (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k) (Q : ℕ) (t : Fin m → ℝ)
    (u : ℂ) : Fin (aL T π w).length → ℂ := fun i => zA Q t u (aL T π w)[i.1]
def ss (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k) :
    Fin (aL T π w).length → Bool := fun i => ((aL T π w)[i.1]).2.1

theorem Pm_zz_eq_sum_atoms (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k) (Q : ℕ)
    (t : Fin m → ℝ) (u : ℂ) (d : ℕ) :
    SignedPowerSum (atomBases T π w Q t u) (ss T π w) d = ((atoms T π w).map fun x => sg x.2.1 * zA Q t u x ^ d).sum := by
  unfold SignedPowerSum atomBases ss
  rw [Fin.sum_univ_fun_getElem (aL T π w) (fun x => sg x.2.1 * zA Q t u x ^ d)]
  conv_rhs => rw [← Multiset.coe_toList (atoms T π w)]
  rw [Multiset.map_coe, Multiset.sum_coe]
  rfl

def eI {B : Places} (v : B.V) (hv : ¬ B.split v) : ℕ+ ≃ {p : B.P // pl p = v} where
  toFun m := ⟨⟨(v, false, m), fun h => absurd h (by simp)⟩, rfl⟩
  invFun p := p.1.1.2.2
  left_inv m := rfl
  right_inv p := by
    obtain ⟨⟨⟨v', b, m⟩, hp⟩, hpv⟩ := p
    simp only [pl] at hpv
    subst hpv
    cases b
    · rfl
    · exact absurd (hp rfl) hv

def eS {B : Places} (v : B.V) (hv : B.split v) : Bool × ℕ+ ≃ {p : B.P // pl p = v} where
  toFun bm := ⟨⟨(v, bm.1, bm.2), fun _ => hv⟩, rfl⟩
  invFun p := (p.1.1.2.1, p.1.1.2.2)
  left_inv bm := rfl
  right_inv p := by
    obtain ⟨⟨⟨v', b, m⟩, hp⟩, hpv⟩ := p
    simp only [pl] at hpv
    subst hpv
    rfl

theorem sqrt_sq_c (m : ℕ) : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m)]; simp

theorem sqrt_ne_c (m : ℕ+) : (Real.sqrt (m : ℕ) : ℂ) ≠ 0 := by
  have : 0 < Real.sqrt (m : ℕ) := Real.sqrt_pos.2 (by exact_mod_cast m.pos)
  exact_mod_cast this.ne'

theorem Ju_eI_eq_Pm_div_sqrt (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (v : (base T).V) (hv : ¬ (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) (d : ℕ+) :
    DualShiftDifference (W0 T Tw n gc) π t u (eI v hv d).1 =
      SignedPowerSum (atomBases T π v.1 ((places k).q v) t u) (ss T π v.1) d / (Real.sqrt (d : ℕ) : ℂ) := by
  have hw : wOf (eI v hv d).1 = v.1 := by simp [wOf, eI]
  rw [key T Tw n gc π t u (eI v hv d).1 hvS d.pos (by rw [hw]; rfl), Pm_zz_eq_sum_atoms, hw]
  rfl

theorem Ju_eS_false_eq_Pm_div_sqrt (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (v : (base T).V) (hv : (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) (d : ℕ+) :
    DualShiftDifference (W0 T Tw n gc) π t u (eS v hv (false, d)).1 =
      SignedPowerSum (atomBases T π v.1 ((places k).q v) t u) (ss T π v.1) d / (Real.sqrt (d : ℕ) : ℂ) := by
  have hw : wOf (eS v hv (false, d)).1 = v.1 := by simp [wOf, eS]
  rw [key T Tw n gc π t u (eS v hv (false, d)).1 hvS d.pos (by rw [hw]; rfl), Pm_zz_eq_sum_atoms, hw]
  rfl

theorem Ju_eS_true_eq_Pm_div_sqrt (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (v : (base T).V) (hv : (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) (d : ℕ+) :
    DualShiftDifference (W0 T Tw n gc) π t u (eS v hv (true, d)).1 =
      SignedPowerSum (atomBases T π (conjOf v.1) ((places k).q v) t u) (ss T π (conjOf v.1)) d / (Real.sqrt (d : ℕ) : ℂ) := by
  have hw : wOf (eS v hv (true, d)).1 = conjOf v.1 := by simp [wOf, eS]
  have hQ : Ideal.absNorm (wOf (eS v hv (true, d)).1).asIdeal = (places k).q (pl (eS v hv (true, d)).1) := by
    rw [hw]; exact ArtinGaloisProofs.g1true.absNorm_conjOf v.1
  rw [key T Tw n gc π t u (eS v hv (true, d)).1 hvS d.pos hQ, Pm_zz_eq_sum_atoms, hw]
  rfl

theorem localExponentialFactor_Ju_eq_Gin (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (v : (base T).V) (hv : ¬ (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) (hz : ∀ i, ‖atomBases T π v.1 ((places k).q v) t u i‖ < 1) :
    LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) π t u) = Gin (atomBases T π v.1 ((places k).q v) t u) (ss T π v.1) := by
  rw [← exp_inert _ _ hz]
  unfold LocalExponentialFactor
  rw [← (eI v hv).tsum_eq, ← (eI v hv).tsum_eq]
  congr 2
  · apply HasSum.tsum_eq
    refine (hasSum_odd_signedPowerSum_div _ _ hz).congr_fun fun d => ?_
    rw [Ju_eI_eq_Pm_div_sqrt T Tw n gc π t u v hv hvS d]
    have hmu : mu ((eI v hv) d).1 = if Odd (d : ℕ) then 1 else 0 := by
      show (if ¬ (base T).split v ∧ Odd (d : ℕ) then (1 : ℂ) else 0) = _
      simp [hv]
    have hdeg : deg ((eI v hv) d).1 = (d : ℕ) := rfl
    rw [hmu, hdeg]
    have := sqrt_sq_c (d : ℕ)
    have h0 := sqrt_ne_c d
    field_simp
    rw [← this]; ring
  · congr 1
    apply HasSum.tsum_eq
    refine (hasSum_signedPowerSum_mul_div _ _ _ _ fun i j => norm_mul_lt (hz i) (hz j)).congr_fun fun d => ?_
    have hbar : bar ((eI v hv) d).1 = ((eI v hv) d).1 := by unfold bar; exact dif_neg hv
    rw [hbar, Ju_eI_eq_Pm_div_sqrt T Tw n gc π t u v hv hvS d]
    have := sqrt_sq_c (d : ℕ)
    have h0 := sqrt_ne_c d
    field_simp
    rw [← this]; ring

theorem localExponentialFactor_Ju_eq_Gsp (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (v : (base T).V) (hv : (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S)
    (hz : ∀ i j, ‖atomBases T π v.1 ((places k).q v) t u i * atomBases T π (conjOf v.1) ((places k).q v) t u j‖ < 1) :
    LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) π t u) = Gsp (atomBases T π v.1 ((places k).q v) t u) (ss T π v.1)
      (atomBases T π (conjOf v.1) ((places k).q v) t u) (ss T π (conjOf v.1)) := by
  rw [← exp_split _ _ _ _ hz]
  unfold LocalExponentialFactor
  rw [← (eS v hv).tsum_eq, ← (eS v hv).tsum_eq]
  have hbar : ∀ b d, bar ((eS v hv) (b, d)).1 = ((eS v hv) (!b, d)).1 := by
    intro b d
    unfold bar
    exact dif_pos hv
  have hf := hasSum_signedPowerSum_mul_div _ (ss T π v.1) _ (ss T π (conjOf v.1)) hz
  set Tv := ∑ i, ∑ j, sg (ss T π v.1 i) * sg (ss T π (conjOf v.1) j) *
    NegLogOneSubFunction (atomBases T π v.1 ((places k).q v) t u i * atomBases T π (conjOf v.1) ((places k).q v) t u j)
  have h0 : (∑' bd : Bool × ℕ+, mu ((eS v hv) bd).1 * DualShiftDifference (W0 T Tw n gc) π t u ((eS v hv) bd).1 /
      (Real.sqrt (deg ((eS v hv) bd).1) : ℂ)) = 0 := by
    apply HasSum.tsum_eq
    refine hasSum_zero.congr_fun fun bd => ?_
    have hmu : mu ((eS v hv) bd).1 = 0 := by
      show (if ¬ (base T).split v ∧ Odd (bd.2 : ℕ) then (1 : ℂ) else 0) = 0
      simp [hv]
    rw [hmu]; simp
  have h2 : (∑' bd : Bool × ℕ+, DualShiftDifference (W0 T Tw n gc) π t u ((eS v hv) bd).1 *
      DualShiftDifference (W0 T Tw n gc) π t u (bar ((eS v hv) bd).1)) = Tv + Tv := by
    apply HasSum.tsum_eq
    refine ((Equiv.boolProdEquivSum ℕ+).symm.hasSum_iff).1 (HasSum.sum ?_ ?_)
    · refine hf.congr_fun fun d => ?_
      show DualShiftDifference (W0 T Tw n gc) π t u ((eS v hv) (false, d)).1 * DualShiftDifference (W0 T Tw n gc) π t u (bar ((eS v hv) (false, d)).1) = _
      rw [hbar, Bool.not_false, Ju_eS_false_eq_Pm_div_sqrt T Tw n gc π t u v hv hvS, Ju_eS_true_eq_Pm_div_sqrt T Tw n gc π t u v hv hvS]
      have := sqrt_sq_c (d : ℕ)
      have h0 := sqrt_ne_c d
      field_simp
      rw [← this]; ring
    · refine hf.congr_fun fun d => ?_
      show DualShiftDifference (W0 T Tw n gc) π t u ((eS v hv) (true, d)).1 * DualShiftDifference (W0 T Tw n gc) π t u (bar ((eS v hv) (true, d)).1) = _
      rw [hbar, Bool.not_true, Ju_eS_false_eq_Pm_div_sqrt T Tw n gc π t u v hv hvS, Ju_eS_true_eq_Pm_div_sqrt T Tw n gc π t u v hv hvS]
      have := sqrt_sq_c (d : ℕ)
      have h0 := sqrt_ne_c d
      field_simp
      rw [← this]; ring
  rw [h0, h2]
  congr 1; ring

theorem localExponentialFactor_Ju_eq_one_of_mem_S (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) {m : ℕ}
    (π : Fin m → (base T).Form) (t : Fin m → ℝ) (u : ℂ) (v : (base T).V) (hvS : v ∈ (W0 T Tw n gc).S) :
    LocalExponentialFactor v (DualShiftDifference (W0 T Tw n gc) π t u) = 1 := by
  have hJ : ∀ p : {p : (base T).P // pl p = v}, DualShiftDifference (W0 T Tw n gc) π t u p.1 = 0 := by
    intro p
    rw [Ju_apply_eq_sum_sub_sum]
    have : pl p.1 ∈ (W0 T Tw n gc).S := by rw [p.2]; exact hvS
    simp [TowerWithFamilies.dat, off, this]
  unfold LocalExponentialFactor
  simp [hJ]

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
