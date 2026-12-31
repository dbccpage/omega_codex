import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.TraceOneNormOne
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
section
open NumberField Matrix MeasureTheory Filter Set
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (dU continuous_dU dU_map_mul cpt_units)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
def conjInv₂ (c : (AdeleRingProduct E)ˣ) : (AdeleRingProduct E)ˣ := (Units.map (starRingEnd (AdeleRingProduct E)).toMonoidHom c)⁻¹
theorem sinv_val_eq_star_inv (c : (AdeleRingProduct E)ˣ) : (conjInv₂ c).val = star (c⁻¹).val := rfl
theorem continuous_sinv₂ : Continuous (conjInv₂ : (AdeleRingProduct E)ˣ → (AdeleRingProduct E)ˣ) :=
  Units.continuous_iff.2 ⟨star_cont.comp Units.continuous_coe_inv, star_cont.comp Units.continuous_val⟩
theorem aT_U (t : ι → ℝ) (ht : ∀ a, t (u.τ a) = -t a) : (aT t : GL ι (AdeleRingProduct E)) ∈ UG S :=
  dU_mem_UG u fun a => by
    show star (eA (-t (u.τ a)) : AdeleRingProduct E) = eA (t a)
    rw [star_realAdeleElement, ht, neg_neg]
theorem aT_comm (t : ι → ℝ) (z : ι → (AdeleRingProduct E)ˣ) : (aT t : GL ι (AdeleRingProduct E)) * dU z = dU z * aT t := by
  rw [aT, ← dU_map_mul, ← dU_map_mul, mul_comm]
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (dU continuous_dU dU_map_mul cpt_units)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem torus (hU : Unr E) (C1 Cu : Set (AdeleRingProduct E)ˣ)
    (hani : ∀ z : (AdeleRingProduct E)ˣ, z.val * star z.val = 1 → ∃ ε : E, ε * star ε = 1 ∧ ∃ c ∈ C1, z.val = φK E ε * c.val)
    (hid : ∀ z : (AdeleRingProduct E)ˣ, ∃ (q : E) (τ : ℝ) (c : (AdeleRingProduct E)ˣ), q ≠ 0 ∧ c ∈ Cu ∧ z.val = φK E q * eA τ * c.val)
    {b : GL ι (AdeleRingProduct E)} (hbU : b ∈ UG S) (hb : VanishesBelowDepth u.wt 0 b.val) :
    ∃ (ρ : GL ι E) (t : ι → ℝ) (dc : ι → (AdeleRingProduct E)ˣ), thR u.τ (ττ u) ρ = ρ ∧ VanishesBelowDepth u.wt 0 ρ.val ∧
      (∀ a, t (u.τ a) = -t a) ∧ (∀ a, dc a ∈ Cu ∪ conjInv₂ '' Cu ∪ C1) ∧
      ∀ a, ((GeneralLinearGroup.map (φK E) ρ)⁻¹ * b).val a a = eA (t a) * (dc a).val ∧
        φK E (ρ.val a a) * ((GeneralLinearGroup.map (φK E) ρ)⁻¹ * b).val a a = b.val a a := by
  classical
  have hd1 : ∀ a, ∃ (q : E) (τ : ℝ) (c : (AdeleRingProduct E)ˣ), 0 < u.wt a → q ≠ 0 ∧ c ∈ Cu ∧
      b.val a a = φK E q * eA τ * c.val := fun a => by
    obtain ⟨q, τ, c, q0, c1, e⟩ := hid (dz u hb a)
    exact ⟨q, τ, c, fun _ => ⟨q0, c1, e⟩⟩
  choose qf τf cf hqf using hd1
  have hd2 : ∀ a, ∃ (ε : E) (c : (AdeleRingProduct E)ˣ), u.wt a = 0 → ε * star ε = 1 ∧ c ∈ C1 ∧ b.val a a = φK E ε * c.val :=
    fun a => by
      by_cases ha : u.wt a = 0
      · have := diag_sym u hbU hb a
        rw [τ_zero u ha] at this
        obtain ⟨ε, hε, c, hc, e⟩ := hani (dz u hb a) this
        exact ⟨ε, c, fun _ => ⟨hε, hc, e⟩⟩
      · exact ⟨1, 1, fun h => absurd h ha⟩
  choose εf c1f hεf using hd2
  let r : ι → E := fun a => if 0 < u.wt a then qf a else if u.wt a < 0 then (star (qf (u.τ a)))⁻¹ else εf a
  have r0 : ∀ a, r a ≠ 0 := fun a => by
    simp only [r]; split_ifs with h1 h2
    · exact (hqf a h1).1
    · exact inv_ne_zero (star_ne_zero.2 (hqf _ (by rw [u.neg]; omega)).1)
    · intro h0; have := (hεf a (by omega)).1; rw [h0, zero_mul] at this; exact zero_ne_one this
  let ρ : GL ι E := dU fun a => Units.mk0 (r a) (r0 a)
  let t : ι → ℝ := fun a => if 0 < u.wt a then τf a else if u.wt a < 0 then -τf (u.τ a) else 0
  let dc : ι → (AdeleRingProduct E)ˣ := fun a => if 0 < u.wt a then cf a else if u.wt a < 0 then conjInv₂ (cf (u.τ a)) else c1f a
  have hrτ : ∀ a, star (r (u.τ a))⁻¹ = r a := fun a => by
    simp only [r, u.neg, ττ]
    by_cases h1 : 0 < u.wt a
    · rw [if_neg (by omega), if_pos (by omega), if_pos h1, inv_inv, star_star]
    · by_cases h2 : u.wt a < 0
      · rw [if_pos (by omega), if_neg h1, if_pos h2, star_inv₀]
      · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, τ_zero u (by omega), star_inv₀]
        exact inv_eq_of_mul_eq_one_left (hεf a (by omega)).1
  refine ⟨ρ, t, dc, Units.ext (Matrix.ext fun a c => ?_), fun a c hac => diagonal_apply_ne _ (by rintro rfl; omega),
    fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [unitaryInvolution_apply u.τ (ττ u)]
    show star ((diagonal fun i => ((Units.mk0 (r i) (r0 i))⁻¹ : Eˣ).val) (u.τ c) (u.τ a)) = (diagonal fun i => r i) a c
    by_cases ea : a = c
    · subst ea; rw [diagonal_apply_eq, diagonal_apply_eq]
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact hrτ a
    · rw [diagonal_apply_ne _ (fun h => ea (u.inj (by rw [← neg_inj, ← u.neg, ← u.neg, h]))), diagonal_apply_ne _ ea,
        star_zero]
  · simp only [t, u.neg, ττ]
    split_ifs <;> first | (exfalso; omega) | ring1 | simp
  · simp only [dc]
    split_ifs with h1 h2
    · exact .inl (.inl (hqf a h1).2.1)
    · exact .inl (.inr ⟨_, (hqf _ (by rw [u.neg]; omega)).2.1, rfl⟩)
    · exact .inr (hεf a (by omega)).2.1
  · have hv : ((GeneralLinearGroup.map (φK E) ρ)⁻¹ * b).val a a = φK E (r a)⁻¹ * b.val a a := by
      rw [← map_inv, Units.val_mul]
      show ((diagonal fun i => ((Units.mk0 (r i) (r0 i))⁻¹ : Eˣ).val).map (φK E) * b.val) a a = _
      rw [diagonal_map (map_zero _), diagonal_mul]; rfl
    have hφ : φK E (r a) * φK E (r a)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (r0 a), map_one]
    have hρa : ρ.val a a = r a := diagonal_apply_eq _ _
    refine ⟨?_, by rw [hv, hρa, ← mul_assoc, hφ, one_mul]⟩
    rw [hv]
    simp only [dc, t, r]
    by_cases h1 : 0 < u.wt a
    · rw [if_pos h1, if_pos h1, if_pos h1, (hqf a h1).2.2, ← mul_assoc, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (hqf a h1).1, map_one, one_mul]
    by_cases h2 : u.wt a < 0
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_neg h1, if_pos h2, sinv_val_eq_star_inv]
      have h3 : 0 < u.wt (u.τ a) := by rw [u.neg]; omega
      obtain ⟨q0, -, eq⟩ := hqf (u.τ a) h3
      have ds := diag_sym u hbU hb a
      rw [eq, star_mul, star_mul, star_realAdeleElement, ← φ_star] at ds
      have ee : (eA (τf (u.τ a)) : AdeleRingProduct E) * eA (-τf (u.τ a)) = 1 := by rw [mul_comm]; exact LocalHarmonicAnalysis.FlathNumberField.e_neg _
      have ec : star (cf (u.τ a)).val * star ((cf (u.τ a))⁻¹).val = 1 := by
        rw [← star_mul', (cf (u.τ a)).mul_inv, star_one]
      calc _ = φK E (star (qf (u.τ a))) * b.val a a * ((eA (τf (u.τ a)) * eA (-τf (u.τ a))) *
            (star (cf (u.τ a)).val * star ((cf (u.τ a))⁻¹).val)) := by rw [ee, ec, one_mul, mul_one, inv_inv]
        _ = (b.val a a * (star (cf (u.τ a)).val * (eA (τf (u.τ a)) * φK E (star (qf (u.τ a)))))) *
            (eA (-τf (u.τ a)) * star ((cf (u.τ a))⁻¹).val) := by ring
        _ = _ := by rw [ds, one_mul]
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h1, if_neg h2, LocalHarmonicAnalysis.FlathNumberField.e_zero, one_mul,
        (hεf a (by omega)).2.2, ← mul_assoc, ← map_mul, inv_mul_cancel₀, map_one, one_mul]
      intro h0; have := (hεf a (by omega)).1; rw [h0, zero_mul] at this; exact zero_ne_one this
end Red
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Set
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
namespace Red
open UnitaryLift SymplecticTransfer AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.Red (dU continuous_dU dU_map_mul cpt_units)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eC eR eV LogIdeleNorm ideleToAdele adK eA aT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
theorem sieg (hU : Unr E) : StSieg u := by
  classical
  obtain ⟨C0, hpot⟩ := pot u hU
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  set D := adK χ
  have d0 : 0 < D.d := one_pos.trans_le D.d1
  obtain ⟨Cid, hCid, hid⟩ := D.idele
  set Cu := {c : (AdeleRingProduct E)ˣ | c.val ∈ Cid ∧ (c⁻¹).val ∈ Cid} with hCud
  have hCu : IsCompact Cu := cpt_units hCid
  obtain ⟨C1, hC1, hani⟩ := aniso (E := E)
  obtain ⟨ωN, hωN, hωNr, hred⟩ := stUniRed E ι S u
  set Kd := Cu ∪ conjInv₂ '' Cu ∪ C1 with hKdd
  have hKd : IsCompact Kd := (hCu.union (hCu.image continuous_sinv₂)).union hC1
  obtain ⟨OneCoboundary, hBd1⟩ := D.lg.2.2 (Units.val '' Kd) (hKd.image Units.continuous_val)
  obtain ⟨Bd2, hBd2⟩ := D.lg.2.2 ((fun c : (AdeleRingProduct E)ˣ => (c⁻¹).val) '' Kd) (hKd.image Units.continuous_coe_inv)
  have hLd : ∀ c ∈ Kd, |D.L c.val| ≤ |OneCoboundary| + |Bd2| := fun c hc => by
    have a1 := hBd1 _ ⟨c, hc, rfl⟩ c.isUnit
    have a2 := hBd2 _ ⟨c, hc, rfl⟩ (c⁻¹).isUnit
    rw [D.L_inv] at a2
    rw [abs_le]; constructor <;> linarith [le_abs_self OneCoboundary, le_abs_self Bd2, abs_nonneg OneCoboundary, abs_nonneg Bd2]
  set Ωgl := ωN * dU '' (univ.pi fun _ => Kd) with hΩd
  have hΩgl : IsCompact Ωgl := hωN.mul ((isCompact_univ_pi fun _ => hKd).image continuous_dU)
  refine ⟨Subtype.val ⁻¹' Ωgl, (C0 + 2 * (|OneCoboundary| + |Bd2|)) / D.d,
    ⟨isClosed_adelicUnitaryGroup₂.isClosedEmbedding_subtypeVal.isCompact_preimage hΩgl, ?_⟩, fun g => ?_⟩
  · rintro ω ⟨n, hn, d, ⟨f, -, rfl⟩, e⟩ a c hac
    show ω.1.val a c = 0
    rw [← e]
    show (n.val * diagonal fun i => (f i).val) a c = 0
    rw [mul_diagonal, hωNr n hn a c hac.le, one_apply_ne (fun h => by rw [h] at hac; omega), zero_mul]
  obtain ⟨γ, hγ, b, k, hk, hkU, hbU, hb, e, hroot⟩ := hpot g.1 g.2
  obtain ⟨ρ, t, dc, hρ, hρD, ht, hdc, hdiag⟩ := torus u hU C1 Cu hani (fun z => by
    obtain ⟨q, τ, c, q0, c1, c2, e⟩ := hid z; exact ⟨q, τ, c, q0, ⟨c1, c2⟩, e⟩) hbU hb
  have hρU := rat_U u hρ
  set b1 := (GeneralLinearGroup.map (φK E) ρ)⁻¹ * b with hb1d
  have hb1U : b1 ∈ UG S := mul_mem (inv_mem hρU) hbU
  have hb1 : VanishesBelowDepth u.wt 0 b1.val := by
    have : VanishesBelowDepth u.wt 0 ((GeneralLinearGroup.map (φK E) ρ)⁻¹).val := by
      rw [← map_inv]; exact Dp_map _ (by rw [Matrix.coe_units_inv]; exact Dp_inv hρD ((Matrix.isUnit_iff_isUnit_det _).1 ρ.isUnit))
    have h2 := this.mul hb; rw [add_zero] at h2; exact h2
  set dg := dU (dz u hb1) with hdgd
  have hdg : dg = aT t * dU dc := Units.ext (by
    show (diagonal fun i => b1.val i i) = (diagonal fun i => (eA (t i) : AdeleRingProduct E)) * diagonal fun i => (dc i).val
    rw [diagonal_mul_diagonal]; congr 1; funext a; exact (hdiag a).1)
  have hdgU : dg ∈ UG S := dU_dz_mem_UG u hb1U hb1
  set n := b1 * dg⁻¹ with hnd
  have hnU : n ∈ UG S := mul_mem hb1U (inv_mem hdgU)
  obtain ⟨ν, hνU, -, hνω⟩ := hred n hnU (rad_of u hb1)
  have haU : (aT t : GL ι (AdeleRingProduct E)) ∈ UG S := aT_U u t ht
  have hdcU : dU dc ∈ UG S := by
    have : dU dc = (aT t)⁻¹ * dg := by rw [hdg]; group
    rw [this]; exact mul_mem (inv_mem haU) hdgU
  refine ⟨⟨GeneralLinearGroup.map (φK E) (ν * ρ⁻¹ * γ), by
    rw [map_mul, map_mul, map_inv]; exact mul_mem (mul_mem hνU (inv_mem hρU)) hγ⟩,
    Subgroup.mem_subgroupOf.2 ⟨_, rfl⟩, t, ⟨GeneralLinearGroup.map (φK E) ν * n * dU dc, by
      exact mul_mem (mul_mem hνU hnU) hdcU⟩, ⟨_, hνω, dU dc, ⟨dc, fun a _ => hdc a, rfl⟩, rfl⟩, ⟨aT t, haU⟩,
    ⟨k, hkU⟩, Subgroup.mem_subgroupOf.2 hk, Subtype.ext ?_, rfl, fun i j hij => ?_⟩
  · show GeneralLinearGroup.map (φK E) (ν * ρ⁻¹ * γ) * g.1 = GeneralLinearGroup.map (φK E) ν * n * dU dc * aT t * k
    have h1 : dU dc * aT t = dg := by rw [hdg, aT_comm]
    calc GeneralLinearGroup.map (φK E) (ν * ρ⁻¹ * γ) * g.1 = GeneralLinearGroup.map (φK E) ν *
          (GeneralLinearGroup.map (φK E) ρ)⁻¹ * (GeneralLinearGroup.map (φK E) γ * g.1) := by
          rw [map_mul, map_mul, map_inv]; group
      _ = GeneralLinearGroup.map (φK E) ν * b1 * k := by rw [e, hb1d]; group
      _ = GeneralLinearGroup.map (φK E) ν * n * (dU dc * aT t) * k := by rw [h1, hnd]; group
      _ = _ := by group
  ·
    have Lb : ∀ a, D.L (b.val a a) = D.d * t a + D.L (dc a).val := fun a => by
      have hr : IsUnit (φK E (ρ.val a a)) := by
        have : ρ.val a a ≠ 0 := fun h => by
          have := Dp_unit_diag u.inj hρD a; rw [h, mul_zero] at this; exact zero_ne_one this
        exact (IsUnit.mk0 _ this).map _
      have e1 := (hdiag a).2
      rw [(hdiag a).1] at e1
      rw [← e1, D.lg.1 _ _ hr ((LocalHarmonicAnalysis.FlathNumberField.e_unit _).mul (dc a).isUnit), D.lg.1 _ _ (LocalHarmonicAnalysis.FlathNumberField.e_unit _) (dc a).isUnit,
        D.Le]
      have : D.L (φK E (ρ.val a a)) = 0 := D.lg.2.1 _ (fun h => by rw [h, map_zero] at hr; exact not_isUnit_zero hr)
      rw [this, zero_add]
    have := hroot i j hij
    have l1 := Lb i
    have l2 := Lb j
    have m1 := hLd _ (hdc i)
    have m2 := hLd _ (hdc j)
    change D.L _ - D.L _ ≤ C0 at this
    rw [le_div_iff₀ d0]
    rw [abs_le] at m1 m2
    nlinarith
end Red
theorem tSieg : UnitarySiegelSetAll := fun _ _ _ _ _ _ _ _ u hU => Red.sieg u hU
end UnitaryWhittaker
end
end
section
namespace UnitaryWhittaker
theorem tIwa' : IwasawaDecompositionAll := iwasawaDecompositionAll_holds
theorem tSieg' : UnitarySiegelSetAll := tSieg
end UnitaryWhittaker
end
