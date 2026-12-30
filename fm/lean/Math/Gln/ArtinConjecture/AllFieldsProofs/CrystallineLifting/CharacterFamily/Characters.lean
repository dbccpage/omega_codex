import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterFamily.Degrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineUnitCharacters
open PadicHodge PeriodModule.UnitValueMap
open ArtinAllFieldsProofs.CrystallinePath (H0 K0 IsChi IsUnr)
variable {p : ℕ} [Fact p.Prime]

abbrev dg1 (ψ : Γ p → (Qp p)ˣ) : LRep p 1 := dgL fun _ : Fin 1 => ψ

theorem character_map_mul_of_isRep₃ {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hr : IsRepL H (dg1 ψ)) {a b : Γ p} (ha : a ∈ H)
    (hb : b ∈ H) : (ψ (a * b) : Qp p) = ψ a * ψ b := by
  have := congrArg (fun X : GL (Fin 1) (Qp p) => X.val 0 0) (hr.2.1 a ha b hb)
  simpa [dg1, dgL, Matrix.mul_apply] using this

theorem character_map_one_of_isRep {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hr : IsRepL H (dg1 ψ)) : (ψ 1 : Qp p) = 1 := by
  have h := character_map_mul_of_isRep₃ hr H.one_mem H.one_mem
  rw [mul_one] at h
  exact (mul_eq_left₀ (Units.ne_zero _)).1 h.symm

theorem norm_character_eq_one₇ {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hr : IsRepL H (dg1 ψ)) {g : Γ p} (hg : g ∈ H) :
    ‖(ψ g : Qp p)‖ = 1 := by
  have le : ∀ x ∈ H, ‖(ψ x : Qp p)‖ ≤ 1 := fun x hx => by
    have := EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hr x hx 0 0
    simpa [dg1, dgL] using this
  refine le_antisymm (le g hg) ?_
  have e := character_map_mul_of_isRep₃ hr hg (H.inv_mem hg)
  rw [mul_inv_cancel, character_map_one_of_isRep hr] at e
  calc (1 : ℝ) = ‖(ψ g : Qp p)‖ * ‖(ψ g⁻¹ : Qp p)‖ := by rw [← norm_mul, ← e, norm_one]
    _ ≤ ‖(ψ g : Qp p)‖ := mul_le_of_le_one_right (norm_nonneg _) (le _ (H.inv_mem hg))

open Classical in
def ou (E : PadicCoeffField p) (x : (Qp p)ˣ) : (OE E)ˣ :=
  if h : ∃ y : (OE E)ˣ, unitValue y = x then h.choose else 1

theorem uval_ou_eq {E : PadicCoeffField p} {x : (Qp p)ˣ} (hx : (x : Qp p) ∈ E) (hn : ‖(x : Qp p)‖ = 1) : unitValue (ou E x) = x := by
  have h : ∃ y : (OE E)ˣ, unitValue y = x := by
    refine ⟨⟨⟨(x : Qp p), hx, hn.le⟩, ⟨((x⁻¹ : (Qp p)ˣ) : Qp p), ?_, ?_⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩, rfl⟩
    · rw [Units.val_inv_eq_inv_val]; exact inv_mem hx
    · rw [Units.val_inv_eq_inv_val, norm_inv, hn, inv_one]
  rw [ou, dif_pos h]; exact h.choose_spec

def integralUnitCharacter₂ (E : PadicCoeffField p) (ψ : Γ p → (Qp p)ˣ) : Γ p → (OE E)ˣ := fun g => ou E (ψ g)

section
variable {E : PadicCoeffField p} {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hr : IsRepL H (dg1 ψ))
  (hE : ∀ g ∈ H, (ψ g : Qp p) ∈ E)
include hr hE

theorem val_integralUnitCharacter {g : Γ p} (hg : g ∈ H) : unitValue (integralUnitCharacter₂ E ψ g) = ψ g := uval_ou_eq (hE g hg) (norm_character_eq_one₇ hr hg)

theorem integralUnitCharacter_isCharacter : PeriodModule.ChR H (integralUnitCharacter₂ E ψ) := by
  refine isContinuousRep_of_norm_sub_one_le hr.1 ?_ (fun a ha b hb => ?_) fun k => ?_
  · rw [val_integralUnitCharacter hr hE H.one_mem]; exact character_map_one_of_isRep hr
  · rw [val_integralUnitCharacter hr hE (H.mul_mem ha hb), val_integralUnitCharacter hr hE ha, val_integralUnitCharacter hr hE hb]; exact character_map_mul_of_isRep₃ hr ha hb
  · obtain ⟨U, hU, h⟩ := PeriodModule.LocalRepContinuity.exists_open_subgroup_norm_sub_one_le₂ hr k
    refine ⟨U, hU, fun g hg gH => ?_⟩
    rw [val_integralUnitCharacter hr hE gH]
    simpa [dg1, dgL, Matrix.sub_apply] using h g hg gH 0 0

theorem chL_integralUnitCharacter {g : Γ p} (hg : g ∈ H) : PeriodModule.chL (integralUnitCharacter₂ E ψ) g = dg1 ψ g := by
  refine Units.ext ?_
  show Matrix.diagonal _ = Matrix.diagonal _
  exact congrArg _ (funext fun _ => val_integralUnitCharacter hr hE hg)

theorem integralUnitCharacter_crystalline {f : ℕ} {A : Qp p} {e : Γ p → ℤ} (hc : Crys H (dg1 ψ))
    (hf : EichlerShimuraIwahori.HasFrobeniusMatrix H (dg1 ψ) f (Matrix.scalar (Fin 1) A)) (hd : ∀ δ, PhiModuleTheory.T.DBs (dg1 ψ) δ ![e δ]) :
    Classicality.IsCrystallineCharacter H f (integralUnitCharacter₂ E ψ) A e :=
  ⟨integralUnitCharacter_isCharacter hr hE, PeriodModule.WedgeCloseness.crys_congr (fun g hg => (chL_integralUnitCharacter hr hE hg).symm) hc,
    PeriodModule.WedgeCloseness.frobeniusMatrix_congr₄ (fun g hg => (chL_integralUnitCharacter hr hE hg).symm) hf,
    fun δ => PeriodModule.WedgeCloseness.deRhamBasis_congr_of_eqOn hr.1 (fun g hg => (chL_integralUnitCharacter hr hE hg).symm) (hd δ)⟩

end

theorem crystalline_data_of_integral_character {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p} {e : Γ p → ℤ}
    (h : Classicality.IsCrystallineCharacter H f η A e) (φ : Γ p → (Qp p)ˣ) (hv : ∀ g ∈ H, (φ g : Qp p) = unitValue (η g)) :
    Crys H (dg1 φ) ∧ EichlerShimuraIwahori.HasFrobeniusMatrix H (dg1 φ) f (Matrix.scalar (Fin 1) A) ∧ ∀ δ, PhiModuleTheory.T.DBs (dg1 φ) δ ![e δ] := by
  have he : ∀ g ∈ H, PeriodModule.chL η g = dg1 φ g := fun g hg => by
    refine Units.ext ?_
    show Matrix.diagonal _ = Matrix.diagonal _
    exact congrArg _ (funext fun _ => (hv g hg).symm)
  exact ⟨PeriodModule.WedgeCloseness.crys_congr he h.2.1, PeriodModule.WedgeCloseness.frobeniusMatrix_congr₄ he h.2.2.1,
    fun δ => PeriodModule.WedgeCloseness.deRhamBasis_congr_of_eqOn h.1.op he (h.2.2.2 δ)⟩

open Classical in
theorem integralUnitCharacter_chi_crystalline {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) {E : PadicCoeffField p} (hE : K0 p ≤ E) {H : Subgroup (Γ p)}
    (hle : H ≤ H0 p) (hop : IsOpen (H : Set (Γ p))) (t : ℕ) :
    Classicality.IsCrystallineCharacter H (2 * t) (integralUnitCharacter₂ E χ) ((p : Qp p)⁻¹ ^ t) (fun δ => if δ ∈ H0 p then (-1 : ℤ) else 0) := by
  refine integralUnitCharacter_crystalline (PeriodModule.CrystallineDataRestriction.isRepL_res hχ.crys.1 hle hop) (fun g hg => hE (hχ.val g (hle hg)))
    (PeriodModule.CrystallineDataRestriction.crys_res hχ.crys hle hop) (PeriodModule.CrystallineDataRestriction.frobeniusMatrix_restrict (PeriodModule.NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow hχ.root t) hle) fun δ => ?_
  have hc : Crys (H0 p) (SemistableCompatibility.ch1 χ) := hχ.crys
  have hL := SemistableCompatibility.A.lawN p
  obtain ⟨v, hv⟩ := PhiModuleTheory.T.DeRhamEigenbasisOfInvariant.exists_dBs_of_deR (hL.dR 1 _ _ (hL.cris 1 _ _ hc)) δ
  have h2 := PadicHodge.W.hasHodgeTateWeights_unique ((PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis hv).has hc.1) (hχ.ht δ)
  have hv0 : v 0 = (if δ ∈ H0 p then (-1 : ℤ) else 0) := by simpa using h2
  convert hv using 2
  exact funext fun i => by fin_cases i; simpa using hv0.symm

theorem deg_zero_mul {F g : Γ p} {f : ℕ} (hF : Deg F 0 f) (hg : Deg g 0 f) : Deg (g * F⁻¹) 0 0 :=
  PhiModuleTheory.G.DegreeDeterminantNorm.deg_cancel f (by simpa [add_comm] using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul hg (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv hF))

theorem unr_frob {u : Γ p → (Qp p)ˣ} {z : Qp p} (hu : IsUnr u z) {g : Γ p} (hg : g ∈ H0 p) {t : ℕ}
    (hd : Deg g 0 (2 * t)) : (u g : Qp p) = z ^ t := by
  obtain ⟨F, hF, hdF⟩ := exists_F2 (p := p)
  have hdt : Deg (F ^ t) 0 (2 * t) := by simpa [mul_comm] using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hdF t
  have hFt : ∀ s, (u (F ^ s) : Qp p) = z ^ s := by
    intro s
    induction s with
    | zero => rw [pow_zero, pow_zero]; exact character_map_one_of_isRep hu.rep
    | succ s ih => rw [pow_succ, character_map_mul_of_isRep₃ hu.rep (pow_mem hF s) hF, ih, hu.frob F hF hdF, pow_succ]
  have h0 := hu.inert _ ((H0 p).mul_mem hg ((H0 p).inv_mem (pow_mem hF t))) (deg_zero_mul hdt hd)
  have e : g = g * (F ^ t)⁻¹ * F ^ t := by group
  rw [e, character_map_mul_of_isRep₃ hu.rep ((H0 p).mul_mem hg ((H0 p).inv_mem (pow_mem hF t))) (pow_mem hF t), h0, hFt]
  simp

theorem integralUnitCharacter_unramified_value {u : Γ p → (Qp p)ˣ} {z : Qp p} (hu : IsUnr u z) {E : PadicCoeffField p} (hE : K0 p ≤ E) {H : Subgroup (Γ p)}
    (hle : H ≤ H0 p) (hop : IsOpen (H : Set (Γ p))) (t : ℕ) :
    PeriodModule.IsUnramifiedCharWithValue₂ H (2 * t) (integralUnitCharacter₂ E u) (z ^ t) := by
  have hr := PeriodModule.CrystallineDataRestriction.isRepL_res hu.rep hle hop
  have hv : ∀ g ∈ H, (u g : Qp p) ∈ E := fun g hg => hE (hu.val g (hle hg))
  refine ⟨integralUnitCharacter_isCharacter hr hv, fun g hg hd => Units.ext (Subtype.ext ?_), fun g hg hd => ?_⟩
  · show unitValue (integralUnitCharacter₂ E u g) = _
    rw [val_integralUnitCharacter hr hv hg, hu.inert g (hle hg) hd]; rfl
  · show unitValue (integralUnitCharacter₂ E u g) = _
    rw [val_integralUnitCharacter hr hv hg]; exact unr_frob hu (hle hg) hd

theorem unramified_eq_of_frobenius_value_eq {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (hf : PeriodModule.RDx H f) {u v : Γ p → (OE E)ˣ} {z : Qp p}
    (hu : PeriodModule.IsUnramifiedCharWithValue₂ H f u z) (hv : PeriodModule.IsUnramifiedCharWithValue₂ H f v z) : ∀ g ∈ H, u g = v g := by
  have hu1 : PeriodModule.Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((u h : (OE E)ˣ) : OE E)) := hu.1
  have hv1 : PeriodModule.Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((v h : (OE E)ˣ) : OE E)) := hv.1
  have key : PeriodModule.IsUnramifiedCharWithValue₂ H f (u * v ^ (-1 : ℤ)) 1 := by
    refine ⟨isContinuousRep_char_mul hu1.op hu1 (isContinuousRep_char_zpow hu1.op hv1 (-1)), fun g hg hd => ?_, fun g hg hd => ?_⟩
    · simp [hu.2.1 g hg hd, hv.2.1 g hg hd]
    · have hz : unitValue (u g) = unitValue (v g) := (hu.2.2 g hg hd).trans (hv.2.2 g hg hd).symm
      have e : u g = v g := Units.ext (Subtype.ext hz)
      simp [e]
  intro g hg
  have := PeriodModule.FrobeniusPowerValues.unr_one hf key g hg
  simpa [mul_inv_eq_one] using this

end ArtinAllFieldsProofs.CrystallineUnitCharacters
