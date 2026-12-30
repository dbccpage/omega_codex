import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (GaloisSemidirectProduct Pre0 SplitWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers (Spn DimensionStatement closedSurfaceTowers_Dim)
open AbsoluteGrothendieck.ClosedSurfaceTowers (gV Ind)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N (RamifiedPretower Pts1 DifferentialOfCharacter)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA (towerAction_eq_act_of_inl_mem₂ splitGeometricRingAut_apply splitGeometricRingAut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters (fxI le_of_independent_combinations additiveOn_pow le_of_index_le)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂ (invariant_class_extends_to_zpowers_sup)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms (weightOne_mem_congr differential_of_eqOn)
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem form_of_character_mem_levelField (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : RamifiedPretower A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) {g : T.KK} (h : T.IsSplitFormOfHom V w g) : g ∈ T.M V := by
  have := (hG X A T.toPre0 V hV).1
  obtain ⟨g0, h0, -⟩ := (((hO X A T V hV).1 w hw).2 g h).2.1
  exact h0 ▸ g0.2

theorem exists_form_of_character (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : RamifiedPretower A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) : ∃ g, T.IsSplitFormOfHom V w g := by
  have := (hG X A T.toPre0 V hV).1
  exact ((hO X A T V hV).1 w hw).1.exists

theorem frm_subset_of_le (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : RamifiedPretower A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.Frm V ⊆ T.Frm N := by
  rintro g ⟨w, hw, h⟩
  have := (hG X A T.toPre0 V hV).1
  exact ⟨w, (((hO X A T V hV).1 w hw).2 g h).2.2.1 N hN hle⟩

theorem formField_antitone (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : RamifiedPretower A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.SplitFormRatioField V ≤ T.SplitFormRatioField N := by
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  exact ⟨g, frm_subset_of_le hG hO T hV hN hle hg1, g', frm_subset_of_le hG hO T hV hN hle hg2, rfl⟩

theorem mem_M_of_mem_KY (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : RamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (z : T.KK) (hz : z ∈ T.SplitFormRatioField V) : z ∈ T.M V := by
  have hle : T.SplitFormRatioField V ≤ (T.M V).restrictScalars (Qb p) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact (IntermediateField.mem_restrictScalars _).mpr
      ((T.M V).div_mem (form_of_character_mem_levelField hG hO T hV hw hg) (form_of_character_mem_levelField hG hO T hV hw' hg'))
  exact (IntermediateField.mem_restrictScalars _).mp (hle hz)

theorem om_conj₂ (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (T : RamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : V.Normal) {m : X.F} (hm : m ∈ T.D)
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) {g : T.KK} (hg : T.IsSplitFormOfHom V w g) :
    (fun y => w (m⁻¹ * y * m)) ∈ SplitWeightOneHoms A V ∧ T.IsSplitFormOfHom V (fun y => w (m⁻¹ * y * m)) (T.a m g) := by
  have := (hG X A T.toPre0 V hV).1
  obtain ⟨Dx, hDx, -⟩ := (hO X A T V hV).2
  have hm' : SemidirectProduct.inl m ∈ T.E := hm
  have hx : T.act ⟨_, hm'⟩ T.x = T.x := T.fixX ⟨_, hm'⟩ rfl _
  have h := (((hO X A T V hV).1 w hw).2 g hg).2.2.2.2 ⟨_, hm'⟩ V (fun y => w (m⁻¹ * y * m)) Dx hDx
    (fun v v' hv => by
      have e : v' = m * v * m⁻¹ := SemidirectProduct.inl_injective (φ := A.ρ1)
        (by rw [hv, map_mul, map_mul, map_inv])
      have e2 : m⁻¹ * v' * m = v := by rw [e]; group
      refine ⟨⟨fun h => e2 ▸ hN.conj_mem' v' h m, fun h => e ▸ hN.conj_mem v h m⟩, ?_⟩
      show w (m⁻¹ * v' * m) = chi p 1 * (1 : padicAbsGaloisGroup p) • w v
      rw [AbsoluteGrothendieck.CrossedProductTowers.E3.e3_chi_one, AbsoluteGrothendieck.CrossedProductTowers.E3.e3_smul_one, one_mul, e2])
  rwa [hx, hDx, mul_one, ← towerAction_eq_act_of_inl_mem₂ T.toPre0 hm'] at h

theorem conj_fixes_character_of_fixes_form (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hI : FormMapInjective p) (T : RamifiedPretower A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : V.Normal) (hVD : V ≤ T.D) {m : X.F} (hm : m ∈ T.D)
    {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) {g : T.KK} (hg : T.IsSplitFormOfHom V w g) (hfix : T.a m g = g) :
    m ∈ fxI V hN w := by
  have := (hG X A T.toPre0 V hV).1
  have h := om_conj₂ hG hO T hV hN hm hw hg
  rw [hfix] at h
  have h2 := (((hO X A T V hV).1 w hw).2 g hg).2.2.2.1 _ h.1 g h.2 (-1)
  have e0 : g + algebraMap (Qb p) T.KK (-1) * g = 0 := by simp
  rw [e0] at h2
  intro v hv
  have h3 : w v + algebraMap (Qb p) ℂ_[p] (-1) * w (m⁻¹ * v * m) = 0 :=
    hI X A T V hV _ h2.1 h2.2 v ⟨hVD hv, hv⟩
  rw [map_neg, map_one] at h3
  linear_combination -h3

theorem mem_of_fixes_ratios (hG : GaloisTheoryStatement p) (hO : DifferentialOfCharacter p) (hI : FormMapInjective p) (hD : DimensionStatement p) (T : RamifiedPretower A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal) (hVD : V ≤ T.D) {m : X.F} (hm : m ∈ T.D)
    (hfix : ∀ z ∈ T.SplitFormRatioField V, T.a m z = z) : m ∈ V := by
  classical
  have hle : V ≤ Subgroup.zpowers m ⊔ V := le_sup_right
  have hmW : m ∈ Subgroup.zpowers m ⊔ V := Subgroup.mem_sup_left (Subgroup.mem_zpowers m)
  have hWD : Subgroup.zpowers m ⊔ V ≤ T.D := sup_le (Subgroup.zpowers_le.mpr hm) hVD
  have hW : IsOpen ((Subgroup.zpowers m ⊔ V : Subgroup X.F) : Set X.F) := Subgroup.isOpen_mono hle hV
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hn : V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hn' : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨w, hs, hi⟩ := hD X A V hV
  obtain ⟨w', hs', hi'⟩ := hD X A _ hW
  let i0 : Fin (gV X (Subgroup.zpowers m ⊔ V)) := ⟨0, Nat.succ_pos _⟩
  obtain ⟨g0, hg0⟩ := exists_form_of_character hG hO T hW (hs'.1 i0)
  have hne : g0 ≠ 0 := fun h0 => by
    have h1 := hI X A T _ hW _ (hs'.1 i0) (h0 ▸ hg0)
    have h2 := hi' (Pi.single i0 1) fun v hv => by
      rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), h1 v ⟨hWD hv, hv⟩, mul_zero]
    have h3 := congrFun h2 i0
    rw [Pi.single_eq_same] at h3
    exact one_ne_zero h3
  have hg1 : T.a m g0 = g0 := form_of_character_mem_levelField hG hO T hW (hs'.1 i0) hg0 m ⟨hm, hmW⟩
  have hg2 : g0 ∈ T.Frm V := frm_subset_of_le hG hO T hW hV hle ⟨_, hs'.1 i0, hg0⟩
  have hinv : ∀ j, m ∈ fxI V hN (w j) := fun j => by
    obtain ⟨g, hg⟩ := exists_form_of_character hG hO T hV (hs.1 j)
    refine conj_fixes_character_of_fixes_form hG hO hI T hV hN hVD hm (hs.1 j) hg ?_
    have h1 := hfix (g / g0) (IntermediateField.subset_adjoin _ _ ⟨g, ⟨_, hs.1 j, hg⟩, g0, hg2, rfl⟩)
    rw [← splitGeometricRingAut_apply T.toPre0 hm, map_div₀, splitGeometricRingAut_apply, splitGeometricRingAut_apply, hg1] at h1
    exact (div_left_inj' hne).mp h1
  choose c hc using fun j => hs'.2 _ (invariant_class_extends_to_zpowers_sup hN (hs.1 j) (hinv j) (hs'.1 i0))
  have hcnt := le_of_independent_combinations (V := V) w w' c (fun j v hv => by
    rw [← hc j v (hle hv), additiveOn_pow (hs.1 j).2.1 hv, inv_mul_cancel_left₀ hn']) hi
  have hg : 0 < X.g - 1 := by have := X.hyp.2.1.1; omega
  exact le_of_index_le hle hn (Nat.le_of_mul_le_mul_right (Nat.le_of_succ_le_succ hcnt) hg) hmW

section
variable (hg : GaloisTheoryStatement p) (ho : DifferentialOfCharacter p) (T : RamifiedPretower A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
include hg ho hV
theorem om_unique {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) {g g' : T.KK} (h : T.IsSplitFormOfHom V w g) (h' : T.IsSplitFormOfHom V w g') :
    g = g' := by
  have := (hg X A T.toPre0 V hV).1
  exact ((ho X A T V hV).1 w hw).1.unique h h'

theorem exists_om₂ {w : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) : ∃ g, T.IsSplitFormOfHom V w g := by
  have := (hg X A T.toPre0 V hV).1
  exact ((ho X A T V hV).1 w hw).1.exists

theorem om_add_mul {w w' : X.F → ℂ_[p]} (hw : w ∈ SplitWeightOneHoms A V) (hw' : w' ∈ SplitWeightOneHoms A V) {g g' : T.KK} (h : T.IsSplitFormOfHom V w g)
    (h' : T.IsSplitFormOfHom V w' g') (s : Qb p) : (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SplitWeightOneHoms A V ∧
      T.IsSplitFormOfHom V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (g + algebraMap (Qb p) T.KK s * g') := by
  have := (hg X A T.toPre0 V hV).1
  exact (((ho X A T V hV).1 w hw).2 g h).2.2.2.1 w' hw' g' h' s

theorem om_sum₂ {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} {w0 : X.F → ℂ_[p]} (h0 : w0 ∈ SplitWeightOneHoms A V)
    (hw : ∀ j, w j ∈ SplitWeightOneHoms A V) (h : ∀ j, T.IsSplitFormOfHom V (w j) (g j)) (a : Fin n → Qb p) (S : Finset (Fin n)) :
    (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v) ∈ SplitWeightOneHoms A V ∧
      T.IsSplitFormOfHom V (fun v => ∑ j ∈ S, algebraMap (Qb p) ℂ_[p] (a j) * w j v)
        (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g0, hg0⟩ := exists_om₂ hg ho T hV h0
    simpa using om_add_mul hg ho T hV h0 h0 hg0 hg0 (-1)
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := om_add_mul hg ho T hV ih.1 (hw j) ih.2 (h j) (a j)
    exact ⟨weightOne_mem_congr h1 fun v _ => add_comm _ _, add_comm (∑ j ∈ S, algebraMap (Qb p) T.KK (a j) * g j) _ ▸
      differential_of_eqOn _ h2 fun v _ => add_comm _ _⟩

theorem om_eq_sum_of_spanning {n : ℕ} {w : Fin n → X.F → ℂ_[p]} {g : Fin n → T.KK} (hw : ∀ j, w j ∈ SplitWeightOneHoms A V)
    (h : ∀ j, T.IsSplitFormOfHom V (w j) (g j)) {u : X.F → ℂ_[p]} (hu : u ∈ SplitWeightOneHoms A V) {z : T.KK} (hz : T.IsSplitFormOfHom V u z)
    {c : Fin n → Qb p} (hc : ∀ v ∈ V, u v = ∑ j, algebraMap (Qb p) ℂ_[p] (c j) * w j v) :
    z = ∑ j, algebraMap (Qb p) T.KK (c j) * g j :=
  om_unique hg ho T hV hu hz (differential_of_eqOn _ (om_sum₂ hg ho T hV hu hw h c Finset.univ).2 fun v hv => (hc v hv).symm)

end


theorem formsSpan_of_differentialOfCharacter (hO : DifferentialOfCharacter p) (hI : FormMapInjective p) : FormsSpanStatement p := by
  intro X A T V hD hV hN
  have hG := closedSurfaceTowers_Gal p
  have hm : ∀ d, d ∈ T.D := fun d => hD ▸ Subgroup.mem_top d
  refine ⟨fun N h1 h2 => formField_antitone hG hO T hV h1 h2, fun d z hz => ?_,
    fun d => ⟨mem_of_fixes_ratios hG hO hI (closedSurfaceTowers_Dim p) T hV hN (fun v _ => hm v) (hm d), fun h z hz => mem_M_of_mem_KY hG hO T hV z hz d ⟨hm d, h⟩⟩⟩
  let S : IntermediateField (Qb p) T.KK := ((T.SplitFormRatioField V).toSubfield.comap (splitGeometricRingAut T.toPre0 (hm d)).toRingHom).toIntermediateField
    fun s => by
      show T.act _ _ ∈ T.SplitFormRatioField V
      rw [T.semi]
      exact (T.SplitFormRatioField V).algebraMap_mem _
  have hS : T.SplitFormRatioField V ≤ S := by
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    show splitGeometricRingAut T.toPre0 (hm d) (g / g') ∈ T.SplitFormRatioField V
    rw [map_div₀, splitGeometricRingAut_apply, splitGeometricRingAut_apply]
    exact subset_adjoin _ _ ⟨_, ⟨_, om_conj₂ hG hO T hV hN (hm d) hw hg⟩, _, ⟨_, om_conj₂ hG hO T hV hN (hm d) hw' hg'⟩, rfl⟩
  rw [← splitGeometricRingAut_apply T.toPre0 (hm d)]
  exact hS hz
end ProPGrothendieck
