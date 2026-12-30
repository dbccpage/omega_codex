import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.VoronoiDefect
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SelfDualFourierStatement
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.HeckeCharacterTwist
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
theorem bump_ex {r : ℝ} (hr : 0 < r) : ∃ P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ, HasCompactSupport P ∧ (∀ x, ∃ t : ℝ, 0 ≤ t ∧ P x = t) ∧
    (∀ x, P x ≠ 0 ↔ ‖x - 1‖ < r) := by
  let f : ContDiffBump (1 : ArchimedeanCompletionProduct L) := ⟨r / 2, r, by positivity, by linarith⟩
  have h1 : HasCompactSupport fun x : ArchimedeanCompletionProduct L => (f x : ℂ) := f.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  have h2 : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) fun x : ArchimedeanCompletionProduct L => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  refine ⟨h1.toSchwartzMap h2, h1, fun x => ⟨f x, f.nonneg, rfl⟩, fun x => ?_⟩
  have e := congrArg (x ∈ ·) f.support_eq
  simp only [Function.mem_support, Metric.mem_ball, dist_eq_norm, eq_iff_iff] at e
  refine Iff.trans ?_ e
  show (f x : ℂ) ≠ 0 ↔ _
  exact Complex.ofReal_ne_zero
theorem exists_schwartz_tensor_two (P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ) (hP : HasCompactSupport P) : ∃ a : SchwartzMap (ArchimedeanRowVector L (Fin 2)) ℂ, ∀ x, a x = P (x 0) * P (x 1) := by
  have h1 : HasCompactSupport fun x : ArchimedeanRowVector L (Fin 2) => P (x 0) * P (x 1) := by
    have K : IsCompact (tsupport P) := hP
    refine HasCompactSupport.intro (K := Set.pi univ fun _ => tsupport P) (isCompact_univ_pi fun _ => K) fun x hx => ?_
    simp only [Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have := image_eq_zero_of_notMem_tsupport hi
    fin_cases i
    · simp only [Fin.zero_eta] at this; rw [this, zero_mul]
    · simp only [Fin.mk_one] at this; rw [this, mul_zero]
  have h2 : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) fun x : ArchimedeanRowVector L (Fin 2) => P (x 0) * P (x 1) :=
    ((P.smooth _).comp (contDiff_apply ℝ (ArchimedeanCompletionProduct L) (0 : Fin 2))).mul ((P.smooth _).comp (contDiff_apply ℝ (ArchimedeanCompletionProduct L) (1 : Fin 2)))
  exact ⟨h1.toSchwartzMap h2, fun x => rfl⟩
def FinitePartCondition (S T : Finset (Pl L)) (ε : ℝ) (y : Fin 2 → FiniteAdeles₄ L) : Prop :=
  (∀ w, w ∉ S → ∀ i, ‖ev w (y i)‖ ≤ 1) ∧ ∀ w ∈ T, w ∉ S → ∀ i, ‖ev w (y i) - 1‖ < ε
def FiniteTestIndicator (S T : Finset (Pl L)) (ε : ℝ) (y : Fin 2 → FiniteAdeles₄ L) : ℂ := if FinitePartCondition S T ε y then 1 else 0
def TestFunctionAwayFrom₂ (S T : Finset (Pl L)) (ε : ℝ) (P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ) (p : V2 L) : ℂ := P (p 0).1 * P (p 1).1 * FiniteTestIndicator S T ε (fin p)
theorem PuI_Ph (T ε P) : PuI (TestFunctionAwayFrom₂ S T ε P) := ⟨P, P, FiniteTestIndicator S T ε, fun p => rfl⟩
def TestFunctionSupport₂ (S T : Finset (Pl L)) (ε : ℝ) : Set (Fin 2 → FiniteAdeles₄ L) :=
  {y | (∀ i, y i ∈ IntegralFiniteAdeles₃ L) ∧ ∀ w ∈ T, w ∉ S → ∀ i, ‖ev w (y i) - 1‖ < ε}
theorem isClopen_testFunctionSupport (S T : Finset (Pl L)) (ε : ℝ) : IsClopen (TestFunctionSupport₂ S T ε) := by
  have e : TestFunctionSupport₂ S T ε = (⋂ i : Fin 2, (fun y : Fin 2 → FiniteAdeles₄ L => y i) ⁻¹' (IntegralFiniteAdeles₃ L : Set (FiniteAdeles₄ L))) ∩
      ⋂ w ∈ T, ⋂ i : Fin 2, {y : Fin 2 → FiniteAdeles₄ L | w ∉ S → ‖ev w (y i) - 1‖ < ε} := by
    ext y
    simp only [TestFunctionSupport₂, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.1, fun w hw i hs => h.2 w hw hs i⟩, fun h => ⟨h.1, fun w hw hs i => h.2 w hw i hs⟩⟩
  rw [e]
  have o : IsClopen (IntegralFiniteAdeles₃ L : Set (FiniteAdeles₄ L)) := ⟨isCompact_integralFiniteAdeles₄.isClosed, isOpen_integralFiniteAdeles₄⟩
  refine (isClopen_iInter_of_finite fun i => o.preimage (continuous_apply i)).inter
    (Set.Finite.isClopen_biInter T.finite_toSet fun w _ => isClopen_iInter_of_finite fun i => ?_)
  by_cases hs : w ∈ S
  · simp [hs]
    exact isClopen_univ
  · simp only [hs, not_false_eq_true, true_imp_iff]
    have b := IsUltrametricDist.isClopen_ball (1 : Fv L w) ε
    have c1 : Continuous fun y : Fin 2 → FiniteAdeles₄ L => y i := continuous_apply i
    have := b.preimage ((ev_cont w).comp c1)
    convert this using 1
    ext y
    simp [dist_eq_norm]
theorem finiteSchwartzBruhat_indicator_Ec (S T : Finset (Pl L)) (ε : ℝ) : FiniteSchwartzBruhat (fun y => if y ∈ TestFunctionSupport₂ S T ε then (1 : ℂ) else 0) := by
  have hc := isClopen_testFunctionSupport S T ε
  refine ⟨?_, HasCompactSupport.intro (K := Set.pi univ fun _ => (IntegralFiniteAdeles₃ L : Set (FiniteAdeles₄ L))) (isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄) fun y hy => ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro y
    by_cases h : y ∈ TestFunctionSupport₂ S T ε
    · exact ⟨_, hc.isOpen, h, fun z hz => by simp [h, hz]⟩
    · exact ⟨_, hc.compl.isOpen, h, fun z hz => by
        have hz' : z ∉ TestFunctionSupport₂ S T ε := hz
        simp [h, hz']⟩
  · rw [if_neg fun h => hy fun i _ => h.1 i]
theorem away_Ph_of_hasCompactSupport (T : Finset (Pl L)) (ε : ℝ) (P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ) (hP : HasCompactSupport P) : Away S (TestFunctionAwayFrom₂ S T ε P) := by
  refine ⟨fun p q h1 h2 => ?_, ?_⟩
  · have a0 : (p 0).1 = (q 0).1 := congrFun h1 0
    have a1 : (p 1).1 = (q 1).1 := congrFun h1 1
    have c : FinitePartCondition S T ε (fin p) ↔ FinitePartCondition S T ε (fin q) := by
      have e : ∀ w, w ∉ S → ∀ i, ev w (fin p i) = ev w (fin q i) := fun w hw i => congrFun (h2 w hw) i
      simp only [FinitePartCondition]
      constructor
      · exact fun h => ⟨fun w hw i => by rw [← e w hw i]; exact h.1 w hw i, fun w hw hs i => by rw [← e w hs i]; exact h.2 w hw hs i⟩
      · exact fun h => ⟨fun w hw i => by rw [e w hw i]; exact h.1 w hw i, fun w hw hs i => by rw [e w hs i]; exact h.2 w hw hs i⟩
    simp only [TestFunctionAwayFrom₂, FiniteTestIndicator, a0, a1, c]
  · obtain ⟨a, ha⟩ := exists_schwartz_tensor_two P hP
    have := isAdelicSchwartzBruhat_tensor₂ a (finiteSchwartzBruhat_indicator_Ec S T ε)
    convert this using 1
    funext p
    simp only [tn, pureTensor₃, TestFunctionAwayFrom₂, FiniteTestIndicator, ha]
    have i0 : (RankinSelbergTheory.inf p) 0 = (p 0).1 := rfl
    have i1 : (RankinSelbergTheory.inf p) 1 = (p 1).1 := rfl
    rw [i0, i1]
    by_cases h : fin p ∈ TestFunctionSupport₂ S T ε
    · have c : FinitePartCondition S T ε (fin p) := ⟨fun w _ i => h.1 i w, h.2⟩
      rw [if_pos h, if_pos c, Finset.prod_eq_one, one_mul]
      intro v hv
      have : ‖cv v p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => h.1 i v
      simp [unitBallIndicator, this]
    · rw [if_neg h]
      by_cases c : FinitePartCondition S T ε (fin p)
      · have : ∃ v ∈ S, ¬ ‖cv v p‖ ≤ 1 := by
          by_contra hc
          push Not at hc
          refine h ⟨fun i w => ?_, c.2⟩
          by_cases hw : w ∈ S
          · exact (norm_le_pi_norm _ i).trans (hc w hw)
          · exact c.1 w hw i
        obtain ⟨v, hv, hn⟩ := this
        rw [Finset.prod_eq_zero hv (by simp [unitBallIndicator, hn])]
        simp
      · rw [if_neg c]; simp
theorem char_eq_one_of_local_eq_one {χ : IdeleGroup₃ L →* ℂˣ} (c : Continuous χ) {y : (FiniteAdeles₄ L)ˣ} (hy : y ∈ IntegralFiniteAdeleUnits L)
    (h : ∀ v, χ (localIdeleEmbedding₂ v (CyclicBaseChange.E.S.FinitePlaceEulerFactors.lu v y)) = 1) : χ (CyclicBaseChange.E.S.FinitePlaceEulerFactors.io y) = 1 := by
  have t := ((c.comp CyclicBaseChange.E.S.FinitePlaceEulerFactors.continuous_finiteIdeleInclusion).tendsto y).comp (CyclicBaseChange.E.S.FinitePlaceEulerFactors.lim_tr hy)
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr fun T => ?_)
  simp only [Function.comp]
  rw [CyclicBaseChange.E.S.FinitePlaceEulerFactors.character_truncation_eq_prod]
  exact (Finset.prod_eq_one fun v hv => h v).symm
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
section
variable (S) (T : Finset (Pl L)) (ε : ℝ) (P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ) (α β : IdeleGroup₃ L →* ℂˣ)
def F2 (σ : ℝ) (z : IdelesTrivialAt S × IdelesTrivialAt S) : ℂ := if z.1.1 ∈ IdelesUnitOutside T ∧ z.2.1 ∈ IdelesUnitOutside T then
  TestFunctionAwayFrom₂ S T ε P ![ideleToAdele z.1.1, ideleToAdele z.2.1] * ((α z.1.1 : ℂ) * (β z.2.1 : ℂ) * ((abI (z.1.1 * z.2.1) ^ σ : ℝ) : ℂ)) else 0
def W1 (r : ℝ) : Set (IdelesTrivialAt S) := {b | ‖(ideleToAdele b.1).1 - 1‖ < r ∧ b.1.2 ∈ IntegralFiniteAdeleUnits L ∧ ∀ w ∈ T, ‖(cu w b.1).val - 1‖ < ε}
end
theorem W1_open (T : Finset (Pl L)) (ε r : ℝ) : IsOpen (W1 S T ε r) := by
  have e : W1 S T ε r = {b : IdelesTrivialAt S | ‖(ideleToAdele b.1).1 - 1‖ < r} ∩ ({b : IdelesTrivialAt S | b.1.2 ∈ IntegralFiniteAdeleUnits L} ∩ ⋂ w ∈ T, {b : IdelesTrivialAt S | ‖(cu w b.1).val - 1‖ < ε}) := by
    ext b
    simp only [W1, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  have c1 : Continuous fun b : IdelesTrivialAt S => (ideleToAdele b.1).1 := continuous_fst.comp (LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp continuous_subtype_val)
  refine (isOpen_lt (c1.sub continuous_const).norm continuous_const).inter
    ((isOpen_integralFiniteAdeleUnits.preimage (continuous_snd.comp continuous_subtype_val)).inter (isOpen_biInter_finset fun w _ => ?_))
  have c2 : Continuous fun b : IdelesTrivialAt S => (cu w b.1).val := (Units.continuous_val.comp (continuous_ideleComponent₃ w)).comp continuous_subtype_val
  exact isOpen_lt (c2.sub continuous_const).norm continuous_const
theorem W1_one (T : Finset (Pl L)) {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) : (1 : IdelesTrivialAt S) ∈ W1 S T ε r := by
  refine ⟨?_, one_mem _, fun w _ => ?_⟩
  · have : (ideleToAdele ((1 : IdelesTrivialAt S).1)).1 = 1 := by
      show (ideleToAdele (1 : IdeleGroup₃ L)).1 = 1
      rw [map_one]; rfl
    rw [this]; simpa using hr
  · show ‖(cu w (1 : IdeleGroup₃ L)).val - 1‖ < ε
    rw [ideleComponent_one]; simpa using he
theorem mem_integralUnits_of_norm_sub_one_lt {T : Finset (Pl L)} {ε : ℝ} (h1 : ε ≤ 1) {b : IdelesTrivialAt S} (hb : b.1 ∈ IdelesUnitOutside T) (hc : ∀ w ∈ T, w ∉ S → ‖(cu w b.1).val - 1‖ < ε) : b.1.2 ∈ IntegralFiniteAdeleUnits L := by
  refine mem_integralFiniteAdeleUnits_iff.2 fun w => ?_
  by_cases hw : w ∈ T
  · by_cases hs : w ∈ S
    · have : (cu w b.1) = 1 := b.2 w hs
      show ‖(cu w b.1).val‖ = 1
      rw [this]; simp
    · exact norm_eq_one_of_norm_sub_one_lt_one₉ ((hc w hw hs).trans_le h1)
  · exact hb w hw
theorem chi_J {T : Finset (Pl L)} {ε : ℝ} (h0 : 0 < ε) {χ : IdeleGroup₃ L →* ℂˣ} (c : Continuous χ)
    (hU : ∀ w, w ∉ T → ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ w x) = 1)
    (hE : ∀ w ∈ T, ∀ x : (Fv L w)ˣ, ‖x.val - 1‖ < ε → χ (localIdeleEmbedding₂ w x) = 1)
    {b : IdelesTrivialAt S} (hb : b.1 ∈ IdelesUnitOutside T) (hc : ∀ w ∈ T, w ∉ S → ‖(cu w b.1).val - 1‖ < ε) (ho : b.1.2 ∈ IntegralFiniteAdeleUnits L) : χ b.1 = χ (b.1.1, 1) := by
  have e : b.1 = (b.1.1, 1) * CyclicBaseChange.E.S.FinitePlaceEulerFactors.io b.1.2 := by
    refine Prod.ext ?_ ?_
    · show b.1.1 = b.1.1 * 1
      rw [mul_one]
    · show b.1.2 = 1 * b.1.2
      rw [one_mul]
  have k : χ (CyclicBaseChange.E.S.FinitePlaceEulerFactors.io b.1.2) = 1 := char_eq_one_of_local_eq_one c ho fun v => by
    have lu : CyclicBaseChange.E.S.FinitePlaceEulerFactors.lu v b.1.2 = cu v b.1 := rfl
    rw [lu]
    by_cases hv : v ∈ T
    · by_cases hs : v ∈ S
      · have : cu v b.1 = 1 := b.2 v hs
        rw [this]
        exact hE v hv 1 (by simpa using h0)
      · exact hE v hv _ (hc v hv hs)
    · exact hU v hv _ (hb v hv)
  conv_lhs => rw [e]
  rw [map_mul, k, mul_one]
section
variable {T : Finset (Pl L)} {ε r : ℝ} {P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ} {α β : IdeleGroup₃ L →* ℂˣ}
theorem F2_re (e0 : 0 < ε) (e1 : ε ≤ 1) (hP : ∀ x, ∃ t : ℝ, 0 ≤ t ∧ P x = t) (hPn : ∀ x, P x ≠ 0 ↔ ‖x - 1‖ < r)
    (cα : Continuous α) (cβ : Continuous β) (nβ : ∀ a, ‖(β a : ℂ)‖ = 1)
    (hU : ∀ w, w ∉ T → ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → α (localIdeleEmbedding₂ w x) = 1 ∧ β (localIdeleEmbedding₂ w x) = 1)
    (hE : ∀ w ∈ T, ∀ x : (Fv L w)ˣ, ‖x.val - 1‖ < ε → α (localIdeleEmbedding₂ w x) = 1 ∧ β (localIdeleEmbedding₂ w x) = 1)
    (hR : ∀ y, ‖(ideleToAdele ((y, 1) : IdeleGroup₃ L)).1 - 1‖ < r → ‖(α (y, 1) : ℂ) - 1‖ < 1 / 4 ∧ ‖(β (y, 1) : ℂ) - 1‖ < 1 / 4) (σ : ℝ) (z : IdelesTrivialAt S × IdelesTrivialAt S) :
    0 ≤ (F2 S T ε P α β σ z).re ∧ (F2 S T ε P α β σ z ≠ 0 → 0 < (F2 S T ε P α β σ z).re) := by
  suffices h : F2 S T ε P α β σ z ≠ 0 → 0 < (F2 S T ε P α β σ z).re by
    refine ⟨?_, h⟩
    by_cases e : F2 S T ε P α β σ z = 0
    · rw [e]; simp
    · exact (h e).le
  intro hne
  obtain ⟨b, b'⟩ := z
  by_cases hu : b.1 ∈ IdelesUnitOutside T ∧ b'.1 ∈ IdelesUnitOutside T
  swap
  · exact (hne (by simp only [F2]; rw [if_neg hu])).elim
  simp only [F2] at hne ⊢
  rw [if_pos hu] at hne ⊢
  have hph : TestFunctionAwayFrom₂ S T ε P ![ideleToAdele b.1, ideleToAdele b'.1] ≠ 0 := left_ne_zero_of_mul hne
  have p0 : P (ideleToAdele b.1).1 ≠ 0 := fun c => hph (by simp [TestFunctionAwayFrom₂, c])
  have p1 : P (ideleToAdele b'.1).1 ≠ 0 := fun c => hph (by simp [TestFunctionAwayFrom₂, c])
  have hcd : FinitePartCondition S T ε (fin (![ideleToAdele b.1, ideleToAdele b'.1] : V2 L)) := by
    by_contra c
    exact hph (by simp [TestFunctionAwayFrom₂, FiniteTestIndicator, c])
  have c0 : ∀ w ∈ T, w ∉ S → ‖(cu w b.1).val - 1‖ < ε := fun w hw hs => hcd.2 w hw hs 0
  have c1 : ∀ w ∈ T, w ∉ S → ‖(cu w b'.1).val - 1‖ < ε := fun w hw hs => hcd.2 w hw hs 1
  have o0 := mem_integralUnits_of_norm_sub_one_lt e1 hu.1 c0
  have o1 := mem_integralUnits_of_norm_sub_one_lt e1 hu.2 c1
  have a1 := chi_J e0 cα (fun w hw x hx => (hU w hw x hx).1) (fun w hw x hx => (hE w hw x hx).1) hu.1 c0 o0
  have a2 := chi_J e0 cβ (fun w hw x hx => (hU w hw x hx).2) (fun w hw x hx => (hE w hw x hx).2) hu.2 c1 o1
  have n0 := (hR b.1.1 ((hPn _).1 p0)).1
  have n1 := (hR b'.1.1 ((hPn _).1 p1)).2
  rw [← a1] at n0
  rw [← a2] at n1
  obtain ⟨t₀, h₀, e₀⟩ := hP (ideleToAdele b.1).1
  obtain ⟨t₁, h₁, e₁⟩ := hP (ideleToAdele b'.1).1
  have t0 : 0 < t₀ := lt_of_le_of_ne h₀ fun c => p0 (by rw [e₀, ← c]; simp)
  have t1 : 0 < t₁ := lt_of_le_of_ne h₁ fun c => p1 (by rw [e₁, ← c]; simp)
  have ρ := Real.rpow_pos_of_pos (ideleNorm_pos₂ (b.1 * b'.1)) σ
  set ρ' := abI (b.1 * b'.1) ^ σ with hρ
  have eP : TestFunctionAwayFrom₂ S T ε P ![ideleToAdele b.1, ideleToAdele b'.1] = ((t₀ * t₁ : ℝ) : ℂ) := by
    simp only [TestFunctionAwayFrom₂, FiniteTestIndicator, if_pos hcd]
    simp [e₀, e₁]
  rw [eP]
  set u : ℂ := (α b.1 : ℂ) * (β b'.1 : ℂ) with hu'
  have nu : ‖u - 1‖ < 1 / 2 := by
    have : u - 1 = ((α b.1 : ℂ) - 1) * (β b'.1 : ℂ) + ((β b'.1 : ℂ) - 1) := by rw [hu']; ring
    rw [this]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, nβ, mul_one]
    linarith
  have ur : 0 < u.re := by
    have := Complex.abs_re_le_norm (u - 1)
    have e2 : (u - 1).re = u.re - 1 := by simp
    rw [e2] at this
    have := abs_lt.1 (this.trans_lt nu)
    linarith
  have : ((t₀ * t₁ : ℝ) : ℂ) * (u * (ρ' : ℂ)) = ((t₀ * t₁ * ρ' : ℝ) : ℂ) * u := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  positivity
theorem F2_ne (e0 : 0 < ε) (e1 : ε ≤ 1) (hPn : ∀ x, P x ≠ 0 ↔ ‖x - 1‖ < r) {z : IdelesTrivialAt S × IdelesTrivialAt S} (hz : z.1 ∈ W1 S T ε r) (hz' : z.2 ∈ W1 S T ε r) (σ : ℝ) :
    F2 S T ε P α β σ z ≠ 0 := by
  have un : ∀ {b : IdelesTrivialAt S}, b ∈ W1 S T ε r → b.1 ∈ IdelesUnitOutside T := fun hb w _ => mem_integralFiniteAdeleUnits_iff.1 hb.2.1 w
  simp only [F2]
  rw [if_pos ⟨un hz, un hz'⟩]
  have hc : FinitePartCondition S T ε (fin (![ideleToAdele z.1.1, ideleToAdele z.2.1] : V2 L)) := by
    refine ⟨fun w _ i => ?_, fun w hw _ i => ?_⟩
    · fin_cases i
      · exact (mem_integralFiniteAdeleUnits_iff.1 hz.2.1 w).le
      · exact (mem_integralFiniteAdeleUnits_iff.1 hz'.2.1 w).le
    · fin_cases i
      · exact hz.2.2 w hw
      · exact hz'.2.2 w hw
  have ρ := Real.rpow_pos_of_pos (ideleNorm_pos₂ (z.1.1 * z.2.1)) σ
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero (chi_ne _ _) (chi_ne _ _)) (by exact_mod_cast ρ.ne'))
  simp only [TestFunctionAwayFrom₂, FiniteTestIndicator, if_pos hc, mul_one]
  exact mul_ne_zero ((hPn _).2 hz.1) ((hPn _).2 hz'.1)
theorem Z2_ne (m₃ : Measure (IdelesTrivialAt S × IdelesTrivialAt S)) [m₃.IsHaarMeasure] (e0 : 0 < ε) (e1 : ε ≤ 1) (r0 : 0 < r) (hP : ∀ x, ∃ t : ℝ, 0 ≤ t ∧ P x = t) (hPn : ∀ x, P x ≠ 0 ↔ ‖x - 1‖ < r)
    (cα : Continuous α) (cβ : Continuous β) (nβ : ∀ a, ‖(β a : ℂ)‖ = 1)
    (hU : ∀ w, w ∉ T → ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → α (localIdeleEmbedding₂ w x) = 1 ∧ β (localIdeleEmbedding₂ w x) = 1)
    (hE : ∀ w ∈ T, ∀ x : (Fv L w)ˣ, ‖x.val - 1‖ < ε → α (localIdeleEmbedding₂ w x) = 1 ∧ β (localIdeleEmbedding₂ w x) = 1)
    (hR : ∀ y, ‖(ideleToAdele ((y, 1) : IdeleGroup₃ L)).1 - 1‖ < r → ‖(α (y, 1) : ℂ) - 1‖ < 1 / 4 ∧ ‖(β (y, 1) : ℂ) - 1‖ < 1 / 4) (σ : ℝ)
    (hI : Integrable (F2 S T ε P α β σ) m₃) : ∫ z, F2 S T ε P α β σ z ∂m₃ ≠ 0 := by
  have pos := F2_re (S := S) (σ := σ) e0 e1 hP hPn cα cβ nβ hU hE hR
  have hW : IsOpen ((W1 S T ε r) ×ˢ (W1 S T ε r)) := (W1_open T ε r).prod (W1_open T ε r)
  have hne : ((W1 S T ε r) ×ˢ (W1 S T ε r)).Nonempty := ⟨(1, 1), W1_one T e0 r0, W1_one T e0 r0⟩
  have mp := hW.measure_pos m₃ hne
  have k : 0 < ∫ z, RCLike.re (F2 S T ε P α β σ z) ∂m₃ := by
    refine (integral_pos_iff_support_of_nonneg (fun z => (pos z).1) hI.re).2 (mp.trans_le (measure_mono fun z hz => ?_))
    exact ((pos z).2 (F2_ne e0 e1 hPn hz.1 hz.2 σ)).ne'
  rw [integral_re hI] at k
  intro c
  rw [c] at k
  simp at k
end
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
theorem p_c {X : Type} [TopologicalSpace X] {f g : X → IdeleGroup₃ L} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (![ideleToAdele (f x), ideleToAdele (g x)] : V2 L) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp hf
  · exact LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp hg
def f0 (Ψ : V2 L → ℂ) (α β : IdeleGroup₃ L →* ℂˣ) (σ : ℝ) (x : IdeleGroup₃ L × IdeleGroup₃ L) : ℂ :=
  Ψ ![ideleToAdele x.1, ideleToAdele x.2] * ((α x.1 : ℂ) * (β x.2 : ℂ) * ((abI (x.1 * x.2) ^ σ : ℝ) : ℂ))
theorem f0_int (ws : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) [m.IsHaarMeasure] {Ψ : V2 L → ℂ} (hΨ : IsAdelicSchwartzBruhat Ψ) {α β : IdeleGroup₃ L →* ℂˣ}
    (cα : Continuous α) (cβ : Continuous β) (nα : ∀ a, ‖(α a : ℂ)‖ = 1) (nβ : ∀ a, ‖(β a : ℂ)‖ = 1) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (f0 Ψ α β σ) (m.prod m) := by
  obtain ⟨cont, N, hN, hB⟩ := (schwartzTwoVariableClosure_holds L Ψ hΨ).2.2.1.1
  obtain ⟨k, c, hk⟩ := ws L C m N inferInstance hN σ hσ
  obtain ⟨A, hA⟩ := hB k
  obtain ⟨-, -, -, i4, -⟩ := hk Ψ A cont hA
  have c0 : Continuous fun x : IdeleGroup₃ L × IdeleGroup₃ L => abI (x.1 * x.2) := continuous_ideleNorm₃.comp (continuous_fst.mul continuous_snd)
  have cf : Continuous (f0 Ψ α β σ) := by
    refine (cont.comp (p_c continuous_fst continuous_snd)).mul (((Units.continuous_val.comp (cα.comp continuous_fst)).mul
      (Units.continuous_val.comp (cβ.comp continuous_snd))).mul (Complex.continuous_ofReal.comp (c0.rpow_const fun x => Or.inl (ideleNorm_pos₂ _).ne')))
  refine i4.mono' cf.aestronglyMeasurable (.of_forall fun x => ?_)
  simp only [f0, norm_mul, nα, nβ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (ideleNorm_pos₂ (x.1 * x.2)) σ)]
  exact le_rfl
theorem measurableSet_idelesUnitOutside₂ (T : Finset (Pl L)) : MeasurableSet (IdelesUnitOutside T) := by
  have e : IdelesUnitOutside T = ⋂ w : {w // w ∉ T}, {x : IdeleGroup₃ L | ‖(cu w.1 x).val‖ = 1} := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h w => h w.1 w.2, fun h w hw => h ⟨w, hw⟩⟩
  rw [e]
  exact (isClosed_iInter fun w => isClosed_eq (Units.continuous_val.comp (continuous_ideleComponent₃ w.1)).norm continuous_const).measurableSet
theorem doubleTateIntegral_eq_integral_indicator (m : Measure (IdeleGroup₃ L)) [SFinite m] {Ψ : V2 L → ℂ} (α β : IdeleGroup₃ L →* ℂˣ) (T : Finset (Pl L)) (σ : ℝ) (hI : Integrable (f0 Ψ α β σ) (m.prod m)) :
    DoubleTateIntegral (IdelesUnitOutside T) m α β Ψ (σ : ℂ) = ∫ x, (IdelesUnitOutside T ×ˢ IdelesUnitOutside T).indicator (f0 Ψ α β σ) x ∂m.prod m := by
  rw [integral_indicator ((measurableSet_idelesUnitOutside₂ T).prod (measurableSet_idelesUnitOutside₂ T)), setIntegral_prod _ hI.integrableOn]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  simp only [f0]
  rw [Complex.ofReal_cpow (ideleNorm_pos₂ _).le]
theorem hf_eq {T : Finset (Pl L)} (hST : S ⊆ T) {g : LocalPairsAtPlaces S → ℂ} {Φ₀ : V2 L → ℂ} (e : ∀ p, Φ₀ p = g (cS S p)) (ε : ℝ) (P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ)
    (hA : Away S (TestFunctionAwayFrom₂ S T ε P)) (α β : IdeleGroup₃ L →* ℂˣ) (σ : ℝ) (a a' : IdelesSupportedAt S) (b b' : IdelesTrivialAt S) :
    (IdelesUnitOutside T ×ˢ IdelesUnitOutside T).indicator (f0 (Φ₀ * TestFunctionAwayFrom₂ S T ε P) α β σ) (a.1 * b.1, a'.1 * b'.1) =
      F1 α β Φ₀ σ (a, a') * F2 S T ε P α β σ (b, b') := by
  have mem : ∀ (a : IdelesSupportedAt S) (b : IdelesTrivialAt S), a.1 * b.1 ∈ IdelesUnitOutside T ↔ b.1 ∈ IdelesUnitOutside T := fun a b => by
    have k : ∀ w, w ∉ T → ‖ev w (a.1 * b.1).2.val‖ = ‖ev w b.1.2.val‖ := fun w hw => by
      have hs : w ∉ S := fun c => hw (hST c)
      rw [← val_ideleComponent, ideleComponent_mul, Units.val_mul, val_ideleComponent, val_ideleComponent, a.2.2 w hs, one_mul]
    exact ⟨fun h w hw => (k w hw).symm.trans (h w hw), fun h w hw => (k w hw).trans (h w hw)⟩
  by_cases hu : b.1 ∈ IdelesUnitOutside T ∧ b'.1 ∈ IdelesUnitOutside T
  · have hm : (a.1 * b.1, a'.1 * b'.1) ∈ IdelesUnitOutside T ×ˢ IdelesUnitOutside T := ⟨(mem a b).2 hu.1, (mem a' b').2 hu.2⟩
    rw [Set.indicator_of_mem hm]
    simp only [f0, F1, F2, if_pos hu, Pi.mul_apply]
    have z0 : idelePairComponents (S := S) (a.1 * b.1) (a'.1 * b'.1) = idelePairComponents a.1 a'.1 := by
      funext w i
      have c1 : cu w.1 b.1 = 1 := b.2 w.1 w.2
      have c2 : cu w.1 b'.1 = 1 := b'.2 w.1 w.2
      fin_cases i
      · show (cu w.1 (a.1 * b.1)).val = (cu w.1 a.1).val
        rw [ideleComponent_mul, c1, mul_one]
      · show (cu w.1 (a'.1 * b'.1)).val = (cu w.1 a'.1).val
        rw [ideleComponent_mul, c2, mul_one]
    have z1 : Φ₀ ![ideleToAdele (a.1 * b.1), ideleToAdele (a'.1 * b'.1)] = Φ₀ ![ideleToAdele a.1, ideleToAdele a'.1] := by
      rw [e, e, cS_mk, cS_mk, z0]
    have z2 : TestFunctionAwayFrom₂ S T ε P ![ideleToAdele (a.1 * b.1), ideleToAdele (a'.1 * b'.1)] = TestFunctionAwayFrom₂ S T ε P ![ideleToAdele b.1, ideleToAdele b'.1] := by
      have : (![ideleToAdele (a.1 * b.1), ideleToAdele (a'.1 * b'.1)] : V2 L) = sc a.1 a'.1 ![ideleToAdele b.1, ideleToAdele b'.1] := by
        funext i
        fin_cases i
        · show ideleToAdele (a.1 * b.1) = ideleToAdele b.1 * ideleToAdele a.1
          rw [map_mul, mul_comm]
        · show ideleToAdele (a'.1 * b'.1) = ideleToAdele b'.1 * ideleToAdele a'.1
          rw [map_mul, mul_comm]
      rw [this, away_sc hA a.2 a'.2]
    have z3 : abI (a.1 * b.1 * (a'.1 * b'.1)) ^ σ = abI (a.1 * a'.1) ^ σ * abI (b.1 * b'.1) ^ σ := by
      rw [← Real.mul_rpow (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
      congr 1
      simp only [ideleNorm_mul₃]
      ring
    rw [z1, z2, z3]
    simp only [map_mul, Units.val_mul]
    push_cast
    ring
  · have hm : (a.1 * b.1, a'.1 * b'.1) ∉ IdelesUnitOutside T ×ˢ IdelesUnitOutside T := fun h => hu ⟨(mem a b).1 h.1, (mem a' b').1 h.2⟩
    rw [Set.indicator_of_notMem hm]
    simp only [F2, if_neg hu, mul_zero]
theorem sph_Ps {T T0 : Finset (Pl L)} (hST : S ⊆ T) (h0 : T0 ⊆ T) (hT0 : ∀ w ∉ T0, ∀ x : Fv L w, (∀ y, ‖y‖ ≤ 1 → LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w (x * y) = 1) ↔ ‖x‖ ≤ 1)
    {g : LocalPairsAtPlaces S → ℂ} {Φ₀ : V2 L → ℂ} (e : ∀ p, Φ₀ p = g (cS S p)) (ε : ℝ) (P : SchwartzMap (ArchimedeanCompletionProduct L) ℂ) :
    IsSphericalOutside T (Φ₀ * TestFunctionAwayFrom₂ S T ε P) := by
  refine ⟨fun w hw x => hT0 w (fun c => hw (h0 c)) x, fun p hp w hw => ?_, fun p q h1 h2 h3 => ?_⟩
  · have hc : FinitePartCondition S T ε (fin p) := by
      by_contra c
      exact hp (by simp [TestFunctionAwayFrom₂, FiniteTestIndicator, c])
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => hc.1 w (fun c => hw (hST c)) i
  · have a0 : (p 0).1 = (q 0).1 := congrFun h1 0
    have a1 : (p 1).1 = (q 1).1 := congrFun h1 1
    have c : FinitePartCondition S T ε (fin p) ↔ FinitePartCondition S T ε (fin q) := by
      have ee : ∀ w, w ∈ T → ∀ i, ev w (fin p i) = ev w (fin q i) := fun w hw i => congrFun (h2 w hw) i
      have up : ∀ (p : V2 L), (∀ w ∉ T, ‖cv w p‖ ≤ 1) → ∀ w, w ∉ T → ∀ i, ‖ev w (fin p i)‖ ≤ 1 := fun p h w hw i =>
        (norm_le_pi_norm (cv w p) i).trans (h w hw)
      have u1 := up p fun w hw => (h3 w hw).1
      have u2 := up q fun w hw => (h3 w hw).2
      simp only [FinitePartCondition]
      constructor
      · refine fun h => ⟨fun w hs i => ?_, fun w hw hs i => by rw [← ee w hw i]; exact h.2 w hw hs i⟩
        by_cases hw : w ∈ T
        · rw [← ee w hw i]; exact h.1 w hs i
        · exact u2 w hw i
      · refine fun h => ⟨fun w hs i => ?_, fun w hw hs i => by rw [ee w hw i]; exact h.2 w hw hs i⟩
        by_cases hw : w ∈ T
        · rw [ee w hw i]; exact h.1 w hs i
        · exact u1 w hw i
    have zS : cS S p = cS S q := funext fun w => h2 w.1 (hST w.2)
    simp only [Pi.mul_apply, TestFunctionAwayFrom₂, FiniteTestIndicator, a0, a1, c, e, zS]
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.VoronoiDefect
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin pureTensor₃ Rap RapidDecayWithFourier FT)
open RankinSelbergTheory.D (FiniteSchwartzBruhat)
open TateIntegralConvergence
variable {L : Type} [Field L] [NumberField L]

variable {S : Finset (Pl L)}
theorem choices (α β : IdeleGroup₃ L →* ℂˣ) (cα : Continuous α) (cβ : Continuous β) (nα : ∀ a, ‖(α a : ℂ)‖ = 1) (nβ : ∀ a, ‖(β a : ℂ)‖ = 1) (T : Finset (Pl L)) :
    (∃ ε > 0, ε ≤ 1 ∧ ∀ w ∈ T, ∀ x : (Fv L w)ˣ, ‖x.val - 1‖ < ε → α (localIdeleEmbedding₂ w x) = 1 ∧ β (localIdeleEmbedding₂ w x) = 1) ∧
    ∃ r > 0, ∀ y, ‖(ideleToAdele ((y, 1) : IdeleGroup₃ L)).1 - 1‖ < r → ‖(α (y, 1) : ℂ) - 1‖ < 1 / 4 ∧ ‖(β (y, 1) : ℂ) - 1‖ < 1 / 4 := by
  constructor
  · have lc : ∀ (χ : IdeleGroup₃ L →* ℂˣ) (hc : Continuous χ) (hn : ∀ a, ‖(χ a : ℂ)‖ = 1) (w : Pl L), ∃ δ > 0, δ ≤ 1 ∧
        ∀ x : (Fv L w)ˣ, ‖x.val - 1‖ < δ → χ (localIdeleEmbedding₂ w x) = 1 := fun χ hc hn w =>
      ker_open w (χ.comp (MonoidHom.mk' (localIdeleEmbedding₂ w) (localIdeleInclusion_mul w))) (hc.comp (continuous_localIdeleInclusion w)) fun x => hn _
    choose d₁ p₁ l₁ h₁ using lc α cα nα
    choose d₂ p₂ l₂ h₂ using lc β cβ nβ
    obtain ⟨ε, e0, he⟩ := fin_min (fun w : T => min (d₁ w.1) (d₂ w.1)) fun w => lt_min (p₁ _) (p₂ _)
    refine ⟨min ε 1, lt_min e0 one_pos, min_le_right _ _, fun w hw x hx => ?_⟩
    have h := hx.trans_le ((min_le_left _ _).trans (he ⟨w, hw⟩))
    exact ⟨h₁ w x (h.trans_le (min_le_left _ _)), h₂ w x (h.trans_le (min_le_right _ _))⟩
  · let Y := (RP L → ℝˣ) × (CP L → ℂˣ)
    have cι : Continuous fun y : Y => ((y, 1) : IdeleGroup₃ L) := continuous_id.prodMk continuous_const
    have cA : Continuous fun y : Y => (α (y, 1) : ℂ) := Units.continuous_val.comp (cα.comp cι)
    have cB : Continuous fun y : Y => (β (y, 1) : ℂ) := Units.continuous_val.comp (cβ.comp cι)
    have one : ((1 : Y), (1 : (FiniteAdeles₄ L)ˣ)) = (1 : IdeleGroup₃ L) := rfl
    have hE : {y : Y | ‖(α (y, 1) : ℂ) - 1‖ < 1 / 4 ∧ ‖(β (y, 1) : ℂ) - 1‖ < 1 / 4} ∈ 𝓝 (1 : Y) := by
      refine ((isOpen_lt (cA.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (cB.sub continuous_const).norm continuous_const)).mem_nhds ?_
      constructor
      · show ‖(α ((1 : Y), 1) : ℂ) - 1‖ < 1 / 4
        rw [one, map_one]; norm_num
      · show ‖(β ((1 : Y), 1) : ℂ) - 1‖ < 1 / 4
        rw [one, map_one]; norm_num
    have emb : Topology.IsEmbedding fun y : Y => (ideleToAdele ((y, 1) : IdeleGroup₃ L)).1 :=
      ((IsOpenEmbedding.piMap fun _ : RP L => Units.isOpenEmbedding_val (R := ℝ)).prodMap
        (IsOpenEmbedding.piMap fun _ : CP L => Units.isOpenEmbedding_val (R := ℂ))).isEmbedding
    rw [emb.nhds_eq_comap] at hE
    obtain ⟨B, hB, hs⟩ := hE
    have v1 : (ideleToAdele (((1 : Y), 1) : IdeleGroup₃ L)).1 = 1 := by
      rw [one, map_one]; rfl
    rw [v1] at hB
    obtain ⟨r, r0, hb⟩ := Metric.mem_nhds_iff.1 hB
    exact ⟨r, r0, fun y hy => hs (hb (by simpa [dist_eq_norm] using hy))⟩
theorem low (ws : VoronoiSumProperties) (fz : DoubleTateEulerProduct) (C : UnitaryIdeleCharacterPair L) {Φ₀ : V2 L → ℂ} (a₀ : IdelesSupportedAt S) (ν : Hecke L) (hL : IsPairTestFunctionAtPlaces S Φ₀) (hν : IsUnitaryHeckeCharacter₄ ν)
    (hsup : ∀ (m : Measure (IdelesSupportedAt S)) (a : IdelesSupportedAt S), m.IsHaarMeasure → WL C S m Φ₀ a.1 ≠ 0 → ∀ w ∈ S, ‖(cu w a.1).val‖ ≤ ‖(cu w a₀.1).val‖)
    (hNz : NzM C S Φ₀ a₀ (fun u => ν.χ u)) : ∃ Φ, Away S Φ ∧ PuI Φ ∧ IsAdelicSchwartzBruhat (Φ₀ * Φ) ∧ ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure →
      ∃ s : ℂ, 1 < s.re ∧ DoubleTateIntegral Set.univ m (C.χ₁ * ν.χ) (C.χ₂ * ν.χ) (Φ₀ * Φ) s ≠ 0 := by
  obtain ⟨g, hg, e⟩ := id hL
  have e' : ∀ p, Φ₀ p = g (cS S p) := e
  set α := C.χ₁ * ν.χ with hα
  set β := C.χ₂ * ν.χ with hβ
  have cα : Continuous α := C.c₁.mul ν.cont
  have cβ : Continuous β := C.c₂.mul ν.cont
  have nα : ∀ a, ‖(α a : ℂ)‖ = 1 := fun a => by
    rw [hα, MonoidHom.mul_apply, Units.val_mul, norm_mul, C.u₁, hν a, one_mul]
  have nβ : ∀ a, ‖(β a : ℂ)‖ = 1 := fun a => by
    rw [hβ, MonoidHom.mul_apply, Units.val_mul, norm_mul, C.u₂, hν a, one_mul]
  obtain ⟨T0, hT0⟩ := exists_finset_addChar_unramified (K := L)
  have ram := Filter.eventually_cofinite.1 (CyclicBaseChange.E.S.ArchimedeanIntegralMajorant.unr_ae ν)
  set T : Finset (Pl L) := S ∪ T0 ∪ ram.toFinset with hT
  have hST : S ⊆ T := fun x h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hT0T : T0 ⊆ T := fun x h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hU : ∀ w, w ∉ T → ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → α (localIdeleEmbedding₂ w x) = 1 ∧ β (localIdeleEmbedding₂ w x) = 1 := fun w hw x hx => by
    have h1 : w ∉ ram.toFinset := fun c => hw (Finset.mem_union_right _ c)
    have h2 : ν.χ (localIdeleEmbedding₂ w x) = 1 := by
      have : ¬ ¬ ∀ x : (Fv L w)ˣ, ‖x.val‖ = 1 → ν.loc w x = 1 := fun c => h1 (ram.mem_toFinset.2 c)
      have := (not_not.1 this) x hx
      rwa [Hecke.loc_apply] at this
    have h3 := C.unr w x hx
    simp only [hα, hβ, MonoidHom.mul_apply, h2, h3.1, h3.2, mul_one, and_self]
  obtain ⟨⟨ε, e0, e1, hE⟩, r, r0, hR⟩ := choices α β cα cβ nα nβ T
  obtain ⟨P, hPc, hP, hPn⟩ := bump_ex (L := L) r0
  have hA : Away S (TestFunctionAwayFrom₂ S T ε P) := away_Ph_of_hasCompactSupport T ε P hPc
  have hΨ := isAdelicSchwartzBruhat_mul_of_away hL hA
  refine ⟨TestFunctionAwayFrom₂ S T ε P, hA, PuI_Ph T ε P, hΨ, fun m hm => ?_⟩
  let m₁ : Measure (IdelesSupportedAt S) := Measure.haar
  let mJ : Measure (IdelesTrivialAt S) := Measure.haar
  haveI : SigmaFinite m₁ := inferInstance
  haveI : SigmaFinite mJ := inferInstance
  haveI h₂ : (m₁.prod m₁).IsHaarMeasure := Measure.prod.instIsHaarMeasure m₁ m₁
  haveI h₃ : (mJ.prod mJ).IsHaarMeasure := Measure.prod.instIsHaarMeasure mJ mJ
  haveI : SigmaFinite (m₁.prod m₁) := inferInstance
  haveI : SigmaFinite (mJ.prod mJ) := inferInstance
  obtain ⟨c, c0, hc⟩ := fact m (m₁.prod m₁) (mJ.prod mJ)
  have nz := hNz m₁ inferInstance
  have pt : ∃ z : IdelesSupportedAt S × IdelesSupportedAt S, g (idelePairComponents z.1.1 z.2.1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine nz ?_
    have : ∀ u : IdelesSupportedAt S, WL C S m₁ Φ₀ (a₀.1 * u.1) = 0 := fun u => by
      have : ∀ t : IdelesSupportedAt S, Φ₀ ![ideleToAdele (a₀.1 * u.1 * t.1), ideleToAdele t.1⁻¹] = 0 := fun t => by
        rw [e', cS_mk]
        exact hcon (a₀ * u * t, t⁻¹)
      rw [WL]
      simp only [this, zero_mul]
      exact integral_zero _ _
    simp [this]
  have nF1 : ∀ σ : ℝ, (m₁.prod m₁) {z | F1 α β Φ₀ σ z ≠ 0} ≠ 0 := fun σ => by
    have hO : IsOpen {z : IdelesSupportedAt S × IdelesSupportedAt S | g (idelePairComponents z.1.1 z.2.1) ≠ 0} := by
      have ct : Continuous fun z : IdelesSupportedAt S × IdelesSupportedAt S => (idelePairComponents z.1.1 z.2.1 : LocalPairsAtPlaces S) := by
        refine continuous_pi fun w => continuous_pi fun i => ?_
        have hv : Continuous (Units.val : (Fv L w.1)ˣ → Fv L w.1) := Units.continuous_val
        fin_cases i
        · exact hv.comp ((continuous_ideleComponent₃ w.1).comp (continuous_subtype_val.comp continuous_fst))
        · exact hv.comp ((continuous_ideleComponent₃ w.1).comp (continuous_subtype_val.comp continuous_snd))
      exact (hg.1 {0}ᶜ).preimage ct
    refine ((hO.measure_pos _ pt).trans_le (measure_mono fun z hz => ?_)).ne'
    have hz' : Φ₀ ![ideleToAdele z.1.1, ideleToAdele z.2.1] ≠ 0 := by
      rw [e', cS_mk]; exact hz
    have ρ := Real.rpow_pos_of_pos (ideleNorm_pos₂ (z.1.1 * z.2.1)) σ
    exact mul_ne_zero hz' (mul_ne_zero (mul_ne_zero (chi_ne _ _) (chi_ne _ _)) (by exact_mod_cast ρ.ne'))
  have nF2 : ∀ σ : ℝ, (mJ.prod mJ) {z | F2 S T ε P α β σ z ≠ 0} ≠ 0 := fun σ => by
    have hW : IsOpen ((W1 S T ε r) ×ˢ (W1 S T ε r)) := (W1_open T ε r).prod (W1_open T ε r)
    have hne : ((W1 S T ε r) ×ˢ (W1 S T ε r)).Nonempty := ⟨(1, 1), W1_one T e0 r0, W1_one T e0 r0⟩
    exact ((hW.measure_pos _ hne).trans_le (measure_mono fun z hz => F2_ne e0 e1 hPn hz.1 hz.2 σ)).ne'
  have hαβ : ∀ t, (α t : ℂ) * (β t : ℂ)⁻¹ = (C.χ₁ t / C.χ₂ t : ℂ) := fun t => by
    have a1 := chi_ne ν.χ t
    have a2 := chi_ne C.χ₂ t
    simp only [hα, hβ, MonoidHom.mul_apply, Units.val_mul]
    field_simp
  have key : ∀ σ : ℝ, 1 < σ → Integrable (F1 α β Φ₀ σ) (m₁.prod m₁) ∧ DoubleTateIntegral (IdelesUnitOutside T) m α β (Φ₀ * TestFunctionAwayFrom₂ S T ε P) (σ : ℂ) =
      (c : ℂ) * ((∫ z, F1 α β Φ₀ σ z ∂m₁.prod m₁) * ∫ z, F2 S T ε P α β σ z ∂mJ.prod mJ) ∧ ∫ z, F2 S T ε P α β σ z ∂mJ.prod mJ ≠ 0 := fun σ hσ => by
    have I0 := f0_int ws C m hΨ cα cβ nα nβ hσ
    obtain ⟨h1, h2⟩ := hc _ (F1 α β Φ₀ σ) (F2 S T ε P α β σ) (hf_eq hST e' ε P hA α β σ)
    have hp := h2 (I0.indicator ((measurableSet_idelesUnitOutside₂ T).prod (measurableSet_idelesUnitOutside₂ T)))
    have i1 := int_l hp (nF2 σ)
    have i2 := int_r hp (nF1 σ)
    exact ⟨i1, (doubleTateIntegral_eq_integral_indicator m α β T σ I0).trans h1, Z2_ne _ e0 e1 r0 hP hPn cα cβ nβ hU hE hR σ i2⟩
  have i2 := (integral_prod_eq_integral_characterTimesLocalFunction C m₁ α β Φ₀ hαβ (key 2 one_lt_two).1).1
  have lim := shell C m₁ (a₀ := a₀) nα (fun c h => hsup m₁ c inferInstance h) i2
  have hu : ∀ u : IdelesSupportedAt S, u ∈ SIdeleUnits S → (α u.1 : ℂ) = (ν.χ u.1 : ℂ) := fun u h => by
    simp only [hα, MonoidHom.mul_apply, (characters_eq_one_of_mem_UG C (show u ∈ SIdeleUnitSubgroup S from h)).1, one_mul]
  have Y : ∫ c, CharacterTimesLocalFunction C m₁ α Φ₀ c * (if a₀⁻¹ * c ∈ SIdeleUnits S then 1 else 0) ∂m₁ ≠ 0 := by
    rw [shell_val C m₁ (ξ := fun u => (ν.χ u : ℂ)) hu]
    exact mul_ne_zero (chi_ne _ _) nz
  obtain ⟨n, hn⟩ := (lim.eventually_ne Y).exists
  set σ : ℝ := ((n + 2 : ℕ) : ℝ) with hσd
  have hσ : 1 < σ := by
    rw [hσd]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨k1, k2, k3⟩ := key σ hσ
  obtain ⟨j1, j2⟩ := integral_prod_eq_integral_characterTimesLocalFunction C m₁ α β Φ₀ hαβ k1
  have hdoubleIntegralNe : ∫ z, F1 α β Φ₀ σ z ∂m₁.prod m₁ ≠ 0 := by
    rw [j2]
    intro hz
    apply hn
    have a0 := ideleNorm_pos₂ a₀.1
    have e3 : ∀ c : IdelesSupportedAt S, CharacterTimesLocalFunction C m₁ α Φ₀ c * ((rr a₀ c ^ (n + 2) : ℝ) : ℂ) =
        (((abI a₀.1 ^ σ)⁻¹ : ℝ) : ℂ) * (CharacterTimesLocalFunction C m₁ α Φ₀ c * ((abI c.1 ^ σ : ℝ) : ℂ)) := fun c => by
      have : rr a₀ c ^ (n + 2) = (abI a₀.1 ^ σ)⁻¹ * abI c.1 ^ σ := by
        rw [rr, div_pow, hσd, Real.rpow_natCast, Real.rpow_natCast]
        field_simp
      rw [this]; push_cast; ring
    simp only [e3]
    rw [integral_const_mul, hz, mul_zero]
  have uα : UnC T α := ⟨cα, nα, fun w hw x hx => (hU w hw x hx).1⟩
  have uβ : UnC T β := ⟨cβ, nβ, fun w hw x hx => (hU w hw x hx).2⟩
  have sph := sph_Ps hST hT0T hT0 e' ε P
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  obtain ⟨E, E0, -, hEq⟩ := (fz L T m α β _ hm uα uβ hΨ sph).2.2.1 _ hs
  refine ⟨(σ : ℂ), hs, ?_⟩
  rw [hEq, k2]
  have cc : (c : ℂ) ≠ 0 := by exact_mod_cast c0
  exact mul_ne_zero (mul_ne_zero cc (mul_ne_zero hdoubleIntegralNe k3)) E0
end CyclicBaseChange.E.VoronoiDefect
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open VoronoiDefect
theorem tRL (sw : SchwartzTwoVariableClosure) (ws : VoronoiSumProperties) : PairTestFunctionTranslation := fun L _ _ C S Φ₀ hL h0 => p1_of ws hL h0
theorem pRJ (sw : SchwartzTwoVariableClosure) (ws : VoronoiSumProperties) (t : PairTestFunctionTranslation) : RamifiedCharacterProjection := fun L _ _ C S Φ₀ a₀ ξ hL h0 hξ hz => prj ws C a₀ ξ hL h0 hξ hz
theorem lOW (sw : SchwartzTwoVariableClosure) (ws : VoronoiSumProperties) (fz : DoubleTateEulerProduct) : LowestTermStatement := fun L _ _ C S Φ₀ a₀ ν hL hν hsup hz => low ws fz C a₀ ν hL hν hsup hz
end CyclicBaseChange.E
end
end
