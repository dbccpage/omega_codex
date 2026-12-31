import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.PlaceByPlace
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG)
open UnitaryWhittaker.SiegelBruhatDecomposition (iH mem_ΓH rationalEmbedding_mem_siegelParabolic_iff siegelParabolicOverRing_levi_decomposition mem_PΓ SiegelParabolicOverRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def SiegelSectionBounds (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop :=
  ∀ (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) du f, AutomorphicRepresentationsGL.Cen π.1 0 → Sec π du f →
    (∃ B, ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)) ∧ ∀ x, Rapid (restrictToSiegelLevi f x)
theorem mH_conj_mem_UH₃ (a : GL (Fin n) (AdeleRingProduct E)) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) :
    mH a * u * (mH a)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 hu
  have hb : b.1ᴴ = -b.1 := b.2
  refine mem_siegelRadical_iff₂.2 ⟨⟨a.val * b.1 * a.valᴴ, ?_⟩, Subtype.ext (Units.ext ?_)⟩
  · show (a.val * b.1 * a.valᴴ)ᴴ = -(a.val * b.1 * a.valᴴ)
    simp [conjTranspose_mul, hb, Matrix.mul_assoc]
  · show fromBlocks 1 (a.val * b.1 * a.valᴴ) 0 1 = UnitaryLift.mat (mH a * UnitaryLift.nH b * (mH a)⁻¹)
    rw [← map_inv]
    show _ = UnitaryLift.mat (mH a) * UnitaryLift.mat (UnitaryLift.nH b) * UnitaryLift.mat (mH a⁻¹)
    rw [mat_siegelLevi_adelic, mat_siegelLevi_adelic, mat_siegelUnipotent_adelic, fromBlocks_multiply, fromBlocks_multiply]
    have e1 : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e2 : (a⁻¹).valᴴ * a.valᴴ = 1 := by rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      conjTranspose_one]
    simp [inv_inv, Matrix.mul_assoc]
    rw [← Matrix.coe_units_inv, ← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
theorem sec_U (h : Sec π du f) (a : LA E n) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) :
    f (mA a * u * g) = f (mA a * g) := by
  have : mA a * u * g = (mA a * u * (mA a)⁻¹) * (mA a * g) := by group
  rw [this]; exact h.2.2.1 _ (mH_conj_mem_UH₃ (jG a) hu) _
theorem sec_rat (h : Sec π du f) (γ : GL (Fin n) E) (g : AdelicUnitaryNN E n) : f (mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) γ) * g) = f g := by
  obtain ⟨φ, hφ, e⟩ := h.2.2.2 g
  have e1 := e 1
  rw [map_one, one_mul] at e1
  have k : ∀ δ : GL (Fin n) E, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) δ) = φ 1 := fun δ => by simpa using π.rat hφ δ 1
  have a1 : adL (1 : LA E n) = 1 := by simp [adL, AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.abI]
  have s1 : stA (1 : LA E n) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (stU 1) := by rw [← UnitaryWhittaker.UnfoldingPlaceByPlace.stA_ratG, map_one]
  rw [e, e1, UnitaryWhittaker.UnfoldingPlaceByPlace.adL_ratG_eq_one, a1]
  cases du
  · simp only [Bool.false_eq_true, if_false, k]
  · simp only [if_true, UnitaryWhittaker.UnfoldingPlaceByPlace.stA_ratG, s1, k]
theorem sec_PΓ (h : Sec π du f) {p : ΓH E n} (hp : p ∈ PΓ E n) (g : AdelicUnitaryNN E n) : f (p.1 * g) = f g := by
  obtain ⟨h0, e0⟩ := mem_ΓH.1 p.2
  have hk : h0 ∈ SiegelParabolicOverRing n E := rationalEmbedding_mem_siegelParabolic_iff.1 (e0 ▸ mem_PΓ.1 hp)
  obtain ⟨a, -, ha⟩ := siegelParabolicOverRing_levi_decomposition hk
  have e : p.1 = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) a) * iH ((UnitaryLift.mH a)⁻¹ * h0) * 1 := by
    rw [← e0, map_mul, map_inv, UnitaryWhittaker.UnfoldingPlaceByPlace.iH_mH_eq_mA_ratG]; simp
  rw [e, mul_one, sec_U h _ (UnitaryWhittaker.UnfoldingPlaceByPlace.iH_rad ha), sec_rat h]
theorem fl_rational_parabolic_mul (hs : SiegelHeightProperties E n) (h : Sec π du f) (s : ℂ) {p : ΓH E n} (hp : p ∈ PΓ E n) (g : AdelicUnitaryNN E n) :
    fl s f (p.1 * g) = fl s f g := by
  rw [fl, fl, UnitaryWhittaker.UnfoldingPlaceByPlace.siegelHeight_rationalParabolic_mul hs hp, sec_PΓ h hp]
end UnitaryWhittaker.UnitaryUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool} {f : AdelicUnitaryNN E n → ℂ}
theorem summable_hH_rpow (hs : SiegelHeightProperties E n) {x : ℝ} (hx : (n : ℝ) < x) (g : AdelicUnitaryNN E n) :
    Summable fun q : RationalSiegelCosets E n => hH (q.out.1 * g) ^ x := by
  obtain ⟨B, r, hB⟩ := hs.2.2.2.2.2.2.1 x hx
  exact summable_of_sum_le (fun q => Real.rpow_nonneg (hs.2.1 _).le _) (hB g)
theorem tsum_hH_rpow_le_height (hs : SiegelHeightProperties E n) {x : ℝ} (hx : (n : ℝ) < x) : ∃ B r : ℝ, ∀ g : AdelicUnitaryNN E n,
    ∑' q : RationalSiegelCosets E n, hH (q.out.1 * g) ^ x ≤ B * ht g.1 ^ r := by
  obtain ⟨B, r, hB⟩ := hs.2.2.2.2.2.2.1 x hx
  exact ⟨B, r, fun g => (summable_hH_rpow hs hx g).tsum_le_of_sum_le (hB g)⟩
theorem exists_hH_mul_le_of_isCompact (base : Base) (hU : Unr E) (hs : SiegelHeightProperties E n) {V : Set (AdelicUnitaryNN E n)} (hV : IsCompact V) :
    ∃ C, 0 ≤ C ∧ ∀ z, ∀ w ∈ V, hH (z * w) ≤ C * hH z := by
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (base.1 E (EvenUnitaryIndex n) _ (unitaryDatumH E n) hU).1
  obtain ⟨C0, hC0⟩ := (hK.prod hV).image (continuous_mul (M := AdelicUnitaryNN E n)) |>.exists_bound_of_continuousOn
    (f := hH) hs.1.continuousOn
  refine ⟨|C0|, abs_nonneg _, fun z w hw => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := hs.2.2.1 z
  have e1 : hH (mA a * u * k * w) = adL a * hH (k * w) := by rw [mul_assoc _ k w]; exact hs.2.2.2.1 a u hu _
  have e2 : hH (mA a * u * k) = adL a := by
    rw [hs.2.2.2.1 a u hu k, show k = 1 * k by simp, hs.2.2.2.2.1 1 k hk, hs.2.2.2.2.2.1, mul_one]
  have b : hH (k * w) ≤ |C0| := (Real.le_norm_self _).trans ((hC0 _ ⟨(k, w), ⟨hk, hw⟩, rfl⟩).trans (le_abs_self _))
  have p : 0 < adL a := by rw [← e2]; exact hs.2.1 _
  rw [e1, e2, mul_comm |C0|]
  exact mul_le_mul_of_nonneg_left b p.le
theorem norm_flatSection_eq_height_rpow_mul (hs : SiegelHeightProperties E n) (s : ℂ) (y : AdelicUnitaryNN E n) : ‖fl s f y‖ = hH y ^ s.re * ‖f y‖ := by
  rw [fl, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hs.2.1 y)]
theorem norm_fl_le_mul_hH_rpow (hs : SiegelHeightProperties E n) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)) (s : ℂ) (y : AdelicUnitaryNN E n) :
    ‖fl s f y‖ ≤ |B| * hH y ^ (s.re + n / 2) := by
  have p := hs.2.1 y
  rw [norm_flatSection_eq_height_rpow_mul hs, Real.rpow_add p, mul_comm |B|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hB y).trans ?_) (Real.rpow_nonneg p.le _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_abs_self B) (Real.rpow_nonneg p.le _)
theorem continuous_fl₃ (hs : SiegelHeightProperties E n) (h : Sec π du f) (s : ℂ) : Continuous (fl s f) :=
  ((Complex.continuous_ofReal.comp hs.1).cpow continuous_const fun g =>
    Complex.ofReal_mem_slitPlane.2 (hs.2.1 g)).mul h.1
def rmul (γ : ΓH E n) : RationalSiegelCosets E n ≃ RationalSiegelCosets E n where
  toFun := Quotient.map' (· * γ) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_assoc] using h
  invFun := Quotient.map' (· * γ⁻¹) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_assoc] using h
  left_inv q := by
    induction q using Quotient.inductionOn' with | h a => ?_
    simp only [Quotient.map'_mk'', mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn' with | h a => ?_
    simp only [Quotient.map'_mk'', inv_mul_cancel_right]
theorem out_rmul (γ : ΓH E n) (q : RationalSiegelCosets E n) : ∃ p ∈ PΓ E n, (rmul γ q).out = p * (q.out * γ) := by
  have e1 : rmul γ q = Quotient.mk'' (q.out * γ) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have e2 : (Quotient.mk'' (rmul γ q).out : RationalSiegelCosets E n) = Quotient.mk'' (q.out * γ) := by
    rw [← e1]; exact Quotient.out_eq _
  have h := QuotientGroup.rightRel_apply.1 (Quotient.eq''.1 e2)
  exact ⟨(rmul γ q).out * (q.out * γ)⁻¹, by simpa using inv_mem h, by group⟩
variable (base : Base) (hU : Unr E) (hs : SiegelHeightProperties E n)
include base hU hs
theorem eis_props (h : Sec π du f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B * hH x ^ ((n : ℝ) / 2)) {s : ℂ}
    (hsr : (n : ℝ) / 2 < s.re) :
    (∀ x, Summable fun q : RationalSiegelCosets E n => fl s f (q.out.1 * x)) ∧ Aut (eis (fl s f)) ∧
      ∃ B r : ℝ, ∀ x, ‖eis (fl s f) x‖ ≤ B * ht x.1 ^ r := by
  have hx : (n : ℝ) < s.re + n / 2 := by linarith
  have sm : ∀ x, Summable fun q : RationalSiegelCosets E n => ‖fl s f (q.out.1 * x)‖ := fun x =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => norm_fl_le_mul_hH_rpow hs hB s _) ((summable_hH_rpow hs hx x).mul_left |B|)
  refine ⟨fun x => (sm x).of_norm, ⟨?_, fun γ hγ x => ?_⟩, ?_⟩
  · show Continuous fun x => ∑' q : RationalSiegelCosets E n, fl s f (q.out.1 * x)
    refine continuous_iff_continuousAt.2 fun x0 => ?_
    obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : AdelicUnitaryNN E n)
    obtain ⟨C, C0, hC⟩ := exists_hH_mul_le_of_isCompact base hU hs hV
    have hS : {y : AdelicUnitaryNN E n | x0⁻¹ * y ∈ V} ∈ 𝓝 x0 :=
      (continuous_const_mul x0⁻¹).continuousAt.preimage_mem_nhds (by rw [inv_mul_cancel]; exact hV1)
    have hf : ∀ q : RationalSiegelCosets E n, ContinuousOn (fun y : AdelicUnitaryNN E n => fl s f (q.out.1 * y)) {y | x0⁻¹ * y ∈ V} :=
      fun q => ((continuous_fl₃ hs h s).comp (continuous_const_mul q.out.1)).continuousOn
    have hb : ∀ (q : RationalSiegelCosets E n), ∀ y ∈ {y : AdelicUnitaryNN E n | x0⁻¹ * y ∈ V},
        ‖fl s f (q.out.1 * y)‖ ≤ |B| * C ^ (s.re + n / 2) * hH (q.out.1 * x0) ^ (s.re + n / 2) := fun q y hy => by
      have e : q.out.1 * y = q.out.1 * x0 * (x0⁻¹ * y) := by group
      have p := hs.2.1 (q.out.1 * x0)
      have b := hC (q.out.1 * x0) _ hy
      rw [← e] at b
      refine (norm_fl_le_mul_hH_rpow hs hB s _).trans ?_
      rw [mul_assoc, ← Real.mul_rpow C0 p.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hs.2.1 _).le b (by linarith)) (abs_nonneg B)
    exact (continuousOn_tsum hf ((summable_hH_rpow hs hx x0).mul_left _) hb).continuousAt hS
  · have e : ∀ q : RationalSiegelCosets E n, fl s f ((rmul ⟨γ, hγ⟩ q).out.1 * x) = fl s f (q.out.1 * (γ * x)) := fun q => by
      obtain ⟨p, hp, e⟩ := out_rmul ⟨γ, hγ⟩ q
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, fl_rational_parabolic_mul hs h s hp, mul_assoc]
    show ∑' q : RationalSiegelCosets E n, fl s f (q.out.1 * (γ * x)) = ∑' q : RationalSiegelCosets E n, fl s f (q.out.1 * x)
    simp only [← e]
    exact (rmul ⟨γ, hγ⟩).tsum_eq fun q => fl s f (q.out.1 * x)
  · obtain ⟨B', r, hB'⟩ := tsum_hH_rpow_le_height hs hx
    refine ⟨|B| * B', r, fun x => ?_⟩
    refine (norm_tsum_le_tsum_norm (sm x)).trans ?_
    refine ((sm x).tsum_le_tsum (fun q => norm_fl_le_mul_hH_rpow hs hB s _) ((summable_hH_rpow hs hx x).mul_left |B|)).trans ?_
    rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB' x) (abs_nonneg B)
end UnitaryWhittaker.UnitaryUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryUnfolding
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT mem_adelicMaximalCompact_iff jG)
open UnitaryWhittaker.AdelicUnitaryHeight (PP lw fM one_le_archimedeanEntrySize one_le_finiteHeight norm_entry_le_localHeight one_le_localHeight exists_Off finiteHeight_eq_prod_localHeight Off lw_eq_one_of_not_mem)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem norm_eC_le (w : AutomorphicRepresentationsGL.CP E) (x : AdeleRingProduct E) : ‖LocalHarmonicAnalysis.FlathNumberField.eC w x‖ ≤ ‖x.1‖ :=
  (norm_le_pi_norm x.1.2 w).trans (norm_snd_le x.1)
theorem norm_entry_le_RR₂ (M : Matrix ι ι (AdeleRingProduct E)) (i j) : ‖(M i j).1‖ ≤ AdelicUnitaryHeight.RR M := by
  unfold AdelicUnitaryHeight.RR
  calc ‖(M i j).1‖ ≤ ∑ j', ‖(M i j').1‖ :=
        Finset.single_le_sum (f := fun j' => ‖(M i j').1‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖(M i' j').1‖ := Finset.single_le_sum (f := fun i' => ∑ j', ‖(M i' j').1‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one
theorem RR_val_le_height (g : GL ι (AdeleRingProduct E)) : AdelicUnitaryHeight.RR g.val ≤ ht g := by
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq]; exact le_mul_of_one_le_right (by linarith [one_le_archimedeanEntrySize g.val]) (one_le_finiteHeight _)
theorem PP_le_height (g : GL ι (AdeleRingProduct E)) : PP (fM g.val) ≤ ht g := by
  rw [UnitaryWhittaker.AdelicUnitaryHeight.ht_eq]; exact le_mul_of_one_le_left (by linarith [one_le_finiteHeight (fM g.val)]) (one_le_archimedeanEntrySize _)
theorem vec_bd {h : GL ι (AdeleRingProduct E)} {u : AutomorphicRepresentationsGL.IdeleGroup₃ E} (hu : 1 ≤ AutomorphicRepresentationsGL.abI u) {y : ι → AdeleRingProduct E} {i0 : ι}
    (he : (y ᵥ* (h⁻¹).val) i0 = LocalHarmonicAnalysis.FlathNumberField.ideleToAdele u) (hl : ∀ j (v : AdelicSymplecticBasics.Pl E), ‖AutomorphicRepresentationsGL.ev v (y j).2‖ ≤ 1) :
    1 ≤ ((∑ j, ‖(y j).1‖) * ht h⁻¹) ^ (2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) * ht h⁻¹ := by
  classical
  set M := (h⁻¹).val with hM
  set a := ∑ j, ‖(y j).1‖ with ha
  have a0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have R1 := one_le_archimedeanEntrySize M
  have hc : ∀ w : AutomorphicRepresentationsGL.CP E, ‖(u.1.2 w : ℂ)‖ ≤ a * AdelicUnitaryHeight.RR M := fun w => by
    have e : (u.1.2 w : ℂ) = LocalHarmonicAnalysis.FlathNumberField.eC w ((y ᵥ* M) i0) := by rw [he]; rfl
    have e' : (y ᵥ* M) i0 = ∑ j, y j * M j i0 := rfl
    rw [e, e', map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [ha, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [map_mul, norm_mul]
    exact mul_le_mul (norm_eC_le w _) ((norm_eC_le w _).trans (norm_entry_le_RR₂ M j i0)) (norm_nonneg _) (norm_nonneg _)
  have hf : ∀ v : AdelicSymplecticBasics.Pl E, ‖AutomorphicRepresentationsGL.ev v u.2.val‖ ≤ lw v (fM M) := fun v => by
    have e : u.2.val = ((y ᵥ* M) i0).2 := by rw [he]; rfl
    have e' : (y ᵥ* M) i0 = ∑ j, y j * M j i0 := rfl
    rw [e, e', Prod.snd_sum, map_sum]
    refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (by linarith [one_le_localHeight v (fM M)]) fun j _ => ?_
    rw [Prod.snd_mul, map_mul, norm_mul]
    have h2 : ‖AutomorphicRepresentationsGL.ev v ((M j i0).2)‖ ≤ lw v (fM M) := norm_entry_le_localHeight v (fM M) j i0
    calc _ ≤ 1 * lw v (fM M) := mul_le_mul (hl j v) h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  obtain ⟨T, hT⟩ := exists_Off (fM M)
  set S := T ∪ (AutomorphicRepresentationsGL.finite_mulSupport_norm_ev u.2).toFinset
  have hprod : ∏ᶠ v, ‖AutomorphicRepresentationsGL.ev v u.2.val‖ ≤ PP (fM M) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv => Finset.mem_union_right _
      ((AutomorphicRepresentationsGL.finite_mulSupport_norm_ev u.2).mem_toFinset.2 hv)), finiteHeight_eq_prod_localHeight (hT.mono Finset.subset_union_left)]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => hf v
  have hr : ∏ w : AutomorphicRepresentationsGL.RP E, |((u.1.1 w : ℝˣ) : ℝ)| = 1 := by
    rw [Finset.prod_eq_one]; intro w _
    exact ((InfinitePlace.not_isReal_iff_isComplex.2 (NumberField.IsTotallyComplex.isComplex w.1)) w.2).elim
  have hcp : ∏ w : AutomorphicRepresentationsGL.CP E, ‖(u.1.2 w : ℂ)‖ ^ 2 ≤ (a * AdelicUnitaryHeight.RR M) ^ (2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) := by
    calc _ ≤ ∏ w : AutomorphicRepresentationsGL.CP E, (a * AdelicUnitaryHeight.RR M) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hc w) 2
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm 2]
  have k1 : AutomorphicRepresentationsGL.abI u ≤ (a * AdelicUnitaryHeight.RR M) ^ (2 * Fintype.card (AutomorphicRepresentationsGL.CP E)) * PP (fM M) := by
    unfold AutomorphicRepresentationsGL.abI
    rw [hr, one_mul]
    exact mul_le_mul hcp hprod (finprod_nonneg fun _ => norm_nonneg _) (pow_nonneg (mul_nonneg a0 (by linarith)) _)
  have r1 : AdelicUnitaryHeight.RR M ≤ ht h⁻¹ := RR_val_le_height h⁻¹
  have p1 : PP (fM M) ≤ ht h⁻¹ := PP_le_height h⁻¹
  calc (1 : ℝ) ≤ _ := hu.trans k1
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left r1 a0) _) p1
      (by linarith [one_le_finiteHeight (fM M)]) (pow_nonneg (mul_nonneg a0 (by linarith [UnitaryWhittaker.AdelicUnitaryHeight.one_le_ht h⁻¹])) _)
end UnitaryWhittaker.UnitaryUnfolding
end
end
