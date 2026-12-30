import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MirabolicInvariance
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section arch
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ent_le' (a : UnitaryConverseTheorem.GLAdeles K n) (i j : Fin n) : ‖((jG a).val i j).1‖ ≤ UnitaryConverseTheorem.nI a :=
  (norm_le_pi_norm (fun j => ((jG a).val i j).1) j).trans (norm_le_pi_norm (fun i j => ((jG a).val i j).1) i)
theorem archimedeanNorm_nonneg (a : UnitaryConverseTheorem.GLAdeles K n) : 0 ≤ UnitaryConverseTheorem.nI a := norm_nonneg _
theorem archimedeanNorm_mul_le (x a : UnitaryConverseTheorem.GLAdeles K n) : UnitaryConverseTheorem.nI (x * a) ≤ n * UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a := by
  have h0 : 0 ≤ n * UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (archimedeanNorm_nonneg x)) (archimedeanNorm_nonneg a)
  refine pi_norm_le_iff_of_nonneg h0 |>.2 fun i => pi_norm_le_iff_of_nonneg h0 |>.2 fun j => ?_
  rw [map_mul, Units.val_mul, Matrix.mul_apply]
  have e : (∑ l, (jG x).val i l * (jG a).val l j).1 = ∑ l, ((jG x).val i l).1 * ((jG a).val l j).1 :=
    map_sum (RingHom.fst _ _) _ _
  rw [e]
  calc _ ≤ ∑ l, ‖((jG x).val i l).1‖ * ‖((jG a).val l j).1‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_mul_le _ _)
    _ ≤ ∑ l : Fin n, UnitaryConverseTheorem.nI x * UnitaryConverseTheorem.nI a := Finset.sum_le_sum fun l _ =>
        mul_le_mul (ent_le' x i l) (ent_le' a l j) (norm_nonneg _) (archimedeanNorm_nonneg x)
    _ = _ := by simp; ring
theorem hI_mul (x a : UnitaryConverseTheorem.GLAdeles K n) : UnitaryConverseTheorem.hI (x * a) ≤ (1 + n * UnitaryConverseTheorem.nI x + n * UnitaryConverseTheorem.nI x⁻¹) * UnitaryConverseTheorem.hI a := by
  have h1 := archimedeanNorm_mul_le x a
  have h2 := archimedeanNorm_mul_le a⁻¹ x⁻¹
  rw [← _root_.mul_inv_rev] at h2
  have p1 := archimedeanNorm_nonneg x; have p2 := archimedeanNorm_nonneg x⁻¹; have p3 := archimedeanNorm_nonneg a; have p4 := archimedeanNorm_nonneg a⁻¹
  have p5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have p6 := mul_nonneg p5 p1; have p7 := mul_nonneg p5 p2
  unfold UnitaryConverseTheorem.hI
  nlinarith [mul_nonneg p6 p4, mul_nonneg p7 p3]
end arch
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem isOpen_S (L : D.L) : IsOpen {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u x ∈ (L u).K'} := by
  have : {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u x ∈ (L u).K'} = ⋂ u ∈ D.S, (cp (ι := Fin (n + 1)) u) ⁻¹' ((L u).K' : Set _) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [this]
  exact isOpen_biInter_finset fun u _ => (L u).op.preimage (continuous_localComponent₂ u)
theorem exists_rational_inv_mul_inRamifiedLevel (L : D.L) (g : G k (n + 1)) : ∃ γ : GL (Fin (n + 1)) k, InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
  have ho : IsOpen {y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 | ∀ v, (y v)⁻¹ * cp v.1 g.2 ∈ (L v.1).K'} := by
    have : {y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 | ∀ v, (y v)⁻¹ * cp v.1 g.2 ∈ (L v.1).K'} =
        ⋂ v, (fun y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 => (y v)⁻¹ * cp v.1 g.2) ⁻¹' ((L v.1).K' : Set _) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rw [this]
    exact isOpen_iInter_of_finite fun v => (L v.1).op.preimage ((continuous_apply v).inv.mul continuous_const)
  obtain ⟨γ, hγ⟩ := (SimpleTraceFormula.Soft.waX (K := k) (n := n + 1) D.S).exists_mem_open ho
    ⟨fun v => cp v.1 g.2, fun v => by simp [one_mem]⟩
  refine ⟨γ, fun u hu => ?_⟩
  have := hγ ⟨u, hu⟩
  rw [Prod.snd_mul, map_mul, Prod.snd_inv, map_inv]
  exact this
theorem phi_cont (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (hU : Continuous (ser (GlobalWhittakerProduct₂ L true W ξ))) :
    Continuous (Phi L W ξ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨γ, hγ⟩ := exists_rational_inv_mul_inRamifiedLevel L g0
  have hc : Continuous fun g : G k (n + 1) => (rationalToAdelicGL₄ k _ γ)⁻¹ * g := continuous_const.mul continuous_id
  have hO : {g : G k (n + 1) | InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)} ∈ 𝓝 g0 :=
    ((isOpen_S L).preimage (continuous_snd.comp hc)).mem_nhds hγ
  refine ((hU.comp hc).continuousAt).congr ?_
  filter_upwards [hO] with g hg
  exact (phi_eq H hξ γ g hg).symm
theorem moderateGrowth_automorphicExtension₂ (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (ser (GlobalWhittakerProduct₂ L true W ξ))) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Phi L W ξ) := by
  intro Ω hΩ
  have hopen : ∀ γ : GL (Fin (n + 1)) k, IsOpen {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u ((rationalToAdelicGL₄ k _ γ)⁻¹.2 * x) ∈ (L u).K'} := fun γ =>
    (isOpen_S L).preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover _ hopen fun x _ => by
    obtain ⟨γ, hγ⟩ := exists_rational_inv_mul_inRamifiedLevel L ((1, x) : G k (n + 1))
    exact Set.mem_iUnion.2 ⟨γ, hγ⟩
  have hb : ∀ γ : GL (Fin (n + 1)) k, ∃ C A : ℝ, ∀ b : G k (n + 1), b.2 ∈ (fun x => (rationalToAdelicGL₄ k _ γ)⁻¹.2 * x) '' Ω →
      ‖ser (GlobalWhittakerProduct₂ L true W ξ) b‖ ≤ C * UnitaryConverseTheorem.hI b ^ A := fun γ => hM _ (hΩ.image (continuous_const.mul continuous_id))
  choose C A hCA using hb
  set c : GL (Fin (n + 1)) k → ℝ := fun γ => 1 + (n + 1 : ℕ) * UnitaryConverseTheorem.nI (rationalToAdelicGL₄ k _ γ)⁻¹ + (n + 1 : ℕ) * UnitaryConverseTheorem.nI ((rationalToAdelicGL₄ k _ γ)⁻¹)⁻¹
  have hc1 : ∀ γ, 1 ≤ c γ := fun γ => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (archimedeanNorm_nonneg (rationalToAdelicGL₄ k _ γ)⁻¹)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (archimedeanNorm_nonneg ((rationalToAdelicGL₄ k _ γ)⁻¹)⁻¹)
    simp only [c]; linarith
  set A' : ℝ := ∑ γ ∈ t, |A γ|
  refine ⟨∑ γ ∈ t, |C γ| * c γ ^ |A γ|, A', fun a ha => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ ∈ t, ∀ u ∈ D.S, cp u ((rationalToAdelicGL₄ k _ γ)⁻¹.2 * a.2) ∈ (L u).K' := by
    have := ht ha; simp only [Set.mem_iUnion] at this; obtain ⟨γ, hγt, h⟩ := this; exact ⟨γ, hγt, h⟩
  set b := (rationalToAdelicGL₄ k _ γ)⁻¹ * a
  have hΦ : Phi L W ξ a = ser (GlobalWhittakerProduct₂ L true W ξ) b := phi_eq H hξ γ a hγ
  have hbI : UnitaryConverseTheorem.hI b ≤ c γ * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := UnitaryConverseTheorem.hI_ge b
  have ha1 := UnitaryConverseTheorem.hI_ge a
  have hU := hCA γ b ⟨a.2, ha, rfl⟩
  rw [hΦ]
  calc ‖ser (GlobalWhittakerProduct₂ L true W ξ) b‖ ≤ C γ * UnitaryConverseTheorem.hI b ^ A γ := hU
    _ ≤ |C γ| * UnitaryConverseTheorem.hI b ^ |A γ| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C γ| * (c γ * UnitaryConverseTheorem.hI a) ^ |A γ| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hbI (abs_nonneg _)) (abs_nonneg _)
    _ = |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ |A γ| := by
        rw [Real.mul_rpow (by linarith [hc1 γ]) (by linarith), mul_assoc]
    _ ≤ |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (Finset.single_le_sum (f := fun γ => |A γ|) (fun _ _ => abs_nonneg _) hγt))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _))
    _ ≤ (∑ γ ∈ t, |C γ| * c γ ^ |A γ|) * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun γ => |C γ| * c γ ^ |A γ|)
          (fun γ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _)) hγt)
        (Real.rpow_nonneg (by linarith) _)
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
