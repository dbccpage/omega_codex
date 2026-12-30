import Gln.ArtinConjecture.GaloisFields.Statements.IntegrandMajorant.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductMajorantIntegrable
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds

variable {k : Fld} [NumberField k] [IsCMField k]

def O1 (k : Fld) [NumberField k] : Set (FiniteAdeleRing (𝓞 k) k) := {y | ∀ w : RamanujanSelberg.Pl k, Valued.v (y w) ≤ 1}

theorem zero_apply (w : RamanujanSelberg.Pl k) : (0 : FiniteAdeleRing (𝓞 k) k) w = 0 := rfl

theorem O1_compact : IsCompact (O1 k) := by
  have h := (ArtinSoluble.Z.K.Ad.isCompact_box (k := k) (fun _ : Unit => (0 : ArtinSoluble.Z.K.Af k)) 1).image (continuous_apply ())
  convert h using 1
  ext y
  constructor
  · intro hy
    exact ⟨fun _ => y, fun i w _ => by simpa [zero_apply] using hy w, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    intro w
    simpa [zero_apply] using hx () w (Set.mem_univ w)

theorem O1_open : IsOpen (O1 k) := by
  have h := (ArtinSoluble.Z.K.Ad.isClopen_box (Set.univ : Set (ArtinSoluble.Z.K.Pl k)) (fun _ : Unit => (0 : ArtinSoluble.Z.K.Af k)) (one_ne_zero (α := k))).2
  have e : O1 k = (fun (y : FiniteAdeleRing (𝓞 k) k) (_ : Unit) => y) ⁻¹'
      ArtinSoluble.Z.K.box Set.univ (fun _ : Unit => (0 : ArtinSoluble.Z.K.Af k)) 1 := by
    ext y
    exact ⟨fun hy i w _ => by simpa [zero_apply] using hy w, fun hy w => by simpa [zero_apply] using hy () w (Set.mem_univ w)⟩
  rw [e]
  exact h.preimage (continuous_pi fun _ => continuous_id)

def reps (k : Fld) [NumberField k] (D : ℕ) : Finset (FiniteAdeleRing (𝓞 k) k) :=
  Finset.univ.image fun f : Module.Free.ChooseBasisIndex ℤ (𝓞 k) → Fin D =>
    algebraMap k (FiniteAdeleRing (𝓞 k) k)
      (((∑ i, ((f i : ℕ) : ℤ) • RingOfIntegers.basis k i : 𝓞 k) : k) / (D : k))

theorem reps_card (D : ℕ) : (reps k D).card ≤ D ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) :=
  Finset.card_image_le.trans (by simp)

theorem reps_cover {D : ℕ} (hD : 0 < D) {x : RamanujanSelberg.Ad k} (hx : HasBoundedDenominator D x) : ∃ s ∈ reps k D, x.2 - s ∈ O1 k := by
  have ho : IsOpen {y : FiniteAdeleRing (𝓞 k) k | x.2 - y ∈ O1 k} :=
    O1_open.preimage (continuous_const.sub continuous_id)
  obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.denseRange_algebraMap.exists_mem_open ho
    ⟨x.2, by intro w; simp [zero_apply]⟩
  have hint : ∀ w : RamanujanSelberg.Pl k, w.valuation k ((D : k) * a) ≤ 1 := by
    intro w
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have h1 : Valued.v (x.2 w - algebraMap k (w.adicCompletion k) a) ≤ 1 := ha w
    have h2 : Valued.v ((D : w.adicCompletion k)) ≤ 1 := by
      have := HeightOneSpectrum.coe_algebraMap_mem (𝓞 k) k w ((D : 𝓞 k))
      rw [← map_natCast (algebraMap (𝓞 k) (w.adicCompletion k)) D]
      exact this
    have e : algebraMap k (w.adicCompletion k) ((D : k) * a) =
        (D : w.adicCompletion k) * x.2 w - (D : w.adicCompletion k) * (x.2 w - algebraMap k (w.adicCompletion k) a) := by
      rw [map_mul, map_natCast]; ring
    calc Valued.v (algebraMap k (w.adicCompletion k) ((D : k) * a)) ≤ _ := by rw [e]; exact Valuation.map_sub _ _ _
      _ ≤ 1 := max_le (hx w) (by rw [map_mul]; exact mul_le_one' h2 h1)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k ((D : k) * a) hint
  let B := RingOfIntegers.basis k
  let f : Module.Free.ChooseBasisIndex ℤ (𝓞 k) → Fin D := fun i => ⟨(B.repr b i % D).toNat, by
    have h1 := Int.emod_nonneg (B.repr b i) (by omega : (D : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (B.repr b i) (by omega : (0 : ℤ) < D)
    omega⟩
  let c : 𝓞 k := ∑ i, (B.repr b i / D) • B i
  have hbc : b = (∑ i, ((f i : ℕ) : ℤ) • B i) + (D : ℤ) • c := by
    conv_lhs => rw [← B.sum_repr b]
    simp only [c, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [f]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨_, Finset.mem_image.2 ⟨f, Finset.mem_univ _, rfl⟩, fun w => ?_⟩
  have hDk : (D : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e1 : ((∑ i, ((f i : ℕ) : ℤ) • B i : 𝓞 k) : k) / (D : k) = a - (c : k) := by
    rw [div_eq_iff hDk, sub_mul, mul_comm a, ← hb]
    have := congrArg (algebraMap (𝓞 k) k) hbc
    simp only [map_add, zsmul_eq_mul, map_mul, Int.cast_natCast] at this ⊢
    rw [this]; push_cast; ring
  change Valued.v (x.2 w - algebraMap k (w.adicCompletion k) (((∑ i, ((f i : ℕ) : ℤ) • B i : 𝓞 k) : k) / (D : k))) ≤ 1
  have e2 : ∀ z u v : w.adicCompletion k, z - (u - v) = (z - u) + v := fun z u v => by ring
  rw [e1, RingHom.map_sub (algebraMap k (w.adicCompletion k)) a, e2]
  refine (Valuation.map_add _ _ _).trans (max_le (ha w) ?_)
  exact HeightOneSpectrum.coe_algebraMap_mem (𝓞 k) k w c

theorem exists_adelicDenominatorBound (x : RamanujanSelberg.Ad k) : ∃ D : ℕ, 0 < D ∧ HasBoundedDenominator D x := by
  obtain ⟨m, hm, h⟩ := ArtinSoluble.Z.K.Ad.exists_subset_box (isCompact_singleton (x := fun _ : Unit => (x.2 : ArtinSoluble.Z.K.Af k)))
  refine ⟨m, Nat.pos_of_ne_zero hm, fun w => ?_⟩
  have h1 : Valued.v (x.2 w) ≤ w.valuation k ((m : k)⁻¹) := by
    simpa [zero_apply] using h rfl () w (Set.mem_univ w)
  have e : w.valuation k ((m : k)⁻¹) = (Valued.v ((m : w.adicCompletion k)))⁻¹ := by
    rw [map_inv₀, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    congr 2
    exact map_natCast (algebraMap k (w.adicCompletion k)) m
  rw [e] at h1
  rw [map_mul]
  calc _ ≤ Valued.v ((m : w.adicCompletion k)) * (Valued.v ((m : w.adicCompletion k)))⁻¹ := mul_le_mul_right h1 _
    _ ≤ 1 := mul_inv_le_one

theorem isClosed_setOf_Bx (D : ℕ) : IsClosed {x : RamanujanSelberg.Ad k | HasBoundedDenominator D x} := by
  have e : {x : RamanujanSelberg.Ad k | HasBoundedDenominator D x} =
      ⋂ w : RamanujanSelberg.Pl k, (fun x : RamanujanSelberg.Ad k => (D : w.adicCompletion k) * x.2 w) ⁻¹' {y | Valued.v y ≤ 1} := by
    ext x; simp [HasBoundedDenominator]
  rw [e]
  refine isClosed_iInter fun w => IsClosed.preimage
    (continuous_const.mul ((RestrictedProduct.continuous_eval w).comp continuous_snd)) ?_
  exact Valued.isClosed_valuationSubring (w.adicCompletion k)

def box (k : Fld) [NumberField k] (R : ℝ) : Set (InfiniteAdeleRing k) := {y | ∀ w : InfinitePlace k, ‖y w‖ ≤ R}

theorem box_compact (R : ℝ) : IsCompact (box k R) := by
  have e : box k R = Set.univ.pi fun w : InfinitePlace k => Metric.closedBall (0 : w.Completion) R := by
    ext y
    exact ⟨fun h w _ => by simpa using h w, fun h w => by simpa using h w (Set.mem_univ w)⟩
  rw [e]
  refine isCompact_univ_pi fun w => ?_
  let φ := InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  have := (isCompact_closedBall (φ 0) R).image φ.symm.continuous
  rwa [φ.symm.image_closedBall, φ.symm_apply_apply] at this

abbrev ArchimedeanLatticeIndex (k : Fld) [NumberField k] : Type := InfinitePlace k → Fin 2 → ℤ

def ctr (n : ArchimedeanLatticeIndex k) : InfiniteAdeleRing k := fun w =>
  (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm
    ((n w 0 : ℂ) + (n w 1 : ℂ) * Complex.I)

def latticeMajorantWeight (n : ArchimedeanLatticeIndex k) : ℝ := ∏ w : InfinitePlace k, 27 * (1 + ‖n w‖) ^ (-3 : ℝ)

theorem Wt_cover (y : InfiniteAdeleRing k) : ∃ n : ArchimedeanLatticeIndex k, y - ctr n ∈ box k 2 ∧ InfiniteComponentWeight y ≤ latticeMajorantWeight n := by
  let z : InfinitePlace k → ℂ := fun w =>
    InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (y w)
  refine ⟨fun w => ![⌊(z w).re⌋, ⌊(z w).im⌋], fun w => ?_, ?_⟩
  · change ‖y w - ctr _ w‖ ≤ 2
    unfold ctr
    rw [← dist_eq_norm, ← (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).dist_eq,
      IsometryEquiv.apply_symm_apply, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := Int.floor_le (z w).re
    have h2 := Int.lt_floor_add_one (z w).re
    have h3 := Int.floor_le (z w).im
    have h4 := Int.lt_floor_add_one (z w).im
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
    norm_num
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · refine Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (by positivity) _) fun w _ => ?_
    have hn : ‖(![⌊(z w).re⌋, ⌊(z w).im⌋] : Fin 2 → ℤ)‖ ≤ ‖z w‖ + 1 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have key : ∀ t : ℝ, |t| ≤ ‖z w‖ → ‖⌊t⌋‖ ≤ ‖z w‖ + 1 := fun t ht => by
        have h1 := Int.floor_le t
        have h2 := Int.lt_floor_add_one t
        have := abs_le.1 ht
        rw [Int.norm_eq_abs, abs_le]
        constructor <;> linarith
      fin_cases i
      · exact key _ (Complex.abs_re_le_norm _)
      · exact key _ (Complex.abs_im_le_norm _)
    have hy : ‖y w‖ = ‖z w‖ := by
      simp only [z]
      rw [← dist_zero_right, ← dist_zero_right, ← (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex w)).dist_eq]
      congr 1
      exact map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))
    rw [hy]
    have hm0 := norm_nonneg (![⌊(z w).re⌋, ⌊(z w).im⌋] : Fin 2 → ℤ)
    generalize ‖(![⌊(z w).re⌋, ⌊(z w).im⌋] : Fin 2 → ℤ)‖ = m at hn hm0 ⊢
    have hm : (0 : ℝ) ≤ ‖z w‖ := norm_nonneg _
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast, zpow_neg, zpow_neg]
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 + m) ^ (3 : ℤ) ≤ (3 * (1 + ‖z w‖)) ^ (3 : ℤ) := zpow_le_zpow_left₀ (by norm_num) (by positivity) (by linarith)
    rw [mul_zpow] at this
    norm_num at this ⊢
    linarith

theorem latticeWeight_nonneg (n : ArchimedeanLatticeIndex k) : 0 ≤ latticeMajorantWeight n :=
  Finset.prod_nonneg fun w _ => mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)

theorem summable_pi {α : Type} {f : α → ℝ} (h0 : ∀ t, 0 ≤ f t) (hf : Summable f) :
    ∀ m : ℕ, Summable fun n : Fin m → α => ∏ i, f (n i)
  | 0 => Summable.of_finite
  | m + 1 => by
    have h := hf.mul_of_nonneg (summable_pi h0 hf m) h0 fun n => Finset.prod_nonneg fun i _ => h0 _
    rw [← (Fin.consEquiv fun _ => α).summable_iff]
    refine h.congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem summable_latticeWeight : Summable (latticeMajorantWeight (k := k)) := by
  have h1 : Summable fun x : Fin 2 → ℤ => 27 * (1 + ‖x‖) ^ (-3 : ℝ) := by
    refine Summable.mul_left _ (Summable.of_norm_bounded_eventually
      (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)) ?_)
    filter_upwards [Set.Finite.compl_mem_cofinite (Set.finite_singleton (0 : Fin 2 → ℤ))] with x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_rpow_of_nonpos hx' (by linarith) (by norm_num)
  have h0 : ∀ x : Fin 2 → ℤ, (0 : ℝ) ≤ 27 * (1 + ‖x‖) ^ (-3 : ℝ) := fun x =>
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have h := summable_pi h0 h1 (Fintype.card (InfinitePlace k))
  rw [← (Equiv.arrowCongr (Fintype.equivFin (InfinitePlace k)).symm (Equiv.refl (Fin 2 → ℤ))).summable_iff]
  refine h.congr fun n => ?_
  simp only [Function.comp, latticeMajorantWeight, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, id]
  exact ((Fintype.equivFin (InfinitePlace k)).prod_comp fun i => 27 * (1 + ‖n i‖) ^ (-3 : ℝ)).symm

end ArtinGaloisProofs.ProductMajorantIntegrable
