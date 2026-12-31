import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.AdditiveApproximation
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Sv

variable {k : Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem norm_cIh_algebraMap (w : InfinitePlace k) (q : k) : ‖infinitePlaceComponentHom w (algebraMap k (RamanujanSelberg.Ad k) q)‖ = w q := by
  show ‖InfinitePlace.Completion.extensionEmbedding w (q : w.Completion)‖ = w q
  rw [InfinitePlace.Completion.extensionEmbedding_coe]
  exact InfinitePlace.norm_embedding_eq w q

omit [IsCMField k] in
theorem val_cFh_algebraMap (v : RamanujanSelberg.Pl k) (q : k) : Valued.v (finitePlaceComponentHom v (algebraMap k (RamanujanSelberg.Ad k) q)) = v.valuation k q := by
  show Valued.v (q : v.adicCompletion k) = v.valuation k q
  exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q

omit [IsCMField k] in
theorem exists_int_of_val (q : k) (h : ∀ v : RamanujanSelberg.Pl k, v.valuation k q ≤ 1) : ∃ m : 𝓞 k, (m : k) = q := by
  obtain ⟨m, hm⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k q h
  exact ⟨m, hm⟩

omit [IsCMField k] in
theorem coord_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ (B : ℝ) (m : 𝓞 k), (∀ w : InfinitePlace k, w (m : k) ≤ B) →
    ∀ i, |((RingOfIntegers.basis k).repr m i : ℝ)| ≤ A * B := by
  set b := mixedEmbedding.latticeBasis k with hb
  set L := b.equivFunL with hL
  refine ⟨‖L.toContinuousLinearMap‖, norm_nonneg _, fun B m hm i => ?_⟩
  have h1 : ((RingOfIntegers.basis k).repr m i : ℝ) = b.repr (mixedEmbedding k (m : k)) i := by
    rw [hb, mixedEmbedding.latticeBasis_repr_apply, integralBasis_repr_apply]
    simp
  have h2 : ‖mixedEmbedding k (m : k)‖ ≤ B := by
    have h3 : (Finset.univ.sup' Finset.univ_nonempty fun w => mixedEmbedding.normAtPlace w (mixedEmbedding k (m : k))) ≤ B :=
      Finset.sup'_le _ _ fun w _ => by rw [mixedEmbedding.normAtPlace_apply]; exact hm w
    convert (le_of_eq (mixedEmbedding.norm_eq_sup'_normAtPlace (K := k) (mixedEmbedding k (m : k)))).trans h3 using 5
    all_goals rfl
  rw [h1]
  calc |b.repr (mixedEmbedding k (m : k)) i| = ‖L (mixedEmbedding k (m : k)) i‖ := by
        rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖L (mixedEmbedding k (m : k))‖ := norm_le_pi_norm _ _
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖mixedEmbedding k (m : k)‖ :=
        L.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖L.toContinuousLinearMap‖ * B := by gcongr

omit [IsCMField k] in
theorem exists_gamma (a : RationalGeneralLinear k r) : ∃ g : GL (Fin r) k, Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) g = a.1 :=
  MonoidHom.mem_range.1 a.2

def gam (a : RationalGeneralLinear k r) : GL (Fin r) k := (exists_gamma a).choose

omit [IsCMField k] in
theorem map_gam (a : RationalGeneralLinear k r) : Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (gam a) = a.1 :=
  (exists_gamma a).choose_spec

omit [IsCMField k] in
theorem gam_injective : Function.Injective (gam (k := k) (r := r)) := by
  intro a b h
  apply Subtype.ext
  rw [← map_gam a, ← map_gam b, h]

omit [IsCMField k] in
theorem val_le_one_of_box (R : ℕ) (x : RamanujanSelberg.G k r) (a b : RationalGeneralLinear k r) (ha : a.1 * x ∈ SliceBoundedDenominatorSet R) (hb : b.1 * x ∈ SliceBoundedDenominatorSet R)
    (v : RamanujanSelberg.Pl k) (i j : Fin r) :
    v.valuation k ((R : k) ^ 2 * (gam a * (gam b)⁻¹).val i j) ≤ 1 := by
  have e1 : Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (gam a * (gam b)⁻¹) = (a.1 * x) * (b.1 * x)⁻¹ := by
    rw [map_mul, map_inv, map_gam, map_gam]; group
  have e2 : finitePlaceComponentHom v (algebraMap k (RamanujanSelberg.Ad k) ((R : k) ^ 2 * (gam a * (gam b)⁻¹).val i j)) =
      (R : v.adicCompletion k) ^ 2 *
      (cpt v (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (gam a * (gam b)⁻¹))).val i j := by
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
    rfl
  rw [← val_cFh_algebraMap, e2, e1, map_mul (cpt v), Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [pow_two, mul_mul_mul_comm, map_mul]
  exact mul_le_one' (ha v i l).1 (hb v l j).2

theorem entry_le_mnorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖M i j‖ ≤ ArtinGalois.KA.entrywiseNorm M := by
  unfold ArtinGalois.KA.entrywiseNorm
  exact (Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem infinitePlace_entry_mul_inv_le (R : ℕ) (x : RamanujanSelberg.G k r) (a b : RationalGeneralLinear k r) (T : ℝ) (w : InfinitePlace k)
    (ha : bs w (a.1 * x) ≤ T) (hb : bs w (b.1 * x) ≤ T) (i j : Fin r) :
    w ((R : k) ^ 2 * (gam a * (gam b)⁻¹).val i j) ≤ (R : ℝ) ^ 2 * (T * T) := by
  have e1 : Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (gam a * (gam b)⁻¹) = (a.1 * x) * (b.1 * x)⁻¹ := by
    rw [map_mul, map_inv, map_gam, map_gam]; group
  have e3 : infinitePlaceComponentHom w (algebraMap k (RamanujanSelberg.Ad k) ((gam a * (gam b)⁻¹).val i j)) = cI w ((a.1 * x) * (b.1 * x)⁻¹) i j := by
    rw [← e1]; rfl
  rw [← norm_cIh_algebraMap, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, norm_mul, norm_pow,
    Complex.norm_natCast, e3]
  gcongr
  refine (entry_le_mnorm _ i j).trans ?_
  rw [complexComponent_mul_distrib]
  refine (mnorm_mul_le _ _).trans ?_
  have h1 : ArtinGalois.KA.entrywiseNorm (cI w (a.1 * x)) ≤ T := (le_add_of_nonneg_right (mnorm_nonneg _)).trans ha
  have h2 : ArtinGalois.KA.entrywiseNorm (cI w (b.1 * x)⁻¹) ≤ T := (le_add_of_nonneg_left (mnorm_nonneg _)).trans hb
  exact mul_le_mul h1 h2 (mnorm_nonneg _) ((mnorm_nonneg _).trans h1)

theorem card_shell (hr : 1 ≤ r) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ (B : ℝ) (m : 𝓞 k), (∀ w : InfinitePlace k, w (m : k) ≤ B) →
      ∀ i, |((RingOfIntegers.basis k).repr m i : ℝ)| ≤ A * B)
    (R : ℕ) (hR : 0 < R) (T : ℝ) (hT : 0 ≤ T) (x : RamanujanSelberg.G k r) (s : Finset (RationalGeneralLinear k r))
    (hs : ∀ a ∈ s, a.1 * x ∈ SliceBoundedDenominatorSet R ∧ ∀ w, bs w (a.1 * x) ≤ T) :
    (s.card : ℝ) ≤ (2 * (A * ((R : ℝ) ^ 2 * (T * T))) + 1) ^
      (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k))) := by
  set B : ℝ := (R : ℝ) ^ 2 * (T * T) with hBdef
  have hB0 : 0 ≤ B := by positivity
  rcases s.eq_empty_or_nonempty with h | ⟨b, hb⟩
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  set N : ℤ := ⌊A * B⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (mul_nonneg hA0 hB0)
  let Δ : RationalGeneralLinear k r → GL (Fin r) k := fun a => gam a * (gam b)⁻¹
  let mm : RationalGeneralLinear k r → Fin r → Fin r → 𝓞 k := fun a i j =>
    if h : ∀ v : RamanujanSelberg.Pl k, v.valuation k ((R : k) ^ 2 * (Δ a).val i j) ≤ 1 then (exists_int_of_val _ h).choose else 0
  have hmm : ∀ a ∈ s, ∀ i j, ((mm a i j : 𝓞 k) : k) = (R : k) ^ 2 * (Δ a).val i j := by
    intro a ha i j
    have h := fun v => val_le_one_of_box R x a b (hs a ha).1 (hs b hb).1 v i j
    simp only [mm]
    rw [dif_pos h]
    exact (exists_int_of_val _ h).choose_spec
  let φ : RationalGeneralLinear k r → Fin r → Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 k) → ℤ :=
    fun a i j l => (RingOfIntegers.basis k).repr (mm a i j) l
  let t := Fintype.piFinset fun _ : Fin r => Fintype.piFinset fun _ : Fin r =>
    Fintype.piFinset fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 k) => Finset.Icc (-N) N
  have hmaps : ∀ a ∈ s, φ a ∈ t := by
    intro a ha
    simp only [t, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j l
    have hw : ∀ w : InfinitePlace k, w ((mm a i j : 𝓞 k) : k) ≤ B := fun w => by
      rw [hmm a ha i j]; exact infinitePlace_entry_mul_inv_le R x a b T w ((hs a ha).2 w) ((hs b hb).2 w) i j
    have hc := hA B (mm a i j) hw l
    rw [abs_le] at hc
    constructor
    · have : -(((RingOfIntegers.basis k).repr (mm a i j) l : ℤ)) ≤ N := Int.le_floor.2 (by push_cast; linarith)
      simp only [φ]; omega
    · exact Int.le_floor.2 (by exact_mod_cast hc.2)
  have hinj : Set.InjOn φ s := by
    intro a ha a' ha' h
    have hm : ∀ i j, mm a i j = mm a' i j := fun i j =>
      (RingOfIntegers.basis k).repr.injective (Finsupp.ext fun l => congrFun (congrFun (congrFun h i) j) l)
    have hR0 : ((R : k) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    have hΔ : Δ a = Δ a' := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      have := congrArg (fun m : 𝓞 k => (m : k)) (hm i j)
      simp only [hmm a ha i j, hmm a' ha' i j] at this
      exact mul_left_cancel₀ hR0 this
    exact gam_injective (mul_right_cancel hΔ)
  have hcard := Finset.card_le_card_of_injOn φ (fun a ha => hmaps a ha) hinj
  have ht : t.card = ((2 * N + 1).toNat) ^ (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k))) := by
    simp only [t, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul]
    congr 1
    · congr 1; omega
    · ring
  calc (s.card : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast hcard
    _ = ((2 * N + 1 : ℤ) : ℝ) ^ (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k))) := by
        rw [ht, Nat.cast_pow]
        congr 1
        have : ((2 * N + 1).toNat : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
    _ ≤ (2 * (A * B) + 1) ^ (r * r * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k))) := by
        have h1 : (N : ℝ) ≤ A * B := Int.floor_le _
        have h2 : (0 : ℝ) ≤ N := by exact_mod_cast hN0
        gcongr
        all_goals (push_cast; linarith)

theorem one_le_mnorm_mul (hr : 1 ≤ r) (w : InfinitePlace k) (y : RamanujanSelberg.G k r) :
    1 ≤ ArtinGalois.KA.entrywiseNorm (cI w y) * ArtinGalois.KA.entrywiseNorm (cI w y⁻¹) := by
  have h1 : cI w y * cI w y⁻¹ = 1 := by rw [← complexComponent_mul_distrib, mul_inv_cancel, complexComponent_map_one]
  have h2 := entry_le_mnorm (cI w y * cI w y⁻¹) ⟨0, hr⟩ ⟨0, hr⟩
  rw [h1, Matrix.one_apply_eq, norm_one] at h2
  rw [← h1] at h2
  exact h2.trans (mnorm_mul_le _ _)

theorem one_le_archimedeanSize₂ (hr : 1 ≤ r) (w : InfinitePlace k) (y : RamanujanSelberg.G k r) : 1 ≤ bs w y := by
  have h := one_le_mnorm_mul hr w y
  have ha := mnorm_nonneg (cI w y)
  have hb := mnorm_nonneg (cI w y⁻¹)
  unfold bs
  nlinarith [sq_nonneg (ArtinGalois.KA.entrywiseNorm (cI w y) - ArtinGalois.KA.entrywiseNorm (cI w y⁻¹))]

theorem sliceArchWeight_le_one (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K) (y : RamanujanSelberg.G k r) : SliceArchWeight K y ≤ 1 := by
  rw [sliceArchWeight_eq]
  exact Finset.prod_le_one₀ (fun w _ => Real.rpow_nonneg (archimedeanSize_pos hr w y).le _)
    fun w _ => Real.rpow_le_one_of_one_le_of_nonpos (one_le_archimedeanSize₂ hr w y) (by linarith)

theorem sliceArchWeight_le_of_big (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K) (y : RamanujanSelberg.G k r) (w0 : InfinitePlace k) (t : ℝ) (ht : 0 < t)
    (h : t ≤ bs w0 y) : SliceArchWeight K y ≤ t ^ (-K) := by
  rw [sliceArchWeight_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w0)]
  have h1 : ∏ w ∈ Finset.univ.erase w0, bs w y ^ (-K) ≤ 1 :=
    Finset.prod_le_one₀ (fun w _ => Real.rpow_nonneg (archimedeanSize_pos hr w y).le _)
      fun w _ => Real.rpow_le_one_of_one_le_of_nonpos (one_le_archimedeanSize₂ hr w y) (by linarith)
  have h2 : bs w0 y ^ (-K) ≤ t ^ (-K) := Real.rpow_le_rpow_of_nonpos ht h (by linarith)
  calc bs w0 y ^ (-K) * ∏ w ∈ Finset.univ.erase w0, bs w y ^ (-K) ≤ bs w0 y ^ (-K) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (archimedeanSize_pos hr w0 y).le _)
    _ ≤ t ^ (-K) := by rw [mul_one]; exact h2
end ArtinGaloisProofs.SliceL2Bound
