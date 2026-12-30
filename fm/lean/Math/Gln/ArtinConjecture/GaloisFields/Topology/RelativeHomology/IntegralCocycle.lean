import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.FaceConeCancellation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeBoundarySplit
open ArtinGalois.Z ArtinGalois.ConeIntegralRelativeDegree

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ell : X.H →ₗ[ℝ] ℝ where
  toFun y := ∑ σ, ∑ a, y σ a a
  map_add' y y' := by simp [Finset.sum_add_distrib]
  map_smul' r y := by simp [Finset.mul_sum]

theorem ell_pos {y : X.H} (hy : y ∈ X.cone) : 0 < ell X y := by
  obtain ⟨⟨σ, a, -⟩⟩ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X)
  have hd : ∀ σ a, 0 < y σ a a := fun σ a => by
    have h := (hy σ).diag_pos (i := a)
    rw [Complex.pos_iff] at h
    have h1 := h.1
    simp [hm] at h1
    linarith
  show 0 < ∑ σ, ∑ a, y σ a a
  exact Finset.sum_pos (fun σ _ => Finset.sum_pos (fun a _ => hd σ a) ⟨a, Finset.mem_univ _⟩) ⟨σ, Finset.mem_univ _⟩

theorem finrank_H : Module.finrank ℝ X.H = Fintype.card X.ι := by
  rw [(ArtinGaloisProofs.z6quo.entryCoordinatesEquiv X).finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem ae_gen (x : Fin (Fintype.card X.ι + 1) → X.H) :
    ∀ᵐ y ∂(volume : Measure X.H), ∀ i j, i ≠ j → ∀ c : Fin (Fintype.card X.ι + 1) → ℝ, c i = 0 → c j = 0 →
      y ≠ ∑ l, c l • x l := by
  let E : Fin (Fintype.card X.ι + 1) → Fin (Fintype.card X.ι + 1) → Submodule ℝ X.H := fun i j =>
    Submodule.span ℝ ((((Finset.univ.erase i).erase j).image x : Finset X.H) : Set X.H)
  have hE : ∀ i j, i ≠ j → volume (E i j : Set X.H) = 0 := by
    intro i j hij
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have h1 := finrank_span_finset_le_card (R := ℝ) (((Finset.univ.erase i).erase j).image x)
    have h2 := Finset.card_image_le (s := (Finset.univ.erase i).erase j) (f := x)
    have h3 : ((Finset.univ.erase i).erase j).card = Fintype.card X.ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have h4 : Module.finrank ℝ (E i j) = Fintype.card X.ι := by
      show Module.finrank ℝ (E i j) = _
      rw [htop, finrank_top, finrank_H]
    have h5 := ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X
    change Module.finrank ℝ (E i j) ≤ _ at h1
    omega
  have hB : volume (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), (E i j : Set X.H)) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => hE i j hij
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB] with y hy
  intro i j hij c hci hcj heq
  apply hy
  simp only [Set.mem_iUnion]
  refine ⟨i, j, hij, ?_⟩
  rw [heq, ← Finset.sum_erase _ (by rw [hci, zero_smul]),
    ← Finset.sum_erase _ (by rw [hcj, zero_smul])]
  exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hl)))

theorem intCoc : ConeIntegralCocycle := by
  intro K _ _ N X o c f hS hc hfc hfi hfs τ hτc hτ2
  have hd : 0 < Fintype.card X.ι := ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X
  set x : Fin (Fintype.card X.ι + 1) → X.H := fun j => (τ j).1 with hx
  set q := (τ 0).2 with hq
  set Sq : Set X.H := {y | 1 ≤ X.detProduct₂ y * Setup.adet q.out ∧ X.detProduct₂ y * Setup.adet q.out ≤ Real.exp 1} with hSq
  set Fq : X.H → ℂ := fun y => f (y, q) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) with hFq
  have htag : ∀ k : Fin (Fintype.card X.ι + 1), X.tag (fun i => τ (k.succAbove i)) = q := by
    intro k
    unfold Setup.tag
    rw [dif_pos hd]
    exact hτ2 _ _
  have hI : ∀ k : Fin (Fintype.card X.ι + 1), SimplexConeIntegral X o f (fun i => τ (k.succAbove i)) =
      (X.orient o (fun i => τ (k.succAbove i)) : ℂ) * ∫ y in cone' X x k ∩ Sq, Fq y := by
    intro k
    unfold SimplexConeIntegral
    rw [if_pos ⟨fun i => hτc _, fun i j => hτ2 _ _⟩, htag k]
    rfl
  have hsg : ∀ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val * (X.orient o (fun i => τ (k.succAbove i)) : ℂ) =
      (((SignType.sign (lam X o x k) : SignType) : ℤ) : ℂ) := by
    intro k
    have e : X.orient o (fun i => τ (k.succAbove i)) = ((SignType.sign (FaceMatrix X o x k).det : SignType) : ℤ) := rfl
    rw [e, lam, sign_mul, sign_pow]
    simp
  have hCm : ∀ k, MeasurableSet (cone' X x k) := fun k => ArtinGaloisProofs.SlabIntegralUnfolding.openSimplexCone_meas X (fun i => τ (k.succAbove i))
  have hint : ∀ k, IntegrableOn Fq (cone' X x k ∩ Sq) := by
    intro k
    obtain ⟨C, hC, hC', hA⟩ := ArtinGaloisProofs.SlabIntegralUnfolding.A_cover X hd (fun i => τ (k.succAbove i)) (fun i => hτc _)
    have hcont : ContinuousOn Fq C := by
      refine ((hfc q).mono hC').mul (ContinuousOn.cpow_const
        (Complex.continuous_ofReal.comp (ArtinGaloisProofs.z6quo.continuous_dete₂ X)).continuousOn fun y hy => ?_)
      exact Or.inl (by simpa using ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hC' hy))
    refine (hcont.integrableOn_compact hC).mono_set ?_
    intro y hy
    apply hA
    unfold ArtinGaloisProofs.SlabIntegralUnfolding.A
    rw [htag k]
    exact hy
  have hgi : ∀ k, Integrable ((cone' X x k).indicator Fq) (volume.restrict Sq) := by
    intro k
    rw [integrable_indicator_iff (hCm k), IntegrableOn, Measure.restrict_restrict (hCm k)]
    exact hint k
  calc ∑ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val * SimplexConeIntegral X o f (fun i => τ (k.succAbove i))
      = ∑ k : Fin (Fintype.card X.ι + 1), ∫ y in Sq,
          (((SignType.sign (lam X o x k) : SignType) : ℤ) : ℂ) * (cone' X x k).indicator Fq y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hI k, ← mul_assoc, hsg k, integral_const_mul, setIntegral_indicator (hCm k), Set.inter_comm]
    _ = ∫ y in Sq, ∑ k : Fin (Fintype.card X.ι + 1),
          (((SignType.sign (lam X o x k) : SignType) : ℤ) : ℂ) * (cone' X x k).indicator Fq y := by
        rw [integral_finsetSum _ fun k _ => (hgi k).const_mul _]
    _ = 0 := by
        refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
        filter_upwards [ae_gen X x] with y hy
        have e : ∑ k : Fin (Fintype.card X.ι + 1),
            (((SignType.sign (lam X o x k) : SignType) : ℤ) : ℂ) * (cone' X x k).indicator Fq y =
            ((∑ k, (if y ∈ cone' X x k then ((SignType.sign (lam X o x k) : SignType) : ℤ) else 0) : ℤ) : ℂ) *
              Fq y := by
          rw [Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases h : y ∈ cone' X x k <;> simp [h, Set.indicator]
        rw [e, pointwise X o x (ell X) (fun i => ell_pos X (hτc i)) hy, Int.cast_zero, zero_mul]
        rfl

end ArtinGaloisProofs.RelativeBoundarySplit
