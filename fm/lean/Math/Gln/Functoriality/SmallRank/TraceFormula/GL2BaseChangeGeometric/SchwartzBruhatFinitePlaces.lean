import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatCalculus
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.PartialFourierSchwartz
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
abbrev I2 (j : ℕ) := Fin j ⊕ Fin j
def gl (p : X (AdeleRingProduct K) j) (q : AdelicRowVector K (I2 j)) : X (AdeleRingProduct K) j := Sum.elim (fun x => p (.inl x)) q
def AdelicVectorCoordinates (p : X (AdeleRingProduct K) j) : AdelicRowVector K (I2 j) := Sum.elim (cl p) (rw p)
theorem mk_gl (p : X (AdeleRingProduct K) j) (q : AdelicRowVector K (I2 j)) : mk (mt p) (q ∘ .inl) (q ∘ .inr) = gl p q := by
  funext i; rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem dot_Y (p : X (AdeleRingProduct K) j) (q : AdelicRowVector K (I2 j)) : rw p ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ cl p = q ⬝ᵥ AdelicVectorCoordinates p := by
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp, AdelicVectorCoordinates, Sum.elim_inl, Sum.elim_inr]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem rowColumnFourierTransform_eq_integral (c : K) (Φ : X (AdeleRingProduct K) j → ℂ) (p) : RowColumnFourierTransform c Φ p = ∫ q, Φ (gl p q) * χK K (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)) ∂μV K _ := by
  unfold RowColumnFourierTransform
  simp only [mk_gl, dot_Y]
theorem rowColumnFourierTransform_eq_character_mul (c : K) {Φ : X (AdeleRingProduct K) j → ℂ} (p : X (AdeleRingProduct K) j) (s : AdelicRowVector K (I2 j)) (h : ∀ q, Φ (gl p (q + s)) = Φ (gl p q)) :
    RowColumnFourierTransform c Φ p = χK K (φK K c * (s ⬝ᵥ AdelicVectorCoordinates p)) * RowColumnFourierTransform c Φ p := by
  conv_lhs => rw [rowColumnFourierTransform_eq_integral, ← integral_add_right_eq_self (μ := μV K _) _ s]
  rw [rowColumnFourierTransform_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q => ?_)
  show Φ _ * _ = _ * (Φ _ * _)
  rw [h, add_dotProduct, mul_add, AddChar.map_add_eq_mul]
  ring
theorem character_join_zero_dotProduct (c : K) (t : I2 j → FiniteAdeles₄ K) (Y : AdelicRowVector K (I2 j)) :
    χK K (φK K c * ((jn 0 t : AdelicRowVector K (I2 j)) ⬝ᵥ Y)) = finiteAdeleAddChar ((φK K c).2 * (t ⬝ᵥ fin Y)) := by
  have e1 : ((jn 0 t : AdelicRowVector K (I2 j)) ⬝ᵥ Y).1 = 0 := by simp [dotProduct, Prod.fst_sum, jn]
  have e2 : ((jn 0 t : AdelicRowVector K (I2 j)) ⬝ᵥ Y).2 = t ⬝ᵥ fin Y := by simp [dotProduct, Prod.snd_sum, jn, fin]
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, Prod.fst_mul, Prod.snd_mul, e1, e2]
  simp [LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI]
section
variable {Φ : X (AdeleRingProduct K) j → ℂ} {L : ℕ}
theorem gl_inv (hi : ∀ a b (c : MatrixRowColumnIndex j → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → Φ (jn a fun i => b i + L * c i) = Φ (jn a b))
    (p : X (AdeleRingProduct K) j) (q : AdelicRowVector K (I2 j)) (t : I2 j → FiniteAdeles₄ K) (ht : ∀ i, t i ∈ IntegralFiniteAdeles₃ K) :
    Φ (gl p (q + jn 0 fun i => (L : FiniteAdeles₄ K) * t i)) = Φ (gl p q) := by
  have := hi (inf (gl p q)) (fin (gl p q)) (Sum.elim 0 t) (by rintro (i | i); exacts [zero_mem _, ht i])
  rw [jn_inf_fin] at this
  rw [← this]
  congr 1
  funext i
  rcases i with i | i
  · refine Prod.ext rfl ?_
    show (p (.inl i)).2 = (p (.inl i)).2 + L * 0
    simp
  · refine Prod.ext ?_ rfl
    show (q i).1 + 0 = (q i).1
    simp
theorem lev_g (c : K) {p : X (AdeleRingProduct K) j} (h : RowColumnFourierTransform c Φ p ≠ 0) : ∃ q, Φ (gl p q) ≠ 0 := by
  by_contra z
  push Not at z
  exact h (by rw [rowColumnFourierTransform_eq_integral]; simp [z])
theorem lev_Y (hi : ∀ a b (c : MatrixRowColumnIndex j → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → Φ (jn a fun i => b i + L * c i) = Φ (jn a b))
    (c : K) (c0 : c ≠ 0) {N₀ M₀ : ℕ} (hN : ∀ y : FiniteAdeles₄ K, (∀ u ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (u * y) = 1) → (N₀ : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K)
    (hM : (M₀ : FiniteAdeles₄ K) * (φK K c⁻¹).2 ∈ IntegralFiniteAdeles₃ K)
    {p : X (AdeleRingProduct K) j} (h : RowColumnFourierTransform c Φ p ≠ 0) (k : I2 j) : ((L * N₀ * M₀ : ℕ) : FiniteAdeles₄ K) * (AdelicVectorCoordinates p k).2 ∈ IntegralFiniteAdeles₃ K := by
  have a : (N₀ : FiniteAdeles₄ K) * ((φK K c).2 * (L * (AdelicVectorCoordinates p k).2)) ∈ IntegralFiniteAdeles₃ K := hN _ fun u hu => by
    have ht : ∀ i, (Pi.single k u : I2 j → FiniteAdeles₄ K) i ∈ IntegralFiniteAdeles₃ K := fun i => by
      by_cases ik : i = k
      · subst ik; simpa using hu
      · simp [Pi.single_eq_of_ne ik, zero_mem]
    have e := rowColumnFourierTransform_eq_character_mul c p (jn 0 fun i => (L : FiniteAdeles₄ K) * (Pi.single k u : I2 j → FiniteAdeles₄ K) i) fun q => gl_inv hi p q (Pi.single k u) ht
    have e1 : χK K (φK K c * ((jn 0 fun i => (L : FiniteAdeles₄ K) * (Pi.single k u : I2 j → FiniteAdeles₄ K) i : AdelicRowVector K (I2 j)) ⬝ᵥ AdelicVectorCoordinates p)) = 1 := by
      have := mul_right_cancel₀ h (e.symm.trans (one_mul _).symm)
      exact this
    rw [character_join_zero_dotProduct] at e1
    have e2 : ((fun i => (L : FiniteAdeles₄ K) * (Pi.single k u : I2 j → FiniteAdeles₄ K) i) ⬝ᵥ fin (AdelicVectorCoordinates p)) = L * u * (AdelicVectorCoordinates p k).2 := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
      simp [fin]
    rw [e2] at e1
    have e3 : u * ((φK K c).2 * (L * (AdelicVectorCoordinates p k).2)) = (φK K c).2 * (L * u * (AdelicVectorCoordinates p k).2) := by ring
    rw [e3]
    exact Circle.ext (e1.trans Circle.coe_one.symm)
  have e4 : (φK K c⁻¹).2 * (φK K c).2 = 1 := by
    rw [← Prod.snd_mul, ← map_mul, inv_mul_cancel₀ c0, map_one]; rfl
  have := mul_mem hM a
  convert this using 1
  push_cast
  calc _ = (M₀ : FiniteAdeles₄ K) * N₀ * L * (AdelicVectorCoordinates p k).2 * 1 := by ring
    _ = _ := by rw [← e4]; ring
theorem rowColumnFourierTransform_add_integral (c : K) {M₂ : ℕ} (hM : (M₂ : FiniteAdeles₄ K) * (φK K c).2 ∈ IntegralFiniteAdeles₃ K) (hl : ∀ p, Φ p ≠ 0 → Lev L p)
    (hi : ∀ a b (c : MatrixRowColumnIndex j → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → Φ (jn a fun i => b i + L * c i) = Φ (jn a b))
    (a : ArchimedeanRowVector K (MatrixRowColumnIndex j)) (b u : MatrixRowColumnIndex j → FiniteAdeles₄ K) (hu : ∀ i, u i ∈ IntegralFiniteAdeles₃ K) :
    RowColumnFourierTransform c Φ (jn a fun i => b i + ((L * M₂ : ℕ) : FiniteAdeles₄ K) * u i) = RowColumnFourierTransform c Φ (jn a b) := by
  rw [rowColumnFourierTransform_eq_integral, rowColumnFourierTransform_eq_integral]
  refine integral_congr_ae (.of_forall fun q => ?_)
  set p : X (AdeleRingProduct K) j := jn a b
  set p' : X (AdeleRingProduct K) j := jn a fun i => b i + ((L * M₂ : ℕ) : FiniteAdeles₄ K) * u i
  have e1 : Φ (gl p' q) = Φ (gl p q) := by
    have := hi (inf (gl p q)) (fin (gl p q)) (Sum.elim (fun x => (M₂ : FiniteAdeles₄ K) * u (.inl x)) 0) (by
      rintro (i | i)
      exacts [mul_mem (natCast_mem _ _) (hu _), zero_mem _])
    rw [jn_inf_fin] at this
    rw [← this]
    congr 1
    funext i
    rcases i with i | i
    · refine Prod.ext rfl ?_
      show b (.inl i) + _ = b (.inl i) + L * (M₂ * u (.inl i))
      push_cast; ring
    · refine Prod.ext rfl ?_
      show (q i).2 = (q i).2 + L * 0
      simp
  show Φ _ * _ = Φ _ * _
  rw [e1]
  by_cases z : Φ (gl p q) = 0
  · simp [z]
  have lq := hl _ z
  have e2 : AdelicVectorCoordinates p' = AdelicVectorCoordinates p + jn 0 fun k => ((L * M₂ : ℕ) : FiniteAdeles₄ K) * Sum.elim (fun x => u (.inr (.inr x))) (fun x => u (.inr (.inl x))) k := by
    funext k
    rcases k with k | k
    · refine Prod.ext ?_ rfl
      show a (.inr (.inr k)) = a (.inr (.inr k)) + 0
      simp
    · refine Prod.ext ?_ rfl
      show a (.inr (.inl k)) = a (.inr (.inl k)) + 0
      simp
  rw [e2, dotProduct_add, mul_add, AddChar.map_add_eq_mul]
  have e3 : χK K (φK K c * (q ⬝ᵥ jn 0 fun k => ((L * M₂ : ℕ) : FiniteAdeles₄ K) * Sum.elim (fun x => u (.inr (.inr x))) (fun x => u (.inr (.inl x))) k)) = 1 := by
    rw [dotProduct_comm, character_join_zero_dotProduct]
    have : finiteAdeleAddChar ((φK K c).2 * ((fun k => ((L * M₂ : ℕ) : FiniteAdeles₄ K) * Sum.elim (fun x => u (.inr (.inr x))) (fun x => u (.inr (.inl x))) k) ⬝ᵥ fin q)) = 1 := by
      refine RankinSelbergTheory.D.finiteAddChar_eq_one_of_integral ?_
      simp only [dotProduct, Finset.mul_sum]
      refine sum_mem fun k _ => ?_
      have ek : (φK K c).2 * (((L * M₂ : ℕ) : FiniteAdeles₄ K) * Sum.elim (fun x => u (.inr (.inr x))) (fun x => u (.inr (.inl x))) k * fin q k) =
          ((M₂ : FiniteAdeles₄ K) * (φK K c).2) * (Sum.elim (fun x => u (.inr (.inr x))) (fun x => u (.inr (.inl x))) k) * (L * (q k).2) := by
        push_cast; simp only [fin]; ring
      rw [ek]
      refine mul_mem (mul_mem hM ?_) (lq (.inr k))
      rcases k with k | k <;> exact hu _
    rw [this, Circle.coe_one]
  rw [e3, mul_one]
end
theorem FC_support_and_periodic {Φ : X (AdeleRingProduct K) j → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (c : K) (c0 : c ≠ 0) : ∃ L : ℕ, 0 < L ∧ (∀ p, RowColumnFourierTransform c Φ p ≠ 0 → Lev L p) ∧
    ∀ a b (u : MatrixRowColumnIndex j → FiniteAdeles₄ K), (∀ i, u i ∈ IntegralFiniteAdeles₃ K) → RowColumnFourierTransform c Φ (jn a fun i => b i + L * u i) = RowColumnFourierTransform c Φ (jn a b) := by
  obtain ⟨L, L0, hl, hi, -, -⟩ := hΦ
  obtain ⟨N₀, N0, hN⟩ := RankinSelbergTheory.D.exists_level_annihilator_integers (K := K)
  obtain ⟨M₀, M0, hM⟩ := den_one (φK K c⁻¹).2
  obtain ⟨M₂, M2, hM₂⟩ := den_one (φK K c).2
  refine ⟨L * N₀ * M₀ * M₂, by positivity, fun p h => ?_, fun a b u hu => ?_⟩
  · have l1 : Lev (L * N₀ * M₀) p := by
      rintro (i | i | i)
      · obtain ⟨q, hq⟩ := lev_g c h
        have : (L : FiniteAdeles₄ K) * (p (.inl i)).2 ∈ IntegralFiniteAdeles₃ K := hl _ hq (.inl i)
        have e : ((L * N₀ * M₀ : ℕ) : FiniteAdeles₄ K) * (p (.inl i)).2 = (N₀ * M₀ : ℕ) * (L * (p (.inl i)).2) := by push_cast; ring
        rw [e]
        exact mul_mem (natCast_mem _ _) this
      · exact lev_Y hi c c0 hN hM h (.inr i)
      · exact lev_Y hi c c0 hN hM h (.inl i)
    exact l1.mul M₂
  · have := rowColumnFourierTransform_add_integral (M₂ := M₂) c hM₂ hl hi a b (fun i => (N₀ * M₀ : ℕ) * u i) fun i => mul_mem (natCast_mem _ _) (hu i)
    rw [← this]
    congr 2
    funext i
    push_cast; ring
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
open SchwartzMap in
theorem schwartz_iteratedFDeriv_le_decay (f : 𝓢(ArchimedeanRowVector K ι, ℂ)) (m N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a, ‖iteratedFDeriv ℝ m f a‖ ≤ C * (1 + ‖a‖) ^ (-(N : ℝ)) := by
  refine ⟨2 ^ N * ((Finset.Iic (N, m)).sup (schwartzSeminormFamily ℝ (ArchimedeanRowVector K ι) ℂ)) f, by positivity, fun a => ?_⟩
  have := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, m)) le_rfl le_rfl f a
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact this
open SchwartzMap in
theorem exists_schwartzMap_archimedean_slice {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (b : ι → FiniteAdeles₄ K) : ∃ f : 𝓢(ArchimedeanRowVector K ι, ℂ), ∀ a, f a = Φ (jn a b) := by
  obtain ⟨L, L0, -, -, c, d⟩ := hΦ
  refine ⟨⟨fun a => Φ (jn a b), c b, fun k n => ?_⟩, fun a => rfl⟩
  obtain ⟨C, hC⟩ := d n k
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 b)) (by positivity)
  refine ⟨C, fun x => ?_⟩
  have h := hC x b
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
  calc _ ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n (fun a => Φ (jn a b)) x‖ := by gcongr; linarith
    _ ≤ _ := by rw [mul_comm]; exact h
theorem continuous_of_isAdelicSchwartzBruhat₂ {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) : Continuous Φ := by
  obtain ⟨L, L0, h⟩ := (sch_iff_isSchwartzBruhatWithBounds Φ).1 hΦ
  obtain ⟨M, hM⟩ := h 0 0
  exact isSchwartzBruhatWithBounds_cont L0 hM
theorem integrable_of_isAdelicSchwartzBruhat₂ {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) : Integrable Φ (μV K ι) := by
  obtain ⟨L, L0, h⟩ := (sch_iff_isSchwartzBruhatWithBounds Φ).1 hΦ
  obtain ⟨N, hN⟩ := exists_nat_gt (RankinSelbergTheory.nd K ι)
  obtain ⟨M, hM⟩ := h 0 N
  exact ((RankinSelbergTheory.wt_int L0 hN).const_mul M).mono' (isSchwartzBruhatWithBounds_cont L0 hM).aestronglyMeasurable (.of_forall (isSchwartzBruhatWithBounds_bd hM))
abbrev E₁ (K : Type) [Field K] [NumberField K] (j : ℕ) := ArchimedeanRowVector K (Fin j × Fin j)
abbrev E₂ (K : Type) [Field K] [NumberField K] (j : ℕ) := ArchimedeanRowVector K (I2 j)
def tau : (E₁ K j × E₂ K j) ≃L[ℝ] ArchimedeanRowVector K (MatrixRowColumnIndex j) := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin j × Fin j) (I2 j) (fun _ => ArchimedeanCompletionProduct K)).symm
theorem tau_ap (γ : E₁ K j) (x : E₂ K j) : tau (γ, x) = Sum.elim γ x := by
  funext i; rcases i with i | i <;> rfl
theorem tau_symm (a : ArchimedeanRowVector K (MatrixRowColumnIndex j)) : tau.symm a = ((fun i => a (.inl i), fun k => a (.inr k)) : E₁ K j × E₂ K j) := rfl
theorem isAdelicSchwartzBruhat_slice₂ {Φ : X (AdeleRingProduct K) j → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (p : X (AdeleRingProduct K) j) : IsAdelicSchwartzBruhat fun q => Φ (gl p q) := by
  have hs := hΦ
  obtain ⟨L, L0, a, b, c, d⟩ := hΦ
  let i₂ : E₂ K j →L[ℝ] ArchimedeanRowVector K (MatrixRowColumnIndex j) := (tau (K := K) (j := j)).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have ej : ∀ (x : E₂ K j) y, gl p (jn x y) = jn (tau (fun i => (p (.inl i)).1, 0) + i₂ x) (Sum.elim (fun i => (p (.inl i)).2) y) := fun x y => by
    funext i
    rcases i with i | i
    · refine Prod.ext ?_ rfl
      show (p (.inl i)).1 = (p (.inl i)).1 + 0
      simp
    · refine Prod.ext ?_ rfl
      show x i = 0 + x i
      simp
  refine ⟨L, L0, fun q e i => a _ e (.inr i), fun x y u hu => ?_, fun y => ?_, fun m N => ?_⟩
  · have := gl_inv (Φ := Φ) b p (jn x y) u hu
    refine Eq.trans (congrArg (fun q => Φ (gl p q)) ?_) this
    funext i
    refine Prod.ext ?_ rfl
    show x i = x i + 0
    simp
  · have : (fun x => Φ (gl p (jn x y))) = (fun z => Φ (jn (tau (fun i => (p (.inl i)).1, 0) + z) (Sum.elim (fun i => (p (.inl i)).2) y))) ∘ i₂ :=
      funext fun x => congrArg Φ (ej x y)
    show ContDiff ℝ ∞ fun x => Φ (gl p (jn x y))
    rw [this]
    refine ContDiff.comp ?_ i₂.contDiff
    exact (c _).comp (contDiff_const.add contDiff_id)
  · obtain ⟨C, hC⟩ := d m N
    have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 0)) (by positivity)
    refine ⟨C * ‖i₂‖ ^ m, fun x y => ?_⟩
    set b' : MatrixRowColumnIndex j → FiniteAdeles₄ K := Sum.elim (fun i => (p (.inl i)).2) y
    set γ₀ : ArchimedeanRowVector K (MatrixRowColumnIndex j) := tau (fun i => (p (.inl i)).1, 0)
    have e0 : (fun x => Φ (gl p (jn x y))) = (fun z => (fun w => Φ (jn w b')) (γ₀ + z)) ∘ i₂ := funext fun x => congrArg Φ (ej x y)
    show ‖iteratedFDeriv ℝ m (fun x => Φ (gl p (jn x y))) x‖ ≤ _
    have cd : ContDiff ℝ ∞ fun z => (fun w => Φ (jn w b')) (γ₀ + z) := (c b').comp (contDiff_const.add contDiff_id)
    rw [e0, i₂.iteratedFDeriv_comp_right cd x (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e5 : iteratedFDeriv ℝ m (fun z => Φ (jn (γ₀ + z) b')) (i₂ x) = iteratedFDeriv ℝ m (fun w => Φ (jn w b')) (γ₀ + i₂ x) :=
      iteratedFDeriv_comp_add_left (f := fun w => Φ (jn w b')) m γ₀ (i₂ x)
    rw [e5]
    have e1 : ‖x‖ ≤ ‖γ₀ + i₂ x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
      have : (γ₀ + i₂ x) (.inr k) = x k := by
        show (0 : ArchimedeanCompletionProduct K) + x k = x k
        simp
      rw [← this]
      exact norm_le_pi_norm (γ₀ + i₂ x) (.inr k)
    have e2 : (1 + ‖γ₀ + i₂ x‖) ^ (-(N : ℝ)) ≤ (1 + ‖x‖) ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by simp)
    calc _ ≤ C * (1 + ‖γ₀ + i₂ x‖) ^ (-(N : ℝ)) * ‖i₂‖ ^ m := by gcongr; exact hC _ _
      _ ≤ C * (1 + ‖x‖) ^ (-(N : ℝ)) * ‖i₂‖ ^ m := by gcongr
      _ = _ := by ring
def ArchimedeanPairing₂ (c : K) : E₂ K j →ₗ[ℝ] E₂ K j →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => 2 * Real.pi * RankinSelbergTheory.D.trL ((φK K c).1 * (x ⬝ᵥ (y ∘ Sum.swap))))
    (fun x x' y => by simp [add_dotProduct, mul_add])
    (fun r x y => by simp [smul_dotProduct, mul_smul_comm]; ring)
    (fun x y y' => by
      have : (y + y') ∘ Sum.swap = y ∘ Sum.swap + y' ∘ Sum.swap := rfl
      simp [this, dotProduct_add, mul_add])
    (fun r x y => by
      have : (r • y) ∘ Sum.swap = r • (y ∘ Sum.swap) := rfl
      simp [this, dotProduct_smul, mul_smul_comm]; ring)
def ArchimedeanPairingContinuous (c : K) : E₂ K j →L[ℝ] E₂ K j →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (E₂ K j →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E₂ K j →L[ℝ] ℝ)).toLinearMap ∘ₗ ArchimedeanPairing₂ c)
theorem archimedeanPairingContinuous_apply (c : K) (x y : E₂ K j) : ArchimedeanPairingContinuous c x y = 2 * Real.pi * LocalHarmonicAnalysis.StrongMultiplicityOne₂.trI ((φK K c).1 * (x ⬝ᵥ (y ∘ Sum.swap))) := rfl
theorem Bc_nondegenerate {c : K} (c0 : c ≠ 0) (y : E₂ K j) (h : ∀ x, ArchimedeanPairingContinuous c x y = 0) : y = 0 := by
  have e : (fun i => (φK K c).1 * (y ∘ Sum.swap) i) = 0 := RankinSelbergTheory.D.eq_zero_of_trI_dotProduct fun x => by
    have := h x
    rw [archimedeanPairingContinuous_apply] at this
    have p : (2 * Real.pi) ≠ 0 := by positivity
    have t := (mul_eq_zero.1 this).resolve_left p
    rw [← t]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : (φK K c⁻¹).1 * (φK K c).1 = 1 := by
    rw [← Prod.fst_mul, ← map_mul, inv_mul_cancel₀ c0, map_one]; rfl
  funext k
  have := congrFun e (Sum.swap k)
  simp only [Function.comp, Sum.swap_swap, Pi.zero_apply] at this
  calc y k = (φK K c⁻¹).1 * (φK K c).1 * y k := by rw [e4, one_mul]
    _ = 0 := by rw [mul_assoc, this, mul_zero]
open SchwartzMap in
theorem st1 {c : K} (c0 : c ≠ 0) (f : 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ)) : ∃ T : 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ), ∀ a,
    T a = ∫ x, ph (ArchimedeanPairingContinuous c) x (fun k => a (.inr k)) * f (Sum.elim (fun i => a (.inl i)) x) ∂μI K (I2 j) := by
  obtain ⟨Q, hQ⟩ := pft (E₁ := E₁ K j) (ArchimedeanPairingContinuous c) (μI K (I2 j)) (Bc_nondegenerate c0) (compCLMOfContinuousLinearEquiv ℂ tau f)
  refine ⟨compCLMOfContinuousLinearEquiv ℂ tau.symm Q, fun a => ?_⟩
  show Q (tau.symm a) = _
  rw [hQ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show _ * f (tau _) = _
  rw [tau_symm, tau_ap]
open SchwartzMap in
theorem exists_schwartz_partialFourier {c : K} (c0 : c ≠ 0) : ∃ T : (ArchimedeanRowVector K (MatrixRowColumnIndex j) → ℂ) → 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ), ∀ (f : 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ)) a,
    T f a = ∫ x, ph (ArchimedeanPairingContinuous c) x (fun k => a (.inr k)) * f (Sum.elim (fun i => a (.inl i)) x) ∂μI K (I2 j) := by
  refine ⟨fun g => if h : ∃ f : 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ), ⇑f = g then (st1 c0 h.choose).choose else 0, fun f a => ?_⟩
  have h : ∃ f' : 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ), ⇑f' = ⇑f := ⟨f, rfl⟩
  simp only [dif_pos h]
  rw [(st1 c0 h.choose).choose_spec a, h.choose_spec]
theorem fin_rng {Φ : AdelicRowVector K ι → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) : (range fun b : ι → FiniteAdeles₄ K => fun a => Φ (jn a b)).Finite := by
  obtain ⟨L, L0, a, b, -, -⟩ := hΦ
  obtain ⟨U, hU, hc⟩ := exists_nhds_zero_subset_natCast_mul_integral (K := K) L0
  have hU' : {u : ι → FiniteAdeles₄ K | ∀ i, u i ∈ U} ∈ 𝓝 (0 : ι → FiniteAdeles₄ K) := by
    have : ∀ᶠ u : ι → FiniteAdeles₄ K in 𝓝 0, ∀ i, u i ∈ U := eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually_mem (by simpa using hU)
    exact this
  obtain ⟨t, -, ht⟩ := (RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel (K := K) (ι := ι) L0).elim_nhds_subcover (fun x => {y | ∀ i, y i - x i ∈ U}) fun x _ => by
    have cc : Continuous fun y : ι → FiniteAdeles₄ K => y - x := by fun_prop
    have := cc.continuousAt (x := x) |>.preimage_mem_nhds (t := {u : ι → FiniteAdeles₄ K | ∀ i, u i ∈ U}) (by simpa using hU')
    exact this
  refine ((t.image fun b x => Φ (jn x b)).finite_toSet.union (finite_singleton 0)).subset ?_
  rintro _ ⟨y, rfl⟩
  by_cases ly : RankinSelbergTheory.D.HasFiniteAdelicLevel L y
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht ly)
    refine Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, funext fun z => ?_⟩))
    choose u hu1 hu2 using fun i => hc _ (hy i)
    have := b z x u hu1
    rw [← this]
    congr 2
    funext i
    rw [← hu2]; ring
  · have z0 : ∀ z, Φ (jn z y) = 0 := fun z => by_contra fun e => ly fun i => a (jn z y) e i
    exact Or.inr (funext z0)
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
theorem int_mul {α : Type} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [OpensMeasurableSpace α] {μ : Measure α} {f w : α → ℂ} (hf : Integrable f μ) (hw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ 1) :
    Integrable (fun x => f x * w x) μ :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable) (.of_forall fun x => by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb x))
theorem dot_cont (Y : AdelicRowVector K ι) : Continuous fun q : AdelicRowVector K ι => q ⬝ᵥ Y :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
theorem chi_cont (c : K) (Y : AdelicRowVector K ι) : Continuous fun q : AdelicRowVector K ι => χK K (φK K c * (q ⬝ᵥ Y)) :=
  LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (continuous_const.mul (dot_cont Y))
theorem fin_Y (a : ArchimedeanRowVector K (MatrixRowColumnIndex j)) (b : MatrixRowColumnIndex j → FiniteAdeles₄ K) : fin (AdelicVectorCoordinates (jn a b : X (AdeleRingProduct K) j)) = fin (AdelicVectorCoordinates (jn 0 b : X (AdeleRingProduct K) j)) := by
  funext k; rcases k with k | k <;> rfl
theorem chi_split (c : K) (x : E₂ K j) (t : I2 j → FiniteAdeles₄ K) (a : ArchimedeanRowVector K (MatrixRowColumnIndex j)) (b : MatrixRowColumnIndex j → FiniteAdeles₄ K) :
    χK K (φK K c * ((jn x t : AdelicRowVector K (I2 j)) ⬝ᵥ AdelicVectorCoordinates (jn a b : X (AdeleRingProduct K) j))) =
      ph (ArchimedeanPairingContinuous c) x (fun k => a (.inr k)) * finiteAdeleAddChar ((φK K c).2 * (t ⬝ᵥ fin (AdelicVectorCoordinates (jn 0 b : X (AdeleRingProduct K) j)))) := by
  have e1 : ((jn x t : AdelicRowVector K (I2 j)) ⬝ᵥ AdelicVectorCoordinates (jn a b : X (AdeleRingProduct K) j)).1 = x ⬝ᵥ ((fun k => a (.inr k)) ∘ Sum.swap) := by
    simp only [dotProduct, Prod.fst_sum, Prod.fst_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with k | k <;> rfl
  have e2 : ((jn x t : AdelicRowVector K (I2 j)) ⬝ᵥ AdelicVectorCoordinates (jn a b : X (AdeleRingProduct K) j)).2 = t ⬝ᵥ fin (AdelicVectorCoordinates (jn 0 b : X (AdeleRingProduct K) j)) := by
    simp only [dotProduct, Prod.snd_sum, Prod.snd_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with k | k <;> rfl
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, Prod.fst_mul, Prod.snd_mul, e1, e2, ph, archimedeanPairingContinuous_apply, Circle.coe_exp]
open SchwartzMap in
theorem rowColumnFourierTransform_eq_finite_sum {Φ : X (AdeleRingProduct K) j → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) {c : K} (c0 : c ≠ 0) :
    ∃ (R : Finset (ArchimedeanRowVector K (MatrixRowColumnIndex j) → ℂ)) (T : (ArchimedeanRowVector K (MatrixRowColumnIndex j) → ℂ) → 𝓢(ArchimedeanRowVector K (MatrixRowColumnIndex j), ℂ)) (W : ℝ), 0 ≤ W ∧ ∀ b : MatrixRowColumnIndex j → FiniteAdeles₄ K,
      ∃ w : (ArchimedeanRowVector K (MatrixRowColumnIndex j) → ℂ) → ℂ, (∀ g ∈ R, ‖w g‖ ≤ W) ∧ ∀ a, RowColumnFourierTransform c Φ (jn a b) = ∑ g ∈ R, w g * T g a := by
  obtain ⟨L, L0, hl, hi, -, -⟩ := id hΦ
  obtain ⟨T, hT⟩ := exists_schwartz_partialFourier (j := j) c0
  have hT0 : ∀ a, T 0 a = 0 := fun a => by
    have := hT 0 a
    simpa using this
  have hfin := fin_rng hΦ
  have hC := RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel (K := K) (ι := I2 j) L0
  obtain ⟨U, hU, hc⟩ := exists_nhds_zero_subset_natCast_mul_integral (K := K) L0
  refine ⟨hfin.toFinset.erase 0, T, (RankinSelbergTheory.μf K (I2 j)).real {y | RankinSelbergTheory.D.HasFiniteAdelicLevel L y}, measureReal_nonneg, fun b => ?_⟩
  set ℱ : (MatrixRowColumnIndex j → FiniteAdeles₄ K) → ArchimedeanRowVector K (MatrixRowColumnIndex j) → ℂ := fun b a => Φ (jn a b) with hℱ
  set u : (I2 j → FiniteAdeles₄ K) → MatrixRowColumnIndex j → FiniteAdeles₄ K := fun t => Sum.elim (fun i => b (.inl i)) t with hu
  set ψ : (I2 j → FiniteAdeles₄ K) → ℂ := fun t => finiteAdeleAddChar ((φK K c).2 * (t ⬝ᵥ fin (AdelicVectorCoordinates (jn 0 b : X (AdeleRingProduct K) j)))) with hψ
  have hψc : Continuous ψ := by
    have : Continuous fun t : I2 j → FiniteAdeles₄ K => (φK K c).2 * (t ⬝ᵥ fin (AdelicVectorCoordinates (jn 0 b : X (AdeleRingProduct K) j))) :=
      continuous_const.mul (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)
    have cz : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
    exact cz.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.continuous_finiteAdeleCharacter.comp this)
  have hψn : ∀ t, ‖ψ t‖ = 1 := fun t => Circle.norm_coe _
  have hop : ∀ g, IsOpen {t | ℱ (u t) = g} := fun g => by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have hV : ∀ᶠ t' : I2 j → FiniteAdeles₄ K in 𝓝 t, ∀ i, t' i - t i ∈ U := eventually_all.2 fun i => by
      have cc : Continuous fun t' : I2 j → FiniteAdeles₄ K => t' i - t i := by fun_prop
      exact cc.continuousAt.eventually_mem (by simpa using hU)
    filter_upwards [hV] with t' h'
    choose e he1 he2 using fun i => hc _ (h' i)
    refine Eq.trans (funext fun a => ?_) ht
    have := hi a (u t) (Sum.elim 0 e) (by rintro (i | i); exacts [zero_mem _, he1 i])
    show Φ (jn a (u t')) = Φ (jn a (u t))
    rw [← this]
    congr 2
    funext i
    rcases i with i | i
    · simp [hu]
    · simp only [hu, Sum.elim_inr, ← he2 i]; ring
  have hsub : ∀ g, g ≠ 0 → {t | ℱ (u t) = g} ⊆ {y | RankinSelbergTheory.D.HasFiniteAdelicLevel L y} := fun g g0 t ht => by
    obtain ⟨a, ha⟩ : ∃ a, g a ≠ 0 := by
      by_contra z
      push Not at z
      exact g0 (funext z)
    have h2 : Φ (jn a (u t)) ≠ 0 := fun z => ha (by rw [← show ℱ (u t) = g from ht]; exact z)
    exact fun i => hl _ h2 (.inr i)
  have hfm : ∀ g, g ≠ 0 → RankinSelbergTheory.μf K (I2 j) {t | ℱ (u t) = g} ≠ ⊤ := fun g g0 =>
    ((measure_mono (hsub g g0)).trans_lt hC.measure_lt_top).ne
  refine ⟨fun g => ∫ t in {t | ℱ (u t) = g}, ψ t ∂(RankinSelbergTheory.μf K (I2 j)), fun g hg => ?_, fun a => ?_⟩
  · have g0 : g ≠ 0 := (Finset.mem_erase.1 hg).1
    have := norm_setIntegral_le_of_norm_le_const (μ := RankinSelbergTheory.μf K (I2 j)) (s := {t | ℱ (u t) = g}) (f := ψ) (C := 1)
      (lt_top_iff_ne_top.2 (hfm g g0)) fun t _ => (hψn t).le
    rw [one_mul] at this
    exact this.trans (measureReal_mono (hsub g g0) hC.measure_lt_top.ne)
  · set p : X (AdeleRingProduct K) j := jn a b with hp
    set h : AdelicRowVector K (I2 j) → ℂ := fun q => Φ (gl p q) * χK K (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)) with hh
    have hI : Integrable h (μV K (I2 j)) := int_mul (integrable_of_isAdelicSchwartzBruhat₂ (isAdelicSchwartzBruhat_slice₂ hΦ p)) (chi_cont c _) fun q => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _).le
    have key : ∀ t, ∫ x, h (jn x t) ∂μI K (I2 j) = ψ t * T (ℱ (u t)) a := fun t => by
      obtain ⟨f, hf⟩ := exists_schwartzMap_archimedean_slice hΦ (u t)
      have e : ℱ (u t) = ⇑f := funext fun a => (hf a).symm
      rw [e, hT f a, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have e3 : gl p (jn x t) = jn (Sum.elim (fun i => a (.inl i)) x) (u t) := by
        funext i; rcases i with i | i <;> rfl
      show Φ _ * _ = ψ t * (ph (ArchimedeanPairingContinuous c) x (fun k => a (.inr k)) * f (Sum.elim (fun i => a (.inl i)) x))
      rw [e3, chi_split, hf]
      ring
    have e1 : ∫ q, h q ∂μV K (I2 j) = ∫ z, h (jn z.1 z.2) ∂((μI K (I2 j)).prod (RankinSelbergTheory.μf K (I2 j))) :=
      RankinSelbergTheory.mp_split.integral_comp (MeasurableEquiv.measurableEmbedding _) (fun z => h (jn z.1 z.2))
    have hI2 : Integrable (fun z : ArchimedeanRowVector K (I2 j) × (I2 j → FiniteAdeles₄ K) => h (jn z.1 z.2)) ((μI K (I2 j)).prod (RankinSelbergTheory.μf K (I2 j))) :=
      (RankinSelbergTheory.mp_split.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).1 hI
    have e2 : ∀ t, ψ t * T (ℱ (u t)) a = ∑ g ∈ hfin.toFinset.erase 0, ({t | ℱ (u t) = g} : Set _).indicator (fun t => ψ t * T g a) t := fun t => by
      by_cases z : ℱ (u t) = 0
      · rw [z, hT0, mul_zero]
        refine (Finset.sum_eq_zero fun g hg => indicator_of_notMem (fun e => ?_) _).symm
        exact (Finset.mem_erase.1 hg).1 (e.symm.trans z)
      · rw [Finset.sum_eq_single (ℱ (u t)) (fun g _ hg => indicator_of_notMem (fun e => hg e.symm) _)
          (fun e => (e (Finset.mem_erase.2 ⟨z, hfin.mem_toFinset.2 ⟨u t, rfl⟩⟩)).elim), indicator_of_mem (by exact rfl)]
    rw [rowColumnFourierTransform_eq_integral, e1, integral_prod_symm _ hI2]
    simp only [key, e2]
    rw [integral_finset_sum]
    · refine Finset.sum_congr rfl fun g hg => ?_
      rw [integral_indicator (hop g).measurableSet, integral_mul_const]
    · intro g hg
      refine (integrable_indicator_iff (hop g).measurableSet).2 (Measure.integrableOn_of_bounded (M := ‖T g a‖) (hfm g (Finset.mem_erase.1 hg).1)
        (hψc.mul continuous_const).aestronglyMeasurable (.of_forall fun t => ?_))
      rw [norm_mul, hψn, one_mul]
theorem sch_FC₂ {Φ : X (AdeleRingProduct K) j → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) {c : K} (c0 : c ≠ 0) : IsAdelicSchwartzBruhat (RowColumnFourierTransform c Φ) := by
  obtain ⟨L, L0, hl, hi⟩ := FC_support_and_periodic hΦ c c0
  obtain ⟨R, T, W, W0, h⟩ := rowColumnFourierTransform_eq_finite_sum hΦ c0
  refine ⟨L, L0, hl, hi, fun b => ?_, fun m N => ?_⟩
  · obtain ⟨w, hw, e⟩ := h b
    have : (fun a => RowColumnFourierTransform c Φ (jn a b)) = fun a => ∑ g ∈ R, w g * T g a := funext e
    rw [this]
    exact ContDiff.sum fun g _ => contDiff_const.mul ((T g).smooth ⊤)
  · choose C hC0 hC using fun g => schwartz_iteratedFDeriv_le_decay (T g) m N
    refine ⟨∑ g ∈ R, W * C g, fun a b => ?_⟩
    obtain ⟨w, hw, e⟩ := h b
    have sm : ∀ g ∈ R, ContDiff ℝ m fun a => w g * T g a := fun g _ => contDiff_const.mul ((T g).smooth m)
    have : (fun a => RowColumnFourierTransform c Φ (jn a b)) = fun a => ∑ g ∈ R, w g * T g a := funext e
    rw [this, iteratedFDeriv_sum sm, Finset.sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
    rw [itc (w g) ((T g).smooth ⊤) m a, mul_assoc]
    exact mul_le_mul (hw g hg) (hC g a) (norm_nonneg _) W0
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
section cos
variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
theorem cos_fin (B : AddSubgroup Y) (hB : IsOpen (B : Set Y)) {C : Set Y} (hC : IsCompact C) :
    ∃ R : Finset Y, (∀ x ∈ R, ∀ x' ∈ R, x - x' ∈ B → x = x') ∧ ∀ y ∈ C, ∃ x ∈ R, y - x ∈ B := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : Y => {y | y - x ∈ B})
    (fun x => hB.preimage (continuous_sub_right x)) fun y _ => mem_iUnion.2 ⟨y, by simp [zero_mem]⟩
  refine ⟨(t.image fun x => (QuotientAddGroup.mk x : Y ⧸ B)).image Quotient.out, fun x hx x' hx' h => ?_, fun y hy => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hx'
    have : a = a' := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq a']
      refine Quotient.sound (QuotientAddGroup.leftRel_apply.2 ?_)
      have := neg_mem h
      simpa [sub_eq_add_neg, add_comm] using this
    rw [this]
  · obtain ⟨x₀, hx₀, h⟩ := mem_iUnion₂.1 (ht hy)
    refine ⟨Quotient.out (QuotientAddGroup.mk x₀ : Y ⧸ B), Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨x₀, hx₀, rfl⟩, rfl⟩, ?_⟩
    have e : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x₀ : Y ⧸ B)) : Y ⧸ B) = QuotientAddGroup.mk x₀ := Quotient.out_eq _
    have := QuotientAddGroup.eq.1 e
    have s := add_mem h this
    convert s using 1
    abel
def ind (B : AddSubgroup Y) (x y : Y) : ℂ := if y - x ∈ B then 1 else 0
theorem expand {B : AddSubgroup Y} {C : Set Y} {R : Finset Y} (h1 : ∀ x ∈ R, ∀ x' ∈ R, x - x' ∈ B → x = x') (h2 : ∀ y ∈ C, ∃ x ∈ R, y - x ∈ B)
    {f : Y → ℂ} (hinv : ∀ y, ∀ u ∈ B, f (y + u) = f y) (hs : ∀ y, f y ≠ 0 → y ∈ C) : f = fun y => ∑ x ∈ R, f x * ind B x y := by
  funext y
  by_cases c : ∃ x ∈ R, y - x ∈ B
  · obtain ⟨x, hx, h⟩ := c
    rw [Finset.sum_eq_single x (fun x' hx' ne => ?_) (fun z => (z hx).elim)]
    · have := hinv x _ h
      rw [add_sub_cancel] at this
      simp [ind, h, this]
    · have : y - x' ∉ B := fun z => ne (h1 x' hx' x hx (by
        have := sub_mem h z
        simpa using this))
      simp [ind, this]
  · have : f y = 0 := by_contra fun z => c (h2 y (hs y z))
    rw [this]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have : y - x ∉ B := fun z => c ⟨x, hx, z⟩
    simp [ind, this]
theorem prop_fun {B : AddSubgroup Y} (hB : IsOpen (B : Set Y)) {C : Set Y} (hC : IsCompact C) (T I : (Y → ℂ) → ℂ)
    (hT : ∀ (R : Finset Y) (a : Y → ℂ), T (fun y => ∑ x ∈ R, a x * ind B x y) = ∑ x ∈ R, a x * T (ind B x))
    (hI : ∀ (R : Finset Y) (a : Y → ℂ), I (fun y => ∑ x ∈ R, a x * ind B x y) = ∑ x ∈ R, a x * I (ind B x))
    (tT : ∀ x, T (ind B x) = T (ind B 0)) (tI : ∀ x, I (ind B x) = I (ind B 0))
    {e f : Y → ℂ} (ie : ∀ y, ∀ u ∈ B, e (y + u) = e y) (se : ∀ y, e y ≠ 0 → y ∈ C)
    (if' : ∀ y, ∀ u ∈ B, f (y + u) = f y) (sf : ∀ y, f y ≠ 0 → y ∈ C) : T e * I f = I e * T f := by
  obtain ⟨R, h1, h2⟩ := cos_fin B hB hC
  have ee := expand h1 h2 ie se
  have ef := expand h1 h2 if' sf
  have a : ∀ g : Y → ℂ, g = (fun y => ∑ x ∈ R, g x * ind B x y) → T g = (∑ x ∈ R, g x) * T (ind B 0) ∧ I g = (∑ x ∈ R, g x) * I (ind B 0) := fun g hg => by
    constructor
    · conv_lhs => rw [hg, hT]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [tT]
    · conv_lhs => rw [hg, hI]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [tI]
  rw [(a e ee).1, (a e ee).2, (a f ef).1, (a f ef).2]
  ring
end cos
section loc
abbrev LocalVectorPairSpace (v : Pl K) (j : ℕ) := I2 j → Fv K v
abbrev Y2 (v : Pl K) (j : ℕ) := (Fin j → Fv K v) × (Fin j → Fv K v)
def el (z : Y2 v j) : LocalVectorPairSpace v j := Sum.elim z.1 z.2
def mv (v : Pl K) (j : ℕ) : Measure (Y2 v j) := (SymplecticTransfer.integralVectorHaar j v).prod (SymplecticTransfer.integralVectorHaar j v)
instance : (mv v j).IsAddHaarMeasure := by
  unfold mv
  exact Measure.prod.instIsAddHaarMeasure _ _
def elH : Y2 v j ≃ₜ LocalVectorPairSpace v j := (Homeomorph.sumPiEquivProdPi (Fin j) (Fin j) fun _ => Fv K v).symm
theorem vectorPairHomeo_apply (z : Y2 v j) : elH z = el z := by
  funext k; rcases k with k | k <;> rfl
theorem continuous_vectorPairElim : Continuous (el : Y2 v j → _) := by
  have : (el : Y2 v j → _) = elH := funext fun z => (vectorPairHomeo_apply z).symm
  rw [this]; exact elH.continuous
theorem integrable_comp_el_of_lcc {e : LocalVectorPairSpace v j → ℂ} (he : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ e) : Integrable (fun z => e (el z)) (mv v j) := by
  have : (fun z : Y2 v j => e (el z)) = e ∘ elH := funext fun z => by rw [Function.comp, vectorPairHomeo_apply]
  rw [this]
  exact (he.1.continuous.comp elH.continuous).integrable_of_hasCompactSupport (he.2.comp_homeomorph elH)
def ClosedBallSubgroup₂ (v : Pl K) (j : ℕ) (r : ℝ) (r0 : 0 ≤ r) : AddSubgroup (LocalVectorPairSpace v j) where
  carrier := {y | ‖y‖ ≤ r}
  zero_mem' := by simpa using r0
  add_mem' {a b} ha hb := (pi_norm_le_iff_of_nonneg r0).2 fun i => SymplecticTransfer.norm_add_le_of_le_local ((norm_le_pi_norm a i).trans ha) ((norm_le_pi_norm b i).trans hb)
  neg_mem' {a} ha := by simpa using ha
theorem isOpen_Bg {r : ℝ} (r0 : 0 < r) : IsOpen (ClosedBallSubgroup₂ v j r r0.le : Set (LocalVectorPairSpace v j)) := by
  have : (ClosedBallSubgroup₂ v j r r0.le : Set (LocalVectorPairSpace v j)) = univ.pi fun _ => Metric.closedBall 0 r := by
    ext y
    simp only [ClosedBallSubgroup₂, AddSubgroup.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk, mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, mem_closedBall_zero_iff]
    exact pi_norm_le_iff_of_nonneg r0.le
  rw [this]
  exact isOpen_set_pi finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ r0.ne'
theorem isCompact_Bg {r : ℝ} (r0 : 0 ≤ r) : IsCompact (ClosedBallSubgroup₂ v j r r0 : Set (LocalVectorPairSpace v j)) := by
  have : (ClosedBallSubgroup₂ v j r r0 : Set (LocalVectorPairSpace v j)) = Metric.closedBall 0 r := by
    ext y; simp [ClosedBallSubgroup₂]
  rw [this]
  exact isCompact_closedBall _ _
theorem locallyConstantCompact_indicator_closedBall {r : ℝ} (r0 : 0 < r) (x : LocalVectorPairSpace v j) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (ind (ClosedBallSubgroup₂ v j r r0.le) x) := by
  have hO := (isOpen_Bg (v := v) (j := j) r0)
  have hc : IsClosed (ClosedBallSubgroup₂ v j r r0.le : Set (LocalVectorPairSpace v j)) := (isCompact_Bg r0.le).isClosed
  have h1 : IsOpen {y : LocalVectorPairSpace v j | y - x ∈ ClosedBallSubgroup₂ v j r r0.le} := hO.preimage (continuous_sub_right x)
  have h2 : IsOpen {y : LocalVectorPairSpace v j | y - x ∈ ClosedBallSubgroup₂ v j r r0.le}ᶜ := (hc.preimage (continuous_sub_right x)).isOpen_compl
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun y => ?_, ?_⟩
  · by_cases m : y - x ∈ ClosedBallSubgroup₂ v j r r0.le
    · exact ⟨_, h1, m, fun z hz => by simp only [ind, if_pos m]; exact if_pos hz⟩
    · exact ⟨_, h2, m, fun z hz => by simp only [ind, if_neg m]; exact if_neg hz⟩
  · refine HasCompactSupport.intro ((isCompact_Bg r0.le).image (continuous_add_right x)) fun y hy => ?_
    refine if_neg fun m => hy ⟨y - x, m, by simp⟩
theorem integralIndicator_eq_indicator_closedBall : (unitBallIndicator v : LocalVectorPairSpace v j → ℂ) = ind (ClosedBallSubgroup₂ v j 1 zero_le_one) 0 := funext fun y => by
  simp [unitBallIndicator, ind, ClosedBallSubgroup₂]
theorem locConstCompactSupport_unitIndicator : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (unitBallIndicator v : LocalVectorPairSpace v j → ℂ) := integralIndicator_eq_indicator_closedBall (v := v) (j := j) ▸ locallyConstantCompact_indicator_closedBall one_pos 0
def lift (v : Pl K) (y : LocalVectorPairSpace v j) : AdelicRowVector K (I2 j) := fun k => (0, upd v 0 (y k))
theorem cv_add_lift_self (q : AdelicRowVector K (I2 j)) (y : LocalVectorPairSpace v j) : cv v (q + lift v y) = cv v q + y := funext fun k => by
  show ev v ((q k).2 + upd v 0 (y k)) = ev v (q k).2 + y k
  rw [map_add, ev_update_self]
theorem cv_add_lift_of_ne {w : Pl K} (h : w ≠ v) (q : AdelicRowVector K (I2 j)) (y : LocalVectorPairSpace v j) : cv w (q + lift v y) = cv w q := funext fun k => by
  show ev w ((q k).2 + upd v 0 (y k)) = ev w (q k).2
  rw [map_add, ev_update_ne h, map_zero, add_zero]
theorem integral_integralIndicator : ∫ z, unitBallIndicator v (el z) ∂mv v j = 1 := by
  have hA : MeasurableSet {x : Fin j → Fv K v | ‖x‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  have e : (fun z : Y2 v j => unitBallIndicator v (el z)) = ({x : Fin j → Fv K v | ‖x‖ ≤ 1} ×ˢ {x : Fin j → Fv K v | ‖x‖ ≤ 1}).indicator fun _ => (1 : ℂ) := by
    funext z
    have : ‖el z‖ ≤ 1 ↔ z ∈ {x : Fin j → Fv K v | ‖x‖ ≤ 1} ×ˢ {x : Fin j → Fv K v | ‖x‖ ≤ 1} := by
      simp only [mem_prod, mem_setOf_eq]
      rw [pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
      exact ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, fun h k => by rcases k with k | k; exacts [h.1 k, h.2 k]⟩
    by_cases m : ‖el z‖ ≤ 1
    · rw [indicator_of_mem (this.1 m)]; simp [unitBallIndicator, m]
    · rw [indicator_of_notMem (fun z' => m (this.2 z'))]; simp [unitBallIndicator, m]
  rw [e, integral_indicator_const _ (hA.prod hA)]
  simp [Measure.real, mv, Measure.prod_prod, SymplecticTransfer.vectorVolume_unitBall]
theorem one_place {h : AdelicRowVector K (I2 j) → ℂ} (hinv : ∀ q y, h (q + lift v y) = h q)
    (hint : ∀ e : LocalVectorPairSpace v j → ℂ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ e → Integrable (fun q => e (cv v q) * h q) (μV K (I2 j))) {e : LocalVectorPairSpace v j → ℂ} (he : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ e) :
    ∫ q, e (cv v q) * h q ∂μV K (I2 j) = (∫ z, e (el z) ∂mv v j) * ∫ q, unitBallIndicator v (cv v q) * h q ∂μV K (I2 j) := by
  obtain ⟨M, M0, h1, h2⟩ := exists_period_and_support_bound_of_locallyConstant he
  have Mn : (M : Fv K v) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have r0 : 0 < ‖(M : Fv K v)‖ := norm_pos_iff.2 Mn
  have r1 : ‖(M : Fv K v)‖ ≤ 1 := norm_nat v M
  set r := ‖(M : Fv K v)‖ with hr
  have ie : ∀ y, ∀ u ∈ ClosedBallSubgroup₂ v j r r0.le, e (y + u) = e y := fun y u hu => by
    have := h1 y ((M : Fv K v)⁻¹ • u) (by
      rw [norm_smul, norm_inv, ← hr, inv_mul_le_iff₀ r0, mul_one]; exact hu)
    rwa [smul_smul, mul_inv_cancel₀ Mn, one_smul] at this
  have if1 : ∀ y, ∀ u ∈ ClosedBallSubgroup₂ v j r r0.le, unitBallIndicator v (y + u) = unitBallIndicator v y := fun y u hu => by
    have hu' : u ∈ ClosedBallSubgroup₂ v j 1 zero_le_one := (show ‖u‖ ≤ r from hu).trans r1
    rw [integralIndicator_eq_indicator_closedBall]
    simp only [ind, sub_zero]
    exact if_congr (AddSubgroup.add_mem_cancel_right _ hu') rfl rfl
  have hC : IsCompact (tsupport e ∪ (ClosedBallSubgroup₂ v j 1 zero_le_one : Set (LocalVectorPairSpace v j))) := he.2.isCompact.union (isCompact_Bg _)
  have se : ∀ y, e y ≠ 0 → y ∈ tsupport e ∪ (ClosedBallSubgroup₂ v j 1 zero_le_one : Set (LocalVectorPairSpace v j)) := fun y hy => Or.inl (subset_tsupport _ hy)
  have sf : ∀ y : LocalVectorPairSpace v j, unitBallIndicator v y ≠ 0 → y ∈ tsupport e ∪ (ClosedBallSubgroup₂ v j 1 zero_le_one : Set (LocalVectorPairSpace v j)) := fun y hy => Or.inr (by
    by_contra z
    have : ¬ ‖y‖ ≤ 1 := z
    exact hy (by simp [unitBallIndicator, this]))
  have key := prop_fun (isOpen_Bg r0) hC (fun f => ∫ q, f (cv v q) * h q ∂μV K (I2 j)) (fun f => ∫ z, f (el z) ∂mv v j) ?_ ?_ ?_ ?_ ie se if1 sf
  · simp only [integral_integralIndicator, mul_one] at key
    exact key
  · intro R a
    simp only [Finset.sum_mul]
    rw [integral_finset_sum _ fun x _ => ?_]
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_assoc]
      exact integral_const_mul _ _
    · simp only [mul_assoc]
      exact (hint _ (locallyConstantCompact_indicator_closedBall r0 x)).const_mul _
  · intro R a
    rw [integral_finset_sum _ fun x _ => ?_]
    · exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
    · exact (integrable_comp_el_of_lcc (locallyConstantCompact_indicator_closedBall r0 x)).const_mul _
  · intro x
    have := integral_add_right_eq_self (μ := μV K (I2 j)) (fun q => ind (ClosedBallSubgroup₂ v j r r0.le) x (cv v q) * h q) (lift v x)
    refine this.symm.trans (integral_congr_ae (.of_forall fun q => ?_))
    show ind _ x (cv v (q + lift v x)) * h (q + lift v x) = ind _ 0 (cv v q) * h q
    rw [cv_add_lift_self, hinv]
    simp [ind]
  · intro x
    have := integral_add_right_eq_self (μ := mv v j) (fun z => ind (ClosedBallSubgroup₂ v j r r0.le) x (el z)) ((fun i => x (.inl i), fun i => x (.inr i)) : Y2 v j)
    refine this.symm.trans (integral_congr_ae (.of_forall fun z => ?_))
    have e1 : el (z + ((fun i => x (.inl i), fun i => x (.inr i)) : Y2 v j)) = el z + x := by
      funext k; rcases k with k | k <;> rfl
    show ind _ x (el _) = ind _ 0 (el z)
    rw [e1]
    simp [ind]
theorem multi (S : Finset (Pl K)) : ∀ (h : AdelicRowVector K (I2 j) → ℂ) (E : ∀ v : Pl K, LocalVectorPairSpace v j → ℂ), (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (E v)) →
    (∀ v ∈ S, ∀ q (y : LocalVectorPairSpace v j), h (q + lift v y) = h q) →
    (∀ E' : ∀ v : Pl K, LocalVectorPairSpace v j → ℂ, (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (E' v)) → Integrable (fun q => (∏ v ∈ S, E' v (cv v q)) * h q) (μV K (I2 j))) →
    ∫ q, (∏ v ∈ S, E v (cv v q)) * h q ∂μV K (I2 j) =
      (∏ v ∈ S, ∫ z, E v (el z) ∂mv v j) * ∫ q, (∏ v ∈ S, unitBallIndicator v (cv v q)) * h q ∂μV K (I2 j) := by
  induction S using Finset.induction_on with
  | empty => intro h E _ _ _; simp
  | insert v S hv ih =>
    intro h E hE hi hI
    have ne : ∀ w ∈ S, w ≠ v := fun w hw e => hv (e ▸ hw)
    have upd_prod : ∀ (E' : ∀ v : Pl K, LocalVectorPairSpace v j → ℂ) (e : LocalVectorPairSpace v j → ℂ) q,
        ∏ w ∈ insert v S, (Function.update E' v e) w (cv w q) = e (cv v q) * ∏ w ∈ S, E' w (cv w q) := fun E' e q => by
      rw [Finset.prod_insert hv, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun w hw => by rw [Function.update_of_ne (ne w hw)]
    have upd_lcc : ∀ (E' : ∀ v : Pl K, LocalVectorPairSpace v j → ℂ) (e : LocalVectorPairSpace v j → ℂ), SimpleTraceFormula.IsLocallyConstantCompactSupport₂ e → (∀ w ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (E' w)) →
        ∀ w ∈ insert v S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ ((Function.update E' v e) w) := fun E' e he hE' w hw => by
      by_cases c : w = v
      · subst c; rwa [Function.update_self]
      · rw [Function.update_of_ne c]; exact hE' w ((Finset.mem_insert.1 hw).resolve_left c)
    have s1 := one_place (v := v) (h := fun q => (∏ w ∈ S, E w (cv w q)) * h q) (fun q y => by
        show (∏ w ∈ S, E w (cv w _)) * h _ = _
        rw [hi v (Finset.mem_insert_self _ _)]
        congr 1
        exact Finset.prod_congr rfl fun w hw => by rw [cv_add_lift_of_ne (ne w hw)])
      (fun e he => by
        have := hI (Function.update E v e) (upd_lcc E e he fun w hw => hE w (Finset.mem_insert_of_mem hw))
        simp only [upd_prod, mul_assoc] at this
        exact this) (hE v (Finset.mem_insert_self _ _))
    have s2 := ih (fun q => unitBallIndicator v (cv v q) * h q) E (fun w hw => hE w (Finset.mem_insert_of_mem hw))
      (fun w hw q y => by
        show unitBallIndicator v (cv v _) * h _ = _
        rw [hi w (Finset.mem_insert_of_mem hw), cv_add_lift_of_ne (ne w hw).symm])
      (fun E' hE' => by
        have := hI (Function.update E' v (unitBallIndicator v)) (upd_lcc E' _ locConstCompactSupport_unitIndicator hE')
        simp only [upd_prod] at this
        refine this.congr (.of_forall fun q => ?_)
        show _ = _
        ring)
    have e1 : ∀ q, (∏ w ∈ insert v S, E w (cv w q)) * h q = E v (cv v q) * ((∏ w ∈ S, E w (cv w q)) * h q) := fun q => by
      rw [Finset.prod_insert hv, mul_assoc]
    have e2 : ∀ q, unitBallIndicator v (cv v q) * ((∏ w ∈ S, E w (cv w q)) * h q) = (∏ w ∈ S, E w (cv w q)) * (unitBallIndicator v (cv v q) * h q) := fun q => by ring
    have e3 : ∀ q, (∏ w ∈ S, unitBallIndicator w (cv w q)) * (unitBallIndicator v (cv v q) * h q) = (∏ w ∈ insert v S, unitBallIndicator w (cv w q)) * h q := fun q => by
      rw [Finset.prod_insert hv]; ring
    simp only [e1, s1, e2, s2, e3]
    rw [Finset.prod_insert hv]
    ring
end loc
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
theorem psi_lc (v : Pl K) : IsLocallyConstant fun x : Fv K v => (psi v x : ℂ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ᶠ y in 𝓝 x, ‖y - x‖ < 1 := by
    have := Metric.ball_mem_nhds x one_pos
    filter_upwards [this] with y hy
    simpa [dist_eq_norm] using hy
  filter_upwards [this] with y hy
  have e : psi v y = psi v x * psi v (y - x) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [e, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ hy.le]
  simp
theorem locConstCompactSupport_unitIndicator_pi : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (unitBallIndicator v : (ι → Fv K v) → ℂ) := by
  have e : {x : ι → Fv K v | ‖x‖ ≤ 1} = univ.pi fun _ => Metric.closedBall 0 1 := by
    ext y
    simp only [mem_setOf_eq, Set.mem_pi, mem_univ, true_implies, mem_closedBall_zero_iff]
    exact pi_norm_le_iff_of_nonneg zero_le_one
  have h1 : IsOpen {x : ι → Fv K v | ‖x‖ ≤ 1} := by
    rw [e]; exact isOpen_set_pi finite_univ fun _ _ => IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hc : IsClosed {x : ι → Fv K v | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun y => ?_, ?_⟩
  · by_cases m : ‖y‖ ≤ 1
    · exact ⟨_, h1, m, fun z hz => by simp only [unitBallIndicator, if_pos m]; exact if_pos hz⟩
    · exact ⟨_, hc.isOpen_compl, m, fun z hz => by simp only [unitBallIndicator, if_neg m]; exact if_neg hz⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ι → Fv K v) 1) fun y hy => ?_
    exact if_neg fun m => hy (by simpa using m)
def LocalVectorCoordinates (p : X (Fv K v) j) : LocalVectorPairSpace v j := Sum.elim (cl p) (rw p)
def kap (g : Matrix (Fin j) (Fin j) (Fv K v)) (y : LocalVectorPairSpace v j) : X (Fv K v) j := mk g (y ∘ .inl) (y ∘ .inr)
theorem kap_cont (g : Matrix (Fin j) (Fin j) (Fv K v)) : Continuous (kap g) := by
  refine continuous_pi fun i => ?_
  rcases i with i | i | i
  · exact continuous_const
  · exact continuous_apply (Sum.inl i)
  · exact continuous_apply (Sum.inr i)
theorem kap_norm (g : Matrix (Fin j) (Fin j) (Fv K v)) (y : LocalVectorPairSpace v j) : ‖y‖ ≤ ‖kap g y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    rcases k with k | k
    · exact norm_le_pi_norm (kap g y) (.inr (.inl k))
    · exact norm_le_pi_norm (kap g y) (.inr (.inr k))
def LocalFourierIntegrand (c : Fv K v) (g : X (Fv K v) j → ℂ) (p : X (Fv K v) j) (y : LocalVectorPairSpace v j) : ℂ := g (kap (mt p) y) * psi v (c * (y ⬝ᵥ LocalVectorCoordinates p))
theorem lcc_Ep (c : Fv K v) {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (p : X (Fv K v) j) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalFourierIntegrand c g p) := by
  refine ⟨(hg.1.comp_continuous (kap_cont _)).mul ((psi_lc v).comp_continuous (continuous_const.mul (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const))), ?_⟩
  obtain ⟨R, hR⟩ := hg.2.isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.intro (isCompact_closedBall (0 : LocalVectorPairSpace v j) R) fun y hy => ?_
  have : g (kap (mt p) y) = 0 := by_contra fun z => hy (by
    simpa using (kap_norm _ y).trans (hR _ (subset_tsupport _ z)))
  simp [LocalFourierIntegrand, this]
theorem el_dotProduct_Yl (z : Y2 v j) (p : X (Fv K v) j) : el z ⬝ᵥ LocalVectorCoordinates p = z.1 ⬝ᵥ cl p + z.2 ⬝ᵥ rw p := by
  simp only [dotProduct, Fintype.sum_sum_type, el, LocalVectorCoordinates, Sum.elim_inl, Sum.elim_inr]
theorem localPartialFourier_eq_integral (c : Fv K v) {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (p : X (Fv K v) j) :
    LocalPartialFourier c g p = ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ∫ z, LocalFourierIntegrand c g p (el z) ∂mv v j := by
  have hI := integrable_comp_el_of_lcc (lcc_Ep c hg p)
  have e : ∀ y y', LocalFourierIntegrand c g p (el ((y, y') : Y2 v j)) = (g (mk (mt p) y y') * psi v (y' ⬝ᵥ c • rw p)) * psi v (y ⬝ᵥ c • cl p) := fun y y' => by
    have e1 : psi v (c * (el ((y, y') : Y2 v j) ⬝ᵥ LocalVectorCoordinates p)) = psi v (y' ⬝ᵥ c • rw p) * psi v (y ⬝ᵥ c • cl p) := by
      rw [el_dotProduct_Yl, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_add, add_comm, AddChar.map_add_eq_mul]
    rw [LocalFourierIntegrand, e1, Circle.coe_mul, mul_assoc]
    rfl
  unfold mv at hI ⊢
  rw [integral_prod _ hI]
  simp only [LocalPartialFourier, hat, e]
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul (L := ℂ)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e5 := integral_mul_const (L := ℂ) (μ := SymplecticTransfer.integralVectorHaar j v) ((psi v (y ⬝ᵥ c • cl p) : ℂ)) (fun y' => g (mk (mt p) y y') * psi v (y' ⬝ᵥ c • rw p))
  simp only [] at e5 ⊢
  rw [e5]
  ring
theorem selfDualVolume_pow_ne_zero₂ (v : Pl K) (j : ℕ) : ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) ≠ 0 := LocalHarmonicAnalysis.Ja.selfDualVolume_pow_ne_zero (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) j
theorem dot_small {c : Fv K v} {y u : LocalVectorPairSpace v j} (h : ∀ k, ‖c * y k * u k‖ ≤ 1) : psi v (c * (y ⬝ᵥ u)) = 1 := by
  refine LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ ?_
  simp only [dotProduct, Finset.mul_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by rw [← mul_assoc]; exact h k
theorem localPartialFourier_add_smul {c : Fv K v} {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) {M M₂ : ℕ} (h1 : ∀ x u : X (Fv K v) j, ‖u‖ ≤ 1 → g (x + (M : Fv K v) • u) = g x)
    (h2 : ∀ x, g x ≠ 0 → ‖(M : Fv K v) • x‖ ≤ 1) (hM : ‖(M₂ : Fv K v) * c‖ ≤ 1) (p u : X (Fv K v) j) (hu : ‖u‖ ≤ 1) :
    LocalPartialFourier c g (p + ((M * M₂ : ℕ) : Fv K v) • u) = LocalPartialFourier c g p := by
  rw [localPartialFourier_eq_integral c hg, localPartialFourier_eq_integral c hg]
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  set y := el z
  set p' := p + ((M * M₂ : ℕ) : Fv K v) • u
  have e1 : kap (mt p') y = kap (mt p) y + (M : Fv K v) • ((M₂ : Fv K v) • (mk (mt u) 0 0 : X (Fv K v) j)) := by
    funext i
    rcases i with ⟨a, b⟩ | i | i
    · show p (.inl (a, b)) + ((M * M₂ : ℕ) : Fv K v) * u (.inl (a, b)) = p (.inl (a, b)) + (M : Fv K v) * ((M₂ : Fv K v) * u (.inl (a, b)))
      push_cast; ring
    · show y (.inl i) = y (.inl i) + (M : Fv K v) * ((M₂ : Fv K v) * 0)
      simp
    · show y (.inr i) = y (.inr i) + (M : Fv K v) * ((M₂ : Fv K v) * 0)
      simp
  have n1 : ‖(M₂ : Fv K v) • (mk (mt u) 0 0 : X (Fv K v) j)‖ ≤ 1 := by
    rw [norm_smul]
    refine mul_le_one₀ (norm_nat v _) (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
    rcases i with ⟨a, b⟩ | i | i
    · exact (norm_le_pi_norm u (.inl (a, b))).trans hu
    · simp [mk]
    · simp [mk]
  have e2 : g (kap (mt p') y) = g (kap (mt p) y) := by rw [e1, h1 _ _ n1]
  show g (kap (mt p') y) * (psi v (c * (y ⬝ᵥ LocalVectorCoordinates p')) : ℂ) = g (kap (mt p) y) * (psi v (c * (y ⬝ᵥ LocalVectorCoordinates p)) : ℂ)
  rw [e2]
  by_cases z0 : g (kap (mt p) y) = 0
  · simp [z0]
  have l := h2 _ z0
  have e3 : LocalVectorCoordinates p' = LocalVectorCoordinates p + ((M * M₂ : ℕ) : Fv K v) • LocalVectorCoordinates u := by
    funext k; rcases k with k | k <;> rfl
  rw [e3, dotProduct_add, mul_add, AddChar.map_add_eq_mul, dotProduct_smul, smul_eq_mul]
  have e4 : psi v (c * (((M * M₂ : ℕ) : Fv K v) * (y ⬝ᵥ LocalVectorCoordinates u))) = 1 := by
    have : c * (((M * M₂ : ℕ) : Fv K v) * (y ⬝ᵥ LocalVectorCoordinates u)) = ((M₂ : Fv K v) * c) * (((M : Fv K v) • y) ⬝ᵥ LocalVectorCoordinates u) := by
      rw [smul_dotProduct, smul_eq_mul]; push_cast; ring
    rw [this]
    refine dot_small fun k => ?_
    have n3 : ‖((M : Fv K v) • y) k‖ ≤ 1 := by
      have := (norm_le_pi_norm (((M : Fv K v) • kap (mt p) y)) (match k with | .inl i => .inr (.inl i) | .inr i => .inr (.inr i))).trans l
      rcases k with i | i <;> exact this
    have n4 : ‖LocalVectorCoordinates u k‖ ≤ 1 := by
      rcases k with i | i
      · exact (norm_le_pi_norm u (.inr (.inr i))).trans hu
      · exact (norm_le_pi_norm u (.inr (.inl i))).trans hu
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ hM (norm_nonneg _) n3) (norm_nonneg _) n4
  rw [e4]
  simp
theorem Fl_support_bounded {c : Fv K v} (c0 : c ≠ 0) {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : ∃ R : ℝ, ∀ p, LocalPartialFourier c g p ≠ 0 → ‖p‖ ≤ R := by
  obtain ⟨M, M0, h1, h2⟩ := exists_period_and_support_bound_of_locallyConstant hg
  obtain ⟨R₁, hR₁⟩ := hg.2.isCompact.isBounded.exists_norm_le
  obtain ⟨x₀, hx₀⟩ : ∃ x, psi v x ≠ 1 := by
    by_contra z
    push Not at z
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v (DFunLike.ext _ _ fun x => by simpa using z x)
  have Mn : (M : Fv K v) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have d0 : 0 < ‖c * (M : Fv K v)‖ := norm_pos_iff.2 (mul_ne_zero c0 Mn)
  refine ⟨max R₁ (‖x₀‖ / ‖c * (M : Fv K v)‖), fun p hp => ?_⟩
  have nz : ∫ z, LocalFourierIntegrand c g p (el z) ∂mv v j ≠ 0 := fun z => hp (by rw [localPartialFourier_eq_integral c hg, z, mul_zero])
  have sh : ∀ w : LocalVectorPairSpace v j, ‖w‖ ≤ 1 → psi v (c * (((M : Fv K v) • w) ⬝ᵥ LocalVectorCoordinates p)) = 1 := fun w hw => by
    have := integral_add_right_eq_self (μ := mv v j) (fun z => LocalFourierIntegrand c g p (el z)) ((fun i => ((M : Fv K v) • w) (.inl i), fun i => ((M : Fv K v) • w) (.inr i)) : Y2 v j)
    have e : ∀ z : Y2 v j, LocalFourierIntegrand c g p (el (z + ((fun i => ((M : Fv K v) • w) (.inl i), fun i => ((M : Fv K v) • w) (.inr i)) : Y2 v j))) =
        (psi v (c * (((M : Fv K v) • w) ⬝ᵥ LocalVectorCoordinates p)) : ℂ) * LocalFourierIntegrand c g p (el z) := fun z => by
      have e1 : el (z + ((fun i => ((M : Fv K v) • w) (.inl i), fun i => ((M : Fv K v) • w) (.inr i)) : Y2 v j)) = el z + (M : Fv K v) • w := by
        funext k; rcases k with k | k <;> rfl
      have e2 : kap (mt p) (el z + (M : Fv K v) • w) = kap (mt p) (el z) + (M : Fv K v) • (kap 0 w) := by
        funext i
        rcases i with ⟨a, b⟩ | i | i
        · show p (.inl (a, b)) = p (.inl (a, b)) + (M : Fv K v) * 0
          simp
        · rfl
        · rfl
      have n1 : ‖kap (0 : Matrix (Fin j) (Fin j) (Fv K v)) w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rcases i with ⟨a, b⟩ | i | i
        · simp [kap, mk]
        · exact (norm_le_pi_norm w (.inl i)).trans hw
        · exact (norm_le_pi_norm w (.inr i)).trans hw
      rw [e1, LocalFourierIntegrand, LocalFourierIntegrand, e2, h1 _ _ n1, add_dotProduct, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    simp only [e] at this
    rw [integral_const_mul] at this
    have := mul_right_cancel₀ nz (this.trans (one_mul _).symm)
    exact Circle.ext (this.trans Circle.coe_one.symm)
  have bk : ∀ k, ‖LocalVectorCoordinates p k‖ ≤ ‖x₀‖ / ‖c * (M : Fv K v)‖ := fun k => by
    rw [le_div_iff₀ d0]
    by_contra z
    push Not at z
    have zy : c * (M : Fv K v) * LocalVectorCoordinates p k ≠ 0 := norm_pos_iff.1 (by
      rw [norm_mul, mul_comm]; exact (norm_nonneg _).trans_lt z)
    set t := x₀ / (c * (M : Fv K v) * LocalVectorCoordinates p k)
    have nt : ‖t‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 zy), norm_mul, mul_comm ‖c * (M : Fv K v)‖]
      exact z.le
    have := sh (Pi.single k t) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      by_cases ik : i = k
      · subst ik; simpa using nt
      · simp [Pi.single_eq_of_ne ik])
    have e : c * (((M : Fv K v) • (Pi.single k t : LocalVectorPairSpace v j)) ⬝ᵥ LocalVectorCoordinates p) = x₀ := by
      rw [smul_dotProduct, single_dotProduct, smul_eq_mul]
      have hy := right_ne_zero_of_mul zy
      simp only [t]
      field_simp
    rw [e] at this
    exact hx₀ this
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by positivity))).2 fun i => ?_
  rcases i with ⟨a, b⟩ | i | i
  · obtain ⟨y, hy⟩ : ∃ y : Y2 v j, g (kap (mt p) (el y)) ≠ 0 := by
      by_contra z
      push Not at z
      exact nz (by simp [LocalFourierIntegrand, z])
    exact le_max_of_le_left ((norm_le_pi_norm (kap (mt p) (el y)) (.inl (a, b))).trans (hR₁ _ (subset_tsupport _ hy)))
  · exact le_max_of_le_right (bk (.inr i))
  · exact le_max_of_le_right (bk (.inl i))
theorem lcc_Fl₂ {c : Fv K v} (c0 : c ≠ 0) {g : X (Fv K v) j → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalPartialFourier c g) := by
  obtain ⟨M, M0, h1, h2⟩ := exists_period_and_support_bound_of_locallyConstant hg
  obtain ⟨M₂, M20, hM₂⟩ := nat_small v (ε := ‖c‖⁻¹) (inv_pos.2 (norm_pos_iff.2 c0))
  have hM : ‖(M₂ : Fv K v) * c‖ ≤ 1 := by
    rw [norm_mul]
    have := norm_pos_iff.2 c0
    exact (mul_le_mul_of_nonneg_right hM₂.le this.le).trans (by field_simp; exact le_rfl)
  have hW : ((M * M₂ : ℕ) : Fv K v) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  obtain ⟨R, hR⟩ := Fl_support_bounded c0 hg
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_, HasCompactSupport.intro (isCompact_closedBall (0 : X (Fv K v) j) R) fun p hp => ?_⟩
  · have := Metric.ball_mem_nhds p (norm_pos_iff.2 hW)
    filter_upwards [this] with p' hp'
    have e := localPartialFourier_add_smul hg h1 h2 hM p (((M * M₂ : ℕ) : Fv K v)⁻¹ • (p' - p)) (by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hW), mul_one]
      exact (by simpa [dist_eq_norm] using hp' : ‖p' - p‖ < _).le)
    rwa [smul_smul, mul_inv_cancel₀ hW, one_smul, add_sub_cancel] at e
  · by_contra z
    exact hp (by simpa using hR p z)
end CyclicBaseChange.E.PartialFourierSchwartz
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em fin den_cpt den_one)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {v : Pl K}
variable {j : ℕ}
theorem finiteAdeleCharacter_eq_mul_local (v : Pl K) (b : FiniteAdeles₄ K) : (finiteAdeleAddChar b : ℂ) = finiteAdeleAddChar (eS {v} * b) * psi v (ev v b) := by
  have e : b = eS {v} * b + upd v 0 (ev v b) := ext_ev fun w => by
    rw [map_add, map_mul, eval_complementIdempotent]
    by_cases h : w = v
    · subst h; simp [ev_update_self]
    · simp [h, ev_update_ne h]
  conv_lhs => rw [e]
  rw [AddChar.map_add_eq_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update, Circle.coe_mul]
theorem psf_eq_mul_prod_psi (S : Finset (Pl K)) (a : FiniteAdeles₄ K) : (finiteAdeleAddChar a : ℂ) = finiteAdeleAddChar (eS S * a) * ∏ v ∈ S, (psi v (ev v a) : ℂ) := by
  induction S using Finset.induction_on with
  | empty => simp [eS_empty_eq_one]
  | insert v S hv ih =>
    have e1 : ev v (eS S * a) = ev v a := by rw [(ev v).map_mul, eval_complementIdempotent, if_neg hv, one_mul]
    have e2 : eS {v} * (eS S * a) = eS (insert v S) * a := by rw [← mul_assoc, mul_comm (eS {v}), complementIdempotent_mul_singleton S hv]
    rw [ih, finiteAdeleCharacter_eq_mul_local v (eS S * a), e1, e2, Finset.prod_insert hv]
    ring
theorem cv_gl_eq_kap (v : Pl K) (p : X (AdeleRingProduct K) j) (q : AdelicRowVector K (I2 j)) : cv v (gl p q) = kap (mt (cv v p)) (cv v q) := by
  funext i; rcases i with ⟨a, b⟩ | i | i <;> rfl
theorem adelicVectorCoordinates_zeroAtPlaces (S : Finset (Pl K)) (p : X (AdeleRingProduct K) j) (k) : AdelicVectorCoordinates (killComponentsAtPlaces S p) k = ((AdelicVectorCoordinates p k).1, eS S * (AdelicVectorCoordinates p k).2) := by
  rcases k with k | k <;> rfl
theorem chi_S (S : Finset (Pl K)) (c : K) (p : X (AdeleRingProduct K) j) (q : AdelicRowVector K (I2 j)) : χK K (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)) =
    χK K (φK K c * (q ⬝ᵥ AdelicVectorCoordinates (killComponentsAtPlaces S p))) * ∏ v ∈ S, (psi v (algebraMap K (Fv K v) c * (cv v q ⬝ᵥ LocalVectorCoordinates (cv v p))) : ℂ) := by
  have f1 : (q ⬝ᵥ AdelicVectorCoordinates (killComponentsAtPlaces S p)).1 = (q ⬝ᵥ AdelicVectorCoordinates p).1 := by
    simp only [dotProduct, Prod.fst_sum, Prod.fst_mul, adelicVectorCoordinates_zeroAtPlaces]
  have f2 : (q ⬝ᵥ AdelicVectorCoordinates (killComponentsAtPlaces S p)).2 = eS S * (q ⬝ᵥ AdelicVectorCoordinates p).2 := by
    simp only [dotProduct, Prod.snd_sum, Prod.snd_mul, adelicVectorCoordinates_zeroAtPlaces, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have f3 : ∀ v, ev v (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)).2 = algebraMap K (Fv K v) c * (cv v q ⬝ᵥ LocalVectorCoordinates (cv v p)) := fun v => by
    rw [Prod.snd_mul, map_mul]
    congr 1
    simp only [dotProduct, Prod.snd_sum, Prod.snd_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with k | k <;> rfl
  have f4 := psf_eq_mul_prod_psi S (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)).2
  have f5 : (φK K c * (q ⬝ᵥ AdelicVectorCoordinates (killComponentsAtPlaces S p))).2 = eS S * (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)).2 := by
    rw [Prod.snd_mul, Prod.snd_mul, f2]; ring
  have f6 : (φK K c * (q ⬝ᵥ AdelicVectorCoordinates (killComponentsAtPlaces S p))).1 = (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)).1 := by rw [Prod.fst_mul, Prod.fst_mul, f1]
  have f7 : ∏ v ∈ S, (psi v (ev v (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p)).2) : ℂ) = ∏ v ∈ S, (psi v (algebraMap K (Fv K v) c * (cv v q ⬝ᵥ LocalVectorCoordinates (cv v p))) : ℂ) :=
    Finset.prod_congr rfl fun v _ => by rw [f3]
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_ap, f5, f6, f4, f7]
  ring
theorem kap0_norm (y : LocalVectorPairSpace v j) : ‖kap (0 : Matrix (Fin j) (Fin j) (Fv K v)) y‖ = ‖y‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) (kap_norm _ y)
  rcases i with ⟨a, b⟩ | i | i
  · simp [kap, mk]
  · exact norm_le_pi_norm y (.inl i)
  · exact norm_le_pi_norm y (.inr i)
theorem rowColumnFourierTransform_tensor_eq_prod_mul {S : Finset (Pl K)} {Φ : X (AdeleRingProduct K) j → ℂ} (hA : Away S Φ) (c : K) (g : ∀ v : Pl K, X (Fv K v) j → ℂ)
    (hg : ∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v)) (p : X (AdeleRingProduct K) j) : RowColumnFourierTransform c (tn S g Φ) p =
      (∏ v ∈ S, ∫ z, LocalFourierIntegrand (algebraMap K (Fv K v) c) (g v) (cv v p) (el z) ∂mv v j) * RowColumnFourierTransform c (tn S unitBallIndicator Φ) (killComponentsAtPlaces S p) := by
  have hS : IsAdelicSchwartzBruhat (tn S unitBallIndicator Φ) := hA.2
  set p' := killComponentsAtPlaces S p with hp'
  set h : AdelicRowVector K (I2 j) → ℂ := fun q => Φ (gl p q) * χK K (φK K c * (q ⬝ᵥ AdelicVectorCoordinates p')) with hh
  have m := multi S h (fun v => LocalFourierIntegrand (algebraMap K (Fv K v) c) (g v) (cv v p)) (fun v hv => lcc_Ep _ (hg v hv) _) (fun v hv q y => ?_) (fun E' hE' => ?_)
  · have e1 : RowColumnFourierTransform c (tn S g Φ) p = ∫ q, (∏ v ∈ S, LocalFourierIntegrand (algebraMap K (Fv K v) c) (g v) (cv v p) (cv v q)) * h q ∂μV K (I2 j) := by
      rw [rowColumnFourierTransform_eq_integral]
      refine integral_congr_ae (.of_forall fun q => ?_)
      show tn S g Φ _ * _ = _ * (Φ _ * _)
      rw [chi_S S, tn]
      simp only [LocalFourierIntegrand, Finset.prod_mul_distrib, cv_gl_eq_kap]
      ring
    have e2 : RowColumnFourierTransform c (tn S unitBallIndicator Φ) p' = ∫ q, (∏ v ∈ S, unitBallIndicator v (cv v q)) * h q ∂μV K (I2 j) := by
      rw [rowColumnFourierTransform_eq_integral]
      refine integral_congr_ae (.of_forall fun q => ?_)
      show tn S unitBallIndicator Φ _ * _ = _ * (Φ _ * _)
      have a1 : ∀ v ∈ S, unitBallIndicator v (cv v (gl p' q)) = unitBallIndicator v (cv v q) := fun v hv => by
        have : mt (cv v p') = (0 : Matrix (Fin j) (Fin j) (Fv K v)) := by
          rw [hp', cv_zS_of_mem hv]; rfl
        rw [cv_gl_eq_kap, this]
        simp only [unitBallIndicator, kap0_norm]
      have a2 : Φ (gl p' q) = Φ (gl p q) := hA.1 _ _ (by funext i; rcases i with i | i <;> rfl) fun w hw => by
        rw [cv_gl_eq_kap, cv_gl_eq_kap, hp', cv_zS_of_not_mem hw]
      rw [tn, Finset.prod_congr rfl a1, a2, mul_assoc]
    rw [e1, e2]
    exact m
  · show Φ _ * _ = Φ _ * _
    have a1 : Φ (gl p (q + lift v y)) = Φ (gl p q) := hA.1 _ _ (by
      funext i
      rcases i with i | i
      · rfl
      · show (q i).1 + 0 = (q i).1
        simp) fun w hw => by
      have : w ≠ v := fun e => hw (e ▸ hv)
      rw [cv_gl_eq_kap, cv_gl_eq_kap, cv_add_lift_of_ne this]
    have a2 : lift v y ⬝ᵥ AdelicVectorCoordinates p' = 0 := Finset.sum_eq_zero fun k _ => by
      refine Prod.ext (by simp [lift]) ?_
      rw [Prod.snd_mul, hp', adelicVectorCoordinates_zeroAtPlaces]
      refine ext_ev fun w => ?_
      show ev w (upd v 0 (y k) * (eS S * _)) = ev w 0
      rw [map_mul, map_mul, map_zero, eval_complementIdempotent]
      by_cases e : w = v
      · subst e; simp [hv]
      · rw [ev_update_ne e]; simp
    rw [a1, add_dotProduct, a2, add_zero]
  · have s := integrable_of_isAdelicSchwartzBruhat₂ (isAdelicSchwartzBruhat_prod_local_mul S E' hE' (isAdelicSchwartzBruhat_slice₂ hS p'))
    have s2 := int_mul s (chi_cont c (AdelicVectorCoordinates p')) fun q => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _).le
    refine s2.congr (.of_forall fun q => ?_)
    have e : gl p' (killComponentsAtPlaces S q) = killComponentsAtPlaces S (gl p q) := by funext i; rcases i with i | i <;> rfl
    show _ * tn S unitBallIndicator Φ _ * _ = _ * (Φ _ * _)
    rw [e, ← away_eq hA, mul_assoc]
end CyclicBaseChange.E.PartialFourierSchwartz
namespace CyclicBaseChange.E
open PartialFourierSchwartz
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
theorem schLib : SchwartzBruhatCalculus :=
  ⟨fun K _ _ ι _ _ => ⟨PartialFourierSchwartz.sch_iff_isSchwartzBruhatWithBounds, fun L m N M Φ L0 h => ⟨PartialFourierSchwartz.isSchwartzBruhatWithBounds_cont L0 h, PartialFourierSchwartz.isSchwartzBruhatWithBounds_bd h⟩, fun Φ Φ' => PartialFourierSchwartz.isAdelicSchwartzBruhat_add₂,
    fun c Φ => PartialFourierSchwartz.isAdelicSchwartzBruhat_smul₂ c, fun S g Φ hg h => PartialFourierSchwartz.isAdelicSchwartzBruhat_tensor_of_away hg h⟩, fun K _ _ j x Φ => PartialFourierSchwartz.isAdelicSchwartzBruhat_comp_act x⟩
theorem fCs (_ : SchwartzBruhatCalculus) : FCs := by
  intro K _ _ j S c Φ c0 hA
  have cn : ∀ v : Pl K, algebraMap K (Fv K v) c ≠ 0 := fun v => (map_ne_zero _).2 c0
  set κ : ℂ := ∏ v ∈ S, (((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ))⁻¹ with hκ
  refine ⟨fun p => κ * RowColumnFourierTransform c (tn S unitBallIndicator Φ) (killComponentsAtPlaces S p), ⟨fun p q e h => ?_, ?_⟩, fun g hg => ⟨fun v hv => lcc_Fl₂ (cn v) (hg v hv), ?_⟩⟩
  · have : killComponentsAtPlaces S p = killComponentsAtPlaces S q := by
      funext i
      refine Prod.ext (congrFun e i) (ext_ev fun w => ?_)
      show ev w (eS S * _) = ev w (eS S * _)
      rw [map_mul, map_mul, eval_complementIdempotent]
      by_cases m : w ∈ S
      · simp [m]
      · have t : ev w (p i).2 = ev w (q i).2 := congrFun (h w m) i
        simp [m, t]
    simp only [this]
  · have := isAdelicSchwartzBruhat_prod_local_mul S (fun v => unitBallIndicator v) (fun v _ => locConstCompactSupport_unitIndicator_pi) (isAdelicSchwartzBruhat_smul₂ κ (sch_FC₂ hA.2 c0))
    convert this using 1
    funext p
    rfl
  · funext p
    have e : ∀ v ∈ S, LocalPartialFourier (algebraMap K (Fv K v) c) (g v) (cv v p) = (((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ)) *
        ∫ z, LocalFourierIntegrand (algebraMap K (Fv K v) c) (g v) (cv v p) (el z) ∂mv v j := fun v hv => localPartialFourier_eq_integral _ (hg v hv) _
    rw [rowColumnFourierTransform_tensor_eq_prod_mul hA c g hg, tn, Finset.prod_congr rfl e, Finset.prod_mul_distrib, hκ, Finset.prod_inv_distrib]
    have ne : (∏ v ∈ S, (((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => mul_ne_zero (selfDualVolume_pow_ne_zero₂ v j) (selfDualVolume_pow_ne_zero₂ v j)
    generalize (∏ v ∈ S, (((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ) * ((selfDualVolume₂ (psi v) ^ j : ℝ) : ℂ))) = P at ne ⊢
    field_simp
end CyclicBaseChange.E
end
end
