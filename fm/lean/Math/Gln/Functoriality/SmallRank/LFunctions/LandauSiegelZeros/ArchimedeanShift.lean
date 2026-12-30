import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.AnySignature
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ArchimedeanEvenShift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem emb_prod_le {ι : Type} [Fintype ι] (g : ι → (k →+* ℂ)) (hg : Function.Injective g) (X : (k →+* ℂ) → ℝ)
    (hX : ∀ τ, 1 ≤ X τ) : ∏ w, X (g w) ≤ ∏ τ, X τ := by
  have e : ∏ w, X (g w) = ∏ τ ∈ Finset.univ.image g, X τ := (Finset.prod_image fun a _ b _ h => hg h).symm
  rw [e, ← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image g))]
  have h1 : 1 ≤ ∏ τ ∈ Finset.univ \ Finset.univ.image g, X τ := by
    calc (1 : ℝ) = ∏ τ ∈ Finset.univ \ Finset.univ.image g, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun τ _ => hX τ
  have h0 : 0 ≤ ∏ τ ∈ Finset.univ.image g, X τ := Finset.prod_nonneg fun τ _ => by linarith [hX τ]
  nlinarith
theorem inj_re : Function.Injective fun w : RP k => w.1.embedding := fun w w' h => by
  have := congrArg InfinitePlace.mk h
  simp only [InfinitePlace.mk_embedding] at this
  exact Subtype.ext this
theorem inj_co : Function.Injective fun w : CP k => w.1.embedding := fun w w' h => by
  have := congrArg InfinitePlace.mk h
  simp only [InfinitePlace.mk_embedding] at this
  exact Subtype.ext this
theorem injective_conj_embedding_complexPlace : Function.Injective fun w : CP k => conjugation₂ w.1.embedding := fun w w' h => by
  have := congrArg InfinitePlace.mk h
  simp only [mk_embeddingConj, InfinitePlace.mk_embedding] at this
  exact Subtype.ext this
theorem card_le : Fintype.card (RP k) + Fintype.card (CP k) ≤ Module.finrank ℚ k := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank k
  have e1 : Fintype.card (RP k) = InfinitePlace.nrRealPlaces k := by
    rw [InfinitePlace.nrRealPlaces]
    congr!
  have e2 : Fintype.card (CP k) = InfinitePlace.nrComplexPlaces k := by
    rw [InfinitePlace.nrComplexPlaces]
    congr!
  omega
theorem cplx_bd (z : ℂ) (l : ℤ) (a b : ℝ) (h1 : ‖z + (l : ℂ) / 2‖ ≤ a) (h2 : ‖z - (l : ℂ) / 2‖ ≤ b) :
    ‖z‖ + (l.natAbs : ℝ) / 2 ≤ a + b := by
  have n1 : ‖z‖ ≤ (a + b) / 2 := by
    have e : (2 : ℂ) * z = (z + (l : ℂ) / 2) + (z - (l : ℂ) / 2) := by ring
    have h := norm_add_le (z + (l : ℂ) / 2) (z - (l : ℂ) / 2)
    rw [← e, norm_mul, Complex.norm_ofNat] at h
    linarith
  have n2 : (l.natAbs : ℝ) ≤ a + b := by
    have e : (l : ℂ) = (z + (l : ℂ) / 2) - (z - (l : ℂ) / 2) := by ring
    have h : ‖(l : ℂ)‖ = l.natAbs := by simp [Nat.cast_natAbs]
    rw [← h, e]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  linarith
theorem data_inf (π : CF k) (μ : (k →+* ℂ) → ℝ) (hμ : ∀ τ, ∀ z ∈ π.f.inf τ, ‖z‖ ≤ μ τ) : ∃ d : TotallyRealFunctoriality.Ba.InducedArchimedeanData k π.rk,
    RankinSelbergTheory.Ind π.f d.e d.u d.l d.z ∧ (∀ (w : RP k) i, ‖d.u w i‖ ≤ μ w.1.embedding) ∧
    ∀ (w : CP k) i, ‖d.z w i‖ + ((d.l w i).natAbs : ℝ) / 2 ≤ μ w.1.embedding + μ (conjugation₂ w.1.embedding) := by
  obtain ⟨d, hI, hu, hX⟩ := UnitaryWhittaker.Im.ind_all π.f
  refine ⟨d, hI, fun w i => hμ _ _ (hu w ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)), fun w i => ?_⟩
  have hp : (d.l w i, d.z w i) ∈ π.f.parC w := by
    rw [← hX w]
    exact Multiset.mem_map_of_mem (fun j => (d.l w j, d.z w j)) (Finset.mem_univ_val i)
  have e1 : π.f.inf w.1.embedding = pz (π.f.parC w) := by rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, embeddingParam_eq_embeddingCases, embeddingCases_complex]
  have e2 : π.f.inf (conjugation₂ w.1.embedding) = (π.f.parC w).map fun a => a.2 - (a.1 : ℂ) / 2 := by
    rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, embeddingParam_eq_embeddingCases, embeddingCases_conj, pz, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp, Int.cast_neg]
    ring
  refine cplx_bd _ _ _ _ (hμ _ _ ?_) (hμ _ _ ?_)
  · rw [e1]
    exact Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) hp
  · rw [e2]
    exact Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 - (a.1 : ℂ) / 2) hp
section
variable {n m : ℕ}
def EvenShiftPolynomial (d : TotallyRealFunctoriality.Ba.InducedArchimedeanData k n) (d' : TotallyRealFunctoriality.Ba.InducedArchimedeanData k m) (R : ℕ) (s : ℂ) : ℂ :=
  (∏ w, ∏ i, ∏ j, RealGammaShiftProduct R (d.e w i + d'.e w j) (d.u w i + d'.u w j) s) *
    ∏ w, ∏ i, ∏ j, ComplexGammaShiftProduct R (d.l w i + d'.l w j) (d.z w i + d'.z w j) s
theorem cont_Wt (d : TotallyRealFunctoriality.Ba.InducedArchimedeanData k n) (d' : TotallyRealFunctoriality.Ba.InducedArchimedeanData k m) (R : ℕ) : Continuous (EvenShiftPolynomial d d' R) := by
  refine Continuous.mul ?_ ?_
  · exact continuous_finsetProd _ fun w _ => continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => continuous_realGammaShiftProduct _ _ _
  · exact continuous_finsetProd _ fun w _ => continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => continuous_complexGammaShiftProduct _ _ _
theorem eqM_gP_shift_two_mul (d : TotallyRealFunctoriality.Ba.InducedArchimedeanData k n) (d' : TotallyRealFunctoriality.Ba.InducedArchimedeanData k m) (R : ℕ) :
    MeromorphicEq (TotallyRealFunctoriality.gP d.e d.u d.l d.z d'.e d'.u d'.l d'.z)
      fun s => TotallyRealFunctoriality.gP d.e d.u d.l d.z d'.e d'.u d'.l d'.z (s + 2 * R) * EvenShiftPolynomial d d' R s := by
  have hR : MeromorphicEq (fun s => ∏ w, ∏ i, ∏ j, gR (d.e w i + d'.e w j) (d.u w i + d'.u w j) s)
      fun s => ∏ w, ∏ i, ∏ j, (gR (d.e w i + d'.e w j) (d.u w i + d'.u w j) (s + 2 * R) *
        RealGammaShiftProduct R (d.e w i + d'.e w j) (d.u w i + d'.u w j) s) :=
    MeromorphicEq.prod _ fun w _ => MeromorphicEq.prod _ fun i _ => MeromorphicEq.prod _ fun j _ => realGammaFactor_iterated_shift R _ _
  have hC : MeromorphicEq (fun s => ∏ w, ∏ i, ∏ j, gC (d.l w i + d'.l w j) (d.z w i + d'.z w j) s)
      fun s => ∏ w, ∏ i, ∏ j, (gC (d.l w i + d'.l w j) (d.z w i + d'.z w j) (s + 2 * R) *
        ComplexGammaShiftProduct R (d.l w i + d'.l w j) (d.z w i + d'.z w j) s) :=
    MeromorphicEq.prod _ fun w _ => MeromorphicEq.prod _ fun i _ => MeromorphicEq.prod _ fun j _ => complexGammaFactor_iterated_shift R _ _
  refine (hR.mul hC).trans (MeromorphicEq.of_eq fun s => ?_)
  simp only [TotallyRealFunctoriality.gP, EvenShiftPolynomial, Finset.prod_mul_distrib]
  ring
end
end CyclicBaseChange.ArchimedeanEvenShift
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.ArchimedeanEvenShift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem tb (R : ℕ) (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t) :
    ((3 * (R : ℝ) + 2 + 2 * (a + b)) * t) ^ (4 * R) ≤ (((3 + a) * (3 + b)) ^ (3 * R + 3) * t) ^ (4 * R) := by
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (D_le R a b ha hb) (by linarith)) _
theorem tb1 (R : ℕ) (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 ≤ t) :
    1 ≤ (((3 + a) * (3 + b)) ^ (3 * R + 3) * t) ^ (4 * R) := by
  have h9 : 1 ≤ (3 + a) * (3 + b) := by nlinarith
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h9) ht)
theorem Wt_le (d : TotallyRealFunctoriality.Ba.InducedArchimedeanData k n) (d' : TotallyRealFunctoriality.Ba.InducedArchimedeanData k m) (R N : ℕ) (hn : n ≤ N) (hm : m ≤ N) (μ : (k →+* ℂ) → ℝ) (h0 : ∀ τ, 0 ≤ μ τ)
    (hu : ∀ (w : RP k) i, ‖d.u w i‖ ≤ μ w.1.embedding) (hu' : ∀ (w : RP k) i, ‖d'.u w i‖ ≤ μ w.1.embedding)
    (hz : ∀ (w : CP k) i, ‖d.z w i‖ + ((d.l w i).natAbs : ℝ) / 2 ≤ μ w.1.embedding + μ (conjugation₂ w.1.embedding))
    (hz' : ∀ (w : CP k) i, ‖d'.z w i‖ + ((d'.l w i).natAbs : ℝ) / 2 ≤ μ w.1.embedding + μ (conjugation₂ w.1.embedding))
    (s : ℂ) (hs : |s.re| ≤ R + 1) :
    ‖EvenShiftPolynomial d d' R s‖ ≤ (∏ τ, (3 + μ τ)) ^ (4 * (3 * R + 3) * (4 * R * N ^ 2)) *
      (1 + |s.im|) ^ (4 * (3 * R + 3) * (4 * R * N ^ 2) * Module.finrank ℚ k) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + |s.im| := ⟨_, rfl⟩
  rw [← hT]
  have hT1 : 1 ≤ T := by rw [hT]; exact le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X : (k →+* ℂ) → ℝ, X = fun τ => 3 + μ τ := ⟨_, rfl⟩
  have hXe : ∀ τ, 3 + μ τ = X τ := fun τ => by rw [hX]
  simp only [hXe]
  have hX1 : ∀ τ, 1 ≤ X τ := fun τ => by rw [← hXe]; linarith [h0 τ]
  obtain ⟨Pn, hPn⟩ : ∃ Pn, Pn = ∏ τ, X τ := ⟨_, rfl⟩
  rw [← hPn]
  have hP1 : 1 ≤ Pn := by
    rw [hPn]
    calc (1 : ℝ) = ∏ τ : k →+* ℂ, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun τ _ => hX1 τ
  obtain ⟨A', hA'⟩ : ∃ A', A' = 3 * R + 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * R * N ^ 2 := ⟨_, rfl⟩
  rw [← hA', ← hK]
  have r1 : ∀ w : RP k, ‖∏ i, ∏ j, RealGammaShiftProduct R (d.e w i + d'.e w j) (d.u w i + d'.u w j) s‖ ≤
      ((X w.1.embedding * X w.1.embedding) ^ A' * T) ^ K := fun w => by
    have a0 := h0 w.1.embedding
    have := pair_le hn hm (fun i j => RealGammaShiftProduct R (d.e w i + d'.e w j) (d.u w i + d'.u w j) s)
      (((X w.1.embedding * X w.1.embedding) ^ A' * T) ^ (4 * R))
      (by simpa only [hXe, hA'] using tb1 R _ _ T a0 a0 hT1) fun i j => by
        have := norm_WR_le_pow R (d.e w i + d'.e w j) (d.u w i + d'.u w j) s (2 * (μ w.1.embedding + μ w.1.embedding)) (by positivity) hs
          (by linarith [norm_add_le (d.u w i) (d'.u w j), hu w i, hu' w j])
        rw [← hT] at this
        simpa only [hXe, hA'] using this.trans (tb R _ _ _ a0 a0 hT1)
    rwa [← pow_mul, ← hK] at this
  have c1 : ∀ w : CP k, ‖∏ i, ∏ j, ComplexGammaShiftProduct R (d.l w i + d'.l w j) (d.z w i + d'.z w j) s‖ ≤
      ((X w.1.embedding * X (conjugation₂ w.1.embedding)) ^ A' * T) ^ K := fun w => by
    have a0 := h0 w.1.embedding
    have b0 := h0 (conjugation₂ w.1.embedding)
    have := pair_le hn hm (fun i j => ComplexGammaShiftProduct R (d.l w i + d'.l w j) (d.z w i + d'.z w j) s)
      (((X w.1.embedding * X (conjugation₂ w.1.embedding)) ^ A' * T) ^ (4 * R))
      (by simpa only [hXe, hA'] using tb1 R _ _ T a0 b0 hT1) fun i j => by
        have hl : (((d.l w i + d'.l w j).natAbs : ℕ) : ℝ) ≤ (d.l w i).natAbs + (d'.l w j).natAbs := by
          exact_mod_cast Int.natAbs_add_le _ _
        have := norm_WC_le_pow R (d.l w i + d'.l w j) (d.z w i + d'.z w j) s (2 * (μ w.1.embedding + μ (conjugation₂ w.1.embedding))) (by positivity) hs
          (by linarith [norm_add_le (d.z w i) (d'.z w j), hz w i, hz' w j])
        rw [← hT] at this
        simpa only [hXe, hA'] using this.trans (tb R _ _ _ a0 b0 hT1)
    rwa [← pow_mul, ← hK] at this
  have hP0 : 0 ≤ ∏ τ, X τ := by rw [← hPn]; linarith
  have eR := emb_prod_le (fun w : RP k => w.1.embedding) inj_re X hX1
  have eC := emb_prod_le (fun w : CP k => w.1.embedding) inj_co X hX1
  have eJ := emb_prod_le (fun w : CP k => conjugation₂ w.1.embedding) injective_conj_embedding_complexPlace X hX1
  rw [← hPn] at eR eC eJ
  have r3 := places_le (fun w : RP k => X w.1.embedding * X w.1.embedding) (Pn ^ 2) T A' K
    (fun w => one_le_mul_of_one_le_of_one_le (hX1 _) (hX1 _)) hT1 (by
      rw [Finset.prod_mul_distrib, sq]
      exact mul_le_mul eR eR (Finset.prod_nonneg fun w _ => by linarith [hX1 w.1.embedding]) (by linarith))
  have c3 := places_le (fun w : CP k => X w.1.embedding * X (conjugation₂ w.1.embedding)) (Pn ^ 2) T A' K
    (fun w => one_le_mul_of_one_le_of_one_le (hX1 _) (hX1 _)) hT1 (by
      rw [Finset.prod_mul_distrib, sq]
      exact mul_le_mul eC eJ (Finset.prod_nonneg fun w _ => by linarith [hX1 (conjugation₂ w.1.embedding)]) (by linarith))
  have r4 : ‖∏ w : RP k, ∏ i, ∏ j, RealGammaShiftProduct R (d.e w i + d'.e w j) (d.u w i + d'.u w j) s‖ ≤
      (Pn ^ 2) ^ (A' * K) * T ^ (K * Fintype.card (RP k)) := by
    refine le_trans ?_ r3
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => r1 w
  have c4 : ‖∏ w : CP k, ∏ i, ∏ j, ComplexGammaShiftProduct R (d.l w i + d'.l w j) (d.z w i + d'.z w j) s‖ ≤
      (Pn ^ 2) ^ (A' * K) * T ^ (K * Fintype.card (CP k)) := by
    refine le_trans ?_ c3
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => c1 w
  have hT0 : 0 ≤ T := by linarith
  have hPp : 0 ≤ Pn := by linarith
  have hc : K * (Fintype.card (RP k) + Fintype.card (CP k)) ≤ 4 * A' * K * Module.finrank ℚ k := by
    have h1 : K * (Fintype.card (RP k) + Fintype.card (CP k)) ≤ K * Module.finrank ℚ k := Nat.mul_le_mul_left _ card_le
    have h2 : 1 ≤ 4 * A' := by omega
    rw [mul_assoc]
    exact h1.trans (Nat.le_mul_of_pos_left _ h2)
  rw [EvenShiftPolynomial, norm_mul]
  calc _ ≤ ((Pn ^ 2) ^ (A' * K) * T ^ (K * Fintype.card (RP k))) * ((Pn ^ 2) ^ (A' * K) * T ^ (K * Fintype.card (CP k))) :=
        mul_le_mul r4 c4 (norm_nonneg _) (by positivity)
    _ = Pn ^ (4 * A' * K) * T ^ (K * (Fintype.card (RP k) + Fintype.card (CP k))) := by
        rw [← pow_mul, mul_mul_mul_comm, ← pow_add, ← pow_add]
        congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 hc) (by positivity)
end CyclicBaseChange.ArchimedeanEvenShift
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
theorem arR (I : AutomorphicTensorProduct.In) (M : TotallyRealFunctoriality.MbX) : ArR := by
  intro N R
  refine ⟨4 * (3 * R + 3) * (4 * R * N ^ 2), ?_⟩
  intro k _ a b μ ua ub ra rb h0 hμ
  obtain ⟨x, y, h⟩ := I.fe k _ _ a.f b.f a.2 b.2 ua ub
  have g := h _ _ ua ub (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨da, iA, uA, zA⟩ := ArchimedeanEvenShift.data_inf a μ fun τ z hz => hμ τ z (Multiset.mem_add.2 (.inl hz))
  obtain ⟨db, iB, uB, zB⟩ := ArchimedeanEvenShift.data_inf b μ fun τ z hz => hμ τ z (Multiset.mem_add.2 (.inr hz))
  have mb : MeromorphicEq (fun s => x s / y s) _ := M k _ _ a.f b.f _ _ _ _ _ _ _ _ x y a.2 b.2 ua ub iA iB g
  refine ⟨x, y, ArchimedeanEvenShift.EvenShiftPolynomial da db R, g, ArchimedeanEvenShift.cont_Wt _ _ _, ?_, fun s hs => ArchimedeanEvenShift.Wt_le da db R N ra rb μ h0 uA uB zA zB s hs⟩
  have s1 := (mb.shift (2 * R)).mul (MeromorphicEq.rfl (f := ArchimedeanEvenShift.EvenShiftPolynomial da db R))
  exact mb.trans ((ArchimedeanEvenShift.eqM_gP_shift_two_mul da db R).trans s1.symm)
end CyclicBaseChange.L
end
end
