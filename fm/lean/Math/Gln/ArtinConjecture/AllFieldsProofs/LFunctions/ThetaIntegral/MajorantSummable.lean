import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.SignedFundamentalDomain
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.ConeChangeOfVariables
set_option autoImplicit false
noncomputable section
open Matrix NumberField Filter Topology MeasureTheory
open NumberField.ComplexEmbedding (conjugate)
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
open scoped Classical
namespace ArtinAllFieldsLemmas.ThetaDirichletSeries
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
variable {K : Type} [Field K] [NumberField K]

theorem countable_numberField_units : Countable Kˣ := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance
  exact Function.Injective.countable Units.val_injective

theorem cpow_prod {α : Type} (T : Finset α) (b : α → ℝ) (hb : ∀ j, 0 ≤ b j) (z : ℂ) :
    ∏ j ∈ T, (b j : ℂ) ^ z = ((∏ j ∈ T, b j : ℝ) : ℂ) ^ z := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hb a) (Finset.prod_nonneg fun j _ => hb j)]

theorem prod_embeddingIndex_eq_prod {M : Type} [CommMonoid M] (Φ : Finset (K →+* ℂ)) (f : (K →+* ℂ) → M) :
    ∏ j : GaussianIndexRankOne Φ, f j.1.1 = ∏ σ ∈ Φ, f σ := by
  simp only [Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one, pow_one]
  exact Finset.prod_coe_sort Φ f

def squaredAbsValues (Φ : Finset (K →+* ℂ)) : Kˣ →* (GaussianIndexRankOne Φ → ℝ) where
  toFun l j := ‖(j.1.1 : K →+* ℂ) (l : K)‖ ^ 2
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_pow]

theorem squaredAbsValues_pos (Φ : Finset (K →+* ℂ)) (l : Kˣ) (j : GaussianIndexRankOne Φ) : 0 < squaredAbsValues Φ l j := by
  have : (j.1.1 : K →+* ℂ) (l : K) ≠ 0 := (map_ne_zero _).2 l.ne_zero
  show 0 < ‖(j.1.1 : K →+* ℂ) (l : K)‖ ^ 2
  positivity

variable [Algebra E K]

theorem conj_iff (hstd : Std ι E ιE) (σ : K →+* ℂ) : conjugate σ ∈ Φ E ιE K ↔ σ ∉ Φ E ιE K := by
  have ne : conjugate ιE ≠ ιE := by
    have := hstd.imag
    exact fun e => (InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk ιE)))
      (ComplexEmbedding.isReal_iff.2 e)
  have c2 : Fintype.card (E →+* ℂ) = 2 := by rw [Embeddings.card, hstd.quad]
  have two : ∀ τ : E →+* ℂ, τ = ιE ∨ τ = conjugate ιE := fun τ => by
    by_contra h
    push Not at h
    have h3 : ({τ, ιE, conjugate ιE} : Finset (E →+* ℂ)).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, h.1, h.2, ne.symm, rfl⟩
    have := Finset.card_le_univ ({τ, ιE, conjugate ιE} : Finset (E →+* ℂ))
    omega
  have e : (conjugate σ).comp (algebraMap E K) = conjugate (σ.comp (algebraMap E K)) := RingHom.ext fun x => rfl
  simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, e]
  rcases two (σ.comp (algebraMap E K)) with h | h <;> rw [h]
  · simpa using ne
  · simp [ne, star_star]

theorem prod_pairs {M : Type} [CommMonoid M] (hstd : Std ι E ιE) (f : (K →+* ℂ) → M) :
    ∏ σ, f σ = ∏ σ ∈ Φ E ιE K, (f σ * f (conjugate σ)) := by
  rw [← Finset.prod_mul_prod_compl (Φ E ιE K), Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_nbij' conjugate conjugate (fun σ h => ?_) (fun σ h => ?_) (fun σ _ => ?_) (fun σ _ => ?_) (fun σ _ => ?_)
  · exact (conj_iff hstd σ).2 (Finset.mem_compl.1 h)
  · rw [Finset.mem_compl]; exact fun h' => (conj_iff hstd σ).1 h' h
  all_goals simp [ComplexEmbedding.involutive_conjugate K σ]

theorem norm_eq_prod_squaredAbsValues (hstd : Std ι E ιE) (l : Kˣ) :
    ((Algebra.norm ℚ (l : K) : ℚ) : ℂ) = ((∏ j, squaredAbsValues (Φ E ιE K) l j : ℝ) : ℂ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x := (l : K))
  rw [eq_ratCast] at h
  rw [h, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => σ (l : K)) _ (fun σ => rfl),
    prod_pairs hstd, Complex.ofReal_prod]
  refine Eq.trans ?_ (prod_embeddingIndex_eq_prod (Φ E ιE K) fun σ => ((‖σ (l : K)‖ ^ 2 : ℝ) : ℂ)).symm
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_abs (hstd : Std ι E ιE) (l : Kˣ) (s : ℂ) :
    (((|Algebra.norm ℚ (l : K)| : ℚ) : ℂ)) ^ s = ∏ j, (squaredAbsValues (Φ E ιE K) l j : ℂ) ^ s := by
  have h := norm_eq_prod_squaredAbsValues hstd l
  have h' : ((Algebra.norm ℚ (l : K) : ℚ) : ℝ) = ∏ j, squaredAbsValues (Φ E ιE K) l j := by exact_mod_cast h
  have pos : 0 ≤ Algebra.norm ℚ (l : K) := by
    exact_mod_cast (h' ▸ Finset.prod_nonneg fun j _ => (squaredAbsValues_pos _ l j).le : (0 : ℝ) ≤ ((Algebra.norm ℚ (l : K) : ℚ) : ℝ))
  rw [cpow_prod _ _ (fun j => (squaredAbsValues_pos _ l j).le), abs_of_nonneg pos, h]

theorem prod_squaredAbsValues_eq_one_of_unit (hstd : Std ι E ιE) {n : ℕ} (u : Fin n → Kˣ) (hu : ∀ i, ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) = (u i : K))
    (γ : Kˣ) (hγ : γ ∈ Subgroup.closure (Set.range u)) : ∏ j, squaredAbsValues (Φ E ιE K) γ j = 1 := by
  let r : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have le : Subgroup.closure (Set.range u) ≤ r.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := hu i
    exact ⟨v, Units.ext hv⟩
  obtain ⟨v, rfl⟩ := le hγ
  have h := norm_eq_prod_squaredAbsValues hstd (r v)
  have a : |Algebra.norm ℚ ((r v : Kˣ) : K)| = 1 := by
    have := (NumberField.isUnit_iff_norm (x := (v : 𝓞 K))).1 v.isUnit
    simpa [RingOfIntegers.coe_norm, r] using this
  have h' : ((Algebra.norm ℚ ((r v : Kˣ) : K) : ℚ) : ℝ) = ∏ j, squaredAbsValues (Φ E ιE K) (r v) j := by exact_mod_cast h
  have pos : 0 < ∏ j, squaredAbsValues (Φ E ιE K) (r v) j := Finset.prod_pos fun j _ => squaredAbsValues_pos _ _ j
  rw [← h'] at pos ⊢
  rw [abs_of_pos (by exact_mod_cast pos)] at a
  rw [a, Rat.cast_one]

theorem card_embeddingIndex_mul_two (hstd : Std ι E ιE) : Fintype.card (GaussianIndexRankOne (Φ E ιE K)) * 2 = Module.finrank ℚ K := by
  rw [← Embeddings.card K ℂ]
  have h : (Φ E ιE K)ᶜ.card = (Φ E ιE K).card :=
    Finset.card_nbij' conjugate conjugate (fun σ h => (conj_iff hstd σ).2 (Finset.mem_compl.1 h))
      (fun σ h => Finset.mem_compl.2 fun h' => (conj_iff hstd σ).1 h' h)
      (fun σ _ => ComplexEmbedding.involutive_conjugate K σ) (fun σ _ => ComplexEmbedding.involutive_conjugate K σ)
  have := Finset.card_add_card_compl (Φ E ιE K)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  omega

theorem one_bound (hstd : Std ι E ιE) (k : (K →+* ℂ) → ℤ)
    (hk : ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0)) (s : ℂ) (l : Kˣ) (j0 : GaussianIndexRankOne (Φ E ιE K))
    (hj0 : ∀ i, squaredAbsValues (Φ E ιE K) l i ≤ squaredAbsValues (Φ E ιE K) l j0) :
    (∀ σ : K →+* ℂ, ‖σ (l : K)‖ ≤ ‖(j0.1.1 : K →+* ℂ) (l : K)‖) ∧
    ‖∏ σ, σ (l : K) ^ (-k σ)‖ * ∏ j, squaredAbsValues (Φ E ιE K) l j ^ k j.1.1 * squaredAbsValues (Φ E ιE K) l j0 ^ (-(s.re + k j.1.1)) ≤
      ‖(j0.1.1 : K →+* ℂ) (l : K)‖ ^ (((∑ σ, if σ ∈ Φ E ιE K then k σ else -k σ : ℤ) : ℝ) -
        2 * (Fintype.card (GaussianIndexRankOne (Φ E ιE K)) * s.re + ((∑ j : GaussianIndexRankOne (Φ E ιE K), k j.1.1 : ℤ) : ℝ))) := by
  let ΦK := Φ E ιE K
  let e : (K →+* ℂ) → ℤ := fun σ => if σ ∈ ΦK then k σ else -k σ
  have e0 : ∀ σ, 0 ≤ e σ := fun σ => by
    simp only [e]; split_ifs with h <;> [linarith [(hk σ).1 h]; linarith [(hk σ).2 h]]
  let A : ℤ := ∑ σ, e σ
  let d : ℝ := Fintype.card (GaussianIndexRankOne ΦK)
  let kS : ℤ := ∑ j : GaussianIndexRankOne ΦK, k j.1.1
  change _ ∧ _ ≤ _ ^ ((A : ℝ) - 2 * (d * s.re + kS))
  let X := squaredAbsValues ΦK l j0
  let M := ‖(j0.1.1 : K →+* ℂ) (l : K)‖
  have M0 : 0 < M := norm_pos_iff.2 ((map_ne_zero _).2 l.ne_zero)
  have Xe : X = M ^ 2 := rfl
  have le : ∀ σ : K →+* ℂ, ‖σ (l : K)‖ ≤ M := fun σ => by
    by_cases h : σ ∈ ΦK
    · exact pow_le_pow_iff_left₀ (norm_nonneg _) M0.le two_ne_zero |>.1 (hj0 (⟨σ, h⟩, 0, 0))
    · have := pow_le_pow_iff_left₀ (norm_nonneg _) M0.le two_ne_zero |>.1 (hj0 (⟨conjugate σ, (conj_iff hstd σ).2 h⟩, 0, 0))
      simpa [ComplexEmbedding.conjugate_coe_eq] using this
  have pos : ∀ σ : K →+* ℂ, 0 < ‖σ (l : K)‖ := fun σ => norm_pos_iff.2 ((map_ne_zero σ).2 l.ne_zero)
  have split1 : ‖∏ σ, σ (l : K) ^ (-k σ)‖ * ∏ j, squaredAbsValues ΦK l j ^ k j.1.1 =
      ∏ σ, ‖σ (l : K)‖ ^ (if σ ∈ ΦK then k σ else -k σ) := by
    refine (congrArg _ (prod_embeddingIndex_eq_prod ΦK fun σ => (‖σ (l : K)‖ ^ 2) ^ k σ)).trans ?_
    rw [norm_prod, ← Finset.prod_mul_prod_compl ΦK, ← Finset.prod_mul_prod_compl ΦK (fun σ => _ ^ (ite _ _ _)),
      mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun σ h => ?_
      rw [if_pos h, norm_zpow, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ (pos σ).ne']; ring_nf
    · refine Finset.prod_congr rfl fun σ h => ?_
      rw [if_neg (Finset.mem_compl.1 h), norm_zpow]
  have bd : ‖∏ σ, σ (l : K) ^ (-k σ)‖ * ∏ j, squaredAbsValues ΦK l j ^ k j.1.1 ≤ M ^ (A : ℝ) := by
    rw [split1, Real.rpow_intCast]
    calc ∏ σ, ‖σ (l : K)‖ ^ e σ ≤ ∏ σ : K →+* ℂ, M ^ e σ :=
          Finset.prod_le_prod₀ (fun σ _ => zpow_nonneg (norm_nonneg _) _) fun σ _ => zpow_le_zpow_left₀ (e0 σ) (norm_nonneg _) (le σ)
      _ = M ^ A := by
        simp only [A]
        induction (Finset.univ : Finset (K →+* ℂ)) using Finset.induction_on with
        | empty => simp
        | insert b T hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, zpow_add₀ M0.ne', ih]
  have pX : ∏ j : GaussianIndexRankOne ΦK, X ^ (-(s.re + k j.1.1)) = M ^ (-2 * (d * s.re + kS)) := by
    rw [← Real.rpow_sum_of_pos (squaredAbsValues_pos ΦK l j0)]
    show X ^ _ = _
    rw [Xe, ← Real.rpow_natCast, ← Real.rpow_mul M0.le]
    congr 1
    simp only [d, kS, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨le, ?_⟩
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  calc _ ≤ M ^ (A : ℝ) * ∏ j : GaussianIndexRankOne ΦK, X ^ (-(s.re + k j.1.1)) :=
        mul_le_mul_of_nonneg_right bd (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (squaredAbsValues_pos _ _ _).le _)
    _ = _ := by rw [pX, ← Real.rpow_add M0]; congr 1; ring

set_option maxHeartbeats 800000 in
theorem majorant (hstd : Std ι E ιE) [Nonempty (GaussianIndexRankOne (Φ E ιE K))] (k : (K →+* ℂ) → ℤ)
    (hk : ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0)) (a : K) (ha : a ≠ 0) (B : ℝ) (φ : Kˣ → ℂ)
    (hB : ∀ l, ‖φ l‖ ≤ B) (hφ : ∀ l, φ l ≠ 0 → ∃ c : 𝓞 K, (c : K) = a * l) :
    ∃ N₀ : ℝ, ∀ s : ℂ, N₀ < s.re → ∃ j0 : Kˣ → GaussianIndexRankOne (Φ E ιE K),
      Summable fun l : Kˣ => ‖φ l * ∏ σ, σ (l : K) ^ (-k σ)‖ *
        ∏ j, squaredAbsValues (Φ E ιE K) l j ^ k j.1.1 * squaredAbsValues (Φ E ιE K) l (j0 l) ^ (-(s.re + k j.1.1)) := by
  let ΦK := Φ E ιE K
  have ex : ∀ l : Kˣ, ∃ j, ∀ i, squaredAbsValues ΦK l i ≤ squaredAbsValues ΦK l j := fun l => Finite.exists_max _
  choose j0 hj0 using ex
  let e : (K →+* ℂ) → ℤ := fun σ => if σ ∈ ΦK then k σ else -k σ
  have e0 : ∀ σ, 0 ≤ e σ := fun σ => by
    simp only [e]; split_ifs with h <;> [linarith [(hk σ).1 h]; linarith [(hk σ).2 h]]
  let A : ℤ := ∑ σ, e σ
  let d : ℝ := Fintype.card (GaussianIndexRankOne ΦK)
  have d0 : 0 < d := by simp only [d]; exact_mod_cast Fintype.card_pos
  let L := mixedEmbedding.integerLattice K
  let kS : ℤ := ∑ j : GaussianIndexRankOne ΦK, k j.1.1
  refine ⟨max 0 (((Module.finrank ℤ L : ℝ) + |(A : ℝ)| + 2 * |(kS : ℝ)| + 1) / (2 * d)), fun s hs => ⟨j0, ?_⟩⟩
  let Ex : ℝ := A - 2 * (d * s.re + kS)
  have hEx : Ex < -(Module.finrank ℤ L : ℝ) ∧ Ex < 0 := by
    have h := (le_max_right _ _).trans_lt hs
    rw [div_lt_iff₀ (by positivity)] at h
    have := neg_abs_le (kS : ℝ)
    have := le_abs_self (A : ℝ)
    have : (0 : ℝ) ≤ Module.finrank ℤ L := Nat.cast_nonneg _
    constructor <;> simp only [Ex] <;> linarith
  let S : Set Kˣ := {l | φ l ≠ 0}
  let Z : S → L := fun l => ⟨mixedEmbedding K (a * (l.1 : K)), by
    obtain ⟨c, hc⟩ := hφ _ l.2; exact ⟨c, by rw [← hc]; rfl⟩⟩
  have Zi : Function.Injective Z := fun l l' h => Subtype.ext (Units.ext (mul_left_cancel₀ ha
    (mixedEmbedding_injective K (congrArg Subtype.val h))))
  let m : ℝ := ∑ σ : K →+* ℂ, ‖σ a‖
  have m0 : 0 < m := Finset.sum_pos (fun σ _ => norm_pos_iff.2 ((map_ne_zero σ).2 ha)) Finset.univ_nonempty
  have sum0 : Summable fun l : S => |B| * m ^ (-Ex) * ‖Z l‖ ^ Ex :=
    ((ZLattice.summable_norm_rpow L Ex hEx.1).comp_injective Zi).mul_left (|B| * m ^ (-Ex))
  have hsub : Summable fun l : S => ‖φ l.1 * ∏ σ, σ (l.1 : K) ^ (-k σ)‖ *
      ∏ j, squaredAbsValues ΦK l.1 j ^ k j.1.1 * squaredAbsValues ΦK l.1 (j0 l.1) ^ (-(s.re + k j.1.1)) := by
    refine .of_nonneg_of_le (fun l => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ =>
      mul_nonneg (zpow_nonneg (squaredAbsValues_pos _ _ _).le _) (Real.rpow_nonneg (squaredAbsValues_pos _ _ _).le _))) (fun l => ?_) sum0
    obtain ⟨le, hb⟩ := one_bound hstd k hk s l.1 (j0 l.1) (hj0 l.1)
    let M := ‖((j0 l.1).1.1 : K →+* ℂ) (l.1 : K)‖
    change _ ≤ M ^ Ex at hb
    have hZ : ‖Z l‖ ≤ m * M := by
      show ‖mixedEmbedding K (a * (l.1 : K))‖ ≤ _
      rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
      refine Finset.sup'_le _ _ fun w _ => ?_
      rw [mixedEmbedding.normAtPlace_apply, ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]
      exact mul_le_mul (Finset.single_le_sum (f := fun σ : K →+* ℂ => ‖σ a‖) (fun σ _ => norm_nonneg _) (Finset.mem_univ _))
        (le _) (norm_nonneg _) m0.le
    have Z0 : 0 < ‖Z l‖ := by
      show 0 < ‖mixedEmbedding K (a * (l.1 : K))‖
      exact norm_pos_iff.2 ((map_ne_zero_iff _ (mixedEmbedding_injective K)).2 (mul_ne_zero ha l.1.ne_zero))
    have key : M ^ Ex ≤ m ^ (-Ex) * ‖Z l‖ ^ Ex := by
      refine (Real.rpow_le_rpow_of_nonpos (div_pos Z0 m0) (show ‖Z l‖ / m ≤ M from (div_le_iff₀ m0).2 (by linarith)) hEx.2.le).trans ?_
      rw [Real.div_rpow Z0.le m0.le, Real.rpow_neg m0.le, div_eq_inv_mul]
    calc _ = ‖φ l.1‖ * (‖∏ σ, σ (l.1 : K) ^ (-k σ)‖ * ∏ j, squaredAbsValues ΦK l.1 j ^ k j.1.1 * squaredAbsValues ΦK l.1 (j0 l.1) ^ (-(s.re + k j.1.1))) := by
          rw [norm_mul, mul_assoc]
      _ ≤ |B| * (m ^ (-Ex) * ‖Z l‖ ^ Ex) := mul_le_mul ((hB l.1).trans (le_abs_self B)) (hb.trans key)
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ =>
            mul_nonneg (zpow_nonneg (squaredAbsValues_pos ΦK l.1 j).le _) (Real.rpow_nonneg (squaredAbsValues_pos ΦK l.1 (j0 l.1)).le _))) (abs_nonneg B)
      _ = _ := (mul_assoc _ _ _).symm
  let F : Kˣ → ℝ := fun l => ‖φ l * ∏ σ, σ (l : K) ^ (-k σ)‖ *
    ∏ j, squaredAbsValues ΦK l j ^ k j.1.1 * squaredAbsValues ΦK l (j0 l) ^ (-(s.re + k j.1.1))
  have hF : S.indicator F = F := Set.indicator_eq_self.2 fun l hl hz => hl (by simp [F, hz])
  change Summable F
  rw [← hF]
  exact (summable_subtype_iff_indicator (s := S) (f := F)).1 hsub

end ArtinAllFieldsLemmas.ThetaDirichletSeries
