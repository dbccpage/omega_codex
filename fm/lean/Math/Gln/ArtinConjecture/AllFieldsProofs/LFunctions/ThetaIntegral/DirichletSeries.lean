import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.SignedFundamentalDomain
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.FourierTransformBound
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.GammaUnfolding
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.MajorantSummable
set_option autoImplicit false
noncomputable section
open Matrix NumberField Filter Topology MeasureTheory
open scoped Classical
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
namespace ArtinAllFieldsLemmas.ThetaDirichletSeries
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
variable {K : Type} [Field K] [NumberField K] [Algebra E K]

theorem exists_unit_glOne_eq (g : GL (Fin 1) K) : ∃ l : Kˣ, gl1 l = g := by
  refine ⟨Matrix.GeneralLinearGroup.det g, Units.ext ?_⟩
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [gl1, Matrix.det_fin_one]

theorem map_glOne_entry (σ : K →+* ℂ) (l : Kˣ) : (gl1 l).val.map σ 0 0 = σ (l : K) := by simp [gl1]

theorem unfolding' {J : Type} [Fintype J] [Nonempty J] [dJ : DecidableEq J] {G : Type} [CommGroup G] [Countable G] (Γ : Subgroup G)
    {P : Type} [fP : Fintype P] (V : P → Matrix J J ℝ)
    (sg : P → ℤ) (hV : ∀ π i j, 0 < V π i j) (x : G →* (J → ℝ)) (hx : ∀ g j, 0 < x g j)
    (hΓ : ∀ γ ∈ Γ, ∏ j, x γ j = 1) (ε : ℤ) (hε : ε ≠ 0)
    (dom : ∀ᵐ h : J → ℝ, (∀ i, 0 < h i) → ∑ᶠ γ : Γ, ∑ π, sg π * (SignType.sign (V π).det : ℤ) *
        (if ∃ t : J → ℝ, (∀ i, 0 < t i) ∧ (fun j => x (γ : G) j * h j) = ∑ i, t i • (V π) i then 1 else 0) = ε)
    (c : G → ℂ) (hc : ∀ l, ∀ γ ∈ Γ, c (l * γ) = c l) (s : ℂ) (k : J → ℤ) (hs : ∀ j, 0 < (s + k j).re)
    (j0 : G → J) (hsum : Summable fun l => ‖c l‖ * ∏ j, x l j ^ k j * x l (j0 l) ^ (-(s.re + k j))) :
    ∑ π, (sg π : ℂ) * ∫ t in {t : J → ℝ | ∀ i, 0 < t i},
        ((V π).det : ℂ) * ∑' l, c l * term s k (x l) (∑ i, t i • (V π) i) =
      (ε : ℂ) * (∏ j, Complex.Gamma (s + k j)) * ∑' q : G ⧸ Γ, c q.out * ∏ j, (x q.out j : ℂ) ^ (-s) := by
  obtain rfl : dJ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact unfolding Γ V sg hV x hx hΓ ε hε dom c hc s k hs j0 hsum

def coef (φ : GL (Fin 1) K → ℂ) (k : (K →+* ℂ) → ℤ) (l : Kˣ) : ℂ :=
  φ (gl1 l) * ∏ σ, σ (l : K) ^ (-k σ)

theorem eval_katzMonomialSymbol (k : (K →+* ℂ) → ℤ) (σ : K →+* ℂ) (M : ArtinSoluble.X.Katz.SquareMatrix₂ 1 ℂ) :
    ArtinSoluble.X.Katz.ev (.id ℂ) M (katzMonomialSymbol E ιE K k σ) = M 0 0 ^ degOf E ιE K k σ := by
  simp [ArtinSoluble.X.Katz.ev, katzMonomialSymbol]

theorem fraction_value_eq_mul_prod (k : (K →+* ℂ) → ℤ) (hk : ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0))
    (φ : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ) (l : Kˣ) (w : (K →+* ℂ) → ℂ) :
    ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) φ (katzMonomialSymbol E ιE K k) (gl1 l) (fun σ => .of fun _ _ => w σ) =
      φ (ArtinGalois.Z.iK K 1 (gl1 l)).val * ((∏ σ ∈ Φ E ιE K, w σ ^ (k σ - 1)) * ∏ σ ∈ (Φ E ιE K)ᶜ, σ (l : K) ^ (-k σ)) := by
  unfold ArtinSoluble.X.Katz.polynomialWeightFraction
  rw [← Finset.prod_mul_prod_compl (Φ E ιE K)]
  congr 2
  · refine Finset.prod_congr rfl fun σ h => ?_
    rw [dif_pos h, eval_katzMonomialSymbol, degOf, if_pos h, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [(hk σ).1 h])]
    rfl
  · refine Finset.prod_congr rfl fun σ h => ?_
    rw [dif_neg (Finset.mem_compl.1 h), eval_katzMonomialSymbol, map_glOne_entry, degOf, if_neg (Finset.mem_compl.1 h), ← zpow_natCast,
      Int.toNat_of_nonneg (by linarith [(hk σ).2 (Finset.mem_compl.1 h)])]

theorem coef_inv (k : (K →+* ℂ) → ℤ) (hk : ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0))
    (φ : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ) (γ : Kˣ)
    (inv : ArtinSoluble.X.Katz.move 1 (gl1 γ) (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) φ (katzMonomialSymbol E ιE K k)) = ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) φ (katzMonomialSymbol E ιE K k))
    (l : Kˣ) : coef (fun g => φ (ArtinGalois.Z.iK K 1 g).val) k (l * γ) = coef (fun g => φ (ArtinGalois.Z.iK K 1 g).val) k l := by
  have h := congrFun (congrFun inv (gl1 l)) (fun σ => .of fun _ _ => 1)
  have e : (fun σ : Φ E ιE K => (gl1 γ)⁻¹.val.map σ.1 * (Matrix.of fun (_ _ : Fin 1) => (1 : ℂ)) * (1 : GL (Fin 1) K).val.map σ.1) =
      fun σ : Φ E ιE K => Matrix.of fun _ _ => (fun σ : K →+* ℂ => (σ (γ : K))⁻¹) σ := by
    funext σ
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, ← map_inv, gl1]
  unfold ArtinSoluble.X.Katz.move at h
  rw [show (1 : GL (Fin 1) K)⁻¹ * gl1 l * gl1 γ = gl1 (l * γ) by simp, one_mul (gl1 γ)⁻¹, e,
    fraction_value_eq_mul_prod k hk φ _ (fun σ => (σ (γ : K))⁻¹), fraction_value_eq_mul_prod k hk φ _ (fun _ => 1)] at h
  simp only [one_mul, ← map_inv, pow_one, _root_.one_zpow, Finset.prod_const_one] at h
  change (∏ σ ∈ Φ E ιE K, σ (gl1 γ⁻¹).val.det) * _ = _ at h
  have d : ∀ σ : K →+* ℂ, σ (gl1 γ⁻¹).val.det = (σ (γ : K))⁻¹ := fun σ => by simp [gl1, Matrix.det_fin_one, map_inv₀]
  simp only [d] at h
  let P0 := ∏ σ ∈ Φ E ιE K, σ (l : K) ^ (-k σ)
  have e2 : ∏ σ ∈ Φ E ιE K, σ ((l * γ : Kˣ) : K) ^ (-k σ) =
      P0 * ((∏ σ ∈ Φ E ιE K, (σ (γ : K))⁻¹) * ∏ σ ∈ Φ E ιE K, (σ (γ : K))⁻¹ ^ (k σ - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have : σ (γ : K) ≠ 0 := (map_ne_zero σ).2 γ.ne_zero
    rw [Units.val_mul, map_mul, mul_zpow, _root_.inv_zpow', ← _root_.zpow_neg_one (σ (γ : K)), ← zpow_add₀ this]
    ring_nf
  unfold coef
  rw [← Finset.prod_mul_prod_compl (Φ E ιE K), ← Finset.prod_mul_prod_compl (Φ E ιE K) (fun σ => σ (l : K) ^ (-k σ)), e2]
  linear_combination P0 * h

theorem metric_diag (Φ : Finset (K →+* ℂ)) (g : Kˣ) :
    ArtinSoluble.L.Op.metric (.refl _) Φ (1, gl1 g) = Matrix.diagonal fun j : GaussianIndexRankOne Φ => ((squaredAbsValues Φ g j : ℝ) : ℂ) := by
  ext ⟨σ, a, b⟩ ⟨σ', a', b'⟩
  obtain rfl := Subsingleton.elim a a'
  obtain rfl := Subsingleton.elim b b'
  by_cases h : σ = σ'
  · subst h
    simp [ArtinSoluble.L.Op.metric, Matrix.mul_apply, gl1, squaredAbsValues, Complex.mul_conj, Complex.normSq_eq_norm_sq, Subsingleton.elim a 0, Subsingleton.elim b 0]
  · simp [ArtinSoluble.L.Op.metric, h, Matrix.diagonal]

theorem gaussThetaIntegrandDetPow_eq [Nonempty (GaussianIndexRankOne (Φ E ιE K))] (k : (K →+* ℂ) → ℤ)
    (hk : ∀ σ, (σ ∈ Φ E ιE K → 1 ≤ k σ) ∧ (σ ∉ Φ E ιE K → k σ ≤ 0))
    (φ : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) → ℂ) {n : ℕ} (u : Fin n → Kˣ) (π : Equiv.Perm (Fin n)) (s : ℂ) :
    gaussThetaIntegrandDetPow (pr1 (stdList u π)) (ArtinSoluble.X.Katz.polynomialWeightFraction (Φ E ιE K) φ (katzMonomialSymbol E ιE K k)) s =
      ∫ t in {t : GaussianIndexRankOne (Φ E ιE K) → ℝ | ∀ i, 0 < t i}, ((coneVertexMatrix₂ (Φ E ιE K) u π).det : ℂ) *
        ∑' l, coef (fun g => φ (ArtinGalois.Z.iK K 1 g).val) k l *
          term s (fun j => k j.1.1) (squaredAbsValues (Φ E ιE K) l) (∑ i, t i • (coneVertexMatrix₂ (Φ E ιE K) u π) i) := by
  let ΦK := Φ E ιE K
  let V := coneVertexMatrix₂ ΦK u π
  have eH : (fun i => ArtinSoluble.L.Op.metric (.refl _) ΦK ((pr1 (stdList u π)).getD (Fintype.equivFin (GaussianIndexRankOne ΦK) i) 1)) =
      fun i => Matrix.diagonal fun j => ((V i j : ℝ) : ℂ) := by
    funext i
    have h1 : (1 : GL (Fin 1) K × GL (Fin 1) K) = (fun g => (1, gl1 g)) 1 := by simp [Prod.ext_iff]
    rw [pr1, h1, List.getD_map, metric_diag]
    rfl
  unfold gaussThetaIntegrandDetPow gaussS
  rw [eH]
  refine setIntegral_congr_fun pos_meas fun t ht => ?_
  let h : GaussianIndexRankOne ΦK → ℝ := ∑ i, t i • V i
  have hV : ∀ i j, 0 < V i j := fun i j => squaredAbsValues_pos ΦK _ j
  have h0 : ∀ j, 0 < h j := fun j => by
    simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_pos (fun i _ => mul_pos (ht i) (hV i j)) Finset.univ_nonempty
  have sH : ∑ i, (t i : ℂ) • Matrix.diagonal (fun j => ((V i j : ℝ) : ℂ)) = Matrix.diagonal fun j => (h j : ℂ) := by
    ext a b
    by_cases e : a = b
    · subst e; simp [Matrix.sum_apply, h]
    · simp [Matrix.sum_apply, Matrix.diagonal, e]
  beta_reduce
  unfold ArtinSoluble.Z.K.gaussAt ArtinSoluble.Z.K.herm
  rw [sH, Matrix.det_diagonal]
  let emb : Kˣ → GaussianIndexRankOne ΦK → ℂ := fun l j => (j.1.1 : K →+* ℂ) (l : K)
  have ei : Function.Injective emb := fun l l' e =>
    Units.ext ((Classical.arbitrary (GaussianIndexRankOne ΦK)).1.1.injective (congrFun e (Classical.arbitrary (GaussianIndexRankOne ΦK))))
  rw [← tsum_mul_left, ← tsum_mul_left]
  rw [← ei.tsum_eq]
  swap
  · intro z hz
    by_contra hr
    apply hz
    beta_reduce
    rw [finsum_eq_zero_of_forall_eq_zero fun l => ?_]
    · simp
    obtain ⟨l, rfl⟩ := exists_unit_glOne_eq l
    rw [finsum_eq_if, if_neg]
    intro e
    exact hr ⟨l, funext fun j => by rw [e j]; simp [emb, gl1, Subsingleton.elim j.2.1 0, Subsingleton.elim j.2.2 0]⟩
  refine tsum_congr fun l => ?_
  beta_reduce
  rw [finsum_eq_single _ (gl1 l) (fun g hg => ?_)]
  swap
  · obtain ⟨l', rfl⟩ := exists_unit_glOne_eq g
    rw [finsum_eq_if, if_neg]
    intro e
    refine hg (congrArg gl1 (ei (funext fun j => ?_)))
    rw [e j]; simp [emb, gl1, Subsingleton.elim j.2.1 0, Subsingleton.elim j.2.2 0]
  rw [finsum_eq_if, if_pos fun j => by simp [emb, gl1, Subsingleton.elim j.2.1 0, Subsingleton.elim j.2.2 0]]
  let cb : (K →+* ℂ) → ℂ := fun σ => starRingEnd ℂ (σ (l : K))
  let hh : (K →+* ℂ) → ℝ := fun σ => if m : σ ∈ ΦK then h (⟨σ, m⟩, 0, 0) else 1
  have hj : ∀ j : GaussianIndexRankOne ΦK, hh j.1.1 = h j := fun j => by
    obtain ⟨⟨σ, m⟩, a, b⟩ := j
    simp [hh, m, Subsingleton.elim a 0, Subsingleton.elim b 0]
  have eu : (fun σ : ΦK => Matrix.of fun (i j : Fin 1) => ((Matrix.diagonal fun j => (h j : ℂ)) *ᵥ star (emb l)) (σ, j, i)) =
      fun σ : ΦK => Matrix.of fun _ _ => (fun σ : K →+* ℂ => (hh σ : ℂ) * cb σ) σ := by
    funext σ
    ext i j
    simp only [Matrix.of_apply, Matrix.mulVec_diagonal]
    rw [← hj (σ, j, i)]
    rfl
  rw [eu, fraction_value_eq_mul_prod k hk φ l (fun σ => (hh σ : ℂ) * cb σ)]
  have ed : (Matrix.of fun i => (Matrix.diagonal fun j => ((V i j : ℝ) : ℂ)) *ᵥ star (emb l)).det =
      (∏ j : GaussianIndexRankOne ΦK, cb j.1.1) * (V.det : ℂ) := by
    refine Eq.trans ?_ ((Matrix.det_mul_row (fun j : GaussianIndexRankOne ΦK => cb j.1.1) (V.map Complex.ofRealHom)).trans ?_)
    · congr 1; ext i j; simp [Matrix.mulVec_diagonal, emb, cb, mul_comm]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have ee : Complex.exp (-(emb l ⬝ᵥ ((Matrix.diagonal fun j => (h j : ℂ)) *ᵥ star (emb l)))) =
      ∏ j : GaussianIndexRankOne ΦK, ((Real.exp (-(squaredAbsValues ΦK l j * h j)) : ℝ) : ℂ) := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.ofReal_exp]
    congr 1
    simp only [Matrix.mulVec_diagonal, emb, Pi.star_apply]
    rw [mul_left_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [squaredAbsValues, mul_comm]
  rw [ed, ee, ← Complex.ofReal_prod, ← cpow_prod _ _ (fun j => (h0 j).le)]
  have et : term s (fun j => k j.1.1) (squaredAbsValues ΦK l) h = ∏ j : GaussianIndexRankOne ΦK, ((fun σ : K →+* ℂ =>
      (σ (l : K) * cb σ) ^ k σ) j.1.1 * ((h j : ℂ) ^ (s + k j.1.1 - 1) * ((Real.exp (-(squaredAbsValues ΦK l j * h j)) : ℝ) : ℂ))) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [ker, h0 j, cb, squaredAbsValues, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [show ∑ i, t i • coneVertexMatrix₂ (Φ E ιE K) u π i = h from rfl, et]
  unfold coef
  rw [← Finset.prod_mul_prod_compl ΦK (fun σ => σ (l : K) ^ (-k σ)), ← prod_embeddingIndex_eq_prod ΦK (fun σ => σ (l : K) ^ (-k σ)),
    ← prod_embeddingIndex_eq_prod ΦK (fun σ => ((hh σ : ℂ) * cb σ) ^ (k σ - 1))]
  simp only [Finset.prod_mul_distrib]
  have one : ∀ j : GaussianIndexRankOne ΦK, ((hh j.1.1 : ℂ) * cb j.1.1) ^ (k j.1.1 - 1) * cb j.1.1 * (h j : ℂ) ^ s =
      (j.1.1 : K →+* ℂ) (l : K) ^ (-k j.1.1) * ((j.1.1 : K →+* ℂ) (l : K) * cb j.1.1) ^ k j.1.1 *
        (h j : ℂ) ^ (s + k j.1.1 - 1) := fun j => by
    have c0 : cb j.1.1 ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 l.ne_zero)
    have l0 : (j.1.1 : K →+* ℂ) (l : K) ≠ 0 := (map_ne_zero _).2 l.ne_zero
    have hn : (h j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 j).ne'
    rw [hj, mul_zpow, mul_zpow, ← mul_assoc (_ ^ (-k j.1.1)), ← zpow_add₀ l0, neg_add_cancel, zpow_zero, one_mul,
      add_sub_assoc, Complex.cpow_add _ _ hn, show ((k j.1.1 : ℂ) - 1) = ((k j.1.1 - 1 : ℤ) : ℂ) by push_cast; rfl,
      Complex.cpow_intCast, mul_assoc ((h j : ℂ) ^ (k j.1.1 - 1)), ← zpow_add_one₀ c0, sub_add_cancel]
    ring
  have key := Finset.prod_congr (rfl : (Finset.univ : Finset (GaussianIndexRankOne ΦK)) = _) fun j _ => one j
  simp only [Finset.prod_mul_distrib] at key
  linear_combination (V.det : ℂ) * φ (ArtinGalois.Z.iK K 1 (gl1 l)).val * (∏ σ ∈ ΦKᶜ, σ (l : K) ^ (-k σ)) *
    (∏ j : GaussianIndexRankOne ΦK, ((Real.exp (-(squaredAbsValues ΦK l j * h j)) : ℝ) : ℂ)) * key

end ArtinAllFieldsLemmas.ThetaDirichletSeries

open ArtinAllFieldsLemmas.ThetaDirichletSeries in
set_option maxHeartbeats 800000 in
theorem ArtinAllFieldsProofs.Z.X.headSteps2_holds : ArtinAllFieldsProofs.Z.X.HeadSteps2 := by
  unfold ArtinAllFieldsProofs.Z.X.HeadSteps2
  intro p _ ι E _ _ ιE hstd K _ _ _ n u ε hdom k h hh
  have := countable_numberField_units (K := K)
  let ΦK := Φ E ιE K
  have hd : Fintype.card (GaussianIndexRankOne (Φ E ιE K)) = n + 1 := by
    have := card_embeddingIndex_mul_two (K := K) hstd
    have := hh.top
    simp only [ArtinSoluble.L.Op.top] at this
    omega
  have : Nonempty (GaussianIndexRankOne (Φ E ιE K)) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨B, a, ha, hB⟩ := fourier_bounded_and_denominators_bounded (T := P ι E ιE K) hh.isLocalSchwartz₂
  let φ := ArtinSoluble.X.Katz.ft (P ι E ιE K) h
  have ei : ∀ l : Kˣ, (ArtinGalois.Z.iK K 1 (gl1 l)).val = Matrix.scalar (Fin 1) (algebraMap K (FiniteAdeles₆ K) (l : K)) := fun l => by
    ext i j
    simp [ArtinGalois.Z.iK, gl1, Subsingleton.elim i j]
  obtain ⟨N₀, hN⟩ := majorant hstd k hh.crit a ha B (fun l => φ (ArtinGalois.Z.iK K 1 (gl1 l)).val)
    (fun l => by rw [ei]; exact (hB _).1) (fun l hl => (hB _).2 (by rw [← ei]; exact hl))
  have hc : ∀ l, ∀ γ ∈ Subgroup.closure (Set.range u), coef (fun g => φ (ArtinGalois.Z.iK K 1 g).val) k (l * γ) =
      coef (fun g => φ (ArtinGalois.Z.iK K 1 g).val) k l := fun l γ hγ => coef_inv k hh.crit φ γ (hh.inv γ hγ) l
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (max N₀ 0))] with s hs
  obtain ⟨j0, hsum⟩ := hN s ((le_max_left _ _).trans_lt hs)
  have hs0 : 0 < s.re := (le_max_right _ _).trans_lt hs
  let c := coef (fun g => φ (ArtinGalois.Z.iK K 1 g).val) k
  have hsum' : Summable fun l => ‖c l‖ * ∏ j, squaredAbsValues (Φ E ιE K) l j ^ k j.1.1 *
      squaredAbsValues (Φ E ιE K) l (j0 l) ^ (-(s.re + k j.1.1)) := by
    refine hsum.congr fun l => ?_
    simp only [c, coef]
  have hdom' : ∀ᵐ h : GaussianIndexRankOne (Φ E ιE K) → ℝ, (∀ i, 0 < h i) →
      ∑ᶠ γ : Subgroup.closure (Set.range u), ∑ π, (Equiv.Perm.sign π : ℤ) * (SignType.sign (coneVertexMatrix₂ (Φ E ιE K) u π).det : ℤ) *
        (if ∃ t : GaussianIndexRankOne (Φ E ιE K) → ℝ, (∀ i, 0 < t i) ∧
            (fun j => squaredAbsValues (Φ E ιE K) (γ : Kˣ) j * h j) = ∑ i, t i • (coneVertexMatrix₂ (Φ E ιE K) u π) i then 1 else 0) = (ε : ℤ) := by
    unfold IsSignedDomain at hdom
    exact hdom
  have hpos : ∀ j : GaussianIndexRankOne (Φ E ιE K), 0 < (s + k j.1.1).re := fun j => by
    simp only [Complex.add_re, Complex.intCast_re]
    have : (1 : ℝ) ≤ k j.1.1 := by exact_mod_cast (hh.crit _).1 j.1.2
    linarith
  have main := unfolding' (J := GaussianIndexRankOne (Φ E ιE K)) (G := Kˣ) (P := Equiv.Perm (Fin n)) (Subgroup.closure (Set.range u))
    (fun π => coneVertexMatrix₂ (Φ E ιE K) u π)
    (fun π : Equiv.Perm (Fin n) => (Equiv.Perm.sign π : ℤ)) (fun π i j => squaredAbsValues_pos (Φ E ιE K) _ j) (squaredAbsValues (Φ E ιE K))
    (squaredAbsValues_pos (Φ E ιE K)) (prod_squaredAbsValues_eq_one_of_unit hstd u hh.units) (ε : ℤ) (Units.ne_zero ε) hdom'
    c hc s (fun j => k j.1.1) hpos j0 hsum'
  rw [prod_embeddingIndex_eq_prod (Φ E ιE K) (fun σ => Complex.Gamma (s + k σ))] at main
  refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun π _ => ?_) main) ?_
  · exact congrArg _ (gaussThetaIntegrandDetPow_eq k hh.crit φ u π s)
  · congr 1
    refine tsum_congr fun q => ?_
    rw [norm_abs hstd q.out (-s)]
    rfl
