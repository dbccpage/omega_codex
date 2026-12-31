import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
noncomputable section
open NumberField IsDedekindDomain Filter Topology
namespace ArtinSoluble.X.Katz.PadicPartialNorm
open Z.K
open scoped Classical
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

open Polynomial in
theorem denseRange : DenseRange ι := by
  refine dense_closure.1 ((UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).mono (Set.range_subset_iff.2 fun x => ?_))
  obtain ⟨f, m, e⟩ : IsIntegral ℚ_[p] (x : ℂ_[p]) := (Algebra.IsIntegral.isIntegral x).algebraMap
  generalize (x : ℂ_[p]) = x at e
  refine Metric.mem_closure_range_iff.2 fun r r0 => ?_
  by_contra! h
  have big (g : ℂ[X]) (m : g.Monic) : r ^ g.natDegree ≤ ‖g.eval₂ ι x‖ := by
    conv_rhs => rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic m]
    rw [(IsAlgClosed.splits g).natDegree_eq_card_roots]
    induction g.roots using Multiset.induction with
    | empty => simp
    | cons a s ih => simpa [pow_succ', dist_eq_norm] using mul_le_mul (h a) ih (by positivity) (by positivity)
  have all (n) (c : Fin n → ℚ_[p]) : r ^ n ≤ ‖x ^ n + ∑ i, algebraMap _ _ (c i) * x ^ i.1‖ := by
    refine (DenseRange.piMap fun _ : Fin n => Padic.denseRange_ratCast p).induction_on c (isClosed_le (by fun_prop) (by fun_prop)) fun c => ?_
    have d := degree_sum_fin_lt fun i => (c i : ℂ)
    have := big _ (monic_X_pow_add d)
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])] at this
    simpa [eval₂_finset_sum] using this
  rw [m.as_sum] at e
  exact (pow_pos r0 _).not_ge ((all f.natDegree (f.coeff ·)).trans (by simpa [eval₂_finset_sum, Finset.sum_range] using e))

theorem exists_round {r : ℝ} (r0 : 0 < r) : ∃ g : ℂ_[p] → ℂ, IsLocallyConstant g ∧ ∀ x, ‖x - ι (g x)‖ ≤ r :=
  ⟨fun x => Classical.epsilon (ι · ∈ Metric.ball x r), (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    eventually_of_mem (Metric.ball_mem_nhds x r0) fun y m => by rw [IsUltrametricDist.ball_eq_of_mem m],
    fun x => (mem_ball_iff_norm'.1 (Classical.epsilon_spec ((denseRange ι).mem_nhds (Metric.ball_mem_nhds x r0)))).le⟩

variable {ι} {k : Type} [Field k] [NumberField k] {Φ : Finset (k →+* ℂ)} {S T : Set (Pl k)}

theorem norm_eq {w : Pl k} {y : w.adicCompletion k} (h : y ≠ 0) : ∃ n : ℤ, ‖y‖ = (w.asIdeal.absNorm : ℝ) ^ n := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simpa)]; exact ⟨_, NNReal.coe_zpow _ _⟩

theorem unit_ne (z : (Af k)ˣ) (w) : z.val w ≠ 0 := left_ne_zero_of_mul_eq_one (b := z⁻¹.val w) (congrArg (fun a : Af k => a w) z.mul_inv)

variable (ab : ∀ σ w, Induces ι σ w → w ∈ S ∧ (σ ∈ Φ ↔ w ∈ T))
include ab

theorem prod_mem (z : Af k) : ∏ σ ∈ Φ, padicEmb ι σ z ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange := by
  refine Ad.denseRange_algebraMap.induction_on z ((algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range.preimage
    (continuous_finset_prod _ fun σ _ => Ad.continuous_padicEmb ι σ)) fun x => ?_
  have bij {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (i : F →+* ℂ_[p]) : Function.Bijective fun σ : k →+* F => i.comp σ :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ => (RingHom.cancel_left i.injective).1, by simp only [Embeddings.card]⟩
  obtain ⟨E, hE⟩ : ∃ E : (k →+* PadicAlgCl p) ≃ (k →+* ℂ), ∀ τ x, ι (E τ x) = algebraMap _ _ (τ x) :=
    ⟨(Equiv.ofBijective _ (bij (algebraMap _ _))).trans (Equiv.ofBijective _ (bij ι)).symm, fun τ => RingHom.congr_fun (Equiv.ofBijective_apply_symm_apply _ (bij ι) _)⟩
  obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (∏ τ with E τ ∈ Φ, τ x)).2 fun g => by
    rw [map_prod]
    refine Finset.prod_bijective (g : PadicAlgCl p →+* PadicAlgCl p).comp (Finite.injective_iff_bijective.1 fun _ _ => (RingHom.cancel_left g.injective).1) (fun τ => ?_) fun _ _ => rfl
    obtain ⟨w, h, -⟩ := Ad.existsUnique_induces ι (E τ)
    simp only [Finset.mem_filter_univ]
    refine (ab _ w h).2.trans (ab _ w fun x => ?_).2.symm
    rw [h x, hE, hE, norm_algebraMap', norm_algebraMap']
    exact iff_of_eq (congrArg (· < 1) (spectralNorm_eq_of_equiv g _))
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), e, map_prod]
  refine Finset.prod_equiv E (by simp) fun τ _ => ?_
  obtain ⟨w, h, -⟩ := Ad.existsUnique_induces ι (E τ)
  obtain ⟨e, -, a, -, b⟩ := Ad.padicEmb_spec h
  rw [b, ← hE, ← a]; rfl

variable (fin : S.Finite) (sub : T ⊆ S) (z : (Af k)ˣ)
include fin sub

theorem norm_eq_one : ‖ι (∏ᶠ w ∈ T, ‖z.val w‖ : ℝ) * ∏ σ ∈ Φ, padicEmb ι σ z.val‖ = 1 := by
  obtain ⟨y, hy⟩ : ∃ y : Af k, ∀ w, y w = if w ∈ T then z.val w else 1 :=
    ⟨⟨fun w => if w ∈ T then z.val w else 1, z.val.2.mono fun w m => ite_mem.2 ⟨fun _ => m, fun _ => (w.adicCompletionIntegers k).one_mem⟩⟩, fun _ => rfl⟩
  have y0 (w) : Valued.v (y w) ≠ 0 := by rw [hy]; split_ifs <;> simp [unit_ne]
  have : ∀ᶠ a : Af k in 𝓝 y, ∀ w ∈ S, Valued.v (a w) = Valued.v (y w) := fin.eventually_all.2 fun w _ =>
    (show Continuous fun a : Af k => a w from RestrictedProduct.continuous_eval w).tendsto y (Valued.locally_const (y0 w))
  obtain ⟨x, hx⟩ : ∃ x : k, ∀ w ∈ S, Valued.v (algebraMap k (w.adicCompletion k) x) = Valued.v (y w) := Ad.denseRange_algebraMap.mem_nhds this
  have x0 : x ≠ 0 := fun e => by
    obtain ⟨w, h, -⟩ := Ad.existsUnique_induces ι (Classical.arbitrary (k →+* ℂ))
    exact y0 w (by rw [← hx w (ab _ _ h).1, e, map_zero, map_zero])
  have A : ‖∏ σ ∈ Φ, padicEmb ι σ z.val‖ = ‖ι (algebraMap ℚ ℂ (Algebra.norm ℚ x))‖ := by
    rw [Algebra.norm_eq_prod_embeddings, ← Fintype.prod_ite_mem, map_prod, norm_prod, norm_prod]
    refine Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun σ => show _ = ‖ι (σ x)‖ from ?_
    obtain ⟨w, h, -⟩ := Ad.existsUnique_induces ι σ
    obtain ⟨e, -, a, l, b⟩ := Ad.padicEmb_spec h
    have v := hx w (ab _ _ h).1
    rw [← a, ((l _ _).2 v.le).antisymm ((l _ _).2 v.ge), hy, apply_ite e, map_one, b]
    simp only [(ab _ _ h).2]
  let χ : ℝ →* ℝ := normHom.toMonoidHom.comp (ι.comp Complex.ofRealHom).toMonoidHom
  have hχ (r : ℝ) : χ r = ‖ι r‖ := rfl
  have B : χ (∏ᶠ w ∈ T, ‖z.val w‖) = χ (∏ᶠ w : FinitePlace k, w x) := by
    rw [χ.map_finprod_mem _ (fin.subset sub), χ.map_finprod (FinitePlace.hasFiniteMulSupport x0), ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun w => show _ = χ ‖algebraMap k (w.adicCompletion k) x‖ from ?_
    rw [finprod_eq_if]
    by_cases m : w ∈ S
    · conv_rhs => rw [FinitePlace.norm_def, hx w m, ← FinitePlace.norm_def, hy]
      split_ifs <;> simp
    obtain ⟨n, e⟩ := norm_eq ((map_ne_zero (algebraMap k (w.adicCompletion k))).2 x0)
    have : ‖(w.asIdeal.absNorm : ℂ_[p])‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).eq_of_not_lt fun l => by
      let _ := Ideal.Quotient.field w.asIdeal
      have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
      have := not_isUnit_prime_of_dvd_card (R := 𝓞 k ⧸ w.asIdeal) (p := p) (Nat.card_eq_fintype_card (α := 𝓞 k ⧸ w.asIdeal) ▸ Ad.norm_nat.1 l)
      obtain ⟨σ, h⟩ := (Ad.exists_induces ι w).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by_contra fun n => this (Ne.isUnit n)))
      exact m (ab _ _ h).1
    rw [if_neg (m <| sub ·), e, hχ]; simp [this]
  rw [norm_mul, ← hχ, A, B, FinitePlace.prod_eq_inv_abs_norm x0, hχ]
  obtain e | e := abs_choice (Algebra.norm ℚ x) <;> simp [e, x0]

theorem mem_witt : ι (∏ᶠ w ∈ T, ‖z.val w‖ : ℝ) * ∏ σ ∈ Φ, padicEmb ι σ z.val ∈ Witt p := by
  have m : ι (∏ᶠ w ∈ T, ‖z.val w‖ : ℝ) ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange := by
    rw [finprod_mem_eq_finite_toFinset_prod _ (fin.subset sub), Complex.ofReal_prod, map_prod]
    refine _root_.prod_mem fun w _ => ?_
    obtain ⟨n, e⟩ := norm_eq (unit_ne z w)
    exact ⟨w.asIdeal.absNorm ^ n, by simp [e]⟩
  obtain ⟨c, e⟩ := mul_mem m (prod_mem ab z.val)
  have l := norm_eq_one ab fin sub z
  rw [← e] at l ⊢
  have this (c : ℤ_[p]) : algebraMap ℚ_[p] ℂ_[p] c ∈ Witt p := PadicInt.denseRange_natCast.induction_on c
    ((Subring.isClosed_topologicalClosure _).preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)) (by simp)
  exact this ⟨c, ((norm_algebraMap' _ c).symm.trans l).le⟩

end ArtinSoluble.X.Katz.PadicPartialNorm
