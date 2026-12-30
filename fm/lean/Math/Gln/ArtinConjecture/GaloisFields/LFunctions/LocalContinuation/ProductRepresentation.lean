import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.RootContinuity
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mem_atoms (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k)
    (x : ℂ × Bool × Fin m) (hx : x ∈ atoms T π w) :
    ∃ f : (base T).Form, (f = (base T).star (π x.2.2) ∨ f = π x.2.2) ∧ x.1 ∈ roots f.out.1 w := by
  unfold atoms at hx
  rcases Multiset.mem_add.1 hx with h | h
  · obtain ⟨j, -, hj⟩ := Multiset.mem_bind.1 h
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hj
    exact ⟨_, Or.inl rfl, hβ⟩
  · obtain ⟨j, -, hj⟩ := Multiset.mem_bind.1 h
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hj
    exact ⟨_, Or.inr rfl, hβ⟩

theorem atom_bd (hBd : RootBd) (hLo : ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.RootLo) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (R : ℕ) {m : ℕ}
    (π : Fin m → (base T).Form) (hπ : ∀ a, (base T).rank (π a) ≤ R) (w : RamanujanSelberg.Pl k) (Q : ℕ)
    (hQw : Ideal.absNorm w.asIdeal = Q) (x : ℂ × Bool × Fin m) (hx : x ∈ atoms T π w) :
    ‖x.1‖ ≤ (Q : ℝ) ^ ((1 : ℝ) / 2 - th R) ∧ (x.1 ≠ 0 → (Q : ℝ) ^ (-((1 : ℝ) / 2 - th R)) ≤ ‖x.1‖) := by
  obtain ⟨f, hf, hmem⟩ := mem_atoms T π w x hx
  have hr : (base T).rank f ≤ R := by
    rcases hf with rfl | rfl
    · exact (rank_conjugateDual T (π x.2.2)).trans_le (hπ _)
    · exact hπ _
  have hq : (RamanujanSelberg.q w : ℝ) = (Q : ℝ) := by simp [RamanujanSelberg.q, hQw]
  refine ⟨?_, fun h0 => ?_⟩
  · have := hBd k k' L K hS T R f hr w x.1 hmem; rwa [hq] at this
  · have := hLo k k' L K hS T R f hr w x.1 hmem h0; rwa [hq] at this

def HasProductRepresentation {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (v : B.V) {m : ℕ} (π : Fin m → B.Form) (M : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (cF : (Fin m → ℝ) → ι → ℂ) (κ : ι → ℂ) (σ : ι → Bool),
    (∀ t u, |u.re| < ϑ / 8 → LocalExponentialFactor v (DualShiftDifference W π t u) = SignedFactorProduct (cF t) κ σ u) ∧ (∀ k, σ k = false → κ k ≠ 0) ∧
    (∀ t (u : ℂ), |u.re| < ϑ / 8 → DenominatorFactorProduct (cF t) κ σ u ≠ 0) ∧ (∀ t, NumeratorFactorProduct (cF t) κ σ M ≠ 0 ∧ DenominatorFactorProduct (cF t) κ σ M ≠ 0) ∧
    (∀ k, Continuous fun t => cF t k)

theorem rep_S (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (ϑ M : ℝ) {m : ℕ}
    (π : Fin m → (base T).Form) (v : (base T).V) (hvS : v ∈ (W0 T Tw n gc).S) :
    HasProductRepresentation (W0 T Tw n gc) ϑ v π M := by
  refine ⟨PEmpty, inferInstance, fun _ k => k.elim, fun k => k.elim, fun k => k.elim, ?_, fun k => k.elim, ?_, ?_,
    fun k => k.elim⟩
  · intro t u _; rw [localExponentialFactor_Ju_eq_one_of_mem_S T Tw n gc π t u v hvS]; simp [SignedFactorProduct]
  · intro t u _; simp [DenominatorFactorProduct]
  · intro t; simp [NumeratorFactorProduct, DenominatorFactorProduct]

theorem one_le_exp_log_mul_sub (Q : ℕ) (hQ : 1 < Q) (M ϑ : ℝ) (h : ϑ ≤ M) : 1 ≤ Real.exp (Real.log Q * (M - ϑ)) := by
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  exact Real.one_le_exp (by nlinarith)

theorem rep_inert (hBd : RootBd) (hLo : ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.RootLo) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
    (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : 1 < M) {m : ℕ} (π : Fin m → (base T).Form)
    (hπ : ∀ a, (base T).rank (π a) ≤ R) (v : (base T).V) (hv : ¬ (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) : HasProductRepresentation (W0 T Tw n gc) (th R) v π M := by
  set Q := (places k).q v
  have hQ : 1 < Q := one_lt_Q v.1
  let xs : Fin (aL T π v.1).length → ℂ × Bool × Fin m := fun i => (aL T π v.1)[i.1]
  have hxs : ∀ i, xs i ∈ atoms T π v.1 := fun i => Multiset.mem_toList.1 (List.getElem_mem _)
  have hbd := fun i => atom_bd hBd hLo T R π hπ v.1 Q rfl (xs i) (hxs i)
  have hzs := fun t u (hu : |u.re| < th R / 8) i => z_strip Q hQ t u (xs i) (th R) (th_pos R) (hbd i).1 hu
  have hg := fun t i => good_shiftedRoot_of_root_bounds Q hQ t (xs i) (th R) M (th_pos R) (th_le R) hM (hbd i).1 (hbd i).2
  have hA := one_le_exp_log_mul_sub Q hQ M (th R) (by linarith [th_le R])
  refine ⟨IdI _, inferInstance, fun t => cI Q t xs, kI Q xs, sI xs, ?_, kI_ne_zero Q xs hQ, ?_, ?_, ?_⟩
  · intro t u hu
    rw [Gf_eq_Gin]
    exact localExponentialFactor_Ju_eq_Gin T Tw n gc π t u v hv hvS (hzs t u hu)
  · intro t u hu
    refine (numerator_and_denominatorFactorProduct_ne_zero _ _ (sI xs) u fun k => ?_).2
    rcases k with i | p
    · rw [wf_inl]; exact one_sub_ne (by rw [norm_boolSign_mul]; exact hzs t u hu i)
    · rw [wf_inr]; exact one_sub_ne (norm_mul_lt (hzs t u hu _) (hzs t u hu _))
  · intro t
    refine numerator_and_denominatorFactorProduct_ne_zero _ _ _ (M : ℂ) fun k => ?_
    rcases k with i | p
    · rw [wf_inl]; exact single_ne (hg t i)
    · rw [wf_inr]; exact pair_ne hA (hg t _) (hg t _)
  · intro k
    rcases k with i | p
    · exact continuous_const.mul (continuous_rootCoefficient Q (xs i))
    · exact (continuous_rootCoefficient Q _).mul (continuous_rootCoefficient Q _)

theorem rep_split (hBd : RootBd) (hLo : ArtinGalois.AutomorphicHeckeAnalysis.StripContinuationRootBounds.RootLo) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k)
    (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (R : ℕ) (M : ℝ) (hM : 1 < M) {m : ℕ} (π : Fin m → (base T).Form)
    (hπ : ∀ a, (base T).rank (π a) ≤ R) (v : (base T).V) (hv : (base T).split v)
    (hvS : v ∉ (W0 T Tw n gc).S) : HasProductRepresentation (W0 T Tw n gc) (th R) v π M := by
  set Q := (places k).q v
  have hQ : 1 < Q := one_lt_Q v.1
  let xs : Fin (aL T π v.1).length → ℂ × Bool × Fin m := fun i => (aL T π v.1)[i.1]
  let ys : Fin (aL T π (conjOf v.1)).length → ℂ × Bool × Fin m := fun i => (aL T π (conjOf v.1))[i.1]
  have hxs : ∀ i, xs i ∈ atoms T π v.1 := fun i => Multiset.mem_toList.1 (List.getElem_mem _)
  have hys : ∀ i, ys i ∈ atoms T π (conjOf v.1) := fun i => Multiset.mem_toList.1 (List.getElem_mem _)
  have hbd := fun i => atom_bd hBd hLo T R π hπ v.1 Q rfl (xs i) (hxs i)
  have hbd' := fun i => atom_bd hBd hLo T R π hπ (conjOf v.1) Q (ArtinGaloisProofs.g1true.absNorm_conjOf v.1) (ys i) (hys i)
  have hzs := fun t u (hu : |u.re| < th R / 8) i => z_strip Q hQ t u (xs i) (th R) (th_pos R) (hbd i).1 hu
  have hzs' := fun t u (hu : |u.re| < th R / 8) i => z_strip Q hQ t u (ys i) (th R) (th_pos R) (hbd' i).1 hu
  have hg := fun t i => good_shiftedRoot_of_root_bounds Q hQ t (xs i) (th R) M (th_pos R) (th_le R) hM (hbd i).1 (hbd i).2
  have hg' := fun t i => good_shiftedRoot_of_root_bounds Q hQ t (ys i) (th R) M (th_pos R) (th_le R) hM (hbd' i).1 (hbd' i).2
  have hA := one_le_exp_log_mul_sub Q hQ M (th R) (by linarith [th_le R])
  refine ⟨_, inferInstance, fun t => cS Q t xs ys, kS Q xs ys, sS xs ys, ?_, kS_ne_zero Q xs ys hQ, ?_, ?_, ?_⟩
  · intro t u hu
    rw [Gf_eq_Gsp]
    exact localExponentialFactor_Ju_eq_Gsp T Tw n gc π t u v hv hvS fun i j => norm_mul_lt (hzs t u hu i) (hzs' t u hu j)
  · intro t u hu
    refine (numerator_and_denominatorFactorProduct_ne_zero _ _ (sS xs ys) u fun p => ?_).2
    rw [wf_S]; exact one_sub_ne (norm_mul_lt (hzs t u hu _) (hzs' t u hu _))
  · intro t
    refine numerator_and_denominatorFactorProduct_ne_zero _ _ _ (M : ℂ) fun p => ?_
    rw [wf_S]; exact pair_ne hA (hg t _) (hg' t _)
  · intro p
    exact (continuous_rootCoefficient Q _).mul (continuous_rootCoefficient Q _)

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
