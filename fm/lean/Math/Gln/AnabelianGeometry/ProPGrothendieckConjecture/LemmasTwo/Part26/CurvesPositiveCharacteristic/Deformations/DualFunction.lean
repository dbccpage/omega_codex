import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Deformations.DualFunctionLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Deformations.OrderFiltration

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open TensorProduct
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL dm)

section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {S : Type} [CommRing S] [Algebra k S] [Module.Finite k S]

omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Module.Finite k S] in
theorem cf_sum₂ {ι : Type} (φ : F →ₗ[k] k) (s : Finset ι) (z : ι → S ⊗[k] F) :
    cf S φ (∑ i ∈ s, z i) = ∑ i ∈ s, cf S φ (z i) := by simp [cf, map_sum]

omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
theorem mem_baseChange_mono {W W' : Submodule k F} (h : W ≤ W') {z : S ⊗[k] F} (hz : z ∈ W.baseChange S) :
    z ∈ W'.baseChange S := by
  rw [mem_baseChange_iff_forall_cp] at hz ⊢
  exact fun ε => h (hz ε)

theorem exists_with_principal_parts {g : ℕ} (P : Fin g → Place k F) (θ : Fin g → F →ₐ[k] LaurentSeries k) (Q N : ℕ)
    (l : Fin g → ℕ → S) (T : Fin g → S) (E : Dv k F)
    (hsd : ∀ φ : Fin g → LaurentSeries k, (∀ h ∈ LL E, ∑ i, (θ i h * φ i).coeff (-1) = 0) →
      ∃ f, (∀ V ∉ Set.range P, f ∈ V.1) ∧ ∀ i, ∀ j < (Q : ℤ), (θ i f).coeff j = (φ i).coeff j)
    (hyp : ∀ h ∈ LL E, ∑ i, ∑ r ∈ Finset.range Q,
      l i r * ∑ m ∈ Finset.range N, (θ i h).coeff (r + Q * m - Q) • T i ^ m = 0) :
    ∃ f : S ⊗[k] F, (∀ V ∉ Set.range P, f ∈ (orderGeSubmodule₂ V 0).baseChange S) ∧
      ∀ i, ∀ j < (Q : ℤ), cf S (laurentCoeffLinearMap₃ (θ i) j) f = principalPartCoeff (l i) (T i) Q N j := by
  let b := Module.finBasis k S
  let φ : _ → Fin g → LaurentSeries k := fun a i => ∑ r ∈ Finset.range Q, ∑ m ∈ Finset.range N,
    HahnSeries.single ((Q : ℤ) - 1 - r - Q * m) (b.coord a (l i r * T i ^ m))
  have hφc : ∀ a i j, (φ a i).coeff j = b.coord a (principalPartCoeff (l i) (T i) Q N j) := by
    intro a i j
    simp only [φ, principalPartCoeff, HahnSeries.coeff_sum, map_sum, HahnSeries.coeff_single, apply_ite (b.coord a), map_zero]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have hres : ∀ a, ∀ h ∈ LL E, ∑ i, (θ i h * φ a i).coeff (-1) = 0 := by
    intro a h hh
    have h1 := congrArg (b.coord a) (hyp h hh)
    rw [map_zero, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [φ, Finset.mul_sum, HahnSeries.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    have h2 : (-1 : ℤ) = (r + Q * m - Q) + ((Q : ℤ) - 1 - r - Q * m) := by ring
    rw [h2, HahnSeries.coeff_mul_single_add, mul_smul_comm, map_smul, smul_eq_mul]
  choose fa hfa1 hfa2 using fun a => hsd (φ a) (hres a)
  refine ⟨∑ a, b a ⊗ₜ[k] fa a, fun V hV => Submodule.sum_mem _ fun a _ =>
    Submodule.tmul_mem_baseChange_of_mem _ (mem_orderFiltration_zero_of_mem (hfa1 a V hV)), fun i j hj => ?_⟩
  rw [cf_sum₂]
  conv_rhs => rw [← b.sum_repr (principalPartCoeff (l i) (T i) Q N j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cf_tmul₂]
  show (θ i (fa a)).coeff j • b a = _
  rw [hfa2 a i j hj, hφc]; rfl

theorem closedPointFibreHom_eq_one (e : S →ₐ[k] k) {g : ℕ} {P : Fin g → Place k F} {u : Fin g → F}
    {θ : Fin g → F →ₐ[k] LaurentSeries k} (hLx : ∀ i, IsExpansionAtPlace (P i) (u i) (θ i)) {f : S ⊗[k] F}
    (h1 : ∀ V ∉ Set.range P, f ∈ (orderGeSubmodule₂ V 0).baseChange S) (h2 : ∀ i, ∀ j < 0, e (cf S (laurentCoeffLinearMap₃ (θ i) j) f) = 0)
    (o : Fin g) (h3 : e (cf S (laurentCoeffLinearMap₃ (θ o) 0) f) = 1) : closedPointFibreHom e f = 1 := by
  have hr : ∀ V : Place k F, 0 ≤ ord V (closedPointFibreHom e f) := by
    intro V
    have : closedPointFibreHom e f ∈ orderGeSubmodule₂ V 0 := by
      by_cases hV : V ∈ Set.range P
      · obtain ⟨i, rfl⟩ := hV
        refine ((hLx i).2.2 _ 0).2 fun j hj => ?_
        have := apply_cf_eq_apply_cp (laurentCoeffLinearMap₃ (θ i) j) e.toLinearMap f
        rw [← rh_eq_cp] at this
        exact this.symm.trans (h2 i j hj)
      · rw [rh_eq_cp]; exact (mem_baseChange_iff_forall_cp _ _).1 (h1 V hV) _
    rcases this with h | h
    · rw [h, ord_zero]
    · exact h
  obtain ⟨c, hc⟩ := const_of_regular hr
  have h5 := apply_cf_eq_apply_cp (laurentCoeffLinearMap₃ (θ o) 0) e.toLinearMap f
  rw [← rh_eq_cp, hc] at h5
  have h4 : laurentCoeffLinearMap₃ (θ o) 0 (algebraMap k F c) = c := by
    show (θ o (algebraMap k F c)).coeff 0 = c
    rw [AlgHom.commutes, algebraMap_laurentSeries_eq_C]; simp
  rw [h4] at h5
  rw [hc, ← h5]
  show algebraMap k F (e (cf S (laurentCoeffLinearMap₃ (θ o) 0) f)) = 1
  rw [h3, map_one]

variable [IsLocalRing S]

theorem local_shape_at_moving_point (e : S →ₐ[k] k) (he : ∀ s, e s = 0 → s ∈ IsLocalRing.maximalIdeal S) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal S ^ N = ⊥) {V : Place k F} {u : F} {θ : F →ₐ[k] LaurentSeries k}
    (h : IsExpansionAtPlace V u θ) {T : S} (heT : e T = 0) {M : ℕ} (hT : T ^ M = 0) (l : ℕ → S) (Q : ℕ) {f f' : S ⊗[k] F}
    (hf : closedPointFibreHom e f = 1) (hc : ∀ j < (Q : ℤ), cf S (laurentCoeffLinearMap₃ θ j) f = principalPartCoeff l T Q M j) (hff : f * f' = 1) :
    ∃ g', f' = (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) * g' ∧ g' ∈ (orderGeSubmodule₂ V 0).baseChange S ∧ closedPointFibreHom e g' = 1 ∧
      f * (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) ∈ (orderGeSubmodule₂ V 0).baseChange S := by
  have hg : f * (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) ∈ (orderGeSubmodule₂ V 0).baseChange S := by
    rw [mem_baseChange_orderFiltration_iff_cf h]
    intro j hj
    have h0 : f * (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) = f + (-T) • (f * ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) := by
      rw [mul_sub, mul_one, mul_smul_comm, neg_smul, sub_eq_add_neg]
    rw [h0, cf_add₂, cf_smul₂, cf_mul_tmul_inv_pow_shift h, hc j (by omega), hc (j + Q) (by omega), ph_recurrence_of_neg l Q hT hj]
    ring
  have hrw : closedPointFibreHom e (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) = 1 := by
    rw [map_sub, map_one, TensorProduct.smul_tmul', rh_tmul, smul_eq_mul, mul_one, heT, zero_smul, sub_zero]
  have hrg : closedPointFibreHom e (f * (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹))) = 1 := by rw [map_mul, hf, hrw, one_mul]
  obtain ⟨g', h1, h2⟩ := exists_inv_mem_baseChange e he hN (one_mem_orderFiltration V le_rfl)
    (fun a ha b hb => by simpa using mul_mem_orderFiltration ha hb) hg hrg
  refine ⟨g', ?_, h2, ?_, hg⟩
  · calc f' = f' * (f * (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) * g') := by rw [h1, mul_one]
      _ = (f * f') * ((1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) * g') := by ring
      _ = (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) * g' := by rw [hff, one_mul]
  · have := congrArg (closedPointFibreHom e) h1
    rwa [map_mul, hrg, one_mul, map_one] at this

omit [IsLocalRing S] in
theorem one_sub_smul_mul_mem_orderFiltration {V : Place k F} {u : F} {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) (T : S) (Q : ℕ)
    {g' : S ⊗[k] F} (hg : g' ∈ (orderGeSubmodule₂ V 0).baseChange S) :
    (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) * g' ∈ (orderGeSubmodule₂ V (-(Q : ℤ))).baseChange S := by
  have hv : (u ^ Q)⁻¹ ∈ orderGeSubmodule₂ V (-(Q : ℤ)) := Or.inr (by rw [ord_inv, ord_pow, ord_unif V h.1, mul_one])
  have hw : (1 - T • ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) ∈ (orderGeSubmodule₂ V (-(Q : ℤ))).baseChange S :=
    Submodule.sub_mem _ (Submodule.tmul_mem_baseChange_of_mem 1 (one_mem_orderFiltration V (by omega)))
      (Submodule.smul_mem _ T (Submodule.tmul_mem_baseChange_of_mem 1 hv))
  exact mul_mem_baseChange₂ (fun a ha b hb => by simpa using mul_mem_orderFiltration ha hb) hw hg

theorem associated_leading_coeff_one_sub_smul_mul (e : S →ₐ[k] k) (he : ∀ s, s ∈ IsLocalRing.maximalIdeal S → e s = 0) {V : Place k F} {u : F}
    {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) (T : S) (q : ℕ) {g' : S ⊗[k] F}
    (hg : g' ∈ (orderGeSubmodule₂ V 0).baseChange S) (hr : closedPointFibreHom e g' = 1) :
    Associated (cf S (laurentCoeffLinearMap₃ θ (-((q + 1 : ℕ) : ℤ))) ((1 - T • ((1 : S) ⊗ₜ[k] (u ^ (q + 1))⁻¹)) * g')) T := by
  have h0 : (1 - T • ((1 : S) ⊗ₜ[k] (u ^ (q + 1))⁻¹)) * g' =
      g' + (-T) • (g' * ((1 : S) ⊗ₜ[k] (u ^ (q + 1))⁻¹)) := by
    rw [sub_mul, one_mul, smul_mul_assoc, neg_smul, sub_eq_add_neg, mul_comm g']
  rw [h0, cf_add₂, cf_smul₂, cf_mul_tmul_inv_pow_shift h, (mem_baseChange_orderFiltration_iff_cf h 0 g').1 hg _ (by push_cast; omega), zero_add, neg_add_cancel]
  have h1 : e (cf S (laurentCoeffLinearMap₃ θ 0) g') = 1 := by
    have h2 := apply_cf_eq_apply_cp (laurentCoeffLinearMap₃ θ 0) e.toLinearMap g'
    rw [← rh_eq_cp, hr] at h2
    refine h2.trans ?_
    show (θ 1).coeff 0 = 1
    rw [map_one]; simp
  have hu : IsUnit (cf S (laurentCoeffLinearMap₃ θ 0) g') := by
    by_contra hc
    have := he _ ((IsLocalRing.mem_maximalIdeal _).2 hc)
    rw [h1] at this
    exact one_ne_zero this
  obtain ⟨U, hU⟩ := hu.neg
  refine Associated.symm ⟨U, ?_⟩
  rw [hU]; ring

omit [IsLocalRing S] in
theorem lTensor_mul_mem_orderFiltration {d : Derivation k F F} {K : Dv k F} (hK : IsDivisorOfDualForm d K) {V : Place k F} {u : F}
    {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ)
    (hθ : ∀ a j, (θ (d a / d u)).coeff j = ((j : k) + 1) * (θ a).coeff (j + 1)) (T : S) {v : F} (hv : d v = 0)
    {f g' : S ⊗[k] F} (hg : g' ∈ (orderGeSubmodule₂ V 0).baseChange S)
    (hfw : f * (1 - T • ((1 : S) ⊗ₜ[k] v)) ∈ (orderGeSubmodule₂ V 0).baseChange S) :
    (d : F →ₗ[k] F).lTensor S f * ((1 - T • ((1 : S) ⊗ₜ[k] v)) * g') ∈ (orderGeSubmodule₂ V (-K V)).baseChange S := by
  have hw : (d : F →ₗ[k] F).lTensor S (1 - T • ((1 : S) ⊗ₜ[k] v)) = 0 := by
    rw [map_sub, TensorProduct.smul_tmul', derivation_lTensor_tmul, hv, TensorProduct.tmul_zero, Algebra.TensorProduct.one_def,
      derivation_lTensor_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero, sub_zero]
  have h1 := lTensor_mem_baseChange_orderFiltration hK h hθ hfw
  rw [derivation_lTensor_mul, hw, mul_zero, add_zero] at h1
  rw [← mul_assoc]
  exact mul_mem_baseChange₂ (fun a ha b hb => by simpa using mul_mem_orderFiltration ha hb) h1 hg
end

theorem dualFunctionStatement_of_principalParts (_hs : HS) (hl : FunctionFieldAuxiliaryStatement) (sd : PrescribedPrincipalParts) : DualFunctionStatement := by
  classical
  intro p _ k _ _ _ Y d x hdx g t K hG hTy hKn P u θ D hP hLx hD _ S _ _ _ _ π q l o hlo hyp
  obtain ⟨e, he⟩ := exists_algHom_ker_eq_maximalIdeal k S
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_eq_bot₂ k S
  have he1 : ∀ s, e s = 0 → s ∈ IsLocalRing.maximalIdeal S := fun s => (he s).1
  have he2 : ∀ s, s ∈ IsLocalRing.maximalIdeal S → e s = 0 := fun s => (he s).2
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · rw [pow_zero, Ideal.one_eq_top] at hN
      exact absurd hN top_ne_bot
    · exact h
  have hTN : ∀ i, π (MvPowerSeries.X i) ^ N = 0 := fun i => by
    have := Ideal.pow_mem_pow (algHom_X_mem_maximalIdeal π i) N
    rwa [hN, Ideal.mem_bot] at this
  have heT : ∀ i, e (π (MvPowerSeries.X i)) = 0 := fun i => he2 _ (algHom_X_mem_maximalIdeal π i)
  have hd1 : ∀ i, d (u i) = 1 := fun i => (hLx i).2
  have hL : ∀ i, IsExpansionAtPlace (P i) (u i) (θ i) := fun i => (hLx i).1
  have hs : ∀ V, ((q + 1) • D) V = ((q + 1 : ℕ) : ℤ) * D V := fun V => by simp
  have hDa : ∀ V, D V = ∑ j, Finsupp.single (P j) (1 : ℤ) V := fun V => by
    rw [hD, Finsupp.finsetSum_apply]
  have hE : K + ∑ i, Finsupp.single (P i) ((q + 1 : ℕ) : ℤ) = K + (q + 1) • D := by
    ext V
    rw [Finsupp.add_apply, Finsupp.add_apply, hs, hDa, Finsupp.finsetSum_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  obtain ⟨f, hf1, hf2⟩ := exists_with_principal_parts P θ (q + 1) N l (fun i => π (MvPowerSeries.X i)) (K + (q + 1) • D)
    (fun φ hφ => (sd p k Y d x hdx g t K hG hTy hKn (Fin g) P u θ (fun _ => ((q + 1 : ℕ) : ℤ)) φ hP hL).1
      (fun h hh => by simp only [hd1, div_one]; exact hφ h (hE ▸ hh)))
    (fun h hh => (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
      rw [map_component_eq_sum_of_nilpotent θ π (q + 1) i r h (hTN i)]).symm.trans (hyp h hh))
  have hρ : closedPointFibreHom e f = 1 := closedPointFibreHom_eq_one e hL hf1
    (fun i j hj => by
      rw [hf2 i j (by push_cast; omega), ph_recurrence_of_neg _ _ (hTN i) hj, map_mul, heT, zero_mul]) o
    (by rw [hf2 o 0 (by push_cast; omega), ph_succ_zero _ _ _ hN0, hlo, map_one])
  obtain ⟨f', hff, -⟩ := exists_inv_mem_baseChange e he1 hN (W := ⊤) trivial (fun _ _ _ _ => trivial)
    (by rw [Submodule.baseChange_top]; trivial) hρ
  have hloc := fun i => local_shape_at_moving_point e he1 hN (hL i) (heT i) (hTN i) (l i) (q + 1) hρ (hf2 i) hff
  have hoff : ∀ V ∉ Set.range P, f' ∈ (orderGeSubmodule₂ V 0).baseChange S := fun V hV => by
    obtain ⟨z, hz1, hz2⟩ := exists_inv_mem_baseChange e he1 hN (one_mem_orderFiltration V le_rfl)
      (fun a ha b hb => by simpa using mul_mem_orderFiltration ha hb) (hf1 V hV) hρ
    have h0 : f' = z := by
      calc f' = f' * (f * z) := by rw [hz1, mul_one]
        _ = (f * f') * z := by ring
        _ = z := by rw [hff, one_mul]
    rw [h0]; exact hz2
  have hnn : ∀ (V : Place k Y.F) j, 0 ≤ Finsupp.single (P j) (1 : ℤ) V := fun V j => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  have hD0 : ∀ V, 0 ≤ D V := fun V => by
    rw [hDa]; exact Finset.sum_nonneg fun j _ => hnn V j
  have hD1 : ∀ i, 1 ≤ D (P i) := fun i => by
    rw [hDa]
    have := Finset.single_le_sum (f := fun j => Finsupp.single (P j) (1 : ℤ) (P i)) (fun j _ => hnn (P i) j)
      (Finset.mem_univ i)
    simpa using this
  refine ⟨f, f', hff, ?_, ?_, ?_⟩
  · rw [mem_baseChange_LS_iff]
    intro V
    by_cases hV : V ∈ Set.range P
    · obtain ⟨i, rfl⟩ := hV
      obtain ⟨g', h1, h2, -, -⟩ := hloc i
      rw [h1]
      refine mem_baseChange_mono (orderFiltration_antitone _ ?_) (one_sub_smul_mul_mem_orderFiltration (hL i) _ (q + 1) h2)
      rw [hs]
      exact neg_le_neg (le_mul_of_one_le_right (by positivity) (hD1 i))
    · refine mem_baseChange_mono (orderFiltration_antitone _ ?_) (hoff V hV)
      rw [hs]
      exact neg_nonpos.2 (mul_nonneg (by positivity) (hD0 V))
  · intro i φ hφ
    obtain ⟨g', h1, h2, h3, -⟩ := hloc i
    have h0 : φ = laurentCoeffLinearMap₃ (θ i) (-((q + 1 : ℕ) : ℤ)) := LinearMap.ext fun a => by
      rw [hφ a]
      show _ = (θ i a).coeff (-((q + 1 : ℕ) : ℤ))
      rw [Nat.cast_add, Nat.cast_one]
    rw [h0, h1]
    exact associated_leading_coeff_one_sub_smul_mul e he2 (hL i) _ q h2 h3
  · intro hqp
    have hp0 : (p : Y.F) = 0 := by
      rw [← map_natCast (algebraMap k Y.F), CharP.cast_eq_zero, map_zero]
    have hv : ∀ i, d ((u i ^ (q + 1))⁻¹) = 0 := fun i => by
      rw [Derivation.leibniz_inv, Derivation.leibniz_pow, hqp, nsmul_eq_mul, hp0, zero_mul, smul_zero]
    refine mem_maximalIdeal_smul_baseChange e he1 ?_ ?_
    · rw [mem_baseChange_LS_iff]
      intro V
      by_cases hV : V ∈ Set.range P
      · obtain ⟨i, rfl⟩ := hV
        obtain ⟨g', h1, h2, -, h4⟩ := hloc i
        rw [h1]
        exact lTensor_mul_mem_orderFiltration hKn (hL i) ((hl p k Y d x hdx (P i) (u i) (hL i).1).2 (θ i) (hL i)) _ (hv i) h2 h4
      · obtain ⟨uV, huV⟩ := exists_isUnif_thm V
        obtain ⟨⟨θV, hθV⟩, hform⟩ := hl p k Y d x hdx V uV huV
        exact mul_mem_baseChange₂ (fun a ha b hb => by simpa using mul_mem_orderFiltration ha hb)
          (lTensor_mem_baseChange_orderFiltration hKn hθV (hform θV hθV) (hf1 V hV)) (hoff V hV)
    · rw [map_mul, rh_eq_cp, cp_derivation_lTensor, ← rh_eq_cp, hρ, Derivation.map_one_eq_zero, zero_mul]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
