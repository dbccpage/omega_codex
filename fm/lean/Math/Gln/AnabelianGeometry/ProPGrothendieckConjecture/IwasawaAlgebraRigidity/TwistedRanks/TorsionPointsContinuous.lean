import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.RankOneFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
theorem hasSubst_X_iwasawaAlgebra (i : Fin r) : PowerSeries.HasSubst (X i : IwasawaAlgebra₂ p r) := .of_constantCoeff_zero (constantCoeff_X i)
theorem binomialSeries_pi_add (v v' : Fin r → ℤ_[p]) : bn (v + v') = bn v * bn v' := by
  simp only [bn, Pi.add_apply, PowerSeries.binomialSeries_add, PowerSeries.subst_mul (hasSubst_X_iwasawaAlgebra _), Finset.prod_mul_distrib]
theorem binomialSeries_pi_natCast (n : Fin r → ℕ) : bn (fun i => (n i : ℤ_[p])) = ∏ i, (1 + X i) ^ n i := by
  simp only [bn, PowerSeries.binomialSeries_nat, ← PowerSeries.coe_substAlgHom (hasSubst_X_iwasawaAlgebra _), map_pow, map_add, map_one, PowerSeries.substAlgHom_X]
theorem binomialSeries_pi_zero : bn (0 : Fin r → ℤ_[p]) = 1 := by simpa [Pi.zero_def] using binomialSeries_pi_natCast (p := p) (0 : Fin r → ℕ)
theorem binomialSeries_pi_single (i : Fin r) : bn (Pi.single i 1 : Fin r → ℤ_[p]) = 1 + X i := by
  have := binomialSeries_pi_natCast (p := p) (Pi.single i 1 : Fin r → ℕ)
  rw [Finset.prod_eq_single i (fun j _ h => by simp [h]) (by simp)] at this
  simp only [Pi.single_eq_same, pow_one] at this
  rw [← this]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]
theorem continuous_binomialSeries_pi : Continuous (bn : _ → IwasawaAlgebra₂ p r) := continuous_finsetProd _ fun i _ => continuous_pi fun d => by
  classical
  refine Continuous.congr ?_ fun v => (PowerSeries.coeff_subst_single i _ d).symm
  split_ifs
  · simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
    exact (PadicInt.continuous_choose _).comp (continuous_apply i)
  · exact continuous_const
theorem padicInt_pi_closed_induction {T : (Fin r → ℤ_[p]) → Prop} (c : IsClosed {u | T u}) (h0 : T 0) (h1 : ∀ u i, T u → T (u + Pi.single i 1)) (u) : T u := by
  refine (DenseRange.piMap fun _ : Fin r => PadicInt.denseRange_natCast (p := p)).induction_on u c fun n => ?_
  let A : AddSubmonoid (Fin r → ℤ_[p]) := ⟨⟨{a | ∀ u, T u → T (u + a)}, fun a b u h => add_assoc u _ _ ▸ b _ (a u h)⟩, fun u h => by simpa using h⟩
  have : ∑ i, n i • (Pi.single i 1 : Fin r → ℤ_[p]) ∈ A := sum_mem fun i _ => A.nsmul_mem (x := Pi.single i 1) (fun u => h1 u i) _
  convert this 0 h0
  funext j
  simp [Finset.sum_apply, Pi.single_apply]
theorem constantCoeff_binomialSeries_pi (u : Fin r → ℤ_[p]) : constantCoeff (bn u) = 1 :=
  padicInt_pi_closed_induction (T := fun u => constantCoeff (bn u) = 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp continuous_binomialSeries_pi) continuous_const) (by simp [binomialSeries_pi_zero])
    (fun u i h => by simp [binomialSeries_pi_add, binomialSeries_pi_single, h]) u
theorem exists_continuous_substitution_of_linearMap (P : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] Fin r → ℤ_[p]) : ∃ σ : IwasawaAlgebra₂ p r →+* IwasawaAlgebra₂ p r, Continuous σ ∧ (∀ c, σ (C c) = C c) ∧ ∀ u, σ (bn u) = bn (P u) := by
  have := IR.isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  have c : Continuous (C : ℤ_[p] →+* IwasawaAlgebra₂ p r) := WithPiTopology.continuous_C
  have hb : HasEval fun i => bn (P (Pi.single i 1)) - 1 := ⟨fun i => WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp [constantCoeff_binomialSeries_pi]), by simp [Filter.cofinite_eq_bot]⟩
  have k : Continuous (eval₂Hom c hb) := coe_eval₂Hom c hb ▸ continuous_eval₂ c hb
  refine ⟨_, k, fun a => by rw [coe_eval₂Hom, eval₂_C], padicInt_pi_closed_induction (isClosed_eq (k.comp continuous_binomialSeries_pi) (continuous_binomialSeries_pi.comp P.continuous_on_pi)) (by simp [binomialSeries_pi_zero]) fun u i h => ?_⟩
  rw [binomialSeries_pi_add, map_mul, h, P.map_add, binomialSeries_pi_add, binomialSeries_pi_single, map_add, map_one, coe_eval₂Hom, eval₂_X, add_sub_cancel]
theorem isClosed_setOf_dvd_iwasawaAlgebra (w : IwasawaAlgebra₂ p r) : IsClosed {f | w ∣ f} := by
  have : CompactSpace (IwasawaAlgebra₂ p r) := Pi.compactSpace
  convert (isCompact_range (continuous_const_mul w)).isClosed using 1
  exact Set.ext fun f => exists_congr fun _ => eq_comm
theorem bn_sub_one_dvd_bn_smul_sub_one (v : Fin r → ℤ_[p]) (c : ℤ_[p]) : bn v - 1 ∣ bn (c • v) - 1 := by
  refine PadicInt.denseRange_natCast.induction_on c ((isClosed_setOf_dvd_iwasawaAlgebra _).preimage (f := fun c : ℤ_[p] => bn (c • v) - 1) ((continuous_binomialSeries_pi.comp (by fun_prop)).sub continuous_const)) fun n => ?_
  induction n with
  | zero => simp [binomialSeries_pi_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, binomialSeries_pi_add]
    convert (ih.mul_right (bn v)).add dvd_rfl using 1
    ring
theorem exists_division_by_one_add_X_pow_sub_one (q : ℕ) (q0 : 0 < q) (f : IwasawaAlgebra₂ p r) : ∃ (a : (Fin r → Fin q) → ℤ_[p]) (h : Fin r → IwasawaAlgebra₂ p r), f = ∑ g, C (a g) * ∏ i, (1 + X i) ^ (g i).1 + ∑ i, h i * ((1 + X i) ^ q - 1) := by
  have : CompactSpace (IwasawaAlgebra₂ p r) := Pi.compactSpace
  have c : Continuous (C : ℤ_[p] →+* IwasawaAlgebra₂ p r) := WithPiTopology.continuous_C
  have k := (isCompact_range (f := fun z : ((Fin r → Fin q) → ℤ_[p]) × (Fin r → IwasawaAlgebra₂ p r) => ∑ g, C (z.1 g) * ∏ i, (1 + X i) ^ (g i).1 + ∑ i, z.2 i * ((1 + X i) ^ q - 1)) (by fun_prop)).isClosed
  obtain ⟨z, hz⟩ := WithPiTopology.denseRange_toMvPowerSeries.induction_on (p := (· ∈ Set.range _)) f k fun F => by
    let J : Ideal (IwasawaAlgebra₂ p r) := .span (Set.range fun i => (1 + X i) ^ q - 1)
    let π := Ideal.Quotient.mkₐ ℤ_[p] J
    have m : π F ∈ Submodule.span ℤ_[p] (Set.range fun n : Fin r → ℕ => ∏ i, π (1 + X i) ^ n i) := by
      induction F using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.coe_C, show π (C a) = a • 1 from (π.commutes a).trans (Algebra.algebraMap_eq_smul_one a)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      | add a b ha hb => rw [MvPolynomial.coe_add, map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [MvPolynomial.coe_mul, map_mul, MvPolynomial.coe_X, show π a * π (X i) = π (1 + X i) * π a - π a by rw [map_add, map_one]; ring]
        refine sub_mem ((Submodule.map_span_le (LinearMap.mulLeft ℤ_[p] (π (1 + X i))) _ _).2 ?_ ⟨_, ha, rfl⟩) ha
        rintro _ ⟨n, rfl⟩
        refine Submodule.subset_span ⟨Pi.single i 1 + n, ?_⟩
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, LinearMap.mulLeft_apply]
        rw [Finset.prod_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, pow_one]
    replace m : π F ∈ Submodule.span ℤ_[p] (Set.range fun g : Fin r → Fin q => ∏ i, π (1 + X i) ^ (g i).1) := by
      refine Submodule.span_mono ?_ m
      rintro _ ⟨n, rfl⟩
      refine ⟨fun i => ⟨n i % q, Nat.mod_lt _ q0⟩, Finset.prod_congr rfl fun i _ => (pow_eq_pow_mod _ ?_).symm⟩
      rw [← map_pow, ← map_one π]
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
    simp only [← map_pow, ← map_prod, ← map_smul, ← map_sum] at ha
    obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (Ideal.Quotient.eq.1 ha.symm)
    refine ⟨(a, h), ?_⟩
    simp only [smul_eq_mul, smul_eq_C_mul] at hh
    exact add_eq_of_eq_sub' hh
  exact ⟨z.1, z.2, hz.symm⟩
theorem mem_torsionPoints_of_isFiniteOrderPoint {e : IwasawaAlgebra₂ p r →+* ℂ_[p]} (t : IR.isFiniteOrderPoint e) : e ∈ FiniteOrderPoints₂ p r := ⟨IR.continuous_ringHom_apply_C t.1, by simpa using t.2⟩
theorem existsUnique_isFiniteOrderPoint (ζ : Fin r → ℂ_[p]) (k : ℕ) (h : ζ ^ p ^ k = 1) : ∃ e : IwasawaAlgebra₂ p r →+* ℂ_[p], IR.isFiniteOrderPoint e ∧ (∀ i, e (1 + X i) = ζ i) ∧ ∀ e' ∈ FiniteOrderPoints₂ p r, (∀ i, e' (1 + X i) = ζ i) → e' = e := by
  have h' i : ζ i ^ p ^ k = 1 := congrFun h i
  obtain ⟨e, c, a, -⟩ := IR.exists_continuous_eval_hasSum _ fun i => IR.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (h' i)
  have t : IR.isFiniteOrderPoint e := ⟨c, k, by simp [a, h']⟩
  have b i : e (1 + X i) = ζ i := by simp [a]
  refine ⟨e, t, b, fun e' t' b' => RingHom.ext fun f => ?_⟩
  obtain ⟨a, h, rfl⟩ := exists_division_by_one_add_X_pow_sub_one _ (pow_pos hp.out.pos k) f
  simp only [↓b, ↓b', map_add, map_sum, map_mul, map_prod, map_pow, map_sub, map_one, h', t'.1, (mem_torsionPoints_of_isFiniteOrderPoint t).1, sub_self, mul_zero]
theorem continuous_of_mem_torsionPoints {e : IwasawaAlgebra₂ p r →+* ℂ_[p]} (t : e ∈ FiniteOrderPoints₂ p r) : Continuous e := by
  obtain ⟨k, h⟩ := t.2
  obtain ⟨e', a, -, b⟩ := existsUnique_isFiniteOrderPoint _ k (funext h)
  exact b e t (fun _ => rfl) ▸ a.1
theorem eval_bn_pow_eq_one {e : IwasawaAlgebra₂ p r →+* ℂ_[p]} (c : Continuous e) {q : ℕ} (h : ∀ i, e (1 + X i) ^ q = 1) : ∀ u, e (bn u) ^ q = 1 :=
  padicInt_pi_closed_induction (isClosed_eq ((c.comp continuous_binomialSeries_pi).pow q) continuous_const) (by simp [binomialSeries_pi_zero]) fun u i k => by rw [binomialSeries_pi_add, map_mul, mul_pow, k, binomialSeries_pi_single, h, one_mul]
theorem finiteOrderPointsDense_holds : FiniteOrderPointsDense₄ := by
  intro p _ r
  have dn (f : IwasawaAlgebra₂ p r) (h : ∀ e ∈ FiniteOrderPoints₂ p r, e f = 0) : f = 0 := IR.eq_zero_of_finiteOrderPoint_vanishing fun e t => h e (mem_torsionPoints_of_isFiniteOrderPoint t)
  refine ⟨binomialSeries_pi_add, fun ζ k h => ?_, fun e t => ?_, fun f => ⟨dn f, ?_⟩⟩
  · obtain ⟨e, a, b, c⟩ := existsUnique_isFiniteOrderPoint ζ k h
    exact ⟨e, ⟨mem_torsionPoints_of_isFiniteOrderPoint a, b⟩, fun e' h => c e' h.1 h.2⟩
  · have : CompactSpace (IwasawaAlgebra₂ p r) := Pi.compactSpace
    have := IR.isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
    obtain ⟨x, m, hx⟩ := ((IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1).preimage (WithPiTopology.continuous_constantCoeff (σ := Fin r) ℤ_[p])).isCompact.exists_isMaxOn
      ⟨0, by simp⟩ (continuous_of_mem_torsionPoints t).norm.continuousOn
    refine ⟨‖e x‖, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := e) (continuous_of_mem_torsionPoints t) (LinearTopology.isTopologicallyNilpotent_of_constantCoeff
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.1 m)))), fun a l => hx (mem_ball_zero_iff.2 (PadicInt.mem_nonunits.1 (mt isUnit_iff_constantCoeff.2 l)))⟩
  rintro v ⟨i, u⟩
  obtain ⟨s, hs⟩ := u.exists_right_inv
  obtain ⟨σ, c, sC, sb⟩ := exists_continuous_substitution_of_linearMap (LinearMap.id - (LinearMap.proj i).smulRight (s • v))
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul] at sb
  have s1 : σ (bn v) = 1 := by rw [sb, hs, one_smul, sub_self, binomialSeries_pi_zero]
  have a g : bn v - 1 ∣ g - σ g := by
    refine WithPiTopology.denseRange_toMvPowerSeries.induction_on g ((isClosed_setOf_dvd_iwasawaAlgebra _).preimage (f := fun g => g - σ g) (continuous_id.sub c)) fun F => ?_
    induction F using MvPolynomial.induction_on with
    | C a => simp [sC]
    | add a b ha hb => rw [MvPolynomial.coe_add, map_add, add_sub_add_comm]; exact ha.add hb
    | mul_X a j ha =>
      have := (bn_sub_one_dvd_bn_smul_sub_one v ((Pi.single j 1 : Fin r → ℤ_[p]) i * s)).mul_left (σ (bn (Pi.single j 1)))
      rw [mul_sub, mul_one, sb, ← binomialSeries_pi_add, sub_add_cancel, ← sb, binomialSeries_pi_single, map_add, map_one] at this
      rw [MvPolynomial.coe_mul, map_mul, MvPolynomial.coe_X]
      convert (ha.mul_right (X j)).add (this.mul_left (σ a)) using 1
      ring
  have b g : bn v - 1 ∣ g ↔ σ g = 0 := ⟨fun ⟨y, hy⟩ => by rw [hy, map_mul, map_sub, s1, map_one, sub_self, zero_mul], fun h => by simpa [h] using a g⟩
  refine ⟨⟨fun z => ?_, fun z => by simpa using (b 1).1 z.dvd, fun x y => by simp only [b, map_mul]; exact mul_eq_zero.1⟩, fun h => (b f).2 (dn _ fun e t => ?_)⟩
  · obtain ⟨τ, -, -, tb⟩ := exists_continuous_substitution_of_linearMap ((LinearMap.proj i).smulRight (s • (Pi.single i 1 : Fin r → ℤ_[p])))
    have := tb v
    rw [sub_eq_zero.1 z, map_one, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_smul, hs, one_smul, binomialSeries_pi_single] at this
    simpa [coeff_one] using congrArg (coeff (Finsupp.single i 1)) this
  · obtain ⟨k, hk⟩ := t.2
    exact h (e.comp σ) ⟨fun c => by rw [RingHom.comp_apply, sC, t.1], k, fun j => by rw [RingHom.comp_apply, ← binomialSeries_pi_single, sb, eval_bn_pow_eq_one (continuous_of_mem_torsionPoints t) hk]⟩ (by rw [RingHom.comp_apply, s1, map_one])
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
