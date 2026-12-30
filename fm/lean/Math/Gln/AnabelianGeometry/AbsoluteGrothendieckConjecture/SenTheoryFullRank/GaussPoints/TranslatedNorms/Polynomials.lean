import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.AlgebraicIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslatedNorms.AbsoluteValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
  Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

abbrev polydiscPolyRing : Type := MvPolynomial (Fin S.g) Cp

def polydiscPolyGauss (f : polydiscPolyRing S) : ℝ := S.gauss (f : MvPowerSeries (Fin S.g) Cp)

theorem isRestricted_polydiscPolyRing (f : polydiscPolyRing S) :
    MvPowerSeries.IsRestricted S.rad (f : MvPowerSeries (Fin S.g) Cp) := by
  unfold MvPowerSeries.IsRestricted
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(f.support.finite_toSet).compl_mem_cofinite] with t ht
  have : MvPolynomial.coeff t f = 0 := MvPolynomial.notMem_support_iff.1 ht
  simp [MvPolynomial.coeff_coe, this]

theorem coe_OP (f : polydiscPolyRing S) : (f : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨isRestricted_polydiscPolyRing S f, fun _ => Subfield.mem_top _⟩

theorem polydiscPolyGauss_nonneg (f : polydiscPolyRing S) : 0 ≤ polydiscPolyGauss S f := gauss_nonneg₂ S _

theorem polydiscPolyGauss_mul (f g : polydiscPolyRing S) : polydiscPolyGauss S (f * g) = polydiscPolyGauss S f * polydiscPolyGauss S g := by
  unfold polydiscPolyGauss
  rw [MvPolynomial.coe_mul]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (aedeca_rad_pos S) (isRestricted_polydiscPolyRing S f) (isRestricted_polydiscPolyRing S g)

theorem polydiscPolyGauss_add (f g : polydiscPolyRing S) :
    polydiscPolyGauss S (f + g) ≤ max (polydiscPolyGauss S f) (polydiscPolyGauss S g) := by
  unfold polydiscPolyGauss
  rw [MvPolynomial.coe_add]
  exact gauss_add_le_max S (coe_OP S f) (coe_OP S g)

theorem norm_coeff_mul_le_polydiscPolyGauss (f : polydiscPolyRing S) (t : Fin S.g →₀ ℕ) :
    ‖MvPolynomial.coeff t f‖ * t.prod (S.rad · ^ ·) ≤ polydiscPolyGauss S f := by
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_polydiscPolyRing S f) t
  rwa [MvPolynomial.coeff_coe] at this

theorem polydiscPolyGauss_le (f : polydiscPolyRing S) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t, ‖MvPolynomial.coeff t f‖ * t.prod (S.rad · ^ ·) ≤ b) : polydiscPolyGauss S f ≤ b :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le hb fun t => by rw [MvPolynomial.coeff_coe]; exact h t

theorem polydiscPolyGauss_eq_zero (f : polydiscPolyRing S) : polydiscPolyGauss S f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    obtain ⟨t, ht⟩ := MvPolynomial.ne_zero_iff.1 hf
    have h1 := norm_coeff_mul_le_polydiscPolyGauss S f t
    have h2 : 0 < ‖MvPolynomial.coeff t f‖ * t.prod (S.rad · ^ ·) :=
      mul_pos (norm_pos_iff.2 ht) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (aedeca_rad_pos S) t)
    linarith
  · rintro rfl
    unfold polydiscPolyGauss
    rw [MvPolynomial.coe_zero]
    exact gauss_zero₂ S

theorem polydiscPolyGauss_C (c : Cp) : polydiscPolyGauss S (MvPolynomial.C c) = ‖c‖ := by
  classical
  apply le_antisymm
  · refine polydiscPolyGauss_le S _ (norm_nonneg c) fun t => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp only [norm_zero, zero_mul]; exact norm_nonneg c
  · have := norm_coeff_mul_le_polydiscPolyGauss S (MvPolynomial.C c) 0
    simpa using this

theorem polydiscPolyGauss_X (i : Fin S.g) : polydiscPolyGauss S (MvPolynomial.X i) = S.rad i := by
  classical
  apply le_antisymm
  · refine polydiscPolyGauss_le S _ (aedeca_rad_pos S i).le fun t => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_X]
    split_ifs with h
    · subst h; simp
    · simp only [norm_zero, zero_mul]; exact (aedeca_rad_pos S i).le
  · have := norm_coeff_mul_le_polydiscPolyGauss S (MvPolynomial.X i) (Finsupp.single i 1)
    simpa using this

abbrev polydiscFracField : Type := FractionRing (polydiscPolyRing S)

def polydiscFracGauss : AbsoluteValue (polydiscFracField S) ℝ :=
  fractionRingAbsoluteValue (polydiscPolyGauss_nonneg S) (polydiscPolyGauss_eq_zero S) (polydiscPolyGauss_mul S) (polydiscPolyGauss_add S)

theorem polydiscFracGauss_alg (f : polydiscPolyRing S) :
    polydiscFracGauss S (algebraMap (polydiscPolyRing S) (polydiscFracField S) f) = polydiscPolyGauss S f :=
  fractionRingAbsoluteValue_alg _ _ _ _ f

theorem isUltrametricAbsoluteValue_polydiscFracGauss : isUltrametricAbsoluteValue (polydiscFracGauss S) :=
  fractionRingAbsoluteValue_nonarch (polydiscPolyGauss_nonneg S) (polydiscPolyGauss_eq_zero S) (polydiscPolyGauss_mul S) (polydiscPolyGauss_add S)

abbrev lieVarIndex : Type := Fin (S.d + 1) ⊕ Fin S.e

abbrev liePolyRing : Type := MvPolynomial (lieVarIndex S) (closedGaussVariableField S)

def lieVarImage : lieVarIndex S → polydiscPolyRing S :=
  Sum.elim (fun j => MvPolynomial.C (S.ta j) * MvPolynomial.X 0) (fun l => MvPolynomial.X l.succ)

def polydiscEval (dz : lieVarIndex S → closedGaussVariableField S) : liePolyRing S →+* polydiscPolyRing S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (closedGaussVariableField S).subtype)
    (fun x => lieVarImage S x + MvPolynomial.C ((dz x : closedGaussVariableField S) : Cp))

def lieTranslation (dz : lieVarIndex S → closedGaussVariableField S) : liePolyRing S →ₐ[closedGaussVariableField S] liePolyRing S :=
  MvPolynomial.aeval (fun x => MvPolynomial.X x + MvPolynomial.C (dz x))

theorem polydiscEval_C₂ (dz : lieVarIndex S → closedGaussVariableField S) (c : closedGaussVariableField S) :
    polydiscEval S dz (MvPolynomial.C c) = MvPolynomial.C (c : Cp) := by
  simp [polydiscEval]

theorem polydiscEval_X (dz : lieVarIndex S → closedGaussVariableField S) (x : lieVarIndex S) :
    polydiscEval S dz (MvPolynomial.X x) = lieVarImage S x + MvPolynomial.C ((dz x : closedGaussVariableField S) : Cp) := by
  simp [polydiscEval]

theorem polydiscEval_tau (dz1 dz2 : lieVarIndex S → closedGaussVariableField S) :
    (polydiscEval S dz1).comp (lieTranslation S dz2).toRingHom = polydiscEval S (dz1 + dz2) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [lieTranslation, polydiscEval_C₂]
  · intro x
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [lieTranslation, MvPolynomial.aeval_X, map_add, polydiscEval_X, polydiscEval_C₂, polydiscEval_X]
    simp only [Pi.add_apply, Subfield.coe_add, map_add]
    ring

theorem lieTranslation_tau (a b : lieVarIndex S → closedGaussVariableField S) :
    (lieTranslation S a).comp (lieTranslation S b) = lieTranslation S (a + b) := by
  apply MvPolynomial.algHom_ext
  intro x
  simp only [lieTranslation, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_add,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Pi.add_apply]
  ring

theorem lieTranslation_zero : lieTranslation S 0 = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  intro x
  simp [lieTranslation]

theorem lieTranslation_inj (a : lieVarIndex S → closedGaussVariableField S) : Function.Injective (lieTranslation S a) := by
  intro f g h
  have h2 := congrArg (lieTranslation S (-a)) h
  have e : ∀ q, lieTranslation S (-a) (lieTranslation S a q) = q := by
    intro q
    have := congrArg (fun F => F q) (lieTranslation_tau S (-a) a)
    simp only [AlgHom.coe_comp, Function.comp_apply, neg_add_cancel, lieTranslation_zero] at this
    exact this
  rwa [e, e] at h2

def polydiscExponent (m : lieVarIndex S →₀ ℕ) : Fin S.g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (∑ j, m (Sum.inl j)) (fun l => m (Sum.inr l)) :
    Fin (S.e + 1) → ℕ)

def tailExponent (m : lieVarIndex S →₀ ℕ) : Fin S.d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m (Sum.inl i.succ)

theorem eq_of_polydiscExponent_eq_of_tailExponent_eq {m m' : lieVarIndex S →₀ ℕ} (h1 : polydiscExponent S m = polydiscExponent S m')
    (h2 : tailExponent S m = tailExponent S m') : m = m' := by
  have ht : ∀ i : Fin S.d, m (Sum.inl i.succ) = m' (Sum.inl i.succ) := fun i => by
    have := congrArg (fun F : Fin S.d →₀ ℕ => F i) h2
    simpa [tailExponent] using this
  have hu : ∀ l : Fin S.e, m (Sum.inr l) = m' (Sum.inr l) := fun l => by
    have := congrArg (fun F : Fin S.g →₀ ℕ => F l.succ) h1
    simpa [polydiscExponent] using this
  have h0 : m (Sum.inl 0) = m' (Sum.inl 0) := by
    have := congrArg (fun F : Fin S.g →₀ ℕ => F 0) h1
    simp only [polydiscExponent, Finsupp.coe_equivFunOnFinite_symm, Fin.cons_zero] at this
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at this
    rw [Finset.sum_congr rfl fun i _ => ht i] at this
    omega
  ext x
  rcases x with j | l
  · induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact ht i
  · exact hu l

theorem Phi0_monomial (m : lieVarIndex S →₀ ℕ) (c : closedGaussVariableField S) :
    polydiscEval S 0 (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (polydiscExponent S m) ((c : Cp) * ∏ i : Fin S.d, S.ta i.succ ^ (tailExponent S m i)) := by
  classical
  rw [polydiscEval, MvPolynomial.eval₂Hom_monomial]
  simp only [RingHom.coe_comp, Function.comp_apply, Pi.zero_apply, ZeroMemClass.coe_zero,
    map_zero, add_zero]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [lieVarImage, Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [polydiscExponent, tailExponent, Finsupp.coe_equivFunOnFinite_symm, MvPolynomial.C_mul, map_prod,
    map_pow, Finset.prod_pow_eq_pow_sum, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    S.auxiliary_zero_case, map_one, one_pow, one_mul, Subfield.coe_subtype]
  ring

theorem Phi0_inj : Function.Injective (polydiscEval S 0) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hne
  obtain ⟨m0, hm0⟩ := CompatibilityTheory.MvPolynomial.ne_zero_iff.1 hne
  set K := polydiscExponent S m0
  have hsum : polydiscEval S 0 P = ∑ m ∈ P.support, MvPolynomial.monomial (polydiscExponent S m)
      (((MvPolynomial.coeff m P : closedGaussVariableField S) : Cp) * ∏ i : Fin S.d, S.ta i.succ ^ (tailExponent S m i)) := by
    conv_lhs => rw [CompatibilityTheory.MvPolynomial.as_sum P]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => Phi0_monomial S m _
  set Qp : MvPolynomial (Fin S.d) (closedGaussVariableField S) :=
    ∑ m ∈ P.support.filter (fun m => polydiscExponent S m = K), MvPolynomial.monomial (tailExponent S m) (P.coeff m)
  have hQ : MvPolynomial.aeval (fun i : Fin S.d => S.ta i.succ) Qp = 0 := by
    have hc := congrArg (MvPolynomial.coeff K) hsum
    rw [hP, CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_sum] at hc
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial] at hc
    rw [← Finset.sum_filter] at hc
    rw [map_sum, hc]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hQ0 := (algebraicIndependent_ta_succ S).eq_zero_of_aeval_eq_zero Qp hQ
  have hc := congrArg (MvPolynomial.coeff (tailExponent S m0)) hQ0
  rw [CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_sum] at hc
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial] at hc
  rw [Finset.sum_eq_single m0] at hc
  · exact hm0 (by simpa using hc)
  · intro m hm hne'
    rw [if_neg]
    intro h
    exact hne' (eq_of_polydiscExponent_eq_of_tailExponent_eq S (Finset.mem_filter.1 hm).2 h)
  · intro h
    exfalso
    exact h (Finset.mem_filter.2 ⟨CompatibilityTheory.MvPolynomial.mem_support_iff.2 hm0, rfl⟩)

theorem polydiscEval_eq (dz : lieVarIndex S → closedGaussVariableField S) :
    polydiscEval S dz = (polydiscEval S 0).comp (lieTranslation S dz).toRingHom := by
  rw [polydiscEval_tau, zero_add]

theorem polydiscEval_inj (dz : lieVarIndex S → closedGaussVariableField S) : Function.Injective (polydiscEval S dz) := by
  rw [polydiscEval_eq]
  exact (Phi0_inj S).comp (lieTranslation_inj S dz)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.TranslationAbsoluteValues
