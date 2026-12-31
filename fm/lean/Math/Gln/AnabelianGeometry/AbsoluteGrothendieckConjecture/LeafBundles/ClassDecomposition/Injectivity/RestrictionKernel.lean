import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.PointCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.TateDivision
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.ExponentialIndependenceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.ScalarReduction

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

theorem polyradius_pos (i : Fin S.g) : 0 < S.rad i := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [W4Base.rad, S.baseElementNeZero]
  · simp [W4Base.rad, S.vr'_ne l]

theorem gnorm_eq_norm_vr_mul_norm_be (hD : S.sDom) (c : padicRationalSpace p S.h) : S.gnorm c = ‖S.vr‖ * ‖S.be c‖ := by
  unfold W4Base.gnorm
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [W4Base.rad, W4Base.lin]
    · simpa [W4Base.rad, W4Base.lin] using hD c l
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [W4Base.rad, W4Base.lin])

theorem be_sub_eq_sub₂ (a b : padicRationalSpace p S.h) : S.be (a - b) = S.be a - S.be b := by
  apply eq_sub_of_add_eq
  rw [← be_map_add₂, sub_add_cancel]

theorem expConvergenceRadius_lt_of_sub_notMem (hW : W4Norm S) (hD : S.sDom) {a b : padicRationalSpace p S.h} (h : a - b ∉ S.T) :
    expConvergenceRadius p < ‖S.vr‖ * ‖S.be a - S.be b‖ := by
  have h1 : ¬ S.gnorm (a - b) < expConvergenceRadius p := h
  have h2 := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm (hW.ne_expConvergenceRadius _))
  rwa [gnorm_eq_norm_vr_mul_norm_be hD, be_sub_eq_sub₂] at h2

theorem coordLineRestriction_tendsto {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    Tendsto (fun k : ℕ => ‖PowerSeries.coeff k (coordLineRestriction (0 : Fin S.g) f)‖ * ‖S.vr‖ ^ k) atTop (nhds 0) := by
  have hr : MvPowerSeries.IsRestricted S.rad f := (Subring.mem_inf.1 hf).1
  have h1 := hr.comp (Finsupp.single_injective (0 : Fin S.g)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h1
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, coordLineRestriction_coeff]
  congr 1
  simp [Finsupp.prod_single_index, W4Base.rad]

theorem mono_finset_sum₂ (a : padicRationalSpace p S.h) {ι : Type*} (t : Finset ι) (g : ι → S.PS) :
    S.mono a (∑ i ∈ t, g i) = ∑ i ∈ t, S.mono a (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mono_zero₂]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, mono_add₂, ih]

theorem coordLineRestriction_zero (hW : W4Norm S) (hD : S.sDom) (hExp : expIndependentOverTate Cp p)
    (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1)
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS) (hs : ∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra ⊤)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b)
    (h : twistedRestriction S ψ hψ (∑ a ∈ s, S.mono a (f a)) = 0) :
    ∀ a ∈ s, coordLineRestriction (0 : Fin S.g) (f a) = 0 := by
  classical
  set eqv : Fin s.card ≃ s := s.equivFin.symm
  set lam : Fin s.card → Cp := fun i => S.be (eqv i).1
  set hh : Fin s.card → PowerSeries Cp := fun i =>
    PowerSeries.C ((ψ (Multiplicative.ofAdd (eqv i).1) : Cpˣ) : Cp) * coordLineRestriction (0 : Fin S.g) (f (eqv i).1)
  have hsum : ∑ i, PowerSeries.rescale (lam i) (PowerSeries.exp Cp) * hh i = 0 := by
    rw [map_sum] at h
    simp only [twistedRestriction_mono] at h
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp eqv] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lam, hh]
    ring
  have hρ : 0 < ‖S.vr‖ := norm_pos_iff.2 S.baseElementNeZero
  have hsep : ∀ i j, i ≠ j → expConvergenceRadius p < ‖S.vr‖ * ‖lam i - lam j‖ := by
    intro i j hij
    apply expConvergenceRadius_lt_of_sub_notMem hW hD
    intro hT
    apply hij
    apply eqv.injective
    apply Subtype.ext
    exact hd _ (eqv i).2 _ (eqv j).2 (AddSubgroup.subset_closure hT)
  have htend : ∀ i, Tendsto (fun k : ℕ => ‖PowerSeries.coeff k (hh i)‖ * ‖S.vr‖ ^ k) atTop (nhds 0) := by
    intro i
    have h1 := (coordLineRestriction_tendsto (hs _ (eqv i).2)).const_mul
      ‖((ψ (Multiplicative.ofAdd (eqv i).1) : Cpˣ) : Cp)‖
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    simp only [hh, PowerSeries.coeff_C_mul, norm_mul, mul_assoc]
  have hz := hExp (Fact.out : p.Prime) S.norm_p ‖S.vr‖ hρ s.card lam hh hsep htend hsum
  intro a ha
  have h2 := hz (eqv.symm ⟨a, ha⟩)
  simp only [hh, Equiv.apply_symm_apply] at h2
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exfalso
    have h4 := congrArg PowerSeries.constantCoeff h3
    simp at h4
  · exact h3

theorem exists_eq_sum_X_mul_of_twistedRestriction_eq_zero (hW : W4Norm S) (hD : S.sDom) (hExp : expIndependentOverTate Cp p)
    (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1)
    {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) (h : twistedRestriction S ψ hψ x = 0) :
    ∃ w : Fin S.e → S.Ainf, (∀ l, w l ∈ S.A n ⊤) ∧
      x = ∑ l, S.mono 0 (MvPowerSeries.X l.succ) * w l := by
  classical
  obtain ⟨s, f, hs, hd, rfl⟩ := exists_eq_sum_mono_distinct_mod_T n hx
  have hres := coordLineRestriction_zero hW hD hExp ψ hψ s f (fun a ha => (hs a ha).2) hd h
  have hq : ∀ a ∈ s, ∀ l, quotientByFirstVariable (f a) l ∈ S.PolydiscTateAlgebra ⊤ := fun a ha l =>
    Subring.mem_inf.2 ⟨quotientByFirstVariable_restricted S.rad polyradius_pos (Subring.mem_inf.1 (hs a ha).2).1 l,
      fun _ => Subfield.mem_top _⟩
  refine ⟨fun l => ∑ a ∈ s, S.mono a (quotientByFirstVariable (f a) l), fun l =>
    Subring.sum_mem _ fun a ha => mono_mem_A_of_mem_lat_of_mem_OP (hs a ha).1 (hq a ha l), ?_⟩
  simp only [Finset.mul_sum, mono_mul_mono_eq_mono_add_mul, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← mono_finset_sum₂]
  congr 1
  exact eq_sum_X_mul_quotientByFirstVariable (f a) (hres a ha)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
