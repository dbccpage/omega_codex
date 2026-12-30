import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.TaylorMaps.Descent
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem constantCoeff_subst_eq_constantCoeff₂ {R : Type*} [CommRing R] {σ τ : Type*} {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (MvPowerSeries.subst a f) = constantCoeff f := by
  have hf : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  rw [hf, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, map_add,
    constantCoeff_C, h0]
  simp

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem constLogShiftFamily_const (n : ℕ) (j : Fin S.g) : constantCoeff (constLogShiftFamily S hgh n j) = 0 := by
  rw [constLogShiftFamily, mapConstCoeffSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, powMulLogFamily_const, map_zero]

theorem constantCoeff_shiftedTaylorHom (n : ℕ) (f : S.PS) : constantCoeff (shiftedTaylorHom S hgh n f) = f := by
  rw [shiftedTaylorHom_apply, constantCoeff_subst_eq_constantCoeff₂ (hasSubst_V S hgh n) (constLogShiftFamily_const S hgh n),
    ← coeff_zero_eq_constantCoeff_apply, coeff_addTaylorRingHom, mvHasseDerivCommRing_zero]

theorem cc_e (n : ℕ) (a : padicRationalSpace p S.h) : constantCoeff (restrictedMonomial S hgh n a) = 1 := by
  rw [restrictedMonomial_eq, constantCoeff_subst_eq_constantCoeff₂ (hasSubst_powMulLogFamily S hgh n) (powMulLogFamily_const S hgh n),
    ← coeff_zero_eq_constantCoeff_apply, aedeca_coeff_expLin]
  simp

theorem cc_tauA (n : ℕ) (x : S.Ainf) : constantCoeff (levelTaylorOnQuotient S hgh n x) = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single a f =>
    have h := levelTaylorOnQuotient_mono S hgh n a f
    rw [W4Base.mono] at h
    rw [h, map_mul, map_mul, constantCoeff_C, constantCoeff_map, cc_e, map_one, mul_one,
      monoZeroShiftedTaylor, RingHom.comp_apply, constantCoeff_map, constantCoeff_shiftedTaylorHom, monoZeroRingHom_apply,
      mono_mul_mono_eq, zero_add, mul_one]
    rfl

theorem hs_OP {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (d : Fin S.g →₀ ℕ) : mvHasseDerivCommRing d f ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  have hr : MvPowerSeries.IsRestricted S.rad f := (Subring.mem_inf.1 hf).1
  show MvPowerSeries.IsRestricted S.rad (mvHasseDerivCommRing d f)
  unfold MvPowerSeries.IsRestricted at hr ⊢
  have hw := prod_rad_pow_pos S d
  have hc : Tendsto (fun K : Fin S.g →₀ ℕ => ‖coeff (K + d) f‖ * (K + d).prod (S.rad · ^ ·))
      cofinite (𝓝 0) :=
    hr.comp (add_left_injective d).tendsto_cofinite
  have hc2 := hc.div_const (d.prod (S.rad · ^ ·))
  rw [zero_div] at hc2
  refine squeeze_zero (fun K => mul_nonneg (norm_nonneg _) (prod_rad_pow_pos S K).le) (fun K => ?_) hc2
  rw [coeff_hs, norm_mul, aedeca_radPow_add, le_div_iff₀ hw]
  have hb : ‖(∏ i, (((K i + d i).choose (d i) : ℕ) : Cp))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => IsUltrametricDist.norm_natCast_le_one Cp _)
  have hk := (prod_rad_pow_pos S K).le
  calc ‖(∏ i, (((K i + d i).choose (d i) : ℕ) : Cp))‖ * ‖coeff (K + d) f‖ *
        K.prod (S.rad · ^ ·) * d.prod (S.rad · ^ ·)
      ≤ 1 * ‖coeff (K + d) f‖ * K.prod (S.rad · ^ ·) * d.prod (S.rad · ^ ·) := by gcongr
    _ = ‖coeff (K + d) f‖ * (K.prod (S.rad · ^ ·) * d.prod (S.rad · ^ ·)) := by ring

theorem C_OP (c : Cp) : (C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

theorem coeff_mapC_prod (n : ℕ) (d : Fin S.g →₀ ℕ) (e : Fin S.g →₀ ℕ) :
    coeff e (d.prod fun s k => (constLogShiftFamily S hgh n s) ^ k) =
      C (coeff e (d.prod fun s k => (powMulLogFamily S hgh n s) ^ k)) := by
  have : (d.prod fun s k => (constLogShiftFamily S hgh n s) ^ k) =
      mapConstCoeffSeries S (d.prod fun s k => (powMulLogFamily S hgh n s) ^ k) := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun s _ => by rw [map_pow]; rfl
  rw [this, mapConstCoeffSeries, coeff_map]

theorem coeff_shiftedTaylorHom_mem_OP (n : ℕ) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (I : Fin S.g →₀ ℕ) :
    coeff I (shiftedTaylorHom S hgh n f) ∈ S.PolydiscTateAlgebra ⊤ := by
  rw [shiftedTaylorHom_apply, coeff_subst (hasSubst_V S hgh n)]
  refine finsum_induction (· ∈ S.PolydiscTateAlgebra ⊤) (zero_mem _) (fun _ _ => add_mem) fun d => ?_
  rw [coeff_addTaylorRingHom, smul_eq_mul, coeff_mapC_prod]
  exact mul_mem (hs_OP S hf d) (C_OP S _)

theorem algebraMap_mem_level_algebra (n : ℕ) (c : Cp) : algebraMap Cp S.Ainf c ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨0, zero_mem _, C c, C_OP S c, rfl⟩

theorem coeff_levelTaylorOnQuotient_mem_A (n : ℕ) {x : S.Ainf} (hx : x ∈ S.A n ⊤) (I : Fin S.g →₀ ℕ) :
    coeff I (levelTaylorOnQuotient S hgh n x) ∈ S.A n ⊤ := by
  classical
  revert I
  refine Subring.closure_induction (p := fun x _ => ∀ I, coeff I (levelTaylorOnQuotient S hgh n x) ∈ S.A n ⊤)
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, f, hf, rfl⟩ I
    rw [levelTaylorOnQuotient_mono, coeff_mul]
    refine sum_mem fun q _ => mul_mem ?_ ?_
    · rw [monoZeroShiftedTaylor, RingHom.comp_apply, coeff_map, monoZeroRingHom_apply]
      exact Subring.subset_closure ⟨0, zero_mem _, _, coeff_shiftedTaylorHom_mem_OP S hgh n hf _, rfl⟩
    · rw [coeff_C_mul, coeff_map]
      exact mul_mem (Subring.subset_closure ⟨a, ha, 1, one_mem _, rfl⟩) (algebraMap_mem_level_algebra S n _)
  · intro I; rw [map_zero, map_zero]; exact zero_mem _
  · intro I; rw [map_one, coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  · intro x y _ _ hx hy I; rw [map_add, map_add]; exact add_mem (hx I) (hy I)
  · intro x _ hx I; rw [map_neg, map_neg]; exact neg_mem (hx I)
  · intro x y _ _ hx hy I
    rw [map_mul, coeff_mul]
    exact sum_mem fun q _ => mul_mem (hx q.1) (hy q.2)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
