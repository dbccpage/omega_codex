import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundFromCoordinates

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

def leafCoordinates (Y : leafFunctionData S L) : Fin S.g → S.PS := Fin.cons Y.sF Y.uF

def monoZeroRingHom₂ (S : W4Base p Cp G) : S.PS →+* S.Ainf where
  toFun f := S.mono 0 f
  map_one' := mono_zero_one S
  map_mul' f g := by
    show S.mono 0 (f * g) = S.mono 0 f * S.mono 0 g
    rw [mono_mul_mono_eq, add_zero]
  map_zero' := groupRingMonomial_zero S 0
  map_add' f g := groupRingMonomial_add S 0 f g

theorem monoZeroRingHom₂_apply (S : W4Base p Cp G) (f : S.PS) : monoZeroRingHom₂ S f = S.mono 0 f := rfl

def boxTruncation (E : S.PS) (N : ℕ) : S.PS :=
  ∑ I ∈ exponentBoxIic (m := S.g) N, monomial I (coeff I E)

theorem boxTruncation_coeff (E : S.PS) (N : ℕ) (J : Fin S.g →₀ ℕ) :
    coeff J (boxTruncation E N) = if J ∈ exponentBoxIic (m := S.g) N then coeff J E else 0 := by
  unfold boxTruncation
  rw [map_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq]

theorem exp1_not_box {g N : ℕ} {J : Fin g →₀ ℕ} (hJ : J ∉ exponentBoxIic (m := g) N) :
    N < J.degree := by
  by_contra h
  push Not at h
  exact hJ (mem_exponentBoxIic_of_degree_le h)

theorem exp1_coeff_prod_zero {g : ℕ} {b : Fin g → MvPowerSeries (Fin g) Cp}
    (hb : ∀ i, constantCoeff (b i) = 0) {d J : Fin g →₀ ℕ} (h : J.degree < d.degree) :
    coeff J (d.prod fun s e => b s ^ e) = 0 := by
  apply coeff_of_lt_order
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine lt_of_lt_of_le (b := ((d.degree : ℕ) : ℕ∞)) (by exact_mod_cast h) ?_
  refine le_trans ?_ (le_order_prod _ _)
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (hb i)

theorem exp1_int_tate {g : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : MvPowerSeries (Fin g) Cp} (hf : ∀ I, ‖coeff I f‖ ≤ 1) : f ∈ tateAlgebraEqualRadius Cp g r := by
  show IsRestricted (fun _ : Fin g => r) f
  unfold IsRestricted
  refine squeeze_zero (fun I => mul_nonneg (norm_nonneg _) ?_) (fun I => ?_)
    (tendsto_pow_sum_finsupp_cofinite_zero hr0 hr1)
  · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact Finset.prod_nonneg fun i _ => pow_nonneg hr0 _
  · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum]
    calc ‖coeff I f‖ * r ^ (∑ i, I i) ≤ 1 * r ^ (∑ i, I i) :=
          mul_le_mul_of_nonneg_right (hf I) (pow_nonneg hr0 _)
      _ = r ^ (∑ i, I i) := one_mul _

theorem exp1_poly_OP (E : S.PS) (N : ℕ) : boxTruncation E N ∈ S.PolydiscTateAlgebra ⊤ := by
  unfold boxTruncation
  refine Subring.sum_mem _ fun I _ => Subring.mem_inf.mpr ⟨?_, fun J => Subfield.mem_top _⟩
  exact isRestricted_monomial _ _ _

theorem ua_pow_smul_eq_subst_expLin (Y : leafFunctionData S L) {n : ℕ} (hn : L.n0 ≤ n) {t : padicRationalSpace p S.h} (ht : t ∈ S.T) :
    Y.ua (((p : ℚ_[p]) ^ n) • t) =
      subst (fun i => C ((p : Cp) ^ n) * leafCoordinates Y i) (S.expLin (S.lin t)) := by
  classical
  set E := S.expLin (S.lin t) with hE
  set b : Fin S.g → S.PS := fun i => C ((p : Cp) ^ n) * leafCoordinates Y i with hb
  have hrad : Y.rho n ∈ admissibleNormRadii Cp p := Y.rho_mem n
  have hPt : ∀ i, leafCoordinates Y i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · exact Y.leafCoord_mem _ hrad
    · exact Y.leafFunctionMem _ hrad l
  have hP0 : ∀ i, constantCoeff (leafCoordinates Y i) = 0 := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · exact Y.leafCoord_constantCoeff
    · exact Y.transverseCoord_constantCoeff l
  have hb0 : ∀ i, constantCoeff (b i) = 0 := by
    intro i
    simp only [hb, map_mul, constantCoeff_C, hP0 i, mul_zero]
  have hbs : HasSubst b := hasSubst_of_constantCoeff_zero hb0
  have hbt : ∀ i, b i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := fun i =>
    mul_mem (C_mem_tateAlgebraEqualRadius _ _) (hPt i)
  have hpn : (p : Cp) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hjP : ∀ i, Y.jt n (leafCoordinates Y i) = S.mono 0 (C (((p : Cp) ^ n)⁻¹) * X i) := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · exact Y.levelRestriction_leafCoord n hn
    · exact Y.levelRestriction_transverseCoord n hn l
  have hjb : ∀ i, Y.jt n (b i) = S.mono 0 (X i) := by
    intro i
    rw [hb, Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius _ _) _ (hPt i), Y.jt_C n hn, hjP i, mono_mul_mono_eq,
      add_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hpn, map_one, one_mul]
  have hmon : ∀ (I : Fin S.g →₀ ℕ) (a : Cp), subst b (monomial I a) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) ∧
      Y.jt n (subst b (monomial I a)) = S.mono 0 (monomial I a) := by
    intro I a
    have hpr : (I.prod fun s e => b s ^ e) = ∏ i, b i ^ I i :=
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
    have hmem : (∏ i, b i ^ I i) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hbt i) _
    rw [subst_monomial hbs, hpr]
    have halg : algebraMap Cp S.PS a = C a := rfl
    rw [halg]
    refine ⟨mul_mem (C_mem_tateAlgebraEqualRadius _ _) hmem, ?_⟩
    rw [Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius _ _) _ hmem, Y.jt_C n hn,
      leaf_jt_prod Y hn _ _ (fun i _ => Subring.pow_mem _ (hbt i) _)]
    have hpw : ∀ i, Y.jt n (b i ^ I i) = S.mono 0 (X i) ^ I i := fun i => by
      rw [leaf_jt_pow Y hn _ (hbt i), hjb i]
    simp only [hpw]
    rw [monomial_eq_C_mul_prod_X_pow, ← monoZeroRingHom₂_apply, ← monoZeroRingHom₂_apply, map_mul, map_prod]
    simp only [map_pow, monoZeroRingHom₂_apply]
  have htr : ∀ N, subst b (boxTruncation E N) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) ∧
      Y.jt n (subst b (boxTruncation E N)) = S.mono 0 (boxTruncation E N) := by
    intro N
    unfold boxTruncation
    rw [← coe_substAlgHom hbs, map_sum]
    simp only [coe_substAlgHom hbs]
    refine ⟨Subring.sum_mem _ fun I _ => (hmon I _).1, ?_⟩
    rw [leaf_jt_sum Y hn _ _ (fun I _ => (hmon I _).1)]
    simp only [fun I => (hmon I (coeff I E)).2]
    rw [← monoZeroRingHom₂_apply, map_sum]
    rfl
  have hEop : E ∈ S.PolydiscTateAlgebra ⊤ :=
    Subring.mem_inf.mpr ⟨(Subring.mem_inf.mp (expLin_lin_mem_OP S ht)).1, fun I => Subfield.mem_top _⟩
  have hDop : ∀ N, E - boxTruncation E N ∈ S.PolydiscTateAlgebra ⊤ := fun N => sub_mem hEop (exp1_poly_OP E N)
  have hA : ∀ F ∈ S.PolydiscTateAlgebra ⊤, S.mono 0 F ∈ S.A n ⊤ := fun F hF =>
    Subring.subset_closure ⟨0, zero_mem _, F, hF, rfl⟩
  have hq0 := normRadiusRatio_nonneg S t
  have hq1 := normRadiusRatio_lt S ht
  have hgt : ∀ N, S.gauss (E - boxTruncation E N) ≤ normRadiusRatio S t ^ (N + 1) := by
    intro N
    unfold W4Base.gauss MvPowerSeries.gaussNorm
    refine Real.iSup_le (fun J => ?_) (pow_nonneg hq0 _)
    rw [map_sub, boxTruncation_coeff]
    split_ifs with hJ
    · simp only [sub_self, norm_zero, zero_mul]
      exact pow_nonneg hq0 _
    · rw [sub_zero]
      refine (expLin_weight S t J).trans ?_
      refine pow_le_pow_of_le_one hq0 hq1.le ?_
      have := exp1_not_box hJ
      rw [Finsupp.degree_eq_sum] at this
      omega
  have hsn : ∀ N, S.snorm (S.mono 0 (E - boxTruncation E N)) ≤ normRadiusRatio S t ^ (N + 1) := by
    intro N
    have h := snorm_sum_mono_le S {0} (fun _ => E - boxTruncation E N)
      (fun _ _ => hDop N) (pow_nonneg hq0 _) (fun _ _ => hgt N)
    simpa using h
  have hlat : ((p : ℚ_[p]) ^ n) • t ∈ S.lat 0 := by
    intro i
    have hti : ‖t i‖ ≤ (p : ℝ) ^ n := S.lat_mono hn (L.n0_T ht) i
    simp only [pow_zero, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    calc ((p : ℝ)⁻¹) ^ n * ‖t i‖ ≤ ((p : ℝ)⁻¹) ^ n * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hti (by positivity)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
  have hua_t : Y.ua (((p : ℚ_[p]) ^ n) • t) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    exp1_int_tate (lt_of_lt_of_le (Real.rpow_pos_of_pos
      (by exact_mod_cast (Fact.out : p.Prime).pos) _) hrad.1).le hrad.2.1 (Y.unit_integral _ hlat)
  have hjua : Y.jt n (Y.ua (((p : ℚ_[p]) ^ n) • t)) = S.mono 0 E := by
    rw [Y.levelRestriction_unit n hn _ hlat, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero)), one_smul, hE, mono_one_eq_mono_zero_expLin S ht]
  have hkE : Y.ua (((p : ℚ_[p]) ^ n) • t) = Y.k n (S.mono 0 E) := by
    rw [← hjua, Y.k_levelRestriction n hn _ hua_t]
  rw [hkE]
  have hrk := Y.rk_mem n
  have hrk0 : 0 < Y.rk n := lt_of_lt_of_le (Real.rpow_pos_of_pos
      (by exact_mod_cast (Fact.out : p.Prime).pos) _) hrk.1
  ext J
  set ρJ : ℝ := J.prod (fun _ e => Y.rk n ^ e) with hρJ
  have hρ0 : 0 < ρJ := by
    rw [hρJ, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact Finset.prod_pos fun i _ => pow_pos hrk0 _
  have hbound : ∀ N, J.degree ≤ N →
      ‖coeff J (Y.k n (S.mono 0 E)) - coeff J (subst b E)‖ ≤ normRadiusRatio S t ^ (N + 1) / ρJ := by
    intro N hN
    set x := Y.k n (S.mono 0 (E - boxTruncation E N)) with hx
    have hsplit : Y.k n (S.mono 0 E) = subst b (boxTruncation E N) + x := by
      have e1 : S.mono 0 E = S.mono 0 (boxTruncation E N) + S.mono 0 (E - boxTruncation E N) := by
        rw [← groupRingMonomial_add, add_sub_cancel]
      rw [e1, Y.k_add n hn _ (hA _ (exp1_poly_OP E N)) _ (hA _ (hDop N)), ← (htr N).2,
        Y.k_levelRestriction n hn _ (htr N).1]
    have hsame : coeff J (subst b (boxTruncation E N)) = coeff J (subst b E) := by
      rw [← sub_eq_zero, ← map_sub, ← subst_sub hbs, coeff_subst hbs]
      refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
      by_cases hd : d ∈ exponentBoxIic (m := S.g) N
      · rw [map_sub, boxTruncation_coeff, if_pos hd, sub_self, zero_smul]
      · rw [exp1_coeff_prod_zero hb0 (lt_of_le_of_lt hN (exp1_not_box hd)), smul_zero]
    have hxmem : x ∈ tateAlgebraEqualRadius Cp S.g (Y.rk n) := Y.k_mem n hn _ (hA _ (hDop N))
    have hle : ‖coeff J x‖ * ρJ ≤ polyradiusGaussNorm (fun _ : Fin S.g => Y.rk n) x :=
      MvPowerSeries.le_gaussNorm _ _ _ (Filter.Tendsto.bddAbove_range_of_cofinite hxmem) J
    have hkx : polyradiusGaussNorm (fun _ : Fin S.g => Y.rk n) x ≤ normRadiusRatio S t ^ (N + 1) :=
      (Y.k_norm n hn _ (hA _ (hDop N))).trans (hsn N)
    rw [hsplit, map_add, hsame, add_sub_cancel_left]
    rw [le_div_iff₀ hρ0]
    exact hle.trans hkx
  have hlim : Tendsto (fun N : ℕ => normRadiusRatio S t ^ (N + 1) / ρJ) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
    simpa using this.div_const ρJ
  have h0 : ‖coeff J (Y.k n (S.mono 0 E)) - coeff J (subst b E)‖ ≤ 0 :=
    ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨J.degree, fun N hN => hbound N hN⟩)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
