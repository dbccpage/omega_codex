import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.LaplacianCalculus
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
section
open UpperHalfPlane Filter Topology Matrix
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
theorem stLapInv : StLapInv := fun _ _ hg h => ⟨IsSmoothOnUpperHalfPlane.smul hg h, lap_smul hg h⟩
theorem upper_vadd (b : GL (Fin 2) ℝ) (h : b 1 0 = 0) (x : ℝ) (z : ℍ) :
    b • (x +ᵥ z) = (b 0 0 / b 1 1 * x) +ᵥ b • z := by
  ext1
  have : num b (x +ᵥ z : ℍ) / denom b (x +ᵥ z : ℍ) =
      ((b 0 0 / b 1 1 * x : ℝ) : ℂ) + num b z / denom b z := by
    simp [num, denom, h]; ring
  rw [coe_smul, this, map_add, σ_ofReal, coe_vadd, coe_smul]
theorem cusp_int {Γ : Subgroup SL(2, ℤ)} {lam : ℂ} {f : ℍ → ℂ} (hf : IsMaass Γ lam f) (g : SL(2, ℤ))
    (k : ℤ) (h : g * ModularGroup.T ^ k * g⁻¹ ∈ Γ) (z : ℍ) :
    ∫ x in (0 : ℝ)..k, f (g • (x +ᵥ z)) = 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n := ⟨k.natAbs, by omega⟩
    have := hf.cusp g n (by omega) (by simpa [mul_assoc] using inv_mem h) ((-n : ℝ) +ᵥ z)
    simp only [vadd_vadd] at this
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => f (g • (x +ᵥ z)))] at this
    rw [intervalIntegral.integral_symm]
    simpa using this
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.natAbs, by omega⟩
    simpa using hf.cusp g n (by omega) (by simpa using h) z
theorem exists_col (s t : ℚ) : ∃ g : SL(2, ℤ), (g 0 0 : ℚ) * t = g 1 0 * s := by
  by_cases h : s = 0
  · exact ⟨ModularGroup.S, by simp [h, ModularGroup.S]⟩
  · obtain ⟨x, y, e⟩ := Int.isCoprime_iff_gcd_eq_one.2
      (show Int.gcd (t / s).num (t / s).den = 1 from (t / s).reduced)
    refine ⟨⟨!![((t / s).den : ℤ), -x; (t / s).num, y], by simp [det_fin_two]; linarith⟩, ?_⟩
    have := Rat.mul_den_eq_num (t / s)
    simp
    rw [← this]; field_simp
theorem stCuspQ : StCuspQ := by
  intro Γ lam f hf α M hM γ hγ e z
  obtain ⟨g, hg⟩ := exists_col (α 0 0) (α 1 0)
  let ι : SL(2, ℤ) →* GL (Fin 2) ℚ := SpecialLinearGroup.mapGL ℚ
  have hι (x : SL(2, ℤ)) (i j) : (ι x).val i j = x i j := rfl
  obtain ⟨b, rfl⟩ : ∃ b, α = ι g * b := ⟨(ι g)⁻¹ * α, by simp⟩
  have dg : (g 0 0 : ℚ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rw [det_fin_two] at this; exact_mod_cast this
  have h0 : b.val 1 0 = 0 := by
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, hι] at hg
    linear_combination hg - b.val 1 0 * dg
  have db : b.val 0 0 * b.val 1 1 ≠ 0 := by
    have := b.det_ne_zero; rwa [det_fin_two, h0, mul_zero, sub_zero] at this
  have e1 : b * nn (M : ℚ) = ι (g⁻¹ * γ * g) * b := by
    have : ι γ = ι g * b * nn (M : ℚ) * (ι g * b)⁻¹ := Units.ext (e.symm ▸ rfl)
    rw [map_mul, map_mul, map_inv, this]; group
  set δ := g⁻¹ * γ * g with hδ
  have c (i j) := congrArg (fun x : GL (Fin 2) ℚ => x.val i j) e1
  have c00 := c 0 0; have c01 := c 0 1; have c10 := c 1 0; have c11 := c 1 1
  simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, hι, nn, h0] at c00 c01 c10 c11
  simp at c00 c01 c10 c11
  have n0 := left_ne_zero_of_mul db
  have n1 := right_ne_zero_of_mul db
  have d00 : δ 0 0 = 1 := by
    have : (δ 0 0 : ℚ) = 1 := mul_right_cancel₀ n0 (by linear_combination -c00)
    exact_mod_cast this
  have d10 : δ 1 0 = 0 := c10.resolve_right n0
  have d11 : δ 1 1 = 1 := by
    rw [d10] at c11
    have : (δ 1 1 : ℚ) = 1 := mul_right_cancel₀ n1 (by push_cast at c11; linear_combination -c11)
    exact_mod_cast this
  have k : b.val 0 0 / b.val 1 1 * M = δ 0 1 := by
    rw [d00] at c01; field_simp; push_cast at c01; linear_combination c01
  have dT : δ = ModularGroup.T ^ (δ 0 1) := by
    ext i j; rw [ModularGroup.coe_T_zpow]; fin_cases i <;> fin_cases j <;> simp [d00, d10, d11]
  have := cusp_int hf g (δ 0 1) (by rw [← dT, hδ]; simpa [mul_assoc] using hγ)
  let b' := GeneralLinearGroup.map (Rat.castHom ℝ) b
  have a (w : ℍ) : GeneralLinearGroup.map (Rat.castHom ℝ) (ι g) • w = g • w := by
    rw [ModularGroup.sl_moeb]; congr 1; ext i j; simp [hι]
  have hb (i j) : b' i j = (b.val i j : ℝ) := rfl
  have t0 : b' 0 0 / b' 1 1 ≠ 0 := by
    rw [hb, hb]; exact div_ne_zero (by exact_mod_cast n0) (by exact_mod_cast n1)
  simp only [map_mul, mul_smul, a]
  simp only [show GeneralLinearGroup.map (Rat.castHom ℝ) b = b' from rfl,
    upper_vadd b' (by rw [hb, h0]; simp)]
  rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => f (g • (u +ᵥ b' • z))) t0, mul_zero,
    show b' 0 0 / b' 1 1 * M = (δ 0 1 : ℝ) by rw [hb, hb]; exact_mod_cast k, this, smul_zero]
end MaassForm
end
end
section
open UpperHalfPlane Matrix MeasureTheory Topology
noncomputable section
namespace MaassForm
open SymplecticTransfer
section ad
variable {H : Type} [Group H] (Γ U : Subgroup H) (r : H →* GL (Fin 2) ℝ) (f : ℍ → ℂ)
open Classical in
def ad (g : H) : ℂ := if h : ∃ γ ∈ Γ, γ * g ∈ U then f (r (h.choose * g) • I) else 0
def Inv : Prop := ∀ γ ∈ Γ, γ ∈ U → ∀ z, f (r γ • z) = f z
variable {Γ U r f}
theorem ad_eq (hi : Inv Γ U r f) {γ g : H} (hγ : γ ∈ Γ) (hu : γ * g ∈ U) :
    ad Γ U r f g = f (r (γ * g) • I) := by
  have h : ∃ γ ∈ Γ, γ * g ∈ U := ⟨γ, hγ, hu⟩
  rw [ad, dif_pos h]
  have h1 := h.choose_spec
  have e : h.choose * g = (h.choose * γ⁻¹) * (γ * g) := by group
  have h2 : h.choose * γ⁻¹ ∈ U := by
    have := mul_mem h1.2 (inv_mem hu)
    rwa [show h.choose * g * (γ * g)⁻¹ = h.choose * γ⁻¹ by group] at this
  rw [e, map_mul, mul_smul, hi _ (mul_mem h1.1 (inv_mem hγ)) h2]
theorem ad_zero {g : H} (h : ¬ ∃ γ ∈ Γ, γ * g ∈ U) : ad Γ U r f g = 0 := dif_neg h
theorem ad_left (hi : Inv Γ U r f) {γ : H} (hγ : γ ∈ Γ) (g : H) :
    ad Γ U r f (γ * g) = ad Γ U r f g := by
  by_cases h : ∃ δ ∈ Γ, δ * g ∈ U
  · obtain ⟨δ, hδ, hu⟩ := h
    have e : δ * γ⁻¹ * (γ * g) = δ * g := by group
    rw [ad_eq hi hδ hu, ad_eq hi (mul_mem hδ (inv_mem hγ)) (e ▸ hu), e]
  · rw [ad_zero h, ad_zero]
    rintro ⟨δ, hδ, hu⟩
    exact h ⟨δ * γ, mul_mem hδ hγ, by rwa [mul_assoc]⟩
theorem supp_mul {g u : H} (hu : u ∈ U) : (∃ γ ∈ Γ, γ * (g * u) ∈ U) ↔ ∃ γ ∈ Γ, γ * g ∈ U := by
  simp only [← mul_assoc, U.mul_mem_cancel_right hu]
theorem ad_right (hi : Inv Γ U r f) {u : H} (hu : u ∈ U) (h1 : r u • I = I) (g : H) :
    ad Γ U r f (g * u) = ad Γ U r f g := by
  by_cases h : ∃ δ ∈ Γ, δ * g ∈ U
  · obtain ⟨δ, hδ, hg⟩ := h
    rw [ad_eq hi hδ hg, ad_eq hi hδ (by rw [← mul_assoc]; exact mul_mem hg hu), ← mul_assoc,
      map_mul, mul_smul, h1]
  · rw [ad_zero h, ad_zero (mt (supp_mul hu).1 h)]
theorem ad_bdd (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) : ∃ C, ∀ g, ‖ad Γ U r f g‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun g => ?_⟩
  unfold ad; split_ifs
  · exact hC _
  · simpa using (norm_nonneg _).trans (hC I)
theorem ad_cont [TopologicalSpace H] [IsTopologicalGroup H] (hi : Inv Γ U r f)
    (ho : IsOpen (U : Set H)) (hr : Continuous r) (hf : Continuous f) : Continuous (ad Γ U r f) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases h : ∃ δ ∈ Γ, δ * g ∈ U
  · obtain ⟨δ, hδ, hg⟩ := h
    have c : Continuous fun x => f (r (δ * x) • I) := by fun_prop
    refine c.continuousAt.congr ?_
    filter_upwards [(ho.preimage (continuous_const_mul δ)).mem_nhds hg] with x hx
    exact (ad_eq hi hδ hx).symm
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(ho.preimage (continuous_const_mul g⁻¹)).mem_nhds
      (show g⁻¹ * g ∈ U by simpa using U.one_mem)] with x hx
    refine (ad_zero fun h' => h ((supp_mul hx).1 ?_)).symm
    rwa [mul_inv_cancel_left]
end ad

theorem cusp_abs {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] {Γ V : Subgroup H} [LocallyCompactSpace V]
    [Countable Γ] {ν : Measure V} {E : Set V} (q : IsQ Γ V ν E) {Φ : V → ℂ} (hc : Continuous Φ)
    (hb : ∃ C, ∀ u, ‖Φ u‖ ≤ C) (hl : ∀ γ : V, γ.1 ∈ Γ → ∀ u, Φ (γ * u) = Φ u) {n : ℝ → V}
    (hn : Continuous n) {M : ℝ} (hM : 0 < M) (h0 : ∀ u, ∫ x in (0 : ℝ)..M, Φ (u * n x) = 0) :
    ∫ u in E, Φ u ∂ν = 0 := by
  have := q.prob
  obtain ⟨C, hC⟩ := hb
  have i : Integrable (Function.uncurry fun (x : ℝ) (u : V) => Φ (u * n x))
      ((volume.restrict (Set.Ioc 0 M)).prod (ν.restrict E)) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) C
      (.of_forall fun _ => hC _)
  have s := integral_integral_swap i
  simp only [q.integral_mul_right hl, ← intervalIntegral.integral_of_le hM.le, h0] at s
  simpa [hM.ne'] using s

theorem pow_mem_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {C U : Subgroup G}
    (hC : IsCompact (C : Set G)) (hU : IsOpen (U : Set G)) {a : G} (ha : a ∈ C) (g : G) :
    ∃ M : ℕ, 0 < M ∧ g⁻¹ * a ^ M * g ∈ U := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let U' := (U.comap (MulAut.conj g⁻¹).toMonoidHom).subgroupOf C
  have o : IsOpen (U' : Set C) := hU.preimage (f := fun c : C => g⁻¹ * c.1 * g⁻¹⁻¹) (by fun_prop)
  have := Subgroup.quotient_finite_of_isOpen U' o
  have := U'.finiteIndex_of_finite_quotient
  obtain ⟨M, h0, -, hM⟩ := U'.exists_pow_mem_of_index_ne_zero this.index_ne_zero ⟨a, ha⟩
  exact ⟨M, h0, by simpa [U', Subgroup.mem_subgroupOf] using hM⟩
end MaassForm
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
abbrev AdelicGLTwo (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) := AdelicGL F S0 (Fin 2)
def rR (w : InfinitePlace F) : AdelicGLTwo F S0 →* GL (Fin 2) ℝ :=
  (GeneralLinearGroup.map (evR w)).comp (MonoidHom.fst _ _)
open Classical in
def cmp (v : Pl F) : AdelicGLTwo F S0 →* GL (Fin 2) (Fv F v) :=
  if h : v ∈ S0 then (GeneralLinearGroup.map (evS ⟨v, h⟩)).comp (MonoidHom.fst _ _)
  else (GeneralLinearGroup.map (finiteAdeleEval ⟨v, h⟩)).comp (MonoidHom.snd _ _)
theorem cmp_S (v : S0) (g : AdelicGLTwo F S0) : cmp v.1 g = GeneralLinearGroup.map (evS v) g.1 := by
  rw [cmp, dif_pos v.2]; rfl
theorem cmp_f (v : Pf F S0) (g : AdelicGLTwo F S0) : cmp v.1 g = GeneralLinearGroup.map (finiteAdeleEval v) g.2 := by
  rw [cmp, dif_neg v.2]; rfl
theorem cmp_rat (v : Pl F) (γ : GL (Fin 2) F) :
    cmp v (rationalToAdelicGL₃ γ : AdelicGLTwo F S0) = GeneralLinearGroup.map (toV v) γ := by
  by_cases h : v ∈ S0
  · exact cmp_S ⟨v, h⟩ _
  · exact cmp_f ⟨v, h⟩ _
theorem rR_ratGL_eq_map (w) (γ : GL (Fin 2) F) : rR w (rationalToAdelicGL₃ γ : AdelicGLTwo F S0) = GeneralLinearGroup.map (re w) γ := rfl
theorem continuous_realEval₂ (w) : Continuous (evR (S0 := S0) w) := (continuous_apply w).comp continuous_fst
theorem continuous_finitePlaceEval (v) : Continuous (evS (S0 := S0) v) := (continuous_apply v).comp continuous_snd
theorem continuous_rR (w) : Continuous (rR (S0 := S0) w) := (glMap_cont (continuous_realEval₂ w)).comp continuous_fst
theorem matrix_ext_of_placeEval {a b : Matrix (Fin 2) (Fin 2) (RR F S0)} (h : ∀ w, a.map (evR w) = b.map (evR w))
    (h' : ∀ v, a.map (evS v) = b.map (evS v)) : a = b := by
  ext i j x
  · exact congrFun (congrFun (h x) i) j
  · exact congrArg _ (congrFun (congrFun (h' x) i) j)
def jM (S0 : Finset (Pl F)) (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) (RR F S0) :=
  fun i j => (fun _ => h i j, (1 : Matrix (Fin 2) (Fin 2) _) i j)
theorem jM_map_evR (w) (h) : (jM S0 h).map (evR w) = h := rfl
theorem jM_map_evS (v) (h) : (jM S0 h).map (evS v) = 1 := by
  ext i j; by_cases e : i = j <;> simp [jM, evS, Matrix.one_apply, e]
theorem jM_mul_jM (a b) : jM S0 a * jM S0 b = jM S0 (a * b) :=
  matrix_ext_of_placeEval (fun w => by rw [Matrix.map_mul, jM_map_evR, jM_map_evR, jM_map_evR])
    fun v => by rw [Matrix.map_mul, jM_map_evS, jM_map_evS, jM_map_evS, mul_one]
theorem jM_map_one : jM S0 1 = 1 := matrix_ext_of_placeEval (fun w => by rw [jM_map_evR, Matrix.map_one _ (map_zero _) (map_one _)])
    fun v => by rw [jM_map_evS, Matrix.map_one _ (map_zero _) (map_one _)]
def jR (S0 : Finset (Pl F)) (h : GL (Fin 2) ℝ) : AdelicGLTwo F S0 :=
  (⟨jM S0 h.val, jM S0 (h⁻¹).val, by rw [jM_mul_jM, h.mul_inv, jM_map_one], by rw [jM_mul_jM, h.inv_mul, jM_map_one]⟩, 1)
theorem rR_jR_eq_self (w) (h) : rR w (jR S0 h) = h := rfl
theorem cmp_of {g : AdelicGLTwo F S0} (h2 : g.2 = 1) {h} (h1 : g.1.val = jM S0 h) (v) : cmp v g = 1 := by
  by_cases hv : v ∈ S0
  · exact (cmp_S ⟨v, hv⟩ _).trans (Units.ext (by
      show g.1.val.map _ = 1
      rw [h1, jM_map_evS]))
  · exact (cmp_f ⟨v, hv⟩ _).trans (by rw [h2, map_one])
theorem component_realEmbedding (v) (h) : cmp v (jR S0 h) = 1 := cmp_of rfl rfl v
theorem jR_mem_G2_of_det_eq_one {h : GL (Fin 2) ℝ} (hd : h.val.det = 1) : jR S0 h ∈ AdelicGL2NormOne F S0 := by
  have : (jM S0 h.val).det = 1 := by
    ext x
    · exact ((evR x).map_det (jM S0 h.val)).trans hd
    · have := (evS x).map_det (jM S0 h.val)
      rw [RingHom.mapMatrix_apply, jM_map_evS, det_one] at this
      exact congrArg _ this
  rw [mem_normOneAdelicGL_iff, abDet]
  show semilocalAbs F S0 (jM S0 h.val).det * finiteAdelicAbs F S0 (1 : Matrix (Fin 2) (Fin 2) _).det = 1
  rw [this, det_one, semilocalAbs_one, finiteAdelicAbs_one, mul_one]

def RowCongruenceSubgroup (T : Set (Fin 2)) (N : ℕ) (v : Pl F) : Subgroup (GL (Fin 2) (Fv F v)) where
  carrier := {g | g ∈ IntegralGLSubgroup v (Fin 2) ∧ ∀ i ∈ T, ∀ j, ‖(g.val - 1) i j‖ ≤ ‖(N : Fv F v)‖}
  one_mem' := ⟨one_mem _, fun i _ j => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun i hi j => by
    rw [show (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) by simp [sub_mul], Matrix.add_apply,
      Matrix.mul_apply]
    refine norm_add_le_of_le_local (norm_sum_le_of_le_local _ _ (norm_nonneg _) fun k _ => ?_) (hb.2 i hi j)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 hb.1).1 k j)).trans (ha.2 i hi k)⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun i hi j => by
    rw [show (a⁻¹).val - 1 = -((a.val - 1) * (a⁻¹).val) by rw [sub_mul, a.mul_inv]; simp,
      Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    refine norm_sum_le_of_le_local _ _ (norm_nonneg _) fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGLSubgroup.1 ha.1).2 k j)).trans (ha.2 i hi k)⟩
variable {T : Set (Fin 2)} {N : ℕ}
theorem mem_Kl {v : Pl F} {g} : g ∈ RowCongruenceSubgroup T N v ↔
    g ∈ IntegralGLSubgroup v (Fin 2) ∧ ∀ i ∈ T, ∀ j, ‖(g.val - 1) i j‖ ≤ ‖(N : Fv F v)‖ := Iff.rfl
theorem Kl_open (hN : N ≠ 0) (v : Pl F) : IsOpen (RowCongruenceSubgroup T N v : Set (GL (Fin 2) (Fv F v))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h : ∀ i j, ∀ᶠ g : GL (Fin 2) (Fv F v) in 𝓝 1, ‖(g.val - 1) i j‖ ≤ ‖(N : Fv F v)‖ := fun i j =>
    ((isClopen_ball v _ (by simpa using hN)).isOpen.preimage
      ((gl_entry_cont i j).sub continuous_const)).mem_nhds (by simp)
  filter_upwards [integralGLSubgroup_open.mem_nhds (one_mem (IntegralGLSubgroup v (Fin 2))),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with g h1 h2
  exact ⟨h1, fun i _ => h2 i⟩
theorem Kl_unr {v : Pl F} (h : ‖(N : Fv F v)‖ = 1) {g} (hg : g ∈ IntegralGLSubgroup v (Fin 2)) : g ∈ RowCongruenceSubgroup T N v :=
  ⟨hg, fun i _ j => by
    rw [h, Matrix.sub_apply]
    refine norm_sub_le_of_le_local ((mem_integralGLSubgroup.1 hg).1 i j) ?_
    rw [Matrix.one_apply]; split_ifs <;> simp⟩
def KlA (S0 : Finset (Pl F)) (T : Set (Fin 2)) (N : ℕ) : Subgroup (GL (Fin 2) (Af F S0)) :=
  ⨅ v, (RowCongruenceSubgroup T N v.1).comap (GeneralLinearGroup.map (finiteAdeleEval v))
theorem mem_adelicLevelSubgroup {g} : g ∈ KlA S0 T N ↔ ∀ v, GeneralLinearGroup.map (finiteAdeleEval v) g ∈ RowCongruenceSubgroup T N v.1 := by
  simp [KlA, Subgroup.mem_iInf]
theorem isOpen_adelicLevelSubgroup (hN : N ≠ 0) : IsOpen (KlA S0 T N : Set (GL (Fin 2) (Af F S0))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h : ∀ i j, ∀ᶠ g : GL (Fin 2) (Af F S0) in 𝓝 1,
      toFiniteAdelesAway F S0 (N : F)⁻¹ * (g.val i j - (1 : Matrix (Fin 2) (Fin 2) _) i j) ∈ IntegralFiniteAdeles₃ F S0 := fun i j =>
    (isOpen_integralFiniteAdeles₃.preimage (continuous_const.mul ((gl_entry_cont i j).sub continuous_const))).mem_nhds
      (by simp [zero_mem])
  filter_upwards [(isOpen_adelicCongruenceGL (m := 0) (by simp)).mem_nhds (one_mem (KfL S0 (Fin 2) 0)),
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with g h1 h2
  refine mem_adelicLevelSubgroup.2 fun v => ⟨mem_adelicCongruenceGL_zero_iff.1 h1 v, fun i _ j => ?_⟩
  have h3 := h2 i j v
  have hp : 0 < ‖(N : Fv F v.1)‖ := by simpa using hN
  rw [map_mul, finiteAdeleEval_toFiniteAdelesAway, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ hp, map_sub] at h3
  have e : finiteAdeleEval v ((1 : Matrix (Fin 2) (Fin 2) (Af F S0)) i j) = (1 : Matrix (Fin 2) (Fin 2) _) i j := by
    rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [e] at h3
  exact h3
def PositiveLevelSubgroup (S0 : Finset (Pl F)) (w : InfinitePlace F) (T : Set (Fin 2)) (N : ℕ) : Subgroup (AdelicGLTwo F S0) where
  carrier := {g | 0 < (rR w g).val.det ∧ ∀ v, cmp v g ∈ RowCongruenceSubgroup T N v}
  one_mem' := ⟨by simp, fun v => by rw [map_one]; exact one_mem _⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, Units.val_mul, det_mul]; exact mul_pos ha.1 hb.1,
    fun v => by rw [map_mul]; exact mul_mem (ha.2 v) (hb.2 v)⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, coe_units_inv, det_nonsing_inv]; simpa using ha.1,
    fun v => by rw [map_inv]; exact inv_mem (ha.2 v)⟩
variable {w : InfinitePlace F}
theorem mem_positiveLevelSubgroup {g} : g ∈ PositiveLevelSubgroup S0 w T N ↔ 0 < (rR w g).val.det ∧ ∀ v, cmp v g ∈ RowCongruenceSubgroup T N v := Iff.rfl
theorem mem_positiveLevelSubgroup_iff_components {g} : g ∈ PositiveLevelSubgroup S0 w T N ↔ 0 < (rR w g).val.det ∧
    (∀ v : S0, GeneralLinearGroup.map (evS v) g.1 ∈ RowCongruenceSubgroup T N v.1) ∧ g.2 ∈ KlA S0 T N := by
  rw [mem_positiveLevelSubgroup, mem_adelicLevelSubgroup]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun v => cmp_S v g ▸ h v.1, fun v => cmp_f v g ▸ h v.1⟩,
    fun h v => ?_⟩
  by_cases hv : v ∈ S0
  · exact (cmp_S ⟨v, hv⟩ g).symm ▸ h.1 ⟨v, hv⟩
  · exact (cmp_f ⟨v, hv⟩ g).symm ▸ h.2 ⟨v, hv⟩
theorem isOpen_positiveLevelSubgroup (hN : N ≠ 0) : IsOpen (PositiveLevelSubgroup S0 w T N : Set (AdelicGLTwo F S0)) := by
  have : (PositiveLevelSubgroup S0 w T N : Set (AdelicGLTwo F S0)) = {g | 0 < (rR w g).val.det} ∩
      ((⋂ v : S0, {g | GeneralLinearGroup.map (evS v) g.1 ∈ RowCongruenceSubgroup T N v.1}) ∩ {g | g.2 ∈ KlA S0 T N}) := by
    ext g; simp [mem_positiveLevelSubgroup_iff_components]
  rw [this]
  exact (isOpen_lt continuous_const (gl_det_cont.comp (continuous_rR w))).inter
    ((isOpen_iInter_of_finite fun v => (Kl_open hN v.1).preimage
      ((glMap_cont (continuous_finitePlaceEval v)).comp continuous_fst)).inter ((isOpen_adelicLevelSubgroup hN).preimage continuous_snd))
end MaassForm
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
section nn
variable {A B : Type} [CommRing A] [CommRing B]
theorem nn_add (x y : A) : nn (x + y) = nn x * nn y := Units.ext (by simp [nn, add_comm])
theorem nn_comm (x y : A) : nn x * nn y = nn y * nn x := by rw [← nn_add, ← nn_add, add_comm]
theorem nn_map (f : A →+* B) (x : A) : GeneralLinearGroup.map f (nn x) = nn (f x) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [nn])
theorem nn_pow (M : ℕ) : nn (1 : A) ^ M = nn (M : A) := by
  induction M with
  | zero => exact Units.ext (by simp [nn, Matrix.one_fin_two])
  | succ k ih => rw [pow_succ, ih, ← nn_add]; simp
theorem nn_det (x : A) : (nn x).val.det = 1 := by simp [nn]
def wt0 : Fin 2 → ℤ := fun a => if a ≤ 0 then 1 else 0
theorem rad_nn {g : GL (Fin 2) A} (h : Rad wt0 g.val) : g = nn (g.val 0 1) := Units.ext (by
  ext i j; fin_cases i <;> fin_cases j
  · exact h 0 0 le_rfl
  · rfl
  · exact h 1 0 (by simp [wt0])
  · exact h 1 1 le_rfl)
theorem nn_smul (x : ℝ) (z : ℍ) : nn x • z = x +ᵥ z := by
  ext1
  rw [coe_smul_of_det_pos (by simp [nn])]
  simp [nn, num, denom, add_comm]
theorem conj_pow_dvd {G : Type} [Group G] {U : Subgroup G} {g a : G} {m M : ℕ} (h : g⁻¹ * a ^ m * g ∈ U)
    (d : m ∣ M) : g⁻¹ * a ^ M * g ∈ U := by
  obtain ⟨k, rfl⟩ := d
  have := pow_mem h k
  rwa [show g⁻¹ * a ^ m * g = g⁻¹ * a ^ m * g⁻¹⁻¹ by simp, conj_pow, inv_inv, ← pow_mul] at this
end nn
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {w : InfinitePlace F} {T : Set (Fin 2)} {N : ℕ}
theorem nn_integralGLSubgroup (v : Pl F) : nn (1 : Fv F v) ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [nn], by simp [nn_det]⟩
theorem exists_period (hN : N ≠ 0) (G : AdelicGLTwo F S0) :
    ∃ M : ℕ, 0 < M ∧ G⁻¹ * rationalToAdelicGL₃ (nn (M : F)) * G ∈ PositiveLevelSubgroup S0 w T N := by
  obtain ⟨M0, h0, hM0⟩ := pow_mem_open (isCompact_adelicCongruenceGL (S0 := S0) (ι := Fin 2) 0) (isOpen_adelicLevelSubgroup (T := T) hN)
    (a := nn 1) (mem_adelicCongruenceGL_zero_iff.2 fun v => by rw [nn_map, map_one]; exact nn_integralGLSubgroup _) G.2
  choose m hm hm' using fun v : S0 => pow_mem_open integralGLSubgroup_compact (Kl_open (T := T) hN v.1)
    (nn_integralGLSubgroup v.1) (cmp v.1 G)
  refine ⟨M0 * ∏ v, m v, mul_pos h0 (Finset.prod_pos fun v _ => hm v), mem_positiveLevelSubgroup_iff_components.2 ⟨?_, fun v => ?_, ?_⟩⟩
  · rw [map_mul, map_mul, rR_ratGL_eq_map, nn_map, Units.val_mul, Units.val_mul, det_mul, det_mul, nn_det,
      mul_one, ← det_mul, ← Units.val_mul, ← map_mul]
    simp
  · rw [← cmp_S, map_mul, map_mul, cmp_rat, nn_map, map_natCast, ← nn_pow, map_inv]
    exact conj_pow_dvd (hm' v) ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).mul_left _)
  · have := conj_pow_dvd hM0 (dvd_mul_right M0 (∏ v, m v))
    rw [nn_pow, ← map_natCast (toFiniteAdelesAway F S0), ← nn_map] at this
    exact this
theorem conj_realEmbedding_mem_positiveLevelSubgroup {h : GL (Fin 2) ℝ} (hd : 0 < h.val.det) (y : AdelicGLTwo F S0) :
    y * jR S0 h * y⁻¹ ∈ PositiveLevelSubgroup S0 w T N := by
  refine ⟨?_, fun v => ?_⟩
  · rw [map_mul, map_mul, rR_jR_eq_self, map_inv, Units.val_mul, Units.val_mul, det_mul, det_mul,
      mul_right_comm, ← det_mul, ← Units.val_mul]
    simpa using hd
  · rw [map_mul, map_mul, component_realEmbedding, mul_one, ← map_mul, mul_inv_cancel, map_one]; exact one_mem _
theorem exists_integral_of_rational_mem_positiveLevelSubgroup (ar : StArith) (hF : IsRat F) (hN : N ≠ 0) {γ : GL (Fin 2) F}
    (h : rationalToAdelicGL₃ γ ∈ PositiveLevelSubgroup S0 w T N) : ∃ δ : SL(2, ℤ), γ.val = δ.val.map (Int.cast : ℤ → F) ∧
      ∀ i ∈ T, ∀ j, (N : ℤ) ∣ (δ.val - 1) i j := by
  obtain ⟨a1, a2, -⟩ := ar.2 F hF
  have k := fun v => cmp_rat (S0 := S0) v γ ▸ h.2 v
  choose A hA using fun i j => a1 (γ.val i j) fun v => (mem_integralGLSubgroup.1 (k v).1).1 i j
  choose B hB using fun i j => a1 ((γ⁻¹).val i j) fun v => (mem_integralGLSubgroup.1 (k v).1).2 i j
  have eA : γ.val = (Int.castRingHom F).mapMatrix (Matrix.of A) := by ext i j; exact hA i j
  have eB : (γ⁻¹).val = (Int.castRingHom F).mapMatrix (Matrix.of B) := by ext i j; exact hB i j
  have d1 : (Matrix.of A).det * (Matrix.of B).det = 1 := by
    apply Int.cast_injective (α := F)
    have := congrArg det γ.mul_inv
    rw [det_mul, eB, eA, ← RingHom.map_det, ← RingHom.map_det] at this
    simpa using this
  have d2 : 0 < (Matrix.of A).det := by
    have := h.1
    rw [rR_ratGL_eq_map, show (GeneralLinearGroup.map (re w) γ).val = (re w).mapMatrix γ.val from rfl,
      ← RingHom.map_det, eA, ← RingHom.map_det] at this
    simpa using this
  refine ⟨⟨Matrix.of A, Int.eq_one_of_mul_eq_one_right d2.le d1⟩, eA, fun i hi j => a2 _ N hN fun v => ?_⟩
  have := (k v).2 i hi j
  rw [Matrix.sub_apply, show (GeneralLinearGroup.map (toV v) γ).val i j = toV v (γ.val i j) from rfl,
    hA, map_intCast] at this
  refine le_of_eq_of_le ?_ this
  by_cases e : i = j <;> simp [Matrix.one_apply, e]
def Lev (Γ : Subgroup SL(2, ℤ)) (T : Set (Fin 2)) (N : ℕ) : Prop :=
  N ≠ 0 ∧ ∀ δ : SL(2, ℤ), (∀ i ∈ T, ∀ j, (N : ℤ) ∣ (δ.val - 1) i j) → δ ∈ Γ
variable {Γ : Subgroup SL(2, ℤ)} {lam : ℂ} {f : ℍ → ℂ}
theorem rR_ratGL_smul_eq_of_integral {γ : GL (Fin 2) F} {δ : SL(2, ℤ)} (e : γ.val = δ.val.map (Int.cast : ℤ → F)) (z : ℍ) :
    rR w (rationalToAdelicGL₃ γ : AdelicGLTwo F S0) • z = δ • z := by
  have : rR w (rationalToAdelicGL₃ γ : AdelicGLTwo F S0) = SpecialLinearGroup.mapGL ℝ δ := Units.ext (by
    ext i j
    show re w (γ.val i j) = _
    rw [e]; simp)
  rw [this]; rfl
theorem inv_of (ar : StArith) (hF : IsRat F) (hL : Lev Γ T N) (hf : IsMaass Γ lam f) :
    Inv (ΓL F S0 (Fin 2)) (PositiveLevelSubgroup S0 w T N) (rR w) f := by
  intro γ hγ hu z
  obtain ⟨γ, rfl⟩ := mem_ΓL.1 hγ
  obtain ⟨δ, e, h⟩ := exists_integral_of_rational_mem_positiveLevelSubgroup ar hF hL.1 hu
  rw [rR_ratGL_smul_eq_of_integral e, hf.inv δ (hL.2 δ h)]
variable (S0 w T N f) in
abbrev AD : AdelicGLTwo F S0 → ℂ := ad (ΓL F S0 (Fin 2)) (PositiveLevelSubgroup S0 w T N) (rR w) f
theorem exists_Q (hF : IsRat F) (γ : GL (Fin 2) F) :
    ∃ α : GL (Fin 2) ℚ, GeneralLinearGroup.map (algebraMap ℚ F) α = γ :=
  let e := RingEquiv.ofBijective (algebraMap ℚ F) ⟨(algebraMap ℚ F).injective, hF⟩
  ⟨GeneralLinearGroup.map e.symm.toRingHom γ, Units.ext (by ext i j; exact e.apply_symm_apply _)⟩
theorem line_zero (ar : StArith) (cq : StCuspQ) (hF : IsRat F) (hL : Lev Γ T N) (hf : IsMaass Γ lam f)
    {G a : AdelicGLTwo F S0} {M : ℕ} (h0 : 0 < M) (hM : G⁻¹ * rationalToAdelicGL₃ (nn (M : F)) * G ∈ PositiveLevelSubgroup S0 w T N)
    (ha : a ∈ adelicUnipotentRadicalGL F S0 (Fin 2) wt0) :
    ∫ x in (0 : ℝ)..M, AD S0 w T N f (a * jR S0 (nn x) * G) = 0 := by
  have c := fun (y : AdelicGLTwo F S0) x => conj_realEmbedding_mem_positiveLevelSubgroup (w := w) (T := T) (N := N)
    (h := nn x) (by rw [nn_det]; exact one_pos) y
  have e (γ : AdelicGLTwo F S0) (x : ℝ) : γ * (a * jR S0 (nn x) * G) =
    (γ * a * jR S0 (nn x) * (γ * a)⁻¹) * (γ * (a * G)) := by group
  by_cases h : ∃ γ ∈ ΓL F S0 (Fin 2), γ * (a * G) ∈ PositiveLevelSubgroup S0 w T N
  · obtain ⟨γ, hγ, hu⟩ := h
    obtain ⟨γ0, rfl⟩ := mem_ΓL.1 hγ
    obtain ⟨α, rfl⟩ := exists_Q hF γ0
    obtain ⟨r1, r2⟩ := mem_adelicRadicalGL_iff.1 ha
    have cm : a * rationalToAdelicGL₃ (nn (M : F)) = rationalToAdelicGL₃ (nn (M : F)) * a := Prod.ext
      (by rw [Prod.fst_mul, Prod.fst_mul, rad_nn r1, rationalToAdelicGL₃, nn_map]; exact nn_comm _ _)
      (by rw [Prod.snd_mul, Prod.snd_mul, rad_nn r2, rationalToAdelicGL₃]; simp only [nn_map]; exact nn_comm _ _)
    have m := mul_mem (mul_mem hu hM) (inv_mem hu)
    rw [show ∀ y b : AdelicGLTwo F S0, y * (a * G) * (G⁻¹ * b * G) * (y * (a * G))⁻¹ = y * (a * b) * a⁻¹ * y⁻¹
      from fun y b => by group, cm, mul_assoc _ _ a⁻¹, mul_inv_cancel_right, ← rationalGL_inv, ← rationalGL_mul,
      ← rationalGL_mul] at m
    obtain ⟨δ, eδ, hδ⟩ := exists_integral_of_rational_mem_positiveLevelSubgroup ar hF hL.1 m
    rw [← map_natCast (algebraMap ℚ F), ← nn_map, ← map_inv, ← map_mul, ← map_mul] at eδ
    have z := cq Γ lam f hf α M h0 δ (hL.2 δ hδ) (by
      ext i j
      apply (algebraMap ℚ F).injective
      exact (congrFun (congrFun eδ i) j).trans (by simp)) (rR w (a * G) • I)
    refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_) z
    have ea : rR w a = nn ((rR w a).val 0 1) := rad_nn (r1.map (evR w))
    have eα : rR w (rationalToAdelicGL₃ (GeneralLinearGroup.map (algebraMap ℚ F) α) : AdelicGLTwo F S0) =
        GeneralLinearGroup.map (Rat.castHom ℝ) α := Units.ext (by
      ext i j; exact eq_ratCast ((re w).comp (algebraMap ℚ F)) _)
    show AD S0 w T N f _ = f _
    rw [AD, ad_eq (inv_of ar hF hL hf) hγ (by rw [e]; exact mul_mem (c _ x) hu), map_mul, map_mul, map_mul,
      rR_jR_eq_self, eα, ← nn_smul, map_mul, ea, nn_comm]
    simp only [mul_smul]
  · have : ∀ x, AD S0 w T N f (a * jR S0 (nn x) * G) = 0 := fun x => ad_zero fun ⟨γ, hγ, hu⟩ =>
      h ⟨γ, hγ, (Subgroup.mul_mem_cancel_left _ (c (γ * a) x)).1 (by rw [← e]; exact hu)⟩
    simp [this]
theorem cb2 (ar : StArith) (cq : StCuspQ) (hF : IsRat F) (hL : Lev Γ T N) (hf : IsMaass Γ lam f) :
    IsBoundedCuspFormGL2 fun y : AdelicGL2NormOne F S0 => AD S0 w T N f y.1 := by
  have hi := inv_of (S0 := S0) (w := w) ar hF hL hf
  have hc : Continuous (AD S0 w T N f) := ad_cont hi (isOpen_positiveLevelSubgroup hL.1) (continuous_rR w) (IsSmoothOnUpperHalfPlane.cont hf.smooth)
  obtain ⟨C, hC⟩ := ad_bdd (Γ := ΓL F S0 (Fin 2)) (U := PositiveLevelSubgroup S0 w T N) (r := rR w) hf.bdd
  refine ⟨hc.comp continuous_subtype_val, ⟨C, fun y => hC _⟩, fun γ hγ y => ad_left hi hγ _, ?_⟩
  rintro V ⟨c, ⟨b, hb⟩, rfl⟩ ν E q g
  obtain rfl : c = 0 := by omega
  obtain ⟨M, h0, hM⟩ := exists_period (w := w) (T := T) hL.1 g.1
  have mem (x : ℝ) : jR S0 (nn x) ∈ adelicUnipotentRadicalGL F S0 (Fin 2) wt0 := mem_adelicRadicalGL_iff.2 ⟨fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [wt0, jR, jM, nn] at h ⊢ <;> rfl, Rad.one _⟩
  refine cusp_abs q (hc.comp (by fun_prop)) ⟨C, fun _ => hC _⟩ (fun γ hγ u => ?_)
    (n := fun x => ⟨⟨jR S0 (nn x), jR_mem_G2_of_det_eq_one (nn_det x)⟩, mem x⟩) ?_ (Nat.cast_pos.2 h0)
    fun u => line_zero ar cq hF hL hf h0 hM u.2
  · exact (congrArg _ (mul_assoc γ.1.1 u.1.1 g.1)).trans (ad_left hi hγ _)
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (cont_gl ?_ ?_)
      continuous_const) _) _ <;> intro i j <;>
      refine Continuous.prodMk (continuous_pi fun _ => ?_) continuous_const <;>
      fin_cases i <;> fin_cases j <;> simp [nn] <;> fun_prop
end MaassForm
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {w : InfinitePlace F} {T : Set (Fin 2)} {N : ℕ} {Γ : Subgroup SL(2, ℤ)} {lam : ℂ} {f : ℍ → ℂ}
theorem isRealPlaceLift_eq_realEmbedding {h : SL(2, ℝ)} {y : AdelicGL2NormOne F S0} (l : IsRealPlaceLift h y) :
    y.1 = jR S0 (SpecialLinearGroup.mapGL ℝ h) :=
  Prod.ext (Units.ext (Matrix.ext fun i j => (l.2 i j).trans (by simp [jR, jM]))) l.1
theorem det_mapGL (h : SL(2, ℝ)) : (SpecialLinearGroup.mapGL ℝ h).val.det = 1 := by simp
theorem jR_mapGL_mem_UU (h : SL(2, ℝ)) : jR S0 (SpecialLinearGroup.mapGL ℝ h) ∈ PositiveLevelSubgroup S0 w T N := by
  simpa using conj_realEmbedding_mem_positiveLevelSubgroup (S0 := S0) (w := w) (T := T) (N := N) (h := SpecialLinearGroup.mapGL ℝ h)
    (by rw [det_mapGL]; exact one_pos) 1
theorem ad_ne (ar : StArith) (hF : IsRat F) (hL : Lev Γ T N) (hf : IsMaass Γ lam f) :
    (fun y : AdelicGL2NormOne F S0 => AD S0 w T N f y.1) ≠ 0 := fun h => hf.ne (funext fun z => by
  have := congrFun h ⟨_, jR_mem_G2_of_det_eq_one (det_mapGL z.toSL2R)⟩
  simp only [AD] at this
  rw [ad_eq (inv_of ar hF hL hf) (one_mem _) (by rw [one_mul]; exact jR_mapGL_mem_UU _), one_mul, rR_jR_eq_self] at this
  rw [← toSL2R_smul_I z]
  exact this)
theorem isWeightZeroEigenfunction_adelicLift (ar : StArith) (hF : IsRat F) (hL : Lev Γ T N) (hf : IsMaass Γ lam f) :
    IsWeightZeroEigenfunction lam fun y : AdelicGL2NormOne F S0 => AD S0 w T N f y.1 := by
  intro g
  by_cases h : ∃ γ ∈ ΓL F S0 (Fin 2), γ * g.1 ∈ PositiveLevelSubgroup S0 w T N
  · obtain ⟨γ, hγ, hu⟩ := h
    obtain ⟨s, l⟩ := stLapInv f _ hu.1 hf.smooth
    refine ⟨_, s, fun z => (l z).trans (hf.eig _), fun h y hy => ?_⟩
    show AD S0 w T N f (g.1 * y.1) = _
    rw [isRealPlaceLift_eq_realEmbedding hy, AD, ad_eq (inv_of ar hF hL hf) hγ
      (by rw [← mul_assoc]; exact mul_mem hu (jR_mapGL_mem_UU _)), ← mul_assoc, map_mul, mul_smul, rR_jR_eq_self]
    rfl
  · refine ⟨fun _ => 0, contDiffOn_const, fun z => ?_, fun k y hy => ?_⟩
    · have this (u : ℂ) : dd u (fun _ => 0) = fun _ => 0 := funext fun _ => by simp [dd]
      simp [hyperbolicLaplacian, this]
    · show AD S0 w T N f (g.1 * y.1) = _
      rw [isRealPlaceLift_eq_realEmbedding hy]
      exact ad_zero (mt (supp_mul (jR_mapGL_mem_UU _)).1 h)
theorem lev_cong (h : IsCongruenceSubgroup Γ) : ∃ N, Lev Γ Set.univ N := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, fun δ hδ => h (Gamma_mem.2 ?_)⟩
  have := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 (hδ i trivial j)
  exact ⟨by simpa [sub_eq_zero] using this 0 0, by simpa using this 0 1, by simpa using this 1 0,
    by simpa [sub_eq_zero] using this 1 1⟩
theorem lev_one (hN : N ≠ 0) : Lev (Gamma1 N) {1} N := by
  refine ⟨hN, fun δ hδ => (Gamma1_mem N δ).2 ?_⟩
  have := fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 (hδ 1 rfl j)
  have c : ((δ 1 0 : ℤ) : ZMod N) = 0 := by simpa using this 0
  have d : ((δ 1 1 : ℤ) : ZMod N) = 1 := by simpa [sub_eq_zero] using this 1
  have e := congrArg (Int.cast : ℤ → ZMod N) δ.det_coe
  rw [det_fin_two] at e
  push_cast at e
  exact ⟨by simpa [c, d] using e, d, c⟩
theorem selOf_of (ar : StArith) : SelOf := by
  intro W D disc rd R Γ lam f hΓ hf
  obtain ⟨N, hL⟩ := lev_cong hΓ
  obtain ⟨v₀, -⟩ := (ar.2 _ ar.1).2.2 2 Nat.prime_two
  obtain ⟨w⟩ : Nonempty (InfinitePlace RatAsTotallyRealField.K) := inferInstance
  have c := cb2 (S0 := {v₀}) (w := w) ar stCuspQ ar.1 hL hf
  obtain ⟨ρ, hρ⟩ := disc v₀ _ c (ad_ne ar ar.1 hL hf)
  obtain ⟨ε, ε', s₁, s₂, hp, rfl⟩ := rd v₀ ρ _ lam w c (isWeightZeroEigenfunction_adelicLift ar ar.1 hL hf) hρ
  exact (R RatAsTotallyRealField _ (by simpa using (D.cusp RatAsTotallyRealField v₀).rank ρ 0 inferInstance)).2 w ε ε' s₁ s₂ hp
end MaassForm
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
section mat
variable {A B : Type} [Field A] [CharZero A] [Field B] [CharZero B] {p : ℕ} (hp : p.Prime)
theorem map_heckeCosetRepresentative (f : A →+* B) (i) : GeneralLinearGroup.map f (al A p hp i) = al B p hp i :=
  Units.ext (by ext a b; cases i <;> fin_cases a <;> fin_cases b <;> simp [al])
theorem al_some_inv_val (b : Fin p) :
    ((al A p hp (some b))⁻¹).val = !![(p : A)⁻¹, ((b : ℕ) : A) / p; 0, 1] := by
  have : (p : A) ≠ 0 := by simpa using hp.ne_zero
  refine Units.inv_eq_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [al, this]
  field_simp; ring
theorem al_none_inv_val : ((al A p hp none)⁻¹).val = !![1, 0; 0, (p : A)⁻¹] := by
  have : (p : A) ≠ 0 := by simpa using hp.ne_zero
  refine Units.inv_eq_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [al, this]
theorem det_heckeRepresentative (i) : (al A p hp i).val.det = p := by cases i <;> simp [al]
variable (A) in
def integralMatrixToGL (δ : SL(2, ℤ)) : GL (Fin 2) A :=
  GeneralLinearGroup.map (Int.castRingHom A) (SpecialLinearGroup.toGL δ)
theorem iz_val_eq_intCast (δ : SL(2, ℤ)) :
    (integralMatrixToGL A δ).val = !![((δ 0 0 : ℤ) : A), (δ 0 1 : ℤ); (δ 1 0 : ℤ), (δ 1 1 : ℤ)] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl
theorem integralEmbedding_inv (δ : SL(2, ℤ)) : integralMatrixToGL A δ⁻¹ = (integralMatrixToGL A δ)⁻¹ := by rw [integralMatrixToGL, map_inv, map_inv]; rfl
theorem mapGL_map (f : A →+* B) (δ : SL(2, ℤ)) :
    GeneralLinearGroup.map f (integralMatrixToGL A δ) = integralMatrixToGL B δ :=
  Units.ext (by ext a b; exact map_intCast f _)
variable (A) in
def be (δ : SL(2, ℤ)) : Option (Fin p) → GL (Fin 2) A
  | some b => (al A p hp (some b))⁻¹
  | none => integralMatrixToGL A δ * (al A p hp none)⁻¹
variable (A) in
def sc : GL (Fin 2) A := GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (p : A) (by simpa using hp.ne_zero))
theorem sc_val : (sc A hp).val = !![(p : A), 0; 0, p] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sc, Matrix.natCast_apply]
theorem sc_comm (g : GL (Fin 2) A) : sc A hp * g = g * sc A hp := Units.ext (by
  rw [Units.val_mul, Units.val_mul, sc_val, Matrix.eta_fin_two g.val]; simp [mul_comm])
theorem map_be_ringHom (f : A →+* B) (δ i) : GeneralLinearGroup.map f (be A hp δ i) = be B hp δ i := by
  cases i <;> simp only [be, map_mul, map_inv, map_heckeCosetRepresentative, mapGL_map]
theorem sc_map (f : A →+* B) : GeneralLinearGroup.map f (sc A hp) = sc B hp :=
  Units.ext (by
    show (sc A hp).val.map f = _
    rw [sc_val, sc_val]; ext a b; fin_cases a <;> fin_cases b <;> simp)
theorem det_inv' (g : GL (Fin 2) A) : (g⁻¹).val.det = g.val.det⁻¹ := by
  rw [coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv']
theorem mapGL_det (δ : SL(2, ℤ)) : (integralMatrixToGL A δ).val.det = 1 := by
  have := (Int.castRingHom A).map_det δ.val
  rw [δ.det_coe, map_one] at this
  exact this.symm
theorem det_be_eq_inv (δ i) : (be A hp δ i).val.det = (p : A)⁻¹ := by
  cases i
  · rw [be, Units.val_mul, det_mul, mapGL_det, det_inv', det_heckeRepresentative, one_mul]
  · rw [be, det_inv', det_heckeRepresentative]
end mat
section loc
variable {F : Type} [Field F] [NumberField F] {p N : ℕ} (hp : p.Prime) {v : Pl F} {δ : SL(2, ℤ)}
theorem nrm_int (n : ℤ) : ‖(n : Fv F v)‖ ≤ 1 := by
  have := norm_toCompletion_integer_le_one (v := v) (n : 𝓞 F)
  rwa [show ((n : 𝓞 F) : F) = n from map_intCast (algebraMap (𝓞 F) F) n, map_intCast] at this
theorem nrm_nat (n : ℕ) : ‖(n : Fv F v)‖ ≤ 1 := Int.cast_natCast (R := Fv F v) n ▸ nrm_int (v := v) n
theorem integralMatrix_two_by_two {a b c d : Fv F v} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    IsIntegralMatrix₃ v !![a, b; c, d] := fun i j => by
  fin_cases i <;> fin_cases j
  exacts [ha, hb, hc, hd]
theorem n0 : ‖(0 : Fv F v)‖ ≤ 1 := by simp
theorem n1 : ‖(1 : Fv F v)‖ ≤ 1 := by simp
theorem mapGL_K (δ : SL(2, ℤ)) : integralMatrixToGL (Fv F v) δ ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨fun i j => nrm_int (v := v) (δ i j), by rw [mapGL_det, norm_one]⟩
theorem al_mem_integralGL (h : ‖(p : Fv F v)‖ = 1) (i) : al (Fv F v) p hp i ∈ IntegralGLSubgroup v (Fin 2) :=
  mem_integralGL_iff_norm_det.2 ⟨by
    cases i
    · exact integralMatrix_two_by_two n1 n0 n0 h.le
    · exact integralMatrix_two_by_two h.le (by rw [norm_neg]; exact nrm_nat _) n0 n1, by rw [det_heckeRepresentative, h]⟩
theorem be_mul_al_mem_integralGL (i) : be (Fv F v) hp δ i * al _ p hp i ∈ IntegralGLSubgroup v (Fin 2) := by
  cases i
  · rw [be, inv_mul_cancel_right]; exact mapGL_K δ
  · rw [be, inv_mul_cancel]; exact one_mem _
theorem mem_rowCongruenceSubgroup_of_bottom_row {g : GL (Fin 2) (Fv F v)} (hg : g ∈ IntegralGLSubgroup v (Fin 2)) {x y : Fv F v} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (h0 : g.val 1 0 = x * N) (h1 : g.val 1 1 = 1 + y * N) : g ∈ RowCongruenceSubgroup {1} N v := by
  refine ⟨hg, ?_⟩
  rintro _ rfl j
  fin_cases j
  · have : (g.val - 1) 1 0 = x * N := by simp [h0]
    exact (congrArg _ this).trans_le (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hx)
  · have : (g.val - 1) 1 1 = y * N := by simp [h1]
    exact (congrArg _ this).trans_le (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hy)
theorem be_mem_Kl (h : ‖(p : Fv F v)‖ = 1) (c : δ 1 0 = N) (d : δ 1 1 = p) (i) :
    be (Fv F v) hp δ i ∈ RowCongruenceSubgroup {1} N v := by
  have : (p : Fv F v) ≠ 0 := by simpa using hp.ne_zero
  cases i
  · refine mem_rowCongruenceSubgroup_of_bottom_row (mul_mem (mapGL_K δ) (inv_mem (al_mem_integralGL hp h _))) n1 n0 ?_ ?_ <;>
      rw [be, Units.val_mul, al_none_inv_val, iz_val_eq_intCast] <;> simp [c, d, this]
  · refine mem_rowCongruenceSubgroup_of_bottom_row (inv_mem (al_mem_integralGL hp h _)) n0 n0 ?_ ?_ <;> rw [be, al_some_inv_val] <;> simp
theorem scalar_mul_inv_mem_rowCongruenceSubgroup (h : ‖(p : Fv F v)‖ = 1) (c : δ 1 0 = N) (d : δ 1 1 = p) :
    sc (Fv F v) hp * integralMatrixToGL _ δ⁻¹ ∈ RowCongruenceSubgroup {1} N v := by
  have e := congrArg (Int.cast : ℤ → Fv F v) δ.det_coe
  rw [det_fin_two, c, d] at e
  push_cast at e
  refine mem_rowCongruenceSubgroup_of_bottom_row (x := -p) (mul_mem (mem_integralGL_iff_norm_det.2 ⟨?_, ?_⟩) (mapGL_K _)) (by rw [norm_neg, h])
    (nrm_int (δ 0 1)) ?_ ?_
  · rw [sc_val]; exact integralMatrix_two_by_two h.le n0 n0 h.le
  · rw [sc_val]; simp [h]
  · rw [Units.val_mul, sc_val, iz_val_eq_intCast]; simp [adjugate_fin_two, c]
  · rw [Units.val_mul, sc_val, iz_val_eq_intCast]; simp [adjugate_fin_two]
    linear_combination e
theorem integral_scalar_mul_heckeCosetRepresentative_inv (i) : IsIntegralMatrix₃ v (sc (Fv F v) hp * (al _ p hp i)⁻¹).val := by
  have : (p : Fv F v) ≠ 0 := by simpa using hp.ne_zero
  rw [Units.val_mul, sc_val]
  cases i with
  | none =>
    rw [al_none_inv_val]
    convert integralMatrix_two_by_two (nrm_nat (v := v) p) n0 n0 n1 using 1
    simp [this]
  | some b =>
    rw [al_some_inv_val]
    convert integralMatrix_two_by_two n1 (nrm_nat (v := v) b) n0 (nrm_nat (v := v) p) using 1
    simp [this, mul_div_cancel₀]
end loc
theorem exists_delta {p N : ℕ} (hp : p.Prime) (h : ¬ p ∣ N) :
    ∃ δ : SL(2, ℤ), δ 1 0 = N ∧ δ 1 1 = p := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  exact ⟨⟨!![a, -b; N, p], by rw [det_fin_two_of]; linear_combination e⟩, rfl, rfl⟩
theorem sum_cosets_eq_sqrt_mul_hecke {p N : ℕ} (hp : p.Prime) {χ lam f} (hf : IsMaassCuspFormGamma0 N χ lam f) {δ : SL(2, ℤ)}
    (c : δ 1 0 = N) (d : δ 1 1 = p) (z : ℍ) :
    ∑ i, f (be ℝ hp δ i • z) = (Real.sqrt p : ℂ) * hecke χ p hp.pos f z := by
  have h0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (p : ℂ) ≠ 0 := by simpa using hp.ne_zero
  rw [hecke, mul_inv_cancel_left₀ (by simpa using hp.ne_zero), Fintype.sum_option]
  congr 1
  · have := hf.neb δ (Gamma0_mem.2 (by simp [c])) ((al ℝ p hp none)⁻¹ • z)
    rw [be, mul_smul]
    refine this.trans ?_
    rw [d, Int.cast_natCast]
    congr 2
    ext1
    rw [coe_smul_of_det_pos (by rw [GeneralLinearGroup.val_det_apply, det_inv', det_heckeRepresentative]; positivity)]
    simp only [num, denom, al_none_inv_val]
    simp [aff, mul_comm]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    ext1
    rw [be, coe_smul_of_det_pos (by rw [GeneralLinearGroup.val_det_apply, det_inv', det_heckeRepresentative]; positivity)]
    simp only [num, denom, al_some_inv_val]
    simp [aff]
end MaassForm
end
end
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {w : InfinitePlace F} {T : Set (Fin 2)} {N p : ℕ} {lam : ℂ} {f : ℍ → ℂ}
theorem ad_lift (hi : Inv (ΓL F S0 (Fin 2)) (PositiveLevelSubgroup S0 w T N) (rR w) f) {l} {y : AdelicGL2NormOne F S0} (h : IsNormOneLift l y)
    (G : AdelicGLTwo F S0) : AD S0 w T N f (G * y.1) = AD S0 w T N f (G * (1, l)) := by
  obtain ⟨rfl, t, ht, e⟩ := h
  have e1 : y.1.1.val = jM S0 (diagonal fun _ => t) := by
    rw [e]; refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp [jM]
    · simp [jM, h]; rfl
  have e2 : rR w ((y.1.1, 1) : AdelicGLTwo F S0) = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 t ht.ne') :=
    Units.ext (by
      show y.1.1.val.map _ = _
      rw [e1, jM_map_evR]; rfl)
  have : y.1 = (1, y.1.2) * (y.1.1, 1) := by simp
  conv_lhs => rw [this, ← mul_assoc]
  refine ad_right hi ⟨?_, fun v => ?_⟩ (by rw [e2, glScalar_smul]) _
  · rw [e2]; simp; positivity
  · rw [cmp_of (g := (y.1.1, 1)) rfl e1]; exact one_mem _
def eV (v : Pf F S0) (g : GL (Fin 2) (Fv F v.1)) : AdelicGLTwo F S0 := (1, localToFiniteAdelicGL₂ v g)
theorem rR_one_prod_eq_one (l) : rR w ((1, l) : AdelicGLTwo F S0) = 1 := map_one (GeneralLinearGroup.map (evR w))
theorem cmp_eV (v : Pf F S0) (g) : cmp v.1 (eV v g) = g := (cmp_f v _).trans (finitePlaceEmbeddingGL_spec v g).1
theorem cmp_eV_ne (v : Pf F S0) (g) {u : Pl F} (h : u ≠ v.1) : cmp u (eV v g) = 1 := by
  by_cases hu : u ∈ S0
  · exact (cmp_S ⟨u, hu⟩ _).trans (map_one _)
  · exact (cmp_f ⟨u, hu⟩ _).trans ((finitePlaceEmbeddingGL_spec v g).2 _ fun e => h (congrArg Subtype.val e))
theorem one_prod_mem_positiveLevelSubgroup {l} (h : l ∈ KlA S0 T N) : ((1, l) : AdelicGLTwo F S0) ∈ PositiveLevelSubgroup S0 w T N :=
  mem_positiveLevelSubgroup_iff_components.2 ⟨by rw [rR_one_prod_eq_one]; simp, fun v => by rw [map_one]; exact one_mem _, h⟩
theorem det_rR_ratGL (γ : GL (Fin 2) F) : (rR w (rationalToAdelicGL₃ γ : AdelicGLTwo F S0)).val.det = re w γ.val.det :=
  ((re w).map_det _).symm
section hecke
variable (hp : p.Prime) {v : Pf F S0} (hv : ‖(p : Fv F v.1)‖ = (p : ℝ)⁻¹)
  (ho : ∀ u : Pl F, u ≠ v.1 → ‖(p : Fv F u)‖ = 1) (hN : ‖(N : Fv F v.1)‖ = 1) {δ : SL(2, ℤ)}
  (c : δ 1 0 = N) (d : δ 1 1 = p)
include ho hN c d
theorem fwd {u : AdelicGLTwo F S0} (hu : u ∈ PositiveLevelSubgroup S0 w {1} N) {i j}
    (h : (al _ p hp j)⁻¹ * (cmp v.1 u * al _ p hp i) ∈ IntegralGLSubgroup v.1 (Fin 2)) :
    rationalToAdelicGL₃ (be F hp δ j) * (u * eV v (al _ p hp i)) ∈ PositiveLevelSubgroup S0 w {1} N := by
  refine ⟨?_, fun x => ?_⟩
  · rw [map_mul, map_mul, eV, rR_one_prod_eq_one, mul_one, Units.val_mul, det_mul, det_rR_ratGL, det_be_eq_inv]
    exact mul_pos (by simpa using hp.pos) hu.1
  · rw [map_mul, map_mul, cmp_rat, map_be_ringHom]
    by_cases e : x = v.1
    · subst e
      rw [cmp_eV]
      refine Kl_unr hN ?_
      simpa [mul_assoc] using mul_mem (be_mul_al_mem_integralGL (δ := δ) hp j) h
    · rw [cmp_eV_ne v _ e, mul_one]
      exact mul_mem (be_mem_Kl hp (ho x e) c d j) (hu.2 x)
include hv
theorem bwd (hF : IsRat F) {g : AdelicGLTwo F S0} {i} (hu : g * eV v (al _ p hp i) ∈ PositiveLevelSubgroup S0 w {1} N) :
    ∃ γ : GL (Fin 2) F, rationalToAdelicGL₃ γ * g ∈ PositiveLevelSubgroup S0 w {1} N := by
  have k := (hu.2 v.1).1
  rw [map_mul, cmp_eV] at k
  have p0 : (p : Fv F v.1) ≠ 0 := by simpa using hp.ne_zero
  obtain ⟨j, hj⟩ := (stCoset F hF p hp v.1 hv).1
    (cmp v.1 g * al _ p hp i * (sc _ hp * (al _ p hp i)⁻¹))
    (by rw [Units.val_mul]; exact (mem_integralGLSubgroup.1 k).1.mul (integral_scalar_mul_heckeCosetRepresentative_inv hp i))
    (by
      rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup k, Units.val_mul, det_mul, det_inv', det_heckeRepresentative,
        sc_val, det_fin_two_of, one_mul, ← hv]
      congr 1; field_simp; ring)
  refine ⟨sc F hp * integralMatrixToGL F δ⁻¹ * be F hp δ j, ?_, fun x => ?_⟩
  · have := hu.1
    rw [map_mul, eV, rR_one_prod_eq_one, mul_one] at this
    rw [map_mul, Units.val_mul, det_mul, det_rR_ratGL, Units.val_mul, det_mul, Units.val_mul, det_mul,
      det_be_eq_inv, mapGL_det, sc_val]
    refine mul_pos ?_ this
    have := hp.pos
    simp; positivity
  · rw [map_mul, cmp_rat, map_mul, map_mul, map_be_ringHom, sc_map, mapGL_map]
    by_cases e : x = v.1
    · subst e
      refine Kl_unr hN ?_
      have := mul_mem (mapGL_K δ⁻¹) (mul_mem (be_mul_al_mem_integralGL (δ := δ) hp j) hj)
      rw [sc_comm, mul_assoc (cmp _ g), mul_inv_cancel_left, mul_assoc (be _ _ _ _),
        mul_inv_cancel_left, ← mul_assoc, ← mul_assoc, ← sc_comm, ← mul_assoc, ← mul_assoc] at this
      exact this
    · have := hu.2 x
      rw [map_mul, cmp_eV_ne v _ e, mul_one] at this
      exact mul_mem (mul_mem (scalar_mul_inv_mem_rowCongruenceSubgroup hp (ho x e) c d) (be_mem_Kl hp (ho x e) c d j)) this
theorem ad_hecke (hF : IsRat F) (h0 : N ≠ 0) {χ} (hf : IsMaassCuspFormGamma0 N χ lam f) {a : ℂ}
    (ha : ∀ z, hecke χ p hp.pos f z = a * f z) (G : AdelicGLTwo F S0) :
    ∑ i, AD S0 w {1} N f (G * eV v (al _ p hp i)) = (Real.sqrt p * a) * AD S0 w {1} N f G := by
  have hi := inv_of (S0 := S0) (w := w) stArith hF (lev_one h0) hf.toIsMaass
  by_cases h : ∃ γ ∈ ΓL F S0 (Fin 2), γ * G ∈ PositiveLevelSubgroup S0 w {1} N
  · obtain ⟨γ, hγ, hu⟩ := h
    obtain ⟨σ, hσ⟩ := (stCoset F hF p hp v.1 hv).2 _ (hu.2 v.1).1
    have e (i) : AD S0 w {1} N f (G * eV v (al _ p hp i)) =
        f (be ℝ hp δ (σ i) • rR w (γ * G) • I) := by
      rw [AD, ← ad_left hi hγ, ← mul_assoc, ad_eq hi (mem_ΓL.2 ⟨_, rfl⟩)
        (fwd hp ho hN c d hu (hσ i)), map_mul, map_mul _ (γ * G), rR_ratGL_eq_map, map_be_ringHom, eV, rR_one_prod_eq_one, mul_one,
        mul_smul]
    rw [Finset.sum_congr rfl fun i _ => e i,
      Equiv.sum_comp σ fun j => f (be ℝ hp δ j • rR w (γ * G) • I), sum_cosets_eq_sqrt_mul_hecke hp hf c d, ha, AD,
      ad_eq hi hγ hu, mul_assoc]
  · rw [AD, ad_zero h, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ad_zero fun ⟨γ, hγ, hu⟩ => h ?_
    obtain ⟨β, hβ⟩ := bwd hp hv ho hN c d hF (g := γ * G) (by rwa [mul_assoc])
    exact ⟨rationalToAdelicGL₃ β * γ, mul_mem (mem_ΓL.2 ⟨_, rfl⟩) hγ, by rwa [mul_assoc]⟩
end hecke
theorem ramOf : RamOf := by
  intro G RC N χ lam f p hp a h0 hpN hf ha
  obtain ⟨v, v₀, hne, hv, ho, hN⟩ := (stArith.2 _ stArith.1).2.2 p hp
  obtain ⟨w⟩ : Nonempty (InfinitePlace RatAsTotallyRealField.K) := inferInstance
  obtain ⟨δ, c, d⟩ := exists_delta hp hpN
  have hi := inv_of (S0 := {v₀}) (w := w) stArith stArith.1 (lev_one h0) hf.toIsMaass
  let v' : Pf RatAsTotallyRealField.K {v₀} := ⟨v, by simpa using hne⟩
  have b := bound_of_adelic G RC hp v' hv
    (cb2 (w := w) stArith stCuspQ stArith.1 (lev_one h0) hf.toIsMaass)
    (ad_ne stArith stArith.1 (lev_one h0) hf.toIsMaass) (KlA {v₀} {1} N) (isOpen_adelicLevelSubgroup h0)
    (fun l hl y hy => funext fun g => (ad_lift hi hy g.1).trans
      (ad_right hi (one_prod_mem_positiveLevelSubgroup hl) (by rw [rR_one_prod_eq_one, one_smul]) _))
    (fun k hk => mem_adelicLevelSubgroup.2 fun u => by
      by_cases e : u = v'
      · subst e; rw [(finitePlaceEmbeddingGL_spec _ k).1]; exact Kl_unr (hN N hpN) hk
      · rw [(finitePlaceEmbeddingGL_spec v' k).2 u e]; exact one_mem _)
    (Real.sqrt p * a) fun y hy => funext fun g => by
      rw [Finset.sum_apply]
      exact (Finset.sum_congr rfl fun i _ => ad_lift hi (hy i) g.1).trans
        (ad_hecke hp (v := v') hv ho (hN N hpN) c d stArith.1 h0 hf ha g.1)
  have s : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.le, mul_comm] at b
  exact le_of_mul_le_mul_right b s
theorem selOf : SelOf := selOf_of stArith
end MaassForm
end
end
