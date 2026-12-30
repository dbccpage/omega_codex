import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.GodementMeasureLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Gln.Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GodementMeasure
open AdelicSymplecticBasics AdelicThetaCover E2
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev AdelicSiegelUnipotent (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :=
  adelicUnipotentRadicalSp (F := F) (n := n) S0 (maximalParabolicWeight n n)
theorem continuous_adelicSiegelLevi_map : Continuous (mA : AdelicGL F S0 (Fin n) → GA F S0 n) := by
  have h1 (w) : Continuous (evR (S0 := S0) w) := (continuous_apply w).comp continuous_fst
  have h2 (w : S0) : Continuous (evS w) := (continuous_apply w).comp continuous_snd
  exact ((continuous_pi fun w => continuous_siegelLevi₂.comp ((glMap_cont (h1 w)).comp continuous_fst)).prodMk
    (continuous_pi fun w => continuous_siegelLevi₂.comp ((glMap_cont (h2 w)).comp continuous_fst))).prodMk
    (continuous_siegelLevi₂.comp continuous_snd)
theorem adelicMaximalCompact_isCompact : IsCompact (AdelicMaximalCompactSp S0 n : Set (GA F S0 n)) := by
  convert (((isCompact_univ_pi fun _ : InfinitePlace F => Kre_compact (n := n)).prod
    (isCompact_univ_pi fun v : S0 => isCompact_integralSp (n := n) (v := v.1))).prod (Kf_compact (S0 := S0) (n := n))) using 1
  ext g; simp [AdelicMaximalCompactSp, and_assoc]
def cU (a : AdelicGL F S0 (Fin n)) : AdelicSiegelUnipotent F S0 n ≃ₜ* AdelicSiegelUnipotent F S0 n := conjSubgroupEquiv₂ (mA a) fun u =>
  ⟨mA_conj_mem_siegelRadical a, fun h => by simpa [adelicSiegelLevi_inv, mul_assoc] using mA_conj_mem_siegelRadical a⁻¹ h⟩
theorem leviConjugation_coe (a : AdelicGL F S0 (Fin n)) (u) : (cU a u).1 = mA a * u.1 * (mA a)⁻¹ := rfl
theorem map_leviConjugation_normOne (l : LeviMeasureData F S0 n) (h1 : l.m.μ.IsMulRightInvariant) (h2 : l.m.μ l.m.D < ⊤) {ν E}
    (hq : IsQ (ΓG S0 n) (AdelicSiegelUnipotent F S0 n) ν E) (a : NormOneAdelicGL F S0 n) : ν.map (cU a.1) = ν := by
  have := l.m.haar
  have := hq.1
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : AdelicSiegelUnipotent F S0 n)
  refine map_triv (c := fun a : NormOneAdelicGL F S0 n => cU a.1) l.m.fd (NeZero.ne _) h2.ne hV.measurableSet
    (Measure.measure_pos_of_mem_nhds ν hV1).ne' hV.measure_lt_top.ne (Continuous.measurable ?_)
    (fun x y u => Subtype.ext ?_) (fun x => ?_) (fun γ => ?_) a
  · have := (continuous_adelicSiegelLevi_map (F := F) (S0 := S0) (n := n)).comp
      ((continuous_subtype_val.comp continuous_fst : Continuous fun p : NormOneAdelicGL F S0 n × AdelicSiegelUnipotent F S0 n => p.1.1))
    exact ((this.mul (continuous_subtype_val.comp continuous_snd)).mul this.inv).subtype_mk _
  · simp only [leviConjugation_coe, Subgroup.coe_mul, adelicSiegelLevi_mul]; group
  · have := (cU x.1).isHaarMeasure_map ν
    obtain ⟨c, hc, e⟩ := haar_eq_smul (ν.map (cU x.1)) ν
    exact ⟨c, ENNReal.coe_ne_zero.2 hc, ENNReal.coe_ne_top, e⟩
  · obtain ⟨g, hg⟩ := mem_ΓL.1 γ.2
    have : mA γ.1.1 ∈ ΓG S0 n := mem_ΓG.2 ⟨mS g, (mA_ratGL_eq_siegelLevi g).symm.trans (congrArg mA hg)⟩
    exact (hq.iso (cU γ.1.1) fun u => conj_mem_iff this u.1).meas_eq hq
def rU (g : GA F S0 n) (p : InfinitePlace F × Sym2 (Fin n)) : ℝ := Sym2.lift
  ⟨fun i j => ((g.1.1 p.1).val (.inl i) (.inr j) + (g.1.1 p.1).val (.inl j) (.inr i)) / 2,
    fun _ _ => congrArg (· / 2) (add_comm _ _)⟩ p.2
def sy (x : InfinitePlace F × Sym2 (Fin n) → ℝ) (w : InfinitePlace F) : Sym n ℝ :=
  ⟨of fun i j => x (w, s(i, j)), by ext i j; simp [Sym2.eq_swap]⟩
theorem rU_apply_eq_of_eq_nS {g : GA F S0 n} {w b} (h : g.1.1 w = nS b) (i j) : rU g (w, s(i, j)) = b.1 i j := by
  have : b.1 j i = b.1 i j := congrFun (congrFun b.2 i) j
  simp [rU, h, siegelUnipotent_val, this]
theorem continuous_realUnipotentCoordinate : Continuous (rU : GA F S0 n → _) := continuous_pi fun ⟨w, s⟩ => by
  induction s using Sym2.ind with | _ i j => ?_
  have h := fun a b => (continuous_symplectic_entry a b).comp (by fun_prop : Continuous fun g : GA F S0 n => g.1.1 w)
  exact ((h _ _).add (h _ _)).div_const _
theorem continuous_symmetricPart (w : InfinitePlace F) : Continuous fun x => sy (n := n) x w :=
  (continuous_matrix fun i j => continuous_apply (w, s(i, j))).subtype_mk _
theorem U_re (u : AdelicSiegelUnipotent F S0 n) (w) : u.1.1.1 w = nS (sy (rU u.1) w) := by
  obtain ⟨b, hb⟩ := (exists_siegelUnipotent_components_of_mem_radical u.2).1 w
  rw [hb]; congr 1
  exact Subtype.ext (Matrix.ext fun i j => (rU_apply_eq_of_eq_nS hb i j).symm)
def jU (x : InfinitePlace F × Sym2 (Fin n) → ℝ) : AdelicSiegelUnipotent F S0 n := ⟨((fun w => nS (sy x w), 1), 1),
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => mem_siegelRadical_iff.2 ⟨_, rfl⟩, fun _ => one_mem _, one_mem _⟩⟩
theorem realUnipotentCoordinate_embedding_mul (x) (u : AdelicSiegelUnipotent F S0 n) : rU (jU x * u).1 = x + rU u.1 := funext fun ⟨w, s⟩ => by
  induction s using Sym2.ind with | _ i j => ?_
  exact rU_apply_eq_of_eq_nS (b := sy x w + sy (rU u.1) w) (by rw [siegelUnipotent_add₂, ← U_re]; rfl) i j
variable [NeZero n]
theorem realUnipotentCoordinate_splitCenter (t : ℝ) (u : AdelicSiegelUnipotent F S0 n) : rU (cU (zA S0 n t) u).1 = Real.exp (2 * t) • rU u.1 :=
  funext fun ⟨w, s⟩ => by
  induction s using Sym2.ind with | _ i j => ?_
  have : (cU (zA S0 n t) u).1.1.1 w = nS (symCongruence (GeneralLinearGroup.map (evR w) (zA S0 n t).1).val
      (sy (rU u.1) w)) := by
    rw [← siegelLevi_conj_siegelUnipotent, ← U_re]; rfl
  rw [rU_apply_eq_of_eq_nS this]
  have e : (GeneralLinearGroup.map (evR w) (zA (F := F) S0 n t).1).val = diagonal fun _ => Real.exp t := by
    ext i j; by_cases h : i = j <;> simp [zA, HeckeIntegralRelation.eR, evR, diagonal_apply, h]
  rw [e]
  simp [symCongruence, sy, two_mul, Real.exp_add, mul_right_comm]
theorem z_fin (t : ℝ) (u : AdelicSiegelUnipotent F S0 n) : (cU (zA S0 n t) u).1.1.2 = u.1.1.2 ∧ (cU (zA S0 n t) u).1.2 = u.1.2 := by
  have h1 : (mA (zA S0 n t) : GA F S0 n).1.2 = 1 := funext fun v => by
    show mS _ = 1
    rw [← siegelLevi_one₂]; congr 1; ext i j
    simp [zA, HeckeIntegralRelation.eR, evS, diagonal_apply, one_apply, apply_ite]
  have h2 : (mA (zA S0 n t) : GA F S0 n).2 = 1 := siegelLevi_one₂
  simp [leviConjugation_coe, h1, h2]
theorem scale (ν : Measure (AdelicSiegelUnipotent F S0 n)) [ν.IsHaarMeasure] : ∃ V : Set (AdelicSiegelUnipotent F S0 n), IsCompact V ∧
    ∃ v : ℝ≥0∞, v ≠ 0 ∧ v ≠ ∞ ∧ ∀ t : ℝ, ν (cU (zA S0 n (-t)) ⁻¹' V) =
      ENNReal.ofReal (Real.exp (Fintype.card (InfinitePlace F) * n * (n + 1) * t)) * v := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n)
  let f : AdelicSiegelUnipotent F S0 n → GS F S0 n × FiniteAdelicSymplecticGroup F S0 n := fun u => (u.1.1.2, u.1.2)
  have hf : Continuous f := by fun_prop
  let r : AdelicSiegelUnipotent F S0 n → _ := fun u => rU u.1
  have hr : Continuous r := continuous_realUnipotentCoordinate.comp continuous_subtype_val
  have hW : MeasurableSet (f ⁻¹' K) := (hK.isClosed.preimage hf).measurableSet
  let lam := (ν.restrict (f ⁻¹' K)).map r
  have hl : ∀ B, MeasurableSet B → lam B = ν (r ⁻¹' B ∩ f ⁻¹' K) := fun B hB => by
    rw [Measure.map_apply hr.measurable hB, Measure.restrict_apply (hr.measurable hB)]
  have hc : ∀ B, IsCompact B → IsCompact (r ⁻¹' B ∩ f ⁻¹' K) := fun B hB => by
    have c1 : Continuous fun p : (InfinitePlace F × Sym2 (Fin n) → ℝ) × GS F S0 n × FiniteAdelicSymplecticGroup F S0 n =>
        (((fun w => nS (sy p.1 w), p.2.1), p.2.2) : GA F S0 n) :=
      ((continuous_pi fun w => continuous_siegelUnipotent.comp ((continuous_symmetricPart w).comp continuous_fst)).prodMk
        (by fun_prop)).prodMk (by fun_prop)
    refine ((isClosed_adelicRadicalSp _).isClosedEmbedding_subtypeVal.isCompact_preimage ((hB.prod hK).image c1)).of_isClosed_subset
      ((hB.isClosed.preimage hr).inter (hK.isClosed.preimage hf)) fun u hu => ⟨(r u, f u), hu, ?_⟩
    exact Prod.ext (Prod.ext (funext fun w => (U_re u w).symm) rfl) rfl
  have : lam.IsAddLeftInvariant := (forall_measure_preimage_add_iff lam).1 fun x B hB => by
    rw [hl _ hB, hl _ (measurable_const_add x hB), ← measure_preimage_mul ν (jU x) (r ⁻¹' B ∩ _)]
    congr 1; ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, r, realUnipotentCoordinate_embedding_mul]
    exact and_congr_right fun _ => by simp [f, jU]
  have h0 : lam (Metric.closedBall 0 1) ≠ 0 := by
    rw [hl _ measurableSet_closedBall]
    refine (Measure.measure_pos_of_mem_nhds ν (x := 1) (inter_mem (hr.continuousAt.preimage_mem_nhds ?_)
      (hf.continuousAt.preimage_mem_nhds hK1))).ne'
    have : r 1 = 0 := funext fun ⟨w, s⟩ => by
      induction s using Sym2.ind with | _ i j => ?_
      exact rU_apply_eq_of_eq_nS (b := 0) siegelUnipotent_zero₂.symm i j
    rw [this]; exact Metric.closedBall_mem_nhds _ one_pos
  have : lam.IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior lam _
    (isCompact_closedBall 0 1) ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ one_pos)⟩ h0
    (by rw [hl _ measurableSet_closedBall]; exact (hc _ (isCompact_closedBall 0 1)).measure_lt_top.ne)
  refine ⟨_, hc _ (isCompact_closedBall 0 1), _, h0, (isCompact_closedBall 0 1).measure_lt_top.ne, fun t => ?_⟩
  have e := Measure.addHaar_preimage_smul lam (Real.exp_ne_zero (2 * -t)) (Metric.closedBall 0 1)
  rw [hl _ (measurable_const_smul _ measurableSet_closedBall)] at e
  convert e using 2
  · ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, r, f, realUnipotentCoordinate_splitCenter, z_fin]
  · rw [← Real.exp_nat_mul, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Sym2.card, Fintype.card_fin, Nat.cast_mul, Nat.cast_choose_two]
    congr 2; push_cast; ring
end SymplecticTransfer.GodementMeasure
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GodementMeasure
open AdelicSymplecticBasics AdelicThetaCover E2
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
abbrev ΓP (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :=
  (ΓL F S0 (Fin n)).subgroupOf (G1 F S0 (Fin n)) × (ΓG S0 n).subgroupOf (AdelicSiegelUnipotent F S0 n)
def dn (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ := Fintype.card (InfinitePlace F) * Fintype.card (Fin n)
def sl (j : ℤ) : Set (GA F S0 n) := {y | ⌊Real.log (AdelicIwasawaHeight y) / dn F n⌋ = j}
theorem sl_meas (j : ℤ) : MeasurableSet (sl j : Set (GA F S0 n)) :=
  (Int.measurable_floor.comp (continuous_adelicHeight.measurable.log.div_const _)) (measurableSet_singleton j)
theorem slice (l : LeviMeasureData F S0 n) (h1 : l.m.μ.IsMulRightInvariant) (h2 : l.m.μ l.m.D < ⊤) {ν E}
    (hq : IsQ (ΓG S0 n) (AdelicSiegelUnipotent F S0 n) ν E) (μ : Measure (GA F S0 n)) [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : GA F S0 n → ℝ≥0∞, Measurable h → ∀ N : ℝ≥0∞,
      (∀ y, ∑' p : ΓP F S0 n, h (mA p.1.1.1 * p.2.1.1 * y) ≤ N) → ∀ j : ℤ,
      ∫⁻ y in sl j, h y ∂μ ≤ ENNReal.ofReal (Real.exp (-(dn F n * (n + 1) * j))) * (C * N) := by
  have := l.m.haar
  have : SigmaFinite l.m.μ := Measure.IsHaarMeasure.sigmaFinite _
  have : SFinite l.m.μ := instSFiniteOfSigmaFinite
  have := hq.1
  obtain ⟨V, hV, v, v0, v1, hv⟩ := scale ν
  obtain ⟨B, hB, hB1⟩ := exists_compact_mem_nhds (1 : NormOneAdelicGL F S0 n)
  have b0 : l.m.μ B ≠ 0 := (Measure.measure_pos_of_mem_nhds _ hB1).ne'
  have b1 : l.m.μ B ≠ ∞ := hB.measure_lt_top.ne
  let φ : (AdelicSiegelUnipotent F S0 n × NormOneAdelicGL F S0 n) × ℝ × GA F S0 n → GA F S0 n := fun p =>
    p.1.1.1⁻¹ * (mA p.1.2.1)⁻¹ * mA (zA S0 n p.2.1) * p.2.2
  have hφ : Continuous φ := by
    have := continuous_adelicSiegelLevi_map (F := F) (S0 := S0) (n := n)
    have := continuous_splitCenter (F := F) (S0 := S0) (n := n)
    fun_prop
  have hW := ((hV.prod hB).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod adelicMaximalCompact_isCompact)).image hφ
  set W := φ '' _
  refine ⟨(v * l.m.μ B)⁻¹ * (l.m.μ l.m.D * μ W), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (mul_ne_zero v0 b0))
    (ENNReal.mul_ne_top h2.ne hW.measure_lt_top.ne), fun h hh N hN j => ?_⟩
  have ci : Continuous fun m : NormOneAdelicGL F S0 n => mA m.1 := continuous_adelicSiegelLevi_map.comp continuous_subtype_val
  have hq' : Measurable fun p : NormOneAdelicGL F S0 n × AdelicSiegelUnipotent F S0 n => mA p.1.1 * p.2.1 := 
    ((ci.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hWj : MeasurableSet ((fun y => (mA (zA S0 n j))⁻¹ * y) ⁻¹' W) := measurable_const_mul _ hW.measurableSet
  have key := core μ (l.m.μ.prod ν) hq' hh (unfold (i := adelicSiegelLeviHom.comp (G1 F S0 _).subtype) (j := (AdelicSiegelUnipotent F S0 n).subtype)
    l.m.fd hq.2.1 ci.measurable continuous_subtype_val.measurable (c := fun m => cU m.1)
    (fun m => (cU m.1).continuous.measurable) (fun m u => by
      show mA m.1 * u.1 = mA m.1 * u.1 * (mA m.1)⁻¹ * mA m.1
      group) (map_leviConjugation_normOne l h1 h2 hq) hh hN) hWj (sl_meas j)
    (κ := ENNReal.ofReal (Real.exp (dn F n * (n + 1) * j)) * (v * l.m.μ B)) fun y hy => ?_
  · rw [measure_preimage_mul, hq.2.2.1, mul_one] at key
    have e : ENNReal.ofReal (Real.exp (-(dn F n * (n + 1) * j))) * (v * l.m.μ B)⁻¹ *
        (ENNReal.ofReal (Real.exp (dn F n * (n + 1) * j)) * (v * l.m.μ B)) = 1 := by
      rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel (mul_ne_zero v0 b0) (ENNReal.mul_ne_top v1 b1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    rw [← one_mul (∫⁻ y in sl j, h y ∂μ), ← e, mul_assoc]
    exact (mul_le_mul_right key _).trans (le_of_eq (by ring))
  obtain ⟨a, u, hu, k, hk, rfl⟩ := adelic_iwasawa_siegel y
  have ht : ⌊tA a⌋ = j := by rw [← hy, adelicIwasawaHeight_eq_absDet a hu hk]; rfl
  refine le_trans ?_ (Measure.prod_apply (hWj.preimage (hq'.inv.mul_const (mA a * u * k)))).ge
  rw [← mul_assoc, ← measure_preimage_mul _ (pj a)⁻¹ B, ← setLIntegral_const]
  refine (setLIntegral_mono' (measurable_const_mul _ hB.measurableSet) fun m hm => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have e := hv j
  rw [show (Fintype.card (InfinitePlace F) * n : ℝ) = dn F n by simp [dn]] at e
  rw [← e, ← measure_preimage_mul _ (cU (m.1⁻¹ * a) ⟨u, hu⟩)⁻¹]
  refine measure_mono fun x hx => ⟨((_, _), tA a - j, k), ⟨⟨hx, hm⟩, ⟨?_, ?_⟩, hk⟩, ?_⟩
  · rw [← ht]; linarith [Int.floor_le (tA a)]
  · rw [← ht]; linarith [Int.lt_floor_add_one (tA a)]
  · have e1 : mA (m.1⁻¹ * a) = mA (zA S0 n j) * ((mA ((pj a)⁻¹ * m).1)⁻¹ * mA (zA S0 n (tA a - j))) := by
      rw [← adelicSiegelLevi_inv, ← adelicSiegelLevi_mul, ← adelicSiegelLevi_mul, ← splitCenter_comm, ← mul_assoc, ← splitCenter_add]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, normOneProjection_val, _root_.mul_inv_rev, inv_inv]
      rw [← mul_assoc, splitCenter_comm, mul_assoc _ (zA _ _ _), ← mul_assoc (zA _ _ _), ← splitCenter_add]
      simp [splitCenter_zero]
    have e2 : mA (zA S0 n (-j)) = (mA (zA (F := F) S0 n j))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← adelicSiegelLevi_mul, ← splitCenter_add]; simp [splitCenter_zero, adelicSiegelLevi_one])
    have e3 : mA a = mA m.1 * mA (m.1⁻¹ * a) := by rw [← adelicSiegelLevi_mul]; simp
    simp only [φ, leviConjugation_coe, Subgroup.coe_mul (AdelicSiegelUnipotent F S0 n), Subgroup.coe_inv (AdelicSiegelUnipotent F S0 n), e2, Pi.inv_apply]
    rw [e3, e1]; group
def Ψ (x t : ℝ) : ℝ := min (t ^ x) t
theorem summable_weight_exp {D x : ℝ} (hD : 0 < D) (hx : (n : ℝ) + 1 < x) :
    Summable fun j : ℤ => Ψ x (Real.exp (D * (j + 1))) * Real.exp (-(D * (n + 1) * j)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have nn : ∀ j : ℤ, 0 ≤ Ψ x (Real.exp (D * (j + 1))) * Real.exp (-(D * (n + 1) * j)) := fun j =>
    mul_nonneg (le_min (by positivity) (by positivity)) (by positivity)
  refine .of_nat_of_neg (.of_nonneg_of_le (fun k => nn _) (fun k => ?_)
    ((Real.summable_exp_nat_mul_iff.2 (show -(D * n) < 0 by nlinarith)).mul_left (Real.exp D)))
    (.of_nonneg_of_le (fun k => nn _) (fun k => ?_)
    ((Real.summable_exp_nat_mul_iff.2 (show -(D * (x - n - 1)) < 0 by nlinarith)).mul_left (Real.exp (D * x))))
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (le_of_eq ?_)
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
theorem Ψ_mono {x s t : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (h : s ≤ t) : Ψ x s ≤ Ψ x t :=
  min_le_min (Real.rpow_le_rpow hs h hx) h
theorem Ψ_nonneg {x s : ℝ} (hs : 0 ≤ s) : 0 ≤ Ψ x s := le_min (Real.rpow_nonneg hs _) hs
theorem int_bd (l : LeviMeasureData F S0 n) (h1 : l.m.μ.IsMulRightInvariant) (h2 : l.m.μ l.m.D < ⊤) {ν E}
    (hq : IsQ (ΓG S0 n) (AdelicSiegelUnipotent F S0 n) ν E) (μ : Measure (GA F S0 n)) [μ.IsHaarMeasure] {x : ℝ}
    (hx : (n : ℝ) + 1 < x) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : GA F S0 n → ℝ≥0∞, Measurable h → ∀ N : ℝ≥0∞,
      (∀ y, ∑' p : ΓP F S0 n, h (mA p.1.1.1 * p.2.1.1 * y) ≤ N) →
      ∫⁻ y, ENNReal.ofReal (Ψ x (AdelicIwasawaHeight y)) * h y ∂μ ≤ C * N := by
  obtain ⟨C, hC, H⟩ := slice l h1 h2 hq μ
  have hD : 0 < dn F n := HeckeIntegralRelation.dn_pos
  have x0 : 0 ≤ x := le_trans (by positivity) hx.le
  refine ⟨(∑' j : ℤ, ENNReal.ofReal (Ψ x (Real.exp (dn F n * (j + 1))) * Real.exp (-(dn F n * (n + 1) * j)))) * C,
    ENNReal.mul_ne_top (summable_weight_exp hD hx).tsum_ofReal_ne_top hC, fun h hh N hN => ?_⟩
  have : (Set.univ : Set (GA F S0 n)) = ⋃ j, sl j := (Set.iUnion_eq_univ_iff.2 fun y => ⟨⌊Real.log (AdelicIwasawaHeight y) / dn F n⌋, rfl⟩).symm
  rw [← setLIntegral_univ, this, mul_assoc, ← ENNReal.tsum_mul_right]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun j => ?_)
  rw [ENNReal.ofReal_mul (Ψ_nonneg (Real.exp_pos _).le), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (H h hh N hN j) _)
  rw [← lintegral_const_mul _ hh]
  refine setLIntegral_mono' (sl_meas j) fun y hy => mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Ψ_mono x0 (adelicHeight_pos y).le ?_)) _
  rw [← Real.log_le_iff_le_exp (adelicHeight_pos y), ← div_le_iff₀' hD, ← show _ = j from hy]
  exact (Int.lt_floor_add_one _).le
end SymplecticTransfer.GodementMeasure
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GodementMeasure
open AdelicSymplecticBasics AdelicThetaCover E2
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
theorem exists_const_mul_HA_le_HA_mul_of_isCompact {Ω : Set (GA F S0 n)} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ g, ∀ y ∈ Ω, c * AdelicIwasawaHeight g ≤ AdelicIwasawaHeight (g * y) := by
  obtain ⟨c, c0, hc⟩ := (adelicMaximalCompact_isCompact.mul hΩ).exists_forall_le' (a := 0) continuous_adelicHeight.continuousOn fun y _ => adelicHeight_pos y
  refine ⟨min c 1, lt_min c0 one_pos, min_le_right _ _, fun g y hy => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := adelic_iwasawa_siegel g
  rw [adelicIwasawaHeight_eq_absDet a hu hk, mul_assoc _ k, adelicHeight_siegelParabolic_mul a hu, mul_comm]
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hc _ ⟨k, hk, y, hy, rfl⟩)) (abDet_pos a).le
theorem Ψ_low {x c t : ℝ} (hx : 1 ≤ x) (c0 : 0 < c) (c1 : c ≤ 1) (ht : 0 ≤ t) : c ^ x * Ψ x t ≤ Ψ x (c * t) := by
  have : c ^ x ≤ c := by simpa using Real.rpow_le_rpow_of_exponent_ge c0 c1 hx
  refine le_min ?_ (mul_le_mul this (min_le_right _ _) (Ψ_nonneg ht) c0.le)
  rw [Real.mul_rpow c0.le ht]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg c0.le _)
theorem Ψ_up {x t M : ℝ} (hx : 1 ≤ x) (ht : 0 < t) (hM : 1 ≤ M) (h : Ψ x t ≤ M) : t ^ x ≤ M ^ x * Ψ x t := by
  have m1 : 1 ≤ M ^ x := Real.one_le_rpow hM (by linarith)
  rcases le_total t 1 with t1 | t1
  · have : t ^ x ≤ t := by simpa using Real.rpow_le_rpow_of_exponent_ge ht t1 hx
    rw [Ψ, min_eq_left this]
    exact le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) m1
  · have : t ≤ t ^ x := by simpa using Real.rpow_le_rpow_of_exponent_le t1 hx
    rw [Ψ, min_eq_right this] at *
    exact (Real.rpow_le_rpow ht.le h (by linarith)).trans (le_mul_of_one_le_right (by linarith) t1)
theorem inj_sum {Rp : Set (Sp n F)} (hR : IsRepsP Rp) (f : GA F S0 n → ℝ≥0∞) (y : GA F S0 n) :
    ∑' p : ΓP F S0 n, ∑' r : Rp, f ((ιG S0 r.1)⁻¹ * (mA p.1.1.1 * p.2.1.1 * y)) ≤
      ∑' γ : ΓG S0 n, f (γ.1⁻¹ * y) := by
  choose a ha using fun γ : (ΓL F S0 (Fin n)).subgroupOf (G1 F S0 (Fin n)) => mem_ΓL.1 γ.2
  have ex : ∀ δ : (ΓG S0 n).subgroupOf (AdelicSiegelUnipotent F S0 n), ∃ β, δ.1.1 = ιG S0 (nS β) := fun δ => by
    obtain ⟨γ, h⟩ := mem_ΓG.1 δ.2
    have h' : δ.1.1 = ιG S0 γ := h.symm
    obtain ⟨β, rfl⟩ := mem_siegelRadical_iff.1 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (h' ▸ δ.1.2))
    exact ⟨β, h'⟩
  choose b hb using ex
  have ha' : ∀ γ, γ.1.1 = rationalToAdelicGL₃ (a γ) := fun γ => (ha γ).symm
  rw [← ENNReal.tsum_prod]
  refine le_trans (le_of_eq (tsum_congr fun p => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun p : ΓP F S0 n × Rp => (⟨ιG S0 ((mS (a p.1.1) * nS (b p.1.2))⁻¹ * p.2.1), mem_ΓG.2 ⟨_, rfl⟩⟩ : ΓG S0 n))
    (fun ⟨⟨γ, δ⟩, r⟩ ⟨⟨γ', δ'⟩, r'⟩ e => ?_) _)
  · simp only [ha', hb, mA_ratGL_eq_siegelLevi, ιG_mul, ιG_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
  · have e1 : (mS (a γ) * nS (b δ))⁻¹ * r.1 = (mS (a γ') * nS (b δ'))⁻¹ * r'.1 :=
      ιG_injective (congrArg Subtype.val e)
    obtain ⟨x, -, hx⟩ := hR r.1
    have e2 : r = r' := Subtype.ext ((hx _ ⟨r.2, 1, 0, by simp⟩).trans (hx _ ⟨r'.2, a γ * (a γ')⁻¹,
      symCongruence (a γ').val (b δ + -b δ'), by
        rw [← siegelLevi_conj_siegelUnipotent, siegelLevi_mul, siegelLevi_inv, siegelUnipotent_add₂, siegelUnipotent_neg₂, eq_mul_of_inv_mul_eq e1]; group⟩).symm)
    subst e2
    obtain ⟨e3, e4⟩ := siegelLevi_mul_siegelUnipotent_inj (inv_injective (mul_right_cancel e1))
    exact Prod.ext (Prod.ext (Subtype.ext (Subtype.ext (by rw [ha', ha', e3])))
      (Subtype.ext (Subtype.ext (by rw [hb, hb, e4])))) rfl
theorem psi_sum (l : LeviMeasureData F S0 n) (h1 : l.m.μ.IsMulRightInvariant) (h2 : l.m.μ l.m.D < ⊤) {ν E}
    (hq : IsQ (ΓG S0 n) (AdelicSiegelUnipotent F S0 n) ν E) {Rp : Set (Sp n F)} (hR : IsRepsP Rp) {x : ℝ} (hx : (n : ℝ) + 1 < x) :
    ∃ B r : ℝ, 0 ≤ B ∧ ∀ g : GA F S0 n, ∀ s : Finset Rp,
      ∑ γ ∈ s, Ψ x (AdelicIwasawaHeight (ιG S0 γ.1 * g)) ≤ B * (1 + htA g) ^ r := by
  let μ : Measure (GA F S0 n) := Measure.haar
  obtain ⟨C, hC, H⟩ := int_bd l h1 h2 hq μ hx
  obtain ⟨Ω, hΩ, hΩ1⟩ := exists_compact_mem_nhds (1 : GA F S0 n)
  obtain ⟨c, c0, c1, hc⟩ := exists_const_mul_HA_le_HA_mul_of_isCompact hΩ
  obtain ⟨K, r, K0, hK⟩ := PoincareSeriesBound.count (tCount F S0 n) hΩ
  have x1 : 1 ≤ x := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hx.le
  have w0 : 0 < μ.real Ω := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ hΩ1).ne' hΩ.measure_lt_top.ne
  have cx : 0 < c ^ x := Real.rpow_pos_of_pos c0 x
  refine ⟨(c ^ x * μ.real Ω)⁻¹ * (C.toReal * K), r, by positivity, fun g s => ?_⟩
  have hg : 0 < (1 + htA g) ^ r := Real.rpow_pos_of_pos (add_pos one_pos (htA_pos g)) r
  let f : GA F S0 n → ℝ≥0∞ := {y | g⁻¹ * y ∈ Ω}.indicator fun _ => 1
  have fm : Measurable f := measurable_const.indicator (measurable_const_mul _ hΩ.measurableSet)
  have pm : Measurable fun y : GA F S0 n => ENNReal.ofReal (Ψ x (AdelicIwasawaHeight y)) :=
    ((continuous_adelicHeight.measurable.pow_const x).min continuous_adelicHeight.measurable).ennreal_ofReal
  have key := H (fun y => ∑' γ : Rp, f ((ιG S0 γ.1)⁻¹ * y)) (Measurable.ennreal_tsum fun γ => by fun_prop) _
    fun y => (inj_sum hR f y).trans (hK g y)
  simp only [← ENNReal.tsum_mul_left] at key
  rw [lintegral_tsum fun γ => Measurable.aemeasurable (by fun_prop), abs_of_pos hg] at key
  have low : ∀ γ : Rp, ENNReal.ofReal (c ^ x * μ.real Ω * Ψ x (AdelicIwasawaHeight (ιG S0 γ.1 * g))) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ x (AdelicIwasawaHeight y)) * f ((ιG S0 γ.1)⁻¹ * y) ∂μ := fun γ => by
    have p0 := (adelicHeight_pos (ιG S0 γ.1 * g)).le
    rw [← lintegral_mul_left_eq_self _ (ιG S0 γ.1 * g), mul_right_comm, ENNReal.ofReal_mul' w0.le,
      ofReal_measureReal hΩ.measure_lt_top.ne, ← setLIntegral_const]
    refine (setLIntegral_mono' hΩ.measurableSet fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [show f _ = 1 from Set.indicator_of_mem (by simpa [mul_assoc] using hy) _, mul_one]
    exact ENNReal.ofReal_le_ofReal ((Ψ_low x1 c0 c1 p0).trans (Ψ_mono (by linarith) (by positivity) (hc _ y hy)))
  have k2 := ((ENNReal.sum_le_tsum s).trans (ENNReal.tsum_le_tsum low)).trans key
  rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ => mul_nonneg (by positivity) (Ψ_nonneg (adelicHeight_pos _).le),
    ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.mul_sum] at k2
  rw [mul_assoc, le_inv_mul_iff₀ (by positivity), mul_assoc C.toReal]
  exact k2
theorem inGod_of (l : LeviMeasureData F S0 n) (h1 : l.m.μ.IsMulRightInvariant) (h2 : l.m.μ l.m.D < ⊤)
    (hq : ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) : GodementModerateGrowth (F := F) S0 n := by
  intro Rp hR x hx
  obtain ⟨ν, E, hq⟩ := hq
  obtain ⟨B, r, B0, H⟩ := psi_sum l h1 h2 hq hR hx
  have x1 : 1 ≤ x := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hx.le
  refine ⟨(B + 1) ^ (x + 1), |r| * (x + 1), fun g s => ?_⟩
  have g1 : 1 ≤ 1 + htA g := le_add_of_nonneg_right (htA_pos g).le
  have a1 : 1 ≤ (1 + htA g) ^ |r| := Real.one_le_rpow g1 (abs_nonneg r)
  set M := (B + 1) * (1 + htA g) ^ |r| with hM
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) a1
  have H' : ∀ s : Finset Rp, ∑ γ ∈ s, Ψ x (AdelicIwasawaHeight (ιG S0 γ.1 * g)) ≤ M := fun s => (H g s).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le g1 (le_abs_self r)) (by positivity) (by linarith))
  refine (Finset.sum_le_sum fun γ _ => Ψ_up x1 (adelicHeight_pos _) M1 (by simpa using H' {γ})).trans ?_
  rw [← Finset.mul_sum, Real.rpow_mul (by linarith), ← Real.mul_rpow (by linarith) (by linarith), ← hM,
    Real.rpow_add_one (by linarith)]
  exact mul_le_mul_of_nonneg_left (H' s) (by positivity)
end SymplecticTransfer.GodementMeasure
namespace SymplecticTransfer
open AdelicSymplecticBasics
theorem inGod {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} (hn : 1 ≤ n)
    (l : LeviMeasureData F S0 n) (spec : InSpecL l) (qU : ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) :
    GodementModerateGrowth (F := F) S0 n :=
  have : NeZero n := ⟨by omega⟩
  GodementMeasure.inGod_of l spec.1 spec.2.1 qU
theorem inputsEis_of {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
    {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
    {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} (hn : 1 ≤ n) (eps : IsEps C M ε)
    (loc : ∀ v : Pf F S0, InBern n v.1 ∧ InSep n v.1 ∧ InGen n (ψ.loc v) ∧ InSupp n (ψ.loc v) ∧ KirillovRestrictionOnto n (ψ.loc v))
    (gam : InGamMul ψ m σ0 ℒ) (spec : InSpecL l) (four : InFourier ψ l) (flath : FlathUniquenessGL ψ l) (bdd : InBddL l)
    (pw : PeterWeylDensity) (whR : WhittakerUniquenessSemilocal ψ m σ0) (eis : InEis ψ M C l ε) (rs : RankinSelbergFunctionalEquation ψ m σ0 ℒ l) (prod : InProdHaar)
    (qU : ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) ν E) : InputsEis ψ m σ0 ℒ M C l ε :=
  ⟨eps, loc, gam, spec, four, flath, bdd, pw, whR, eis, rs, inGod hn l spec qU, prod, qU⟩
end SymplecticTransfer
end
end
