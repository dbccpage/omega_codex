import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.BlockMatrices
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.TowerPoint

open Complex Matrix Filter Topology MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace O
open Raw
variable {n n' : ℕ}

theorem analyticAt_comp_index (e : Fin n → Fin n') (ξ) : AnalyticAt ℂ (fun ξ : Fin n' → ℂ => ξ ∘ e) ξ :=
  analyticAt_pi_iff.2 fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (e i)).analyticAt ξ
theorem partialDeriv_comp_index (e : Fin n → Fin n') {G : Fn n} (h : AnalyticAt ℂ G 0) (j) :
    partialDerivAt j (fun ξ => G (ξ ∘ e)) =ᶠ[𝓝 0] fun ξ => fderiv ℂ G (ξ ∘ e) (Pi.single j 1 ∘ e) := by
  filter_upwards [(analyticAt_comp_index e 0).continuousAt.eventually h.eventually_analyticAt] with ξ k
  exact congrArg (· (Pi.single j 1)) (k.differentiableAt.hasFDerivAt.comp ξ
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n' => ℂ) (e i)).hasFDerivAt).fderiv
theorem split {σ : Type} {d : σ →₀ ℕ} {k} (h : d k ≠ 0) : ∃ c, d = c + Finsupp.single k 1 :=
  ⟨d - Finsupp.single k 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero h))).symm⟩
theorem coeff_taylorSeries_comp_injective {e : Fin n → Fin n'} (he : e.Injective) (m : ℕ) : ∀ d : Fin n →₀ ℕ, d.degree = m → ∀ {G : Fn n}, AnalyticAt ℂ G 0 →
    coeff (d.mapDomain e) (tc fun ξ => G (ξ ∘ e)) = coeff d (tc G) := by
  induction m with
  | zero =>
    intro d hd G _
    rw [(Finsupp.degree_eq_zero_iff d).1 hd, Finsupp.mapDomain_zero, taylorCoeff_zero₄, taylorCoeff_zero₄]; rfl
  | succ m ih =>
    intro d hd G h
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 (show d ≠ 0 by rintro rfl; simp at hd)
    obtain ⟨c, rfl⟩ := split hk
    refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (c k)) ?_
    rw [← coeff_taylorSeries_partialDeriv h, ← ih c (by simpa using hd) (analyticAt_partialDeriv₂ h k), Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← Finsupp.mapDomain_apply' Set.univ c (Set.subset_univ _) he.injOn (Set.mem_univ k),
      ← coeff_taylorSeries_partialDeriv (F := fun ξ => G (ξ ∘ e)) (h.comp_of_eq (analyticAt_comp_index e 0) rfl), taylorSeries_congr₂ (partialDeriv_comp_index e h _)]
    congr 2
    funext ξ
    rw [partialDerivAt]
    congr 1
    funext i
    simp [Pi.single_apply, he.eq_iff]
theorem coeff_taylorSeries_of_notMem_range {e : Fin n → Fin n'} (he : e.Injective) {d} (hd : d ∉ Set.range (Finsupp.mapDomain (M := ℕ) e)) {G : Fn n} (h : AnalyticAt ℂ G 0) :
    coeff d (tc fun ξ => G (ξ ∘ e)) = 0 := by
  obtain ⟨j, hj, k⟩ := Set.not_subset.1 fun k => hd ⟨_, Finsupp.mapDomain_comapDomain e he d k⟩
  obtain ⟨c, rfl⟩ := split (Finsupp.mem_support_iff.1 hj)
  refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (c j)) ?_
  have : (Pi.single j 1 : Fin n' → ℂ) ∘ e = 0 := funext fun i => Pi.single_eq_of_ne (fun q => k ⟨i, q⟩) _
  rw [← coeff_taylorSeries_partialDeriv (F := fun ξ => G (ξ ∘ e)) (h.comp_of_eq (analyticAt_comp_index e 0) rfl), taylorSeries_congr₂ (partialDeriv_comp_index e h _), this]
  simp [taylorSeries_const₃]

variable {K₀ K₁ : IntermediateField ℚ ℂ} {r g N l p : ℕ} [Fact l.Prime] [Fact p.Prime]
structure Pw (Φ : Raw K₀ n g) (Φ' : Raw K₁ n' N) (l : ℕ) (e : Fin r → Fin n → Fin n') (ix : Fin r × Fin (g + g) ≃ Fin (N + N)) (b : Φ'.ι → Fin r → Φ.ι) : Prop where
  s : LG.Std Φ K₀ l
  s' : LG.Std Φ' K₁ l
  inj : ∀ a, (e a).Injective
  sur : ∀ j, ∃ a i, e a i = j
  E : StandardAlternatingMatrix₂ ℤ N = dg ix fun _ => StandardAlternatingMatrix₂ ℤ g
  mem : ∀ τ ∈ Φ'.T, ∀ a, τ ∘ e a ∈ Φ.T
  y : ∀ τ ∈ Φ'.T, ∀ a, Φ'.y τ ∘ e a = Φ.y (τ ∘ e a)
  per : ∀ τ ∈ Φ'.T, Φ'.per τ = dg ix fun a => Φ.per (τ ∘ e a)
  Y : ∀ τ ∈ Φ'.T, ∀ M m i, Φ'.Y M m i τ = ∏ a, Φ.Y M (fun s => m (ix (a, s))) (b i a) (τ ∘ e a)
variable {Φ : Raw K₀ n g} {Φ' : Raw K₁ n' N} {e : Fin r → Fin n → Fin n'} {ix : Fin r × Fin (g + g) ≃ Fin (N + N)} {b : Φ'.ι → Fin r → Φ.ι}
  {io : ℂ →+* ℂ_[p]}

theorem torsionCoordinate_mem_admissible (h : LG.Std Φ K₀ l) {z} (hz : z ∈ Φ.T) (hg : Φ.Good io z) (ν m i) : Φ.Y (l ^ ν) m i ∈ Φ.SlowGrowthSubring io z := by
  obtain ⟨X, -⟩ := tow_gen h ν
  have e : ∀ τ ∈ Φ.T, ext Φ (dz Φ (l ^ ν) m i 0) τ = Φ.Y (l ^ ν) m i τ := fun τ hτ => (extendZero_apply_of_mem _ _ hτ).trans (congrFun (thetaJet_zero m i) _)
  refine mem_admissible_iff.2 ⟨h.fam.mem_analyticSubring_of_analyticAt hz ((X.an _ (X.fibreDerivative_mem m i 0) z hz).congr (eventually_of_mem (h.fam.dom.1.mem_nhds hz) e)), polynomialGrowth_of_mem_integralSeries fun d => ?_⟩
  refine le_of_eq_of_le ?_ (X.tay_int ((io.comp (Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩)).comp X.S.subtype) h
    (fun f => pt_norm h io ⟨z, hz⟩ hg (X.int _ f.2)) ⟨_, X.fibreDerivative_mem m i 0⟩ d)
  rw [← h.fam.ser_congr hz e, Tow.tay_coeff]
  change _ = ‖io (((∏ i, (d i).factorial : ℕ) : ℂ) * _) / _‖
  rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]
  rfl

variable (P : Pw Φ Φ' l e ix b) {z : Fin n' → ℂ} (hz : z ∈ Φ'.T) {x : Fin n' → ℂ_[p]}
include P hz
omit [Fact l.Prime] in
theorem Pw.sec (a) (F : Fn n) : (fun τ => F (τ ∘ e a)) ∘ Φ'.sec z =ᶠ[𝓝 0] fun ξ => (F ∘ Φ.sec (z ∘ e a)) (ξ ∘ e a) := by
  obtain ⟨c1, c2, c3⟩ := P.s'.fam.chart.2 z hz
  have t : Tendsto (fun ξ => Φ'.sec z ξ ∘ e a) (𝓝 0) (𝓝 (z ∘ e a)) := (analyticAt_comp_index (e a) z).continuousAt.tendsto.comp (c2 ▸ c1.continuousAt.tendsto :)
  filter_upwards [t.eventually (eventually_section_coordinate_sub P.s.fam (P.mem z hz a)), c3, P.s'.fam.sec_mem hz] with ξ h1 h2 h3
  rw [← P.y _ h3, ← P.y _ hz, h2] at h1
  refine congrArg F (h1.symm.trans (congrArg _ (funext fun i => by simp)))
omit [Fact l.Prime] in
theorem Pw.val (a) {F : Fn n} (h : F ∈ Φ.AnalyticSubring (z ∘ e a)) : Φ'.val io z x (fun τ => F (τ ∘ e a)) = Φ.val io (z ∘ e a) (x ∘ e a) F := by
  rw [Raw.val, Raw.ser, taylorSeries_congr₂ (P.sec hz a F), ← (Finsupp.mapDomain_injective (P.inj a)).tsum_eq fun d hd => by_contra fun c => hd (by
    simp only [coeff_taylorSeries_of_notMem_range (P.inj a) c h, map_zero, zero_mul])]
  refine tsum_congr fun d => ?_
  rw [coeff_taylorSeries_comp_injective (P.inj a) _ d rfl h, ← P.y _ hz, ← Finsupp.prod_fintype _ (fun i k => (x i - io (Φ'.y z i)) ^ k) fun _ => pow_zero _,
    Finsupp.prod_mapDomain_index_inj (P.inj a), Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
omit [Fact l.Prime] in
theorem Pw.ok (a) {F : Fn n} (h : F ∈ Φ.SlowGrowthSubring io (z ∘ e a)) : (fun τ => F (τ ∘ e a)) ∈ Φ'.SlowGrowthSubring io z := by
  obtain ⟨h, B, C, k⟩ := mem_admissible_iff.1 h
  refine mem_admissible_iff.2 ⟨(AnalyticAt.comp_of_eq h (analyticAt_comp_index (e a) 0) rfl).congr (P.sec hz a F).symm, |B|, C, fun d => ?_⟩
  rw [coeff_map, Raw.ser, taylorSeries_congr₂ (P.sec hz a F)]
  by_cases c : d ∈ Set.range (Finsupp.mapDomain (M := ℕ) (e a))
  · obtain ⟨d, rfl⟩ := c
    rw [coeff_taylorSeries_comp_injective (P.inj a) _ d rfl h, Finsupp.degree_mapDomain]
    exact (k d).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  · rw [coeff_taylorSeries_of_notMem_range (P.inj a) c h, map_zero, norm_zero]; positivity
theorem Pw.val_Y (hg : ∀ a, Φ.Good io (z ∘ e a)) (hx : Φ'.Near io z x) (ν m i) :
    Φ'.val io z x (Φ'.Y (l ^ ν) m i) = ∏ a, Φ.val io (z ∘ e a) (x ∘ e a) (Φ.Y (l ^ ν) (fun s => m (ix (a, s))) (b i a)) := by
  have k := fun a => torsionCoordinate_mem_admissible P.s (P.mem z hz a) (hg a) ν (fun s => m (ix (a, s))) (b i a)
  let F : Fin r → Φ'.SlowGrowthSubring io z := fun a => ⟨_, P.ok hz a (k a)⟩
  rw [Raw.val_eq, P.s'.fam.ser_congr hz (G := (∏ a, F a).1) fun τ hτ => by rw [P.Y τ hτ, SubmonoidClass.coe_finsetProd, Finset.prod_apply], ← Raw.val_eq,
    ← Finset.prod_congr rfl fun a _ => P.val (x := x) hz a (mem_admissible_iff.1 (k a)).1]
  exact map_prod (valHom hx) F _
omit [Fact l.Prime] in
theorem Pw.jm : Jm Φ' io z x = dg ix fun a => Jm Φ io (z ∘ e a) (x ∘ e a) := blockMatrix_ext ix fun s t => by
  rw [Jm, of_apply, Raw.val_eq, P.s'.fam.ser_congr hz fun τ hτ => by
    rw [P.per τ hτ, P.per z hz, diagonalBlocks_inv ix fun a => P.s.fam.per_unit (P.mem z hz a), diagonalBlocks_mul_diagonalBlocks, blockDiagonal_apply_index], ← Raw.val_eq, blockDiagonal_apply_index]
  split_ifs
  · rw [Jm, of_apply, ← P.val hz s.1 (P.s.fam.period_mul_inv_mem_analyticSubring (P.mem z hz s.1) s.2 t.2)]
  · rw [val_const, map_zero]
omit [Fact l.Prime] in
theorem Pw.hom (o) {φ : Fin r → Mx g ℤ} (h : ∀ a, Hom Φ (z ∘ e o) (z ∘ e a) (φ a)) : Hom Φ' z z (cl ix o φ) := by
  rw [hom_iff (P.s'.fam.per_unit hz), P.per z hz, diagonalBlocks_inv ix fun a => P.s.fam.per_unit (P.mem z hz a), cl_map _ _ _ Int.cast_zero, diagonalBlocks_mul_columnBlocks, blockColumn_mul_blockDiagonal]
  exact cl_up ix o P.E fun a => (hom_iff (P.s.fam.per_unit (P.mem z hz o)) _).1 (h a)
omit [Fact l.Prime] in
theorem Pw.deRham_entry_formula_power (hg : Φ'.Good io z) (hx : Φ'.Near io z x) (o) (φ : Fin r → Mx g ℤ) (L : AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per (z ∘ e o))) (s) :
    Φ'.val io z x (Φ'.deRhamFormOfTensor (two (cl ix o φ)) s) = cl ix o (fun a => Jm Φ io (z ∘ e a) (x ∘ e a) *
      ((Φ.per (z ∘ e a) * (φ a).map ((↑) : ℤ → ℂ) * (Φ.per (z ∘ e o))⁻¹ : Mx g ℂ).map io * StandardAlternatingMatrix₂ _ g) * (Jm Φ io (z ∘ e o) (x ∘ e o))ᵀ) (s 1) (s 0) := by
  obtain ⟨C, hC⟩ := hg.2.2.2
  refine (P.s'.fam.value_deRham_eq_tensorPower hz hC hx _ s).2.trans (Eq.trans ?_ (congrFun (tensorPower_blockColumn ix o _ _) s))
  rw [← P.jm hz]
  refine congrArg (fun v => slotwiseTensorAction _ v s) (funext fun t => ?_)
  rw [Raw.deRhamFormOfTensor, two_cl ix o P.E, P.per z hz, tensorPower_blockColumn, pow_one]
  refine (congr_fun₂ (cl_map ix o (fun c => io (2 * Real.pi * I * c)) (by simp) _) _ _).trans (congr_fun₂ (congrArg (cl ix o) (funext fun a => ?_)) _ _)
  have k := (Z.mul_adj two_pi_I_ne_zero L).2.2
  rw [Matrix.smul_mul, Matrix.smul_mul, smul_right_inj two_pi_I_ne_zero] at k
  rw [← Z.map_standardSymplectic io, ← Matrix.map_mul]
  conv_rhs => rw [← k, Matrix.mul_assoc, Matrix.mul_assoc (Φ.per (z ∘ e o)), nonsing_inv_mul_cancel_left _ _ (P.s.fam.per_unit (P.mem z hz o)),
    transpose_smul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (StandardAlternatingMatrix₂ ℂ g)]
  rfl
theorem Pw.sends (hg : ∀ a, Φ.Good io (z ∘ e a)) (hx : Φ'.Near io z x) (σ : ℂ_[p] →+* ℂ_[p]) {ρ : Fin r → Mx g ℤ_[l]}
    (h : ∀ a, Φ.Sends (fun F => σ (Φ.val io (z ∘ e a) (x ∘ e a) F)) (Φ.val io (z ∘ e a) (x ∘ e a)) (ρ a)) :
    Φ'.Sends (fun F => σ (Φ'.val io z x F)) (Φ'.val io z x) (dg ix ρ) := fun ν m m' k => by
  rw [diagonalBlocks_map _ _ (map_zero _)] at k
  choose c hc using fun a => h a ν (fun s => m (ix (a, s))) (fun s => m' (ix (a, s))) ((funext fun s => congrFun k _).trans (blockDiagonal_mulVec₂ ix _ _ a))
  refine ⟨∏ a, c a, fun i => ?_⟩
  simp only [P.val_Y hz hg hx, map_prod, hc, Finset.prod_mul_distrib]

end O
end MumfordTateTateForms.LG.LevelRing
