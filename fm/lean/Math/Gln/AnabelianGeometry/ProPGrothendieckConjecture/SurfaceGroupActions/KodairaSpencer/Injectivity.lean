import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.ApproximateIdempotent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.Solution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {l : X.Au → ℤ_[p]}
theorem k1_inj : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem k1_add (h : IsUnramifiedContinuousRep X t B J fun s => !![1, zC p (l s); 0, 1]) {s s' : X.Au} (a : s ∈ J) (b : s' ∈ J) : l (s * s') = l s + l s' :=
  k1_inj (by simpa [Matrix.mul_apply, add_comm] using congrFun (congrFun (h.2.2.2.2.1 s a s' b) 0) 1)
theorem k1_e_add (N : ℕ) (a b : ℤ_[p]) : rootOfUnityPadicPow X N (a + b) = rootOfUnityPadicPow X N a * rootOfUnityPadicPow X N b := by simpa [mul_comm] using rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) N a b 1
theorem k1_e_norm (N : ℕ) (a : ℤ_[p]) : ‖rootOfUnityPadicPow X N a‖ = 1 := by rw [rootOfUnityPadicPow, norm_pow, bas_norm_ζ, one_pow]
theorem k1_e_pow (N : ℕ) (a : ℤ_[p]) : rootOfUnityPadicPow X N a ^ p ^ N = 1 := by rw [rootOfUnityPadicPow, ← pow_mul, mul_comm, pow_mul, (X.ep N).1.pow_eq_one, one_pow]
theorem k1_e_one {N : ℕ} {a : ℤ_[p]} (h : ‖a‖ ≤ (p : ℝ) ^ (-N : ℤ)) : rootOfUnityPadicPow X N a = 1 := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker] at h
  simp [rootOfUnityPadicPow, h]
variable {c : AnnulusChart X} {M : CompletedChartRing c} {V : X.ValuationRings} {ρ : Qb p} {b : X.Ω} {ε : M.A}
theorem k1_idem (h : ChartRingElementCondition t B J c M V ρ b ε) : IsIdempotentElem ε := M.inj fun W => by
  by_cases k : W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b
  · simp [(h.2 W).1 k]
  · simp [(h.2 W).2 k]
theorem k1_cc (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) (h : PadicSimpsonCocycles.IsChartInSheetDisc t B J c V ρ b) {n : ℕ} {r : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} (k : IsUnramifiedContinuousRep X t B J r) : IsOpenUnramifiedOnChart J c ∧ IsContinuousMatrixCocycle₂ J c M fun s => (r s).map M.k := by
  obtain ⟨z, r, -, -, e⟩ := h.2.2.2
  exact isOpenUnramifiedOnChart_and_matrixCocycle ev hp k h.2.1 c M (Y0_subset_Y.trans (chartPlaces_subset_placesOver_compl h)) ⟨z, r, .inl e⟩
end
theorem kodairaSpencer_K1 : W0 → RestrictionSmallCharts → LevelZeroOnSheet → FX → PadicSimpsonCocycles.CircleLineUnitGenerator → K1 := by
  intro w _ sg _ ge p _ X hp c M t B J V ρ b ε l g ci rc N
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨o, -, cn⟩ := k1_cc (M := M) w.ev hp ci.1 rc
  obtain ⟨S, s, fS, bd⟩ := cn ((p : ℝ) ^ (-N : ℤ)) (by positivity)
  have u1 : ∀ s : c.G, s.1 ∈ J ⊓ X.PointwiseFixingSubgroup S → rootOfUnityPadicPow X N (l s) = 1 := fun s m => k1_e_one (by simpa [norm_k_eq, norm_zC₂] using bd s m 0 1)
  obtain ⟨e, ne, he⟩ := ge p X hp c M t B J V ρ b ε (fun s => M.k (rootOfUnityPadicPow X N (l s))) 1 S g ci
    ⟨fun s s' m m' => by ext i j; simp [Matrix.mul_apply, k1_add rc m m', k1_e_add, coe_Qb_mul, smul_k_eq_of_mem_fx_Cs M (o.1 m).2],
      fun δ d => ⟨S, s, fS, fun s m i j => by fin_cases i; fin_cases j; simp [u1 s m, d.le, UniformSpace.Completion.coe_one]⟩⟩ fS s
    (fun W => ⟨by simp, fun s _ => by simp [M.ek, k1_e_norm]⟩) fun s m => by simp [u1 s m, UniformSpace.Completion.coe_one]
  have ip : ε ^ p ^ N = ε := (k1_idem ci).pow_eq (prime_pow_ne_zero₂ N)
  obtain ⟨a, ga, ea, -⟩ := ((sg p X hp c M t B J V ρ b).2 ε ci).1 (e ^ p ^ N) fun s m => by
    have := congrArg (· ^ p ^ N) (he s m)
    simp only [mul_pow, ip, coe_Qb_eq_algebraMap, ← map_pow, k1_e_pow, map_one, one_mul] at this
    rwa [smul_pow']
  have na : ∀ W, ‖M.e W a‖ = 1 := fun W => by
    obtain ⟨s, m⟩ := exists_inv_smul_mem_sheet w.ev hp ci.1 W
    let W' : c.Y := ⟨_, smul_mem_Y_of_mem_G (inv_mem s.1.2) W.2⟩
    have := congrArg (M.e W') ea
    rw [map_mul, map_mul, (ci.2 W').1 m, one_mul, one_mul] at this
    rw [← ga s.1 s.2, e_smul_eq_of_mem_fx_Cs M s.2 W' W (by simp [W']), this, map_pow, norm_pow, ne, one_pow]
  obtain ⟨f, r, hf, n⟩ := exists_rational_approx_of_gf M w hp a ((p : ℝ) ^ (N + 3))⁻¹ (by positivity) ga
  have nf : ∀ W : c.Y, ‖X.ev W f‖ = 1 := fun W => by
    have := ((norm_e_le_norm M W _).trans n).trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ p1 (by omega)))
    rw [map_sub, M.ej _ hf, ← na W] at this
    rw [← na W, ← UniformSpace.Completion.norm_coe, ← sub_sub_cancel (M.e W a) (X.ev W f), norm_sub_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
  have f0 : ∀ W : c.Y, X.ev W f ≠ 0 := fun W => norm_pos_iff.1 (nf W ▸ one_pos)
  refine ⟨e, f, ne, he, r, fun W m => ⟨mem_valuationSubring_of_mem_Rb hf ⟨W, m⟩, (nf ⟨W, m⟩).le⟩, fun W m => ?_, fun z => (nonempty_Y M).elim fun W => f0 W (z ▸ place_ev_zero W.2.1), ?_⟩
  · obtain ⟨x, y⟩ := inv_mem_and_ev_inv m.1 (mem_valuationSubring_of_mem_Rb hf ⟨W, m⟩) (f0 ⟨W, m⟩)
    exact ⟨x, by rw [y, norm_inv, nf ⟨W, m⟩, inv_one]⟩
  · rw [mul_sub, ← ea, ← mul_sub, ← le_div_iff₀ (by positivity), one_div]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_chartRingElementCondition ci)).trans n)
end ProPGrothendieck.SurfaceActionWeightCriterion
