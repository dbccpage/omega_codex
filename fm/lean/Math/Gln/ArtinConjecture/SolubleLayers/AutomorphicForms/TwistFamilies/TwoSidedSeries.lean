import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.TwistMap
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.Val
open ArtinSoluble.P Filter Topology Bdry Phase
variable {p : ℕ} [hp : Fact p.Prime] {C σ : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C)

theorem exists_X : ∃ (m : ℕ) (R : B.Banach m) (X : R.R), IsUnit X ∧ ‖X‖ < 1 ∧ (∀ n l, R.ι n l X = algebraMap _ C (B.ζ n - 1)) ∧
    ∀ w, ∃ y : R.R, ‖y‖ ≤ 1 ∧ ∀ n l, R.ι n l y = B.j w := by
  obtain ⟨z, z1, zι⟩ := exists_zeta B 1
  have ne : z - 1 ≠ 0 := sub_ne_zero.2 fun e => by
    have := (zι 1).symm
    rw [e, map_one, FaithfulSMul.algebraMap_eq_one_iff, Units.val_eq_one, B.ker] at this
    exact hp.1.one_lt.not_ge (by simpa using this)
  obtain ⟨m, lt⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ne) (q1 (p := p))
  obtain ⟨R, J⟩ : ∃ R : B.Banach m, ∀ w, ∃ y : R.R, ‖y‖ ≤ 1 ∧ ∀ n l, R.ι n l y = B.j w :=
    ⟨banach B m, fun w => ⟨⟨_, (gr_j w).conv⟩, (size_pow_le_of_bound ((bd_j w).mono (B.norm_j w))).trans (one_pow _).le, fun _ _ => (gr_j w).eq⟩⟩
  have a := (R.τ.sub' (Phase.none z1).le norm_one.le).trans_lt (R.ε_eq.trans_lt
    ((pow_le_pow_of_le_one q0.le q1.le (Nat.lt_pow_self hp.1.one_lt).le).trans_lt lt))
  have nt y : ‖R.τ.tm y‖ = ‖y‖ := by rw [R.τ.normTeichmuller₂, R.e_eq, Real.rpow_one]
  refine ⟨m, R, R.τ.tm z - R.τ.tm 1, ?_, ?_, fun n l => by simp only [map_sub, map_one, R.iota_teichmuller, zι, Roots.ζ], J⟩
  · exact (Units.ofNearby (Units.map R.τ.tm.toMonoidHom (.mk0 _ ne)) _ (a.trans_eq
      (show _ = ‖R.τ.tm (z - 1)⁻¹‖⁻¹ by rw [nt, norm_inv, inv_inv]))).isUnit
  · simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (a.trans z1) ((nt _).trans_lt z1))

variable [Fintype σ] (b : ℕ) {L : ℕ}

def Has (y : ((σ →₀ ℕ) × ℕ) × ℕ → C) : Prop := ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ χ : Chars p σ, ∀ᶠ n in atTop, ∃ u, (ev a χ, u) ∈ B.graph n ∧
  HasSum (fun i => y i * (Disc.mon C χ i.1.1 * (algebraMap _ C (B.ζ n - 1) ^ b)⁻¹ ^ i.1.2 * algebraMap _ C (B.ζ n - 1) ^ i.2)) u

theorem has_witt (L0 : 0 < L) (w : ((σ →₀ ℕ) × ℕ) × ℕ → WittVector p B.k) : Has B b fun i => p ^ (i.1.2 / L - i.1.1.degree) * B.j (w i) := by
  classical
  have := B.ultraC; have := B.complete
  obtain ⟨m, R, X, un, X1, Xι, J⟩ := exists_X B
  choose J J1 Jι using J
  obtain ⟨U, e⟩ := (un.pow b).exists_left_inv
  have Uι n l : R.ι n l U = (R.ι n l X ^ b)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using congrArg (R.ι n l) e)
  have X0 : Tendsto (fun k : ℕ => X ^ k) cofinite (𝓝 0) := Nat.cofinite_eq_atTop ▸ tendsto_pow_atTop_nhds_zero_of_norm_lt_one X1
  choose G hG using fun o => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (fun k => nmul (J1 (w (o, k))) (le_refl ‖X ^ k‖)) (tendsto_norm_zero.comp X0))
  have G1 o : ‖G o‖ ≤ 1 := (hG o).tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun k => nmul (J1 _) (npow X1.le _)
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries σ B.F, ∀ μ, a.coeff μ = ∑' j, (p : B.F) ^ (j / L - μ.degree) * B.wit (R.incl (G (μ, j) * U ^ j)) :=
    ⟨fun μ => ∑' j, (p : B.F) ^ (j / L - μ.degree) * B.wit (R.incl (G (μ, j) * U ^ j)), fun _ => rfl⟩
  refine ⟨a, ⟨1, fun μ => ha μ ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun j =>
    nmul (npow (IsUltrametricDist.norm_natCast_le_one _ _) _) (B.norm_witt_le_one _)⟩, fun χ => ?_⟩
  obtain ⟨η, η1, pη, cη⟩ := ((le_mem_nhds (q1 (p := p))).and (eventually_all.2 fun i => le_mem_nhds (Disc.coord_lt χ i))).exists_lt
  let d (o : (σ →₀ ℕ) × ℕ) := o.2 / L - o.1.degree + o.1.degree
  have le o : o.2 ≤ L * (d o + 1) := (Nat.lt_mul_div_succ o.2 L0).le.trans (by gcongr; exact le_tsub_add)
  have key (G : _ → R.R) (G1 : ∀ o, ‖G o‖ ≤ 1) := sum_bounded_overconvergent R (s := Finset.univ.image fun i => algebraMap _ C (coord χ i))
    (Finset.forall_mem_image.2 fun i _ => isIntegral_of_le B (Disc.coord_lt χ i).le) d
    (tendsto_atTop.2 fun N => (((Finsupp.finite_of_degree_le N).prod (Set.finite_Iic (L * (N + 1)))).eventually_cofinite_notMem).mono fun o h =>
      le_of_not_ge fun k => h ⟨le_of_add_le_right k, (le o).trans (by gcongr)⟩) (q0.trans_le pη) η1 (one_le_pow₀ (n := L) (le_max_right ‖U‖ 1))
    (fun o => p ^ (o.2 / L - o.1.degree) * Disc.mon C χ o.1) (fun o => ⟨mul_mem (pow_mem (natCast_mem _ _) _)
      (Subring.prod_mem _ fun i _ => pow_mem (Subring.subset_closure (.inr (Finset.mem_image.2 ⟨i, by simp, rfl⟩))) _), by
        refine (norm_mul_le_of_le ?_ ?_).trans (pow_add _ _ _).ge
        · rw [norm_pow, (emb_boundary_j B).norm_p]; gcongr
        · rw [Disc.norm_mon, Disc.wt, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]; gcongr; exact cη _⟩)
    (fun (_ : Unit) o => G o * U ^ o.2) (fun _ => max ‖U‖ 1 ^ L) (by simp) fun _ o => nmul (G1 o) ((norm_pow_le _ _).trans (by
      rw [← pow_succ', ← pow_mul]; exact (pow_le_pow_left₀ (norm_nonneg _) le_sup_left _).trans (pow_le_pow_right₀ le_sup_right (le o))))
  filter_upwards [key G G1, key (fun _ => 1) fun _ => norm_one.le, eventually_ge_atTop m] with n ⟨x, u, _, h⟩ ⟨_, _, _, k⟩ l
  clear key
  obtain ⟨g, hx, hu⟩ := h ()
  replace k := (k ()).2.2.summable.tendsto_cofinite_zero
  simp only [← R.ι_eq n l] at hu k
  rw [← Xι n l, ← Uι]
  refine ⟨u (), ?_, ?_⟩
  · suffices ev a χ = x () by rwa [this]
    rw [← hx.tsum_eq, hx.summable.tsum_prod, Disc.ev_eq]
    refine tsum_congr fun μ => ?_
    rw [ha, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    simp only [Disc.mon, Algebra.smul_def, map_prod, map_pow, map_mul, map_natCast, ← IsScalarTower.algebraMap_apply]; ring
  have t := tendsto_norm_zero.comp (tendsto_mul_cofinite_nhds_zero k (((continuous_ι R l).tendsto' 0 0 (map_zero _)).comp X0))
  have {f : ((σ →₀ ℕ) × ℕ) × ℕ → C} {g u} (a : HasSum g u) (s : Summable f) (c : ∀ o, HasSum (fun k => f (o, k)) (g o)) : HasSum f u :=
    a.unique (s.hasSum.prod_fiberwise c) ▸ s.hasSum
  refine this hu (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun i => ?_) t)) fun o => ?_
  · refine le_of_eq_of_le (congrArg _ ?_) (nmul (B.norm_j (w i)) le_rfl)
    simp only [Function.comp, one_mul, map_pow]; ring
  · refine ((((hG o).mul_right _).map (R.ι n l) (continuous_ι R l)).mul_left _).congr_fun fun k => ?_
    simp only [Function.comp, map_mul, map_pow, Jι]; ring

variable (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]

theorem exists_coords : ∃ (n : ℕ) (e : Fin n → C), ∀ y ∈ E, ∀ N : ℕ, ‖y‖ ≤ (p : ℝ)⁻¹ ^ N → ∃ w : Fin n → _, algebraMap _ C y = ∑ i, e i * (p ^ N * B.j (w i)) := by
  have v := Module.finBasis ℚ_[p] E
  obtain ⟨M, M0, bd⟩ := v.equivFunL.toContinuousLinearMap.bound
  obtain ⟨c, lt⟩ := NormedField.exists_lt_norm ℚ_[p] M
  refine ⟨_, fun i => algebraMap _ C (c • (v i).1), fun y m N le => ?_⟩
  have this i : ∃ z : ℤ_[p], c * p ^ N * z = v.equivFun ⟨y, m⟩ i := ⟨⟨v.equivFun ⟨y, m⟩ i / (c * p ^ N), by
    rw [norm_div, norm_mul, norm_pow, Padic.norm_p]
    exact div_le_one_of_le₀ ((norm_le_pi_norm _ i).trans ((bd _).trans (mul_le_mul lt.le le (norm_nonneg _) (norm_nonneg _)))) (by positivity)⟩,
    mul_div_cancel₀ _ (mul_ne_zero (norm_pos_iff.1 (M0.trans lt)) (NeZero.ne _))⟩
  choose z hz using this
  choose w hw using fun i => padicInt_mem' B (z i)
  refine ⟨w, (congrArg (fun y => algebraMap _ C (E.val y)) (v.sum_equivFun ⟨y, m⟩)).symm.trans ?_⟩
  simp only [map_sum, map_smul, ← hz, hw]
  exact Finset.sum_congr rfl fun i _ => by simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, AlgHom.commutes]; rw [IntermediateField.coe_val]; ring

theorem has (L0 : 0 < L) (y : ((σ →₀ ℕ) × ℕ) × ℕ → PadicAlgCl p) (m : ∀ i, y i ∈ E) (le : ∀ i, ‖y i‖ ≤ (p : ℝ)⁻¹ ^ (i.1.2 / L - i.1.1.degree)) :
    Has B b fun i => algebraMap _ C (y i) := by
  obtain ⟨n, e, h⟩ := exists_coords B E
  choose w hw using fun i => h _ (m i) _ (le i)
  choose a bd h using fun k => has_witt B b L0 (w · k)
  replace bd k : Bdd (algebraMap C B.F (e k) • a k) := let ⟨_, h⟩ := bd k; ⟨_, fun μ => norm_mul_le_of_le le_rfl (h μ)⟩
  refine ⟨∑ k, algebraMap C B.F (e k) • a k, ⟨∑ k, (bd k).choose, fun μ => ?_⟩, fun χ => (eventually_all.2 (h · χ)).mono fun n h => ?_⟩
  · rw [map_sum]; exact norm_sum_le_of_le _ fun k _ => (bd k).choose_spec μ
  choose u g s using h
  simp only [Disc.ev_sum _ bd, Disc.ev_smul, hw, Finset.sum_mul, mul_assoc (e _)]
  exact ⟨_, sum_mem_graph _ e g, hasSum_sum fun k _ => (s k).mul_left _⟩

variable (p) in
theorem exists_decay {Λ : Type} [CommRing Λ] {J : Ideal Λ} (fg : J.FG) (φ : Λ →+* MvPowerSeries σ (PadicAlgCl p)) (le : ∀ a μ, ‖(φ a).coeff μ‖ ≤ 1)
    (lt : ∀ a ∈ J, ‖(φ a).constantCoeff‖ < 1) : ∃ L > 0, ∀ j : ℕ, ∀ a ∈ J ^ j, ∀ μ, ‖(φ a).coeff μ‖ ≤ (p : ℝ)⁻¹ ^ (j / L - μ.degree) := by
  classical
  have add {μ r} a b (h : ‖(φ a).coeff μ‖ ≤ r) (k : ‖(φ b).coeff μ‖ ≤ r) : ‖(φ (a + b)).coeff μ‖ ≤ r := by
    rw [map_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
  obtain ⟨I, hI⟩ : ∃ I : Ideal Λ, ∀ a, a ∈ I ↔ ‖(φ a).constantCoeff‖ ≤ (p : ℝ)⁻¹ :=
    ⟨⟨⟨⟨{a | ‖(φ a).constantCoeff‖ ≤ (p : ℝ)⁻¹}, add (μ := 0) _ _⟩, by simp⟩, fun c a h => show ‖(φ (c * a)).constantCoeff‖ ≤ _ by
      rw [map_mul, map_mul]; exact nmul (le c 0) h⟩, fun _ => .rfl⟩
  obtain ⟨L, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := I)
    (fun a m => (exists_pow_lt_of_lt_one (q0 (p := p)) (lt a m)).imp fun n k => by simpa [hI] using k.le) fg
  refine ⟨L + 1, L.succ_pos, fun j a m μ => ?_⟩
  replace m : a ∈ I ^ (j / (L + 1)) := Ideal.pow_right_mono ((Ideal.pow_le_pow_right L.le_succ).trans h) _
    (by rw [← pow_mul]; exact Ideal.pow_le_pow_right (Nat.mul_div_le _ _) m)
  generalize j / (L + 1) = n at m ⊢
  induction n generalizing a μ with
  | zero => simpa using le a μ
  | succ n ih =>
    rw [pow_succ] at m
    refine Submodule.mul_induction_on m (fun a ha c hc => ?_) add
    rw [map_mul, MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ⟨u, v⟩ e => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 e, map_add]; dsimp only
    rcases eq_or_ne v 0 with rfl | ne
    · exact (norm_mul_le_of_le (ih a u ha) ((hI c).1 hc)).trans ((pow_succ _ _).ge.trans (pow_le_pow_of_le_one q0.le q1.le (by omega)))
    have := (Finsupp.degree_eq_zero_iff v).not.2 ne
    exact (nmul' (ih a u ha) (le c v)).trans (pow_le_pow_of_le_one q0.le q1.le (by omega))

end ArtinSoluble.X.CohomologyInFamilies.Val
