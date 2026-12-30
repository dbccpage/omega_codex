import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.UnitCriterion.LowerBound

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem lp_b1 : W0 → FieldOnChart → NormOffFiniteFibres → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → CornerRules → FX → LevelZeroOnSheet → B1 := by
  intro w th' _ re _ hu cr' fx sg p _ X hp k M t B J l c c' G η δ V ρ b ε z h3 η0 zr g e hV ci i hi
  obtain ⟨r3, hJ, -, l1, -, -, hG⟩ := h3
  have p1 : (1 : ℝ) ≤ p ^ 6 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans (zr.2.2.2 0 (by decide))
  have off : ∀ W : k.Y, W.1 ∈ X.PP t Bᶜ := fun W => mem_pp_compl_of_cj ci.1 W.2
  have rl : IsUnramifiedContinuousRep X t B J fun s => !![1, l s; 0, 1] := rc_unipotent_of_additive_entry r3 (i := 1) (j := 0) (by decide) (fun _ => rfl) fun s m s' m' => by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, add_comm] using congrFun (congrFun (r3.2.2.2.2.1 s m s' m') 1) 0
  have rc : IsUnramifiedContinuousRep X t B J fun s => !![1, c s; 0, 1] := rc_unipotent_of_additive_entry r3 (i := 0) (j := 2) (by decide) (fun _ => rfl) fun s m s' m' => by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun (r3.2.2.2.2.1 s m s' m') 0) 2
  obtain ⟨u, F, u1, F1, u2, F2⟩ := exists_coboundary_with_value_cr_on_sp w hp re hu sg ci rl g e l1
  obtain ⟨_, c1⟩ := exists_norm_bound_of_rc_unipotent w.ev hp rc hJ
  obtain ⟨a, β, -, β1, a2, β2⟩ := exists_coboundary_with_value_cr_on_sp w hp re hu sg ci rc g e c1
  obtain ⟨Θ, Θ1, Θ2, -⟩ := th' p X hp k M t B J _ _ z r3 hJ (fun _ m => off ⟨_, Y0_subset_Y m⟩) ⟨ρ, .inl e⟩
  have sh : ∀ W : k.Y, th X t (fun s => !![1, 0, c s; l s, 1, c' s; 0, 0, 1]) W = !![0, 0, cr X t 1 c W; cr X t 1 l W, 0, b3 t l c c' 1 W; 0, 0, 0] := fun W => by
    obtain ⟨x, hx⟩ := ((cr' p X hp t B J W (off W)).2 l c c').2.1 r3
    rw [b3, hx]; rfl
  have b0 : ∀ W : k.Y, b3 t l c c' 0 W = cr X t 1 c W := fun W => by rw [b3, sh]; rfl
  have en : ∀ (W : k.Y) x y, M.e W (Θ x y) = ((X.ev W t - z : Qb p) : ℂ_[p]) * !![0, 0, cr X t 1 c W; cr X t 1 l W, 0, b3 t l c c' 1 W; 0, 0, 0] x y := fun W x y => by
    rw [← sh]; exact congrFun (congrFun (Θ1 W ((chart_Y0_eq_Y_of_g_eq_X k g).ge W.2)) x) y
  have z1 : Θ 1 1 = 0 := M.inj fun W => by simp [en]
  have z2 : Θ 2 2 = 0 := M.inj fun W => by simp [en]
  have eF : ε * Θ 1 0 = ε * F := (mul_eq_mul_iff_eval_eq_on_sp ci).2 fun W m => by rw [en, F2 W m]; rfl
  have eβ : ε * Θ 0 2 = ε * β := (mul_eq_mul_iff_eval_eq_on_sp ci).2 fun W m => by rw [en, β2 W m]; rfl
  obtain ⟨γ, γ1, γ2, -⟩ := ((sg p X hp k M t B J V ρ b).2 ε ci).1 (Θ 1 2 + u * β - F * a) fun s m => by
    have q := congrFun (congrFun (Θ2 s m) 1) 2
    have q' := congrArg (s • ·) eβ
    simp only [smul_mul', smul_eq_self_of_ci ci m, β1 s (r3.2.2.1 m)] at q'
    simp [Matrix.mul_apply, Fin.sum_univ_three, z1, z2] at q
    have q1 := u2 s m
    have q2 := a2 s m
    rw [Algebra.smul_def] at q1 q2
    rw [smul_sub, smul_add, smul_mul', smul_mul', β1 s (r3.2.2.1 m), F1 s (r3.2.2.1 m)]
    linear_combination ε * q - M.k (l s) * q' + M.k (c s) * eF - β * q1 + F * q2
  have nT : ∀ W : k.Y, ‖X.ev W (k.τ 0)‖ = 1 := fun W => (chart_domain_eq_unit_circle k g).le W.2.2.2
  have eT : ∀ W : k.Y, X.ev W t = z + ρ * X.ev W (k.τ 0) := fun W => by
    rw [e, place_ev_add W.2.1 (c_mem_valuationSubring W.2.1 z) (mul_mem (c_mem_valuationSubring W.2.1 ρ) W.2.2.1), placeValue_const W.2.1, place_ev_c_mul W.2.1 _ W.2.2.1]
  have nπ : ∀ W : k.Y, ‖((X.ev W t - z : Qb p) : ℂ_[p])‖ = ‖ρ‖ := fun W => by rw [PadicComplex.norm_extends, eT, add_sub_cancel_left, norm_mul, nT, mul_one]
  have ρ0 : 0 < ‖ρ‖ := norm_pos_iff.2 zr.1.1
  let V' : k.Y := ⟨V, hV⟩
  have vs : V'.1 ∈ SheetPlacesOverDisc X t V ρ b := zr.1.2.1
  let D : k.Y → ℂ_[p] := fun W => X.ev W (k.τ 0) - X.ev V (k.τ 0)
  have nD : ∀ W : k.Y, ‖X.ev W t - X.ev V t‖ = ‖ρ‖ * ‖D W‖ := fun W => by
    rw [eT W, eT V', add_sub_add_left_eq_sub, ← mul_sub, norm_mul, ← PadicComplex.norm_extends p (_ - _), coe_Qb_sub]
  have dv : ∀ x, ModelElementCondition k M x → ∃ y, ModelElementCondition k M y ∧ ∀ W, M.e W x = M.e V' x + D W * M.e W y := fun x hx => by
    obtain ⟨v, y, y1, -, rfl⟩ := ((fx p X hp k M).2 g x hx).1 (X.ev V (k.τ 0)) (by rw [PadicComplex.norm_extends]; exact nT V')
    exact ⟨y, y1, fun W => by simp [M.ek, M.ej _ tau_zero_mem_Rb, D, V']⟩
  obtain ⟨U, U1, U2⟩ := dv F F1
  obtain ⟨q0, -, q0e⟩ := dv β β1
  obtain ⟨q1, -, q1e⟩ := dv γ γ1
  have FV : M.e V' F = 0 := by rw [F2 V' vs, hG _ (off V'), zr.2.1]; simp
  simp only [FV, zero_add] at U2
  have lo : ∀ W : k.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → D W ≠ 0 → η ≤ ‖M.e W U‖ := fun W m n => by
    have h1 := zr.2.2.1 W m
    have h2 := congrArg norm ((U2 W).symm.trans (F2 W m))
    rw [norm_mul, norm_mul, nπ, hG _ (off W), PadicComplex.norm_extends] at h2
    rw [nD, sq, mul_assoc ‖ρ‖, ← h2, ← mul_assoc ‖ρ‖, mul_comm η] at h1
    exact le_of_mul_le_mul_left h1 (mul_pos ρ0 (norm_pos_iff.2 n))
  obtain ⟨U, rfl⟩ := isUnit_of_norm_eval_lower_bound w hp fx g U1 η0 (X.ev V (k.τ 0)) fun W n => by
    obtain ⟨s, hs⟩ := exists_inv_smul_mem_sheet w.ev hp ci.1 W
    let W' : k.Y := ⟨_, smul_mem_Y_of_mem_G s.1⁻¹.2 W.2⟩
    have gf : ∀ x, ModelElementCondition k M x → M.e W x = M.e W' x := fun x hx => by
      rw [← e_smul_eq_of_mem_fx_Cs M s.2 W' W (smul_inv_smul s.1.1 W.1).symm, hx s.1 s.2]
    rw [gf U U1]
    refine lo W' hs fun n' => n ?_
    have := gf _ (gf_j_of_mem_adjoin M tau_zero_mem_Rb (mem_adjoin_simple_self _ _))
    rw [M.ej _ tau_zero_mem_Rb, M.ej _ tau_zero_mem_Rb, sub_eq_zero.1 n'] at this
    exact (algebraMap (Qb p) ℂ_[p]).injective this
  have jet : ∀ j, j ≠ 2 → ‖((X.ev V t - z : Qb p) : ℂ_[p]) * b3 t l c c' j V‖ ≤ δ := fun j n => by
    have := zr.2.2.2 j n
    rw [norm_mul, PadicComplex.norm_extends] at this
    rwa [norm_mul, nπ V']
  have βV : ‖M.e V' β‖ ≤ δ := by rw [β2 V' vs, ← b0]; exact jet 0 (by decide)
  obtain ⟨q, hq⟩ : ∃ q, ∀ W : k.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → ‖((X.ev W t - z : Qb p) : ℂ_[p]) * b3 t l c c' i W - D W * M.e W q‖ ≤ p ^ 6 * δ := by
    have : i = 0 ∨ i = 1 := by revert hi; revert i; decide
    rcases this with rfl | rfl
    · refine ⟨q0, fun W m => ?_⟩
      rw [b0, ← β2 W m, q0e W, add_sub_cancel_right]
      exact βV.trans (le_mul_of_one_le_left δ0 p1)
    · refine ⟨q1 - u * q0 + U * a, fun W m => ?_⟩
      have h : ∀ W : k.Y, W.1 ∈ SheetPlacesOverDisc X t V ρ b → M.e W γ = ((X.ev W t - z : Qb p) : ℂ_[p]) * b3 t l c c' 1 W + M.e W u * M.e W β - M.e W F * M.e W a := fun W m => by
        rw [(mul_eq_mul_iff_eval_eq_on_sp ci).1 γ2 W m, map_sub, map_add, map_mul, map_mul, en]; rfl
      have n : ∀ W, ‖M.e W u * M.e V' β‖ ≤ p ^ 6 * δ := fun W => by
        rw [norm_mul]; exact mul_le_mul ((norm_e_le_norm M W u).trans (by simpa using u1)) βV (norm_nonneg _) (by positivity)
      rw [show _ - _ = ((X.ev V t - z : Qb p) : ℂ_[p]) * b3 t l c c' 1 V + (M.e V' u * M.e V' β + -(M.e W u * M.e V' β)) by
        rw [map_add, map_sub, map_mul, map_mul]
        linear_combination q1e W - h W m + h V' vs - M.e W u * q0e W + M.e W a * U2 W - M.e V' a * FV]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((jet 1 (by decide)).trans (le_mul_of_one_le_left δ0 p1)) ?_)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n _) (by rw [norm_neg]; exact n _))
  refine ⟨q * U⁻¹.1, fun W m => ?_⟩
  rw [nD]
  rcases eq_or_ne (D W) 0 with n | n
  · rw [n, norm_zero, mul_zero, mul_zero]; positivity
  have h1 := lo W m n
  have h2 : M.e W U * M.e W U⁻¹.1 = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have h3 := (U2 W).symm.trans (F2 W m)
  rw [hG _ (off W)] at h3
  have h4 : ((X.ev W G : Qb p) : ℂ_[p]) ≠ 0 := right_ne_zero_of_mul (h3 ▸ mul_ne_zero n (left_ne_zero_of_mul_eq_one h2))
  have h5 := hq W m
  rw [show _ - _ = (b3 t l c c' i W / X.ev W G - M.e W (q * U⁻¹.1)) * D W * M.e W U by
    rw [map_mul]
    linear_combination D W * M.e W q * h2 - (b3 t l c c' i W / X.ev W G) * h3 - ((X.ev W t - z : Qb p) : ℂ_[p]) * div_mul_cancel₀ (b3 t l c c' i W) h4, norm_mul, norm_mul] at h5
  rw [mul_comm ‖ρ‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ η0).2 ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h5)) ρ0.le
end ProPGrothendieck.PadicSimpsonCocycles
