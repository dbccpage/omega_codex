import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.CentralAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Statement
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Loc Function
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {χ ψ : Chars Kˣ ℂ_[p]}
attribute [local instance] Vec.CoefficientExtension₂.ultra
open C.Rec (M Pole)
open Matrix.GeneralLinearGroup (scalar)
variable (F : Model 𝔈 K)

theorem exists_ne_zero {c : ℤ → ℂ_[p]} (h : Tendsto c cofinite (𝓝 0)) (c0 : c 0 ≠ 0) : ∃ z : ℂ_[p], ‖z‖ = 1 ∧ ¬ HasSum (fun k => z ^ k * c k) 0 := by
  by_contra! H
  have pos := norm_pos_iff.2 c0
  obtain ⟨n, hn⟩ := ((eventually_cofinite.1 (h.eventually_mem (Metric.closedBall_mem_nhds _ (half_pos pos)))).image Int.natAbs).bddAbove
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (n + 1)
  have s := ((hasSum_sum (s := .range (n + 1)) fun i _ => H (ζ ^ i) (r.isOfFinOrder n.succ_ne_zero).pow.norm_eq_one).div_const (n + 1)).sub
    (hasSum_ite_eq 0 (c 0))
  refine (half_lt_self pos).not_ge (le_trans (by rw [s.tsum_eq]; simp) (IsUltrametricDist.norm_tsum_le_of_forall_le
    (f := fun k : ℤ => (∑ i ∈ .range (n + 1), (ζ ^ i) ^ k * c k) / (n + 1) - if k = 0 then c 0 else 0) fun k => ?_))
  have sw (i : ℕ) : (ζ ^ i) ^ k = (ζ ^ k) ^ i := by simp only [← zpow_natCast, ← zpow_mul, mul_comm]
  simp only [sw]
  by_cases e : ζ ^ k = 1
  · by_cases k0 : k = 0
    · simpa [k0, Nat.cast_add_one_ne_zero] using (half_pos pos).le
    have := Int.natAbs_le_of_dvd_ne_zero ((r.zpow_eq_one_iff_dvd k).1 e) k0
    simpa [e, k0, Nat.cast_add_one_ne_zero] using show c k ∈ Metric.closedBall 0 (‖c 0‖ / 2) from by_contra fun q => by have := hn ⟨k, q, rfl⟩; omega
  · rw [← Finset.sum_mul, geom_sum_eq e, ← sw, r.1, if_neg (by rintro rfl; simp at e)]
    simpa using (half_pos pos).le

theorem det_sc (u : Kˣ) : (scalar (Fin 1) u).det = u := Units.ext (by simp [FarAux.coe_scalar])

theorem det_inj {g h : GL (Fin 1) K} (e : g.det = h.det) : g = h :=
  Units.ext (Matrix.ext (by simpa [Fin.forall_fin_one] using congrArg Units.val e))

theorem comm (g h : GL (Fin 1) K) : g * h = h * g := det_inj (by rw [map_mul, map_mul, mul_comm])

theorem pull_eq (g h : GL (Fin 1) K) : F.pull g h = F.pull (g * h) 1 := by
  refine congrArg 𝔈.pull (Matrix.ext fun i j => congrArg (F.repr · i.1) ?_)
  simp [Subsingleton.elim i.2 0, Subsingleton.elim j.2 0, Matrix.mul_apply, mul_right_comm]

theorem tr_one (g h : GL (Fin 1) K) (α : EndValuedBanachSpace F .one) (o) : tr χ g h α o o = (χ (g * h).det : ℂ_[p]) • F.pull (g * h) 1 (α o o) := by
  have l (g : GL (Fin 1) K) u v : Weight.one.loc χ g u v = χ g.det := by
    have a : Weight.one.shift = 0 := rfl
    have b u v : Weight.one.poly u v = 1 := rfl
    simp [Weight.twist, Weight.tens, Weight.rep, Weight.ρ, a, b]
  have : Subsingleton Weight.one.d := inferInstanceAs (Subsingleton Unit)
  rw [tr, Fintype.sum_subsingleton _ o, Fintype.sum_subsingleton _ o, l, l, pull_eq, map_mul, map_mul, Units.val_mul, mul_comm]

variable {Λ : Line K 1} (hΛ : Λ.IsMax)
include hΛ

theorem mem_J {g : GL (Fin 1) K} (h : ‖(g.det : K)‖ = 1) : g ∈ Λ.J := hΛ.mem g (by simpa [Fin.forall_fin_one] using h.le) h

theorem tendsto_orbit {w : Kˣ} (hw : ∀ u : Kˣ, ∃ k : ℤ, ‖(u : K)‖ = ‖(w : K)‖ ^ k) (α : M p (F.Idx 1)) (a) :
    Tendsto (fun k : ℤ => F.pull (scalar (Fin 1) w ^ k) 1 α a) cofinite (𝓝 0) := by
  obtain ⟨e, he⟩ := hw (FarAux.primeUnit₅ K)
  have e0 : e ≠ 0 := by rintro rfl; exact (Pow.inv_p_lt p).ne ((Pow.norm_p p K).symm.trans (he.trans (zpow_zero _)))
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have cp := (Set.finite_Ico 0 |e|).isCompact_biUnion fun i _ => isCompact_range (f := fun j : Λ.J => F.pull (scalar (Fin 1) w ^ i * j.1) 1 α)
    ((F.continuous_pull α).comp (f := fun j : Λ.J => (scalar (Fin 1) w ^ i * j.1, (1 : GL (Fin 1) K))) (by fun_prop))
  obtain ⟨s, -, fin, cov⟩ := cp.finite_cover_balls pos
  have inj : Injective fun n : ℤ => scalePole (-(2 * n)) a := fun m n h => by
    have : (p : ℚ) ^ (-(2 * m)) = (p : ℚ) ^ (-(2 * n)) := mul_right_cancel₀ (ne_of_gt (α := ℚ) (a.pos (0, 0, 0))) (congrArg (fun b => (b.e (0, 0, 0)).1) h)
    have := zpow_right_injective₀ (a := (p : ℚ)) (mod_cast hp.out.pos) (mod_cast hp.out.ne_one) this
    omega
  have ev : ∀ᶠ n : ℤ in cofinite, ∀ β ∈ s, dist (β (scalePole (-(2 * n)) a)) 0 < ε := fin.eventually_all.2 fun β _ =>
    Metric.tendsto_nhds.1 ((zero_at_infty β).comp (cocompact_eq_cofinite (Pole p (F.Idx 1)) ▸ inj.tendsto_cofinite)) ε pos
  have mod (k : ℤ) : k % e ∈ Set.Ico 0 |e| := ⟨Int.emod_nonneg _ e0, Int.emod_lt_abs _ e0⟩
  refine eventually_cofinite.2 (((Set.finite_Ico 0 |e|).image2 (· + e * ·) (eventually_cofinite.1 ev)).subset fun k hk =>
    ⟨k % e, mod k, k / e, fun h => hk ?_, Int.emod_add_mul_ediv k e⟩)
  obtain ⟨β, m, l⟩ := Set.mem_iUnion₂.1 (cov (Set.mem_biUnion (mod k) ⟨⟨scalar (Fin 1) (w ^ e / FarAux.primeUnit₅ K) ^ (k / e), zpow_mem (mem_J hΛ (by
    rw [det_sc, Units.val_div_eq_div_val, norm_div, Units.val_zpow_eq_zpow_val, norm_zpow, ← he, div_self (norm_ne_zero_iff.2 (Units.ne_zero _))])) _⟩, rfl⟩))
  have dil (n : ℤ) (β : M p (F.Idx 1)) : F.pull (scalar (Fin 1) (FarAux.primeUnit₅ K ^ n)) 1 β a = β (scalePole (-(2 * n)) a) := by
    rw [Model.pull, ← 𝔈.op_eq_pull (F.isUnit_mulMat _ _), FarAux.coe_scalar, Units.val_zpow_eq_zpow_val]
    erw [F.mulMat_zpow, 𝔈.op_zpow]; rfl
  refine (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt (lt_of_le_of_lt (le_of_eq_of_le ?_
    (BoundedContinuousFunction.dist_coe_le_dist (scalePole (-(2 * (k / e))) a))) (ZeroAtInftyContinuousMap.dist_toBCF_eq_dist.trans_lt l)) (h β m))
  refine congrArg (dist · _) (.trans ?_ (dil _ _))
  simp only [F.pull_pull, mul_one, ← map_zpow, ← map_mul]
  rw [div_zpow, mul_assoc, div_mul_cancel, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]

theorem exists_eigen {w : Kˣ} (hw : ∀ u : Kˣ, ∃ k : ℤ, ‖(u : K)‖ = ‖(w : K)‖ ^ k) {β : M p (F.Idx 1)} (β0 : β ≠ 0) :
    ∃ (z : ℂ_[p]ˣ) (l : M p (F.Idx 1) →L[ℂ_[p]] ℂ_[p]), l β ≠ 0 ∧ ∀ α, z * l (F.pull (scalar (Fin 1) w) 1 α) = l α := by
  obtain ⟨a, a0⟩ := DFunLike.ne_iff.1 β0
  obtain ⟨z, z1, ne⟩ := exists_ne_zero (tendsto_orbit F hΛ hw β a) (by simpa [F.pull_one] using a0)
  have z0 : z ≠ 0 := by rintro rfl; simp at z1
  choose l h using fun α => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (f := fun k : ℤ => z ^ k * F.pull (scalar (Fin 1) w ^ k) 1 α a)
    (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [z1] using (tendsto_orbit F hΛ hw α a).norm))
  refine ⟨.mk0 z z0, LinearMap.mkContinuous ⟨⟨l, fun α β => (h _).unique (by simpa [mul_add] using (h α).add (h β))⟩,
    fun c α => (h _).unique (by simpa [mul_left_comm] using (h α).mul_left c)⟩ 1 fun α => ?_, fun e => ne ((show l β = 0 from e) ▸ h β), fun α => ?_⟩
  · show ‖l α‖ ≤ _
    rw [← (h α).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => norm_mul_le_of_le (by simp [z1]) ?_
    exact ((F.pull (scalar (Fin 1) w ^ k) 1 α).toBCF.norm_coe_le_norm a).trans (𝔈.norm_pull (F.isUnit_mulMat _ _) α).le
  · refine ((h _).mul_left z).unique (((Equiv.addLeft (1 : ℤ)).hasSum_iff.2 (h α)).congr_fun fun k => ?_)
    simp [F.pull_pull, zpow_add, zpow_add₀ z0, mul_assoc]

omit hΛ in
theorem exists_val {S : Vec.Site K E} (h : S.IsUniv) : ∃ w : Kˣ, S.π w = 1 ∧ (∀ u : Kˣ, ∃ k : ℤ, ‖(u : K)‖ = ‖(w : K)‖ ^ k) ∧
    ∀ z, ∃ ξ : Chars Kˣ ℂ_[p], ξ w = z ∧ ∀ u : Kˣ, ‖(u : K)‖ = 1 → ξ u = 1 := by
  obtain ⟨w, e, w1, max⟩ : ∃ w : Kˣ, S.π w = 1 ∧ ‖(w : K)‖ < 1 ∧ ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(w : K)‖ := by
    obtain ⟨w, k⟩ := Vec.CoefficientExtension₂.exists_unif p K
    obtain ⟨u, l, e⟩ := h.surj (S.π w)
    exact ⟨w / u, by simp [e], by rwa [Units.val_div_eq_div_val, norm_div, Pow.norm_of_sub_one l, div_one]⟩
  have w0 := w.norm_pos
  have ex (u : Kˣ) : ∃ k : ℤ, ‖(u : K)‖ = ‖(w : K)‖ ^ k := by
    obtain ⟨k, a, b⟩ := exists_mem_Ico_zpow u.norm_pos ((one_lt_inv₀ w0).2 w1)
    rw [inv_zpow'] at a b
    have := max (u / w ^ (-(k + 1)))
    rw [norm_div, norm_zpow, div_lt_one (by positivity), div_le_iff₀ (by positivity), ← zpow_one_add₀ w0.ne'] at this
    exact ⟨-k, le_antisymm ((this b).trans_eq (by congr 1; ring)) a⟩
  refine ⟨w, e, ex, fun z => ?_⟩
  choose v hv using ex
  have eq {u : Kˣ} {k} (h : ‖(u : K)‖ = ‖(w : K)‖ ^ (k : ℤ)) : v u = k := zpow_right_injective₀ w0 w1.ne ((hv u).symm.trans h)
  let ξ : Kˣ →* ℂ_[p]ˣ := .mk' (z ^ v ·) fun a b => by rw [← zpow_add, eq (k := v a + v b) (by rw [zpow_add₀ w0.ne', ← hv, ← hv, ← norm_mul]; rfl)]
  have one (u : Kˣ) (h : ‖(u : K)‖ = 1) : ξ u = 1 := (congrArg (z ^ ·) (eq (h.trans (zpow_zero _).symm))).trans (zpow_zero z)
  exact ⟨⟨ξ, continuous_of_continuousAt_one ξ (EventuallyEq.continuousAt (y := 1) ((LocalCharacterWeights.eventually_norm p K).mono one))⟩,
    (congrArg (z ^ ·) (eq (zpow_one _).symm)).trans (zpow_one z), one⟩

theorem exists_form {S : Vec.Site K E} (hS : S.IsUniv) {β : M p (F.Idx 1)} (β0 : β ≠ 0) (o) :
    ∃ (ξ : Chars Kˣ ℂ_[p]) (l : M p (F.Idx 1) →L[ℂ_[p]] ℂ_[p]) (Z : Chars Kˣ ℂ_[p] → EndValuedBanachSpace F .one →ₗ[ℂ_[p]] ℂ_[p]),
      (∀ u : Kˣ, ‖(u : K)‖ = 1 → ξ u = 1) ∧ l β ≠ 0 ∧
      (∀ U, Chars.Affinoid U → ∀ c (t : Chars Kˣ ℂ_[p] → EndValuedBanachSpace F .one), Chars.Approx U t → (∀ ψ ∈ U, Level ψ c (t ψ)) → Chars.Approx U fun ψ => Z ψ (t ψ)) ∧
      ∀ (δ : Chars G ℂ_[p]) χ, χ = ξ * δ.comp S.π → Z χ ∈ BerkovichSpaces.etaForms F .one (A := ℂ_[p]) 1 χ ∧
        ∀ α, Λ.Has χ α → ∀ g : GL (Fin 1) K, Z χ α = χ g.det * l (F.pull g 1 (α o o)) := by
  obtain ⟨w, πw, hw, ex⟩ := exists_val hS
  obtain ⟨z, l, l0, eig⟩ := exists_eigen F hΛ hw β0
  obtain ⟨ξ, ξw, ξ1⟩ := ex z
  obtain ⟨μ, hμ⟩ : ∃ μ : (Λ.J → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ f, IsLocallyConstant f → μ f = avg p f := by
    obtain ⟨μ, e⟩ := LinearMap.dualMap_surjective_of_injective (f := LocallyConstant.coeFnₗ ℂ_[p] (X := Λ.J) (Y := ℂ_[p])) LocallyConstant.coe_injective
      ⟨⟨fun f => avg p f, fun f g => (Periodic.of_locConst f.2).avg_add (.of_locConst g.2)⟩,
        fun c f => ((Periodic.of_locConst f.2).map_avg (LinearMap.lsmul ℂ_[p] ℂ_[p] c)).symm⟩
    exact ⟨μ, fun f h => LinearMap.congr_fun e ⟨f, h⟩⟩
  obtain ⟨f, hf⟩ : ∃ f : Chars Kˣ ℂ_[p] → EndValuedBanachSpace F .one →ₗ[ℂ_[p]] GL (Fin 1) K → ℂ_[p], ∀ χ α g, f χ α g = χ g.det * l (F.pull g 1 (α o o)) :=
    ⟨fun χ => ⟨⟨fun α g => χ g.det * l (F.pull g 1 (α o o)), fun _ _ => by ext; simp [mul_add]⟩, fun _ _ => by ext; simp [mul_left_comm]⟩, fun _ _ _ => rfl⟩
  have mv (χ α b b' g) : f χ (tr χ b b' α) g = f χ α (g * (b * b')) := by
    rw [hf, hf, tr_one, ContinuousLinearMap.map_smul, l.map_smul, F.pull_pull, comm _ g]
    simp [mul_assoc]
  have per {χ α k} (h : move χ true k α = α) : k ∈ periods (f χ α) := inv_mem_iff.1 fun g => by
    rw [← mul_one k⁻¹, ← mv]; exact congrArg (f χ · g) h
  have lc {χ c α} (h : Level χ c α) : IsLocallyConstant (f χ α) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    rw [← map_mul_left_nhds_one, eventually_map]
    exact mem_of_superset (hasBasis_cong.mem c) fun k m => per (h true k m) g
  refine ⟨ξ, l, fun χ => μ ∘ₗ LinearMap.funLeft _ _ Subtype.val ∘ₗ f χ, ξ1, l0, fun U af c t ht lev => ?_, fun δ χ e => ?_⟩
  · obtain ⟨V, hV, -⟩ := exists_subgroup_cong (K := K) (N := 1) c
    let V' := V.comap Λ.J.subtype continuous_subtype_val
    have := Fintype.ofFinite (Λ.J ⧸ V'.toSubgroup)
    refine Chars.Approx.congr ?_ fun ψ m => ((hμ _ ((lc (lev ψ m)).comp_continuous continuous_subtype_val)).trans
      (avg_eq (U := V'.toSubgroup) fun k h g => per (lev ψ m true k.1 (hV.le h)) g.1)).symm
    refine (Chars.Approx.const _).smul af (UnifLim.sum _ fun g _ => Chars.Approx.unif ?_).approx
    simp only [comp_apply, hf]
    exact (Chars.Approx.apply _).mul af ((((ht.unif.map (.proj o)).map (.proj o)).map (F.pull g.out.1 1)).map l).approx
  have dec (b : GL (Fin 1) K) : ∃ j : Λ.J, ∀ α g, f χ α (g * b) = f χ α (g * j) := by
    obtain ⟨k, h⟩ := hw b.det⁻¹
    refine ⟨⟨b * scalar (Fin 1) w ^ k, mem_J hΛ ?_⟩, fun α g => ?_⟩
    · rw [map_mul, map_zpow, det_sc, Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, ← h, ← norm_mul, Units.mul_inv, norm_one]
    have : scalar (Fin 1) w ∈ periods (f χ α) := fun g => by
      rw [hf, hf, ← eig (F.pull g 1 _), F.pull_pull, map_mul, map_mul, det_sc, show χ w = z by simp [e, πw, ξw], mul_one]
      exact mul_assoc ..
    exact (zpow_mem this k (g * b)).symm.trans (congrArg _ (mul_assoc ..))
  refine ⟨fun α ⟨c, h⟩ b d b' d' _ _ => ?_, fun α h g => ?_⟩
  · obtain ⟨j, hj⟩ := dec (b * b')
    have a := (lc h).comp_continuous (continuous_subtype_val (p := (· ∈ Λ.J)))
    rw [show borel (R := ℂ_[p]) 1 true d * borel 1 false d' = 1 by simp [borel], one_smul]
    refine (congrArg μ (funext fun g => (mv ..).trans (hj ..))).trans ((hμ _ (a.comp_continuous (continuous_id.mul (continuous_const (y := j))))).trans
      (.trans ?_ (hμ _ a).symm))
    simpa [comp_def] using (Periodic.of_locConst a).avg_mul (p := p) 1 j
  · have this (g) : f χ α g = f χ α 1 := by
      obtain ⟨j, hj⟩ := dec g
      rw [← one_mul g, hj]
      exact per ((h true j).trans (by simp [hΛ.one])) 1
    rw [← hf, this]
    exact (congrArg μ (funext fun g => this g.1)).trans ((hμ _ (.const _)).trans (avg_const _))

end ArtinSoluble.L.Multivectors.BalancedPairs
