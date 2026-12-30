import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Analyticity.AffinoidStability
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.CofactorAnalyticity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open CritCl (add_le p1 p0 np norm_embedding₂)
set_option linter.unusedSectionVars false
variable {p N : ℕ} [P : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {ι : Type}
  {m : Emb p K → ℤ} {G : SquareMatrix₁₂ N ℂ_[p] → SquareMatrix₁₂ N ℂ_[p]} {a g : SquareMatrix₁₂ N K} {U : Set (Mats K N)}

theorem sub_le {a b : ℂ_[p]} {r : ℝ} (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by rw [sub_eq_add_neg]; exact add_le h (by simpa)
theorem crit_le (f : Crit K s 𝒱) (ω) : ‖f ω‖ ≤ 1 := (Crit.exists_iff.1 ⟨f, rfl⟩).1 ω
theorem gen_co (u n w) (y : Mats K N) : gen s 𝒱 u n w y = pw w (∏ σ ∈ cmType K !s, y σ 0 0) * ∏ σ, co 𝒱 (u σ) (n σ) (y σ) := by
  simp only [gen, co, Ring.inverse_eq_inv, div_eq_mul_inv]

theorem crit_cl {M : Submodule ℂ_[p] (Mats K N → ℂ_[p])} (f : Crit K s 𝒱) (ω : AffinoidPoint K N) {Y Y' : Mats K N → Mats K N} {κ : Mats K N → ℂ_[p]}
    (I : ∀ X ∈ U, (∃ r, InAffinoid r (Y X)) ∧ (∃ r, InAffinoid r (Y' X)) ∧ ‖κ X‖ ≤ 1)
    (h : ∀ u n, (∀ σ ∉ cmType K !s, n σ = 0) → (fun X => gen s 𝒱 u n ω.w (Y X) - κ X * gen s 𝒱 u n ω.w (Y' X)) ∈ cl U M) :
    (fun X => f (put ω (Y X)) - κ X * f (put ω (Y' X))) ∈ cl U M := fun ε e => by
  obtain ⟨g, m, l⟩ := (Crit.exists_iff.1 ⟨f, rfl⟩).2 ε e
  have C {φ ψ} (h : φ ∈ cl U M) (k : ∀ X ∈ U, φ X = ψ X) : ψ ∈ cl U M := fun ε e => (h ε e).imp fun g h => ⟨h.1, fun X u => k X u ▸ h.2 X u⟩
  obtain ⟨q, m, k⟩ := CritCl.ind (P := fun g => (fun X => g (put ω (Y X)) - κ X * g (put ω (Y' X))) ∈ cl U M) m
    (fun k u n z => C (Submodule.smul_mem _ ((p : ℂ_[p]) ^ k)⁻¹ (h u n z)) fun X u => by
      simp only [update_w, update_y ω (I X u).1, update_y ω (I X u).2.1, Pi.smul_apply, smul_eq_mul]; ring)
    (C (zero_mem _) (by simp)) (fun _ _ a b => C (add_mem a b) fun _ _ => by simp only [Pi.add_apply]; ring)
    (fun Q _ a => C (Submodule.smul_mem _ (Q.aeval ω.w) a) fun _ _ => by simp only [update_w, Pi.smul_apply, smul_eq_mul]; ring) ε e
  exact ⟨q, m, fun X u => (congrArg norm (by ring)).trans_le (add_le (sub_le (l (put ω (Y X))) (WeightCharacter.mul_le (I X u).2.2 (l (put ω (Y' X))))) (k X u))⟩

variable (s 𝒱 m G) in
def IsRig : Prop := ∃ e : ℕ, (∀ σ ∈ cmType K s, (N + e * ∑ i, 𝒱.hw i : ℕ) ≤ m σ) ∧
  ∀ (R : Type) [CommRing R] (B : SquareMatrix₁₂ N R), ∃ M : SquareMatrix₁₂ N R, ∀ (f : R →+* ℂ_[p]) (X : SquareMatrix₁₂ N ℂ_[p]), X * B.map f = 1 → G X = X.det ^ e • M.map f

theorem IsRig.mem (h : IsRig s 𝒱 m G) {σ} (hσ : σ ∈ cmType K s) (u v) :
    (fun x : GL (Fin N) K => 𝒱.ρ (G (mats x.val σ)) u v * embIn ℂ_[p] σ x.val.det ^ (N - m σ)) ∈ MatrixEntrySubalgebra N K s := by
  obtain ⟨e, l, h⟩ := h
  obtain ⟨k, hk⟩ := Int.le.dest (l σ hσ)
  let B : SquareMatrix₁₂ N (MatrixEntrySubalgebra N K s) := .of fun i j => ⟨fun x => mats x⁻¹.val σ i j, Algebra.subset_adjoin ⟨(σ, i, j), funext fun _ => if_pos hσ⟩⟩
  obtain ⟨M, h⟩ := h _ B
  refine Set.mem_of_eq_of_mem (funext fun x => ?_) (𝒱.ρ M u v * B.det ^ k).2
  let f : MatrixEntrySubalgebra N K s →+* ℂ_[p] := (Pi.evalRingHom _ x).comp (MatrixEntrySubalgebra N K s).val.toRingHom
  have o : mats x.val σ * B.map f = 1 := (Matrix.GeneralLinearGroup.map (embIn ℂ_[p] σ) x).mul_inv
  have d := congrArg Matrix.det o
  rw [Matrix.det_mul, det_map, Matrix.det_one, det_mats] at d
  change _ = f (𝒱.ρ M u v * B.det ^ k)
  have n := det_ne x σ
  rw [h f _ o, 𝒱.ρ_smul, ← 𝒱.map_ρ, f.map_mul, f.map_pow, eq_inv_of_mul_eq_one_right d, det_mats, ← hk, ← Nat.cast_add, zpow_sub₀ n, zpow_natCast, zpow_natCast,
    pow_add, pow_add, pow_mul, inv_pow, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  field_simp

theorem core_crit (ha : EntriesNormLe₁₄ 1 a) (hU : U ∈ 𝓝 (mats a)) (R : IsRig s 𝒱 m G) (n : Emb p K → ℕ) (le : ∀ σ ∈ cmType K !s, m σ ≤ n σ)
    (f : ι → Crit K s 𝒱) (ω : ι → AffinoidPoint K N) (Y : Emb p K → SquareMatrix₁₂ N ℂ_[p] → SquareMatrix₁₂ N ℂ_[p] → SquareMatrix₁₂ N ℂ_[p]) (hY : ∀ σ ∈ cmType K s, ∀ X y, Y σ X y = G X * y)
    (κ : Mats K N → ℂ_[p]) (hκ : ∀ x X, κ (mix s x X) = κ X)
    (I : ∀ i, ∀ X ∈ U, (∃ r, InAffinoid r fun σ => G (X σ) * (ω i).y σ) ∧ (∃ r, InAffinoid r fun σ => Y σ (X σ) ((ω i).y σ)) ∧ ‖κ X‖ ≤ 1)
    (d : Lim U (Pol N K)) (hd : ∀ X, ev X d = dets s n X.1)
    (D : ∀ i u k, ∃ v, d ∣ v ∧ ∀ X, ev X v = gen s 𝒱 u k (ω i).w (fun σ => G (X.1 σ) * (ω i).y σ) - κ X * gen s 𝒱 u k (ω i).w fun σ => Y σ (X.1 σ) ((ω i).y σ)) :
    ∃ ψ ∈ bdd N K ι s, ∀ᶠ x : GL (Fin N) K in comap Units.val (𝓝 a), ∀ i, ψ i x = (f i (put (ω i) fun σ => G (mats x.val σ) * (ω i).y σ) -
      κ (mats x.val) * f i (put (ω i) fun σ => Y σ (mats x.val σ) ((ω i).y σ))) / algHom m x.det := by
  let b (k : cmType K s → 𝒱.d × 𝒱.d) (x : GL (Fin N) K) := ∏ σ : cmType K s, 𝒱.ρ (G (mats x.val σ.1)) (k σ).1 (k σ).2
  let W := Submodule.span ℂ_[p] (.range b)
  have : FiniteDimensional ℂ_[p] W := .span_of_finite _ (Set.finite_range b)
  refine core (W := W) ha hU (fun φ h => ?_) n le
    (fun i X => f i (put (ω i) fun σ => G (X σ) * (ω i).y σ) - κ X * f i (put (ω i) fun σ => Y σ (X σ) ((ω i).y σ)))
    (fun i X h => sub_le (crit_le _ _) (WeightCharacter.mul_le (I i X h).2.2 (crit_le _ _)))
    (fun i => crit_cl _ _ (I i) fun u k z => le_cl fun X => ?_) fun i => crit_cl _ _ (I i) fun u k _ ε e => ?_
  · refine (Submodule.span_le (p := (MatrixEntrySubalgebra N K s).toSubmodule.comap (LinearMap.mulRight ℂ_[p] fun x : GL (Fin N) K => ∏ σ ∈ cmType K s, embIn ℂ_[p] σ x.val.det ^ (N - m σ)))).2
      (Set.range_subset_iff.2 fun k => ?_) h
    refine Set.mem_of_eq_of_mem (s := (MatrixEntrySubalgebra N K s : Set (GL (Fin N) K → ℂ_[p]))) (funext fun x => ?_) ((MatrixEntrySubalgebra N K s).prod_mem (t := .univ) fun (σ : cmType K s) _ => R.mem σ.2 (k σ).1 (k σ).2)
    rw [Finset.prod_apply, Finset.prod_mul_distrib, LinearMap.mulRight_apply, Pi.mul_apply, ← Finset.prod_coe_sort (cmType K s)]
  · generalize (ω i).y = y, (ω i).w = w
    have H (Z : Emb p K → SquareMatrix₁₂ N ℂ_[p] → SquareMatrix₁₂ N ℂ_[p]) (hZ : ∀ σ ∈ cmType K s, ∀ X, Z σ X = G X * y σ) : (fun x => gen s 𝒱 u k w fun σ => Z σ (mix s x X σ)) ∈ W := by
      refine Set.mem_of_eq_of_mem (funext fun x => ?_) (W.smul_mem (pw w (∏ σ ∈ cmType K !s, Z σ (X σ) 0 0) * ∏ σ ∈ cmType K !s, co 𝒱 (u σ) (k σ) (Z σ (X σ)))
        (W.sum_mem (t := .univ) fun (v : cmType K s → 𝒱.d) _ => W.smul_mem (∏ σ : cmType K s, (𝒱.ρ (y σ.1)).mulVec (𝒱.vec ·) (v σ)) (Submodule.subset_span ⟨fun σ => (u σ.1, v σ), rfl⟩)))
      rw [gen_co, prod_split s, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
      refine congrArg₂ _ (by simp +contextual only [mix, if_true]) ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun (σ : cmType K s) v => (𝒱.ρ (y σ.1)).mulVec (𝒱.vec ·) v * 𝒱.ρ (G (mats x.val σ.1)) (u σ.1) v, ← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun σ _ => ?_
      have n : σ.1 ∉ cmType K !s := fun h => mem_cmType_not_iff.1 h σ.2
      simp only [mix, if_neg n, z _ n, hZ _ σ.2, co, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, map_mul, ← Matrix.mulVec_mulVec]
      exact dotProduct_comm _ _
    simp only [hκ]
    exact W.sub_mem (H (fun σ X => G X * y σ) fun _ _ _ => rfl) (W.smul_mem (κ X) (H (fun σ X => Y σ X (y σ)) fun σ h _ => hY σ h _ _))
  · obtain ⟨_, ⟨v, rfl⟩, h⟩ := D i u k
    obtain ⟨C, c⟩ : ∃ C, ∀ X, ‖ev X d‖ ≤ C := (show lims U (Pol N K) from d).2.1
    obtain ⟨δ, e, -, l⟩ := exists_mul_le (p := p) C e
    obtain ⟨q, m, a⟩ := v.approx δ e
    refine ⟨_, ⟨q, m, rfl⟩, fun X u => ?_⟩
    have := l _ _ (c ⟨X, u⟩) (a ⟨X, u⟩)
    rwa [mul_sub, ← map_mul, h, hd] at this

variable {φ : Mats K N → ℂ_[p]} (A : Mats K N)

theorem ev_pol (h : φ ∈ Pol N K) (c : Continuous φ) : ∀ᶠ U in (𝓝 A).smallSets, ∃ u : Lim U (Pol N K), ∀ X, ev X u = φ X :=
  (eventually_smallSets_forall.2 ((c.norm.tendsto A).eventually_le_const (lt_add_one _))).mono fun _ l =>
    Lim.exists ⟨⟨_, fun X => l X X.2⟩, fun ε e => ⟨φ, h, by simp [e.le]⟩⟩

theorem ev_unit (c : Continuous φ) (n : φ A ≠ 0) : ∀ᶠ U in (𝓝 A).smallSets, ∀ u : Lim U (Pol N K), (∀ X, ev X u = φ X) → IsUnit u := by
  have : Continuous fun X => ‖φ X / φ A - 1‖ := by fun_prop
  exact (eventually_smallSets_forall.2 ((this.tendsto' A 0 (by simp [n])).eventually_le_const (ppos (p := p)))).mono fun _ l u e =>
    Lim.isUnit (φ A) fun X => e X ▸ l X X.2

theorem ev_mat (σ) : ∀ᶠ U in (𝓝 A).smallSets, ∃ B : SquareMatrix₁₂ N (Lim U (Pol N K)), ∀ X, B.map (ev X) = X.1 σ := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => ev_pol A (coord_mem σ i j) ((continuous_apply σ).matrix_elem i j)] with U h
  choose B h using h
  exact ⟨.of B, fun X => Matrix.ext fun i j => h i j X⟩

theorem ev_ball (t : ∀ σ, Tendsto G (𝓝 (A σ)) (𝓝 (mats g σ))) : ∀ᶠ U in (𝓝 A).smallSets, ∀ X ∈ U, ∀ σ, G (X σ) ∈ ball (mats g σ) (del K) :=
  eventually_smallSets_forall.2 (eventually_all.2 fun σ => (t σ).comp ((continuous_apply σ).tendsto A) (ball_mem _ del_pos))

theorem map_cst (X : U) (y : SquareMatrix₁₂ N ℂ_[p]) : (y.map cst : SquareMatrix₁₂ N (Lim U (Pol N K))).map (ev X) = y := rfl

theorem regular [HasQuad K] (hp : 2 < p) (ha : EntriesNormLe₁₄ 1 a) (hg : Good g) (t : ∀ σ, Tendsto G (𝓝 (mats a σ)) (𝓝 (mats g σ)))
    (an : ∀ σ, ∀ᶠ U in (𝓝 (mats a)).smallSets, ∃ B : SquareMatrix₁₂ N (Lim U (Pol N K)), ∀ X, B.map (ev X) = G (X.1 σ)) (R : IsRig s 𝒱 m G)
    (hm : a.det = 0 → ∀ σ ∈ cmType K !s, m σ ≤ 0) (f : ι → Crit K s 𝒱) (ω : ι → AffinoidPoint K N) :
    ∃ ψ ∈ bdd N K ι s, ∀ᶠ x : GL (Fin N) K in comap Units.val (𝓝 a), ∀ i, ψ i x = f i (put (ω i) fun σ => G (mats x.val σ) * (ω i).y σ) / algHom m x.det := by
  have c : Continuous (dets (N := N) s fun σ => (m σ).toNat) := by unfold dets; fun_prop
  obtain ⟨U, hU, b, an, ⟨d, hd⟩, un⟩ := ((ev_ball _ t).and <| (eventually_all.2 an).and <| (ev_pol _ (dets_mem _ _) c).and <|
    ev_unit _ c (Finset.prod_ne_zero_iff.2 fun σ h => by simpa [det_mats] using fun z => hm z σ h)).exists_mem_of_smallSets
  choose B hB using an
  have I (i X) (h : X ∈ U) := (exists_inAffinoid (ω i)).imp fun _ k => InAffinoid.mul_near k hg (b X h)
  simpa only [zero_mul, sub_zero] using core_crit ha hU R _ (fun σ _ => Int.self_le_toNat (m σ)) f ω (fun _ X y => G X * y) (fun _ _ _ _ => rfl) (fun _ => 0) (fun _ _ => rfl)
    (fun i X h => ⟨I i X h, I i X h, by simp⟩) d hd fun i u k => by
    obtain ⟨r, h⟩ := exists_inAffinoid (ω i)
    obtain ⟨Y, hY⟩ : ∃ Y : Emb p K → SquareMatrix₁₂ N (Lim U (Pol N K)), ∀ σ X, (Y σ).map (ev X) = G (X.1 σ) * (ω i).y σ :=
      ⟨fun σ => B σ * ((ω i).y σ).map cst, fun σ X => by rw [Matrix.map_mul, hB, map_cst]⟩
    have e (σ X) : ev X (Y σ 0 0) = _ := congr($(hY σ X) 0 0)
    have l (σ X) : ‖ev X (Y σ 0 0) / (mats g σ * (ω i).y σ) 0 0 - 1‖ ≤ (p : ℝ)⁻¹ := e σ X ▸ h.ratio hg (b X X.2) σ
    have W {y : Mats K N} (h : ∃ r, InAffinoid r y) : IsInPowerDomain (∏ σ ∈ cmType K !s, y σ 0 0) := update_y (ω i) h ▸ AffinoidPoint.isPw_prod_entry_zero_zero _ _
    obtain ⟨v, hv⟩ := Lim.exists_lim_ev_eq_weightPow hp (ω i).le (W ⟨r, h.mul hg⟩) (∏ σ ∈ cmType K !s, Y σ 0 0) (fun X => by simpa only [map_prod, e] using W (I i X X.2)) fun X => by
      rw [map_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_induction _ (fun z : ℂ_[p] => ‖z - 1‖ ≤ (p : ℝ)⁻¹) (fun a b h k => ?_) (by simp) fun σ _ => l σ X
      exact (congrArg norm (by ring)).trans_le (add_le h (WeightCharacter.mul_le (CritCl.eq_one (h.trans_lt p1)).le k))
    refine ⟨v * ∏ σ, co 𝒱 (u σ) (k σ) (Y σ), (un d hd).dvd, fun X => ?_⟩
    simp only [zero_mul, sub_zero, gen_co, map_mul, hv, map_prod, e, map_co _ _ _ _ (Lim.isUnit _ (l _)), hY]

theorem mats_cof (a : SquareMatrix₁₂ N K) (σ) : mats (cof a) σ = cof (mats a σ) := map_cof _
theorem continuous_cof : Continuous (cof : SquareMatrix₁₂ N ℂ_[p] → _) := continuous_id.matrix_transpose.matrix_adjugate
theorem tendsto_cof (a : SquareMatrix₁₂ N K) (σ) : Tendsto cof (𝓝 (mats a σ)) (𝓝 (mats (cof a) σ)) := continuous_cof.tendsto' _ _ (mats_cof a σ).symm

theorem singular (ha : EntriesNormLe₁₄ 1 a) (hg : Good (cof a)) (z : a.det = 0) (R : IsRig s 𝒱 m cof) {𝔰} (hs : 𝔰 ∈ cmType K !s)
    (hm : ∀ σ ∈ cmType K !s, m σ ≤ tl 𝒱 + if σ = 𝔰 then 1 else 0) (f : ι → Crit K s 𝒱) (ω : ι → AffinoidPoint K N) (hw : ∀ i, (ω i).w = 0) :
    ∃ ψ ∈ bdd N K ι s, ∀ᶠ x : GL (Fin N) K in comap Units.val (𝓝 a), ∀ i, ψ i x = (f i (put (ω i) fun σ => cof (mats x.val σ) * (ω i).y σ) -
      (mats x.val 𝔰).det ^ tl 𝒱 * f i (put (ω i) fun σ => if σ = 𝔰 then bd (mats x.val σ) ((ω i).y σ) else cof (mats x.val σ) * (ω i).y σ)) / algHom m x.det := by
  have c : Continuous fun X : Mats K N => ‖(X 𝔰).det‖ := by fun_prop
  obtain ⟨U, hU, b, an, b', sm⟩ := ((ev_ball _ (tendsto_cof a)).and <| (eventually_all.2 (ev_mat (mats a))).and <| (ev_ball (g := a) (mats a) fun _ => tendsto_id).and <|
    eventually_smallSets_forall.2 ((c.tendsto' (mats a) 0 (by simp [det_mats, z])).eventually_le_const (del_pos (K := K)))).exists_mem_of_smallSets
  choose B hB using an
  have o (σ) : ‖mats (cof a) σ 0 0‖ = 1 := (norm_embedding₂ _ _).trans hg.eq
  refine core_crit ha hU R (fun σ => tl 𝒱 + if σ = 𝔰 then 1 else 0) (by simpa using hm) f ω (fun σ X y => if σ = 𝔰 then bd X y else cof X * y)
    (fun σ h _ _ => if_neg (ne_of_mem_of_not_mem h (mem_cmType_not_iff.1 hs))) (fun X => (X 𝔰).det ^ tl 𝒱) (by simp [mix, hs]) (fun i X u => ?_)
    (∏ σ ∈ cmType K !s, (B σ).det ^ (tl 𝒱 + if σ = 𝔰 then 1 else 0)) (fun X => by simp only [map_prod, map_pow, ← det_map, hB, dets]) fun i u k => ?_
  all_goals obtain ⟨r, h⟩ := exists_inAffinoid (ω i)
  · have k := h.mul_near hg (b X u)
    exact ⟨⟨r, k⟩, ⟨r, h.bdry k ((ha.mats 𝔰).near (b' X u 𝔰) del_lt.le) (norm_near ((b X u 𝔰 0 0).trans_lt del_lt) (o 𝔰)) (sm X u)⟩,
      (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ((sm X u).trans del_lt.le))⟩
  obtain ⟨y, hy⟩ : ∃ y : Emb p K → SquareMatrix₁₂ N (Lim U (Pol N K)), ∀ σ X, (y σ).map (ev X) = (ω i).y σ := ⟨_, fun σ X => map_cst X ((ω i).y σ)⟩
  have e (σ X) : (cof (B σ) * y σ).map (ev X) = cof (X.1 σ) * (ω i).y σ := by rw [Matrix.map_mul, map_cof, hB, hy]
  have u1 (σ) : IsUnit (cof (B σ) 0 0) := Lim.isUnit (mats (cof a) σ 0 0) fun X => by
    rw [← Matrix.map_apply (f := ev X), map_cof, hB, div_sub_one (norm_ne_zero_iff.1 (o σ ▸ one_ne_zero)), norm_div, o, div_one]
    exact (b X X.2 σ 0 0).trans del_le
  have u2 (σ) : IsUnit ((cof (B σ) * y σ) 0 0) := Lim.isUnit ((mats (cof a) σ * (ω i).y σ) 0 0) fun X => by
    rw [← Matrix.map_apply (f := ev X), e]; exact h.ratio hg (b X X.2) σ
  refine ⟨(co 𝒱 (u 𝔰) (k 𝔰) (cof (B 𝔰) * y 𝔰) - (B 𝔰).det ^ tl 𝒱 * co 𝒱 (u 𝔰) (k 𝔰) (bd (B 𝔰) (y 𝔰))) *
    ∏ σ ∈ .erase .univ 𝔰, co 𝒱 (u σ) (k σ) (cof (B σ) * y σ), ?_, fun X => ?_⟩
  · rw [← Finset.mul_prod_erase _ _ hs, if_pos rfl]
    refine mul_dvd_mul (dvd_co _ _ _ (u1 𝔰) (u2 𝔰)) ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset_erase _ (Finset.subset_univ _))).trans
      (Finset.prod_dvd_prod_of_dvd _ _ fun σ h => ?_))
    rw [if_neg (Finset.ne_of_mem_erase h)]; exact ⟨_, co_cof _ _ _ (u1 σ) (u2 σ)⟩
  · have u3 : IsUnit (bd (B 𝔰) (y 𝔰) 0 0) := by rw [bd_zero (u1 𝔰)]; exact u2 𝔰
    simp only [gen_co, hw, CritCl.pw0, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 𝔰), if_true, map_mul, map_sub, map_pow, map_prod, map_co _ _ _ _ (u2 _),
      map_co _ _ _ _ u3, map_bd _ (u1 _) (u2 _), e, hy, ← det_map, hB, sub_mul, mul_assoc]
    exact congrArg _ (congrArg _ (congrArg _ (Finset.prod_congr rfl fun σ h => by rw [if_neg (Finset.ne_of_mem_erase h)])))

end ArtinAllFields.EF.An.CofactorAnalyticity
