import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.Atlas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.RegularisedThetaSum

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Matrix

variable {J Γ I : Type} [Fintype J] [DecidableEq J] [Group Γ] [MulAction Γ I] {ρ : Γ →* GL J ℂ} {A : Atlas ρ I} {d : ℕ} {o : Fin d ≃ J}
  {N : Submodule ℂ (Frac J)}

theorem exists_cutOffTotalCocycle_theta (hd : d ≠ 0) (le : N ≤ A.fracs) (st : ∀ γ, ∀ α ∈ N, push (ρ γ) α ∈ N) {H : I → Matrix J J ℂ} (hH : IsMetric ρ H) :
    ∃ z, IsCutOffTotalCocycle A o N (fun v α => (-1) ^ d * gauss (fun j => H (v (o.symm j))) α) z := by
  obtain ⟨g, hg⟩ := exists_frame A.free
  obtain ⟨Λ, _, big⟩ := exists_big A
  choose tg sp using fun α (h : α ∈ N) => fracs_le A big (le h)
  have hm : ∀ γ x v z, herm (H (γ • x)) v z = herm (H x) ((ρ γ)⁻¹.val *ᵥ v) ((ρ γ)⁻¹.val *ᵥ z) := fun γ x v z => by simp [← hH.smul γ x]
  obtain ⟨G, Gs, Ga, G1⟩ : ∃ G : ℕ → I → SmoothFunctionRing (J → ℂ), (∀ n x, (fun _ => G n x) ∈ symb _ Unit) ∧ (∀ γ n x, act (ρ γ) (G n x) = G n (γ • x)) ∧
      ∀ x, ∀ δ > 0, ∀ᶠ n in atTop, ∀ z, δ < ‖z‖ → G n x z * hs (H x) z = 1 := by
    choose G hG _ using fun n : ℕ => exists_hol (F := fun s : ℂ => s⁻¹) (isClosed_le continuous_const Complex.continuous_re)
      fun s (h : 1 / (n + 1 : ℝ) ≤ s.re) => analyticAt_inv (Complex.ne_zero_of_re_pos (n.one_div_pos_of_nat.trans_le h))
    choose c p l using fun x => Th.herm_ge (hH.pos x)
    have k : ∀ (n : ℕ) x z, 1 / (n + 1) ≤ c x * ‖z‖ ^ 2 → G n (hs (H x) z) * hs (H x) z = 1 := fun n x z h => by
      rw [hs_apply, hG n _ (h.trans (l x z)), inv_mul_cancel₀ (Complex.ne_zero_of_re_pos (n.one_div_pos_of_nat.trans_le (h.trans (l x z))))]
    refine ⟨fun n x => .mk _ ((G n).smooth.comp (hs (H x)).smooth), fun n x => inv_symb (hH.pos x)
      (((((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop).const_mul_atTop (p x)).eventually_ge_atTop _).mono (k n x)),
      fun γ n x => by ext; simp [act_apply, hm], fun x δ q =>
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (mul_pos (p x) (pow_pos q 2))).mono fun n h z hz => k n x z ?_⟩
    have := p x
    exact h.trans (by gcongr)
  let σ := fun n (y : I × Fin d) => G n y.1 * hb (H y.1) ((ρ (g y.1)).val *ᵥ bs o y.2)
  let a := fun y : I × Fin d => act (ρ (g y.1)) (co 0 (o y.2))
  let t := fun y j => a y (bs o j)
  let c := fun s => algebraMap ℂ (SmoothFunctionRing (J → ℂ)) (cf t s)
  have lin : ∀ (H M : Matrix J J ℂ) w z, ∑ k, herm H (M *ᵥ bs o k) z * w (o k) = herm H (M *ᵥ w) z := fun H M w z => by
    conv_rhs => rw [pi_eq_sum_univ' w, ← o.sum_comp]
    simp only [herm, mulVec_sum, mulVec_smul, sum_dotProduct, smul_dotProduct, bs, smul_eq_mul, mul_comm]
  have σa : ∀ n x w z, ∑ k, σ n (x, k) z * a (x, k) w = G n x z * herm (H x) w z := fun n x w z => by
    simp [σ, a, act_apply, mul_assoc, ← Finset.mul_sum, lin]
  have Ks : ∀ n l, (fun _ => stair (σ n) d c l) ∈ symb _ Unit := fun n l =>
    stair_mem (fun _ => (symb _ Unit).toSubmodule.comap (LinearMap.pi fun _ => .id)) (fun _ v _ ⟨k, h⟩ => ⟨k, sym_wd h _ v⟩)
      (fun y _ _ h => (symb _ Unit).mul_mem (mul_mem (Gs n y.1) ⟨1, hermitian_mem_degree_one _ _⟩) h) fun s _ => (symb _ Unit).algebraMap_mem (cf t s)
  have cl : ∀ l : List (I ⊕ (J → ℂ)), l.length = d + 1 → ∀ δ > 0, ∀ᶠ n in atTop, koszulCoboundary₂ (tot db) (stair (σ n) d c) l ∈ tiny δ := fun l e δ p =>
    ((l.finite_toSet.preimage Sum.inl_injective.injOn).eventually_all.2 fun x _ => G1 x δ p).mono fun n h =>
      stair_closed (a := a) isClosed_closedBall.isOpen_compl (by simp [a, act, wd_lin]) (by simp [c])
        (fun s e z _ => koszul_cauchyFantappie_eq_zero (z ∘ o) (fun y => by simp [t, a, act_apply, bs]; exact (comp_equiv_dotProduct_comp_equiv ((ρ (g y.1)).val⁻¹ (o y.2)) z o).symm) e)
        (fun x m z hz => by rw [σa, ← hs_apply]; exact h x m z (by simpa using hz)) e
  have R := reg_right (P := per A) A.kill_one
  have : ∀ n l, ∃ S : Frac J →ₗ[ℂ] SmoothFunctionRing (J → ℂ), (fv l = none → S = 0) ∧ ∀ α ∈ N, Reg (per A) α (stair (σ n) d c l) (S α) := fun n l => by
    by_cases e : fv l = none
    · have : ∀ m ≠ 0, stair (σ n) m c l = 0 := fun | _ + 1, _ => stair_none e
      exact ⟨0, fun _ => rfl, fun α _ => this d hd ▸ ((R α).zero _).2 rfl⟩
    · exact (exists_reg (P := per A) (Λ := Λ) A.kill_one (Ks n l)).imp fun S h => ⟨fun h => (e h).elim, fun α a => h α (tg α a)⟩
  choose S S0 hS using this
  have dS : ∀ α ∈ N, ∀ n l (φ : List _ → List _), Reg (per A) α (koszulCoboundary₂ (tot (I := I) db) (fun t => stair (σ n) d c (φ t)) l) (koszulCoboundary₂ (tot db) (fun t => S n (φ t) α) l) := by
    intro α h n l
    induction l with
    | nil => exact fun _ => ((R α).zero _).2 rfl
    | cons x l ih => exact fun φ => (R α).sub (by cases x; exacts [hS _ _ α h, (hS _ _ α h).db (tg α h).1 (Ks _ _) _]) (ih fun t => φ (x :: t))
  have sums := fun α h n l δ => (dS α h n l fun t => t).sums (δ := δ) A.kill_one (tg α h).1 (tg α h).2
  have z0 : ∀ α ∈ N, ∀ {δ f}, f ∈ tiny δ → ∀ z x, (x ∈ A.Z → δ < dist z x) → op (α x) f (z - x) = 0 := fun α h δ f hf z x k => by
    by_cases m : x ∈ A.Z
    · exact mem_tiny.1 ((tame_poly (tg α h).1 x).van isClosed_closedBall.isOpen_compl hf) _ (dist_eq_norm z x ▸ k m)
    · simp [sp α h x m]
  refine ⟨S, S0, fun α h n l => (hS n l α h).good A.kill_one (tg α h).2, fun α h l e δ p => (cl l e δ p).mono fun n k z hz =>
    (sums α h n l δ k z).unique (hasSum_zero.congr_fun fun x => z0 α h k z x (hz x)), fun α h γ n l => ?_, fun α h v => ?_, fun α h i δ p s => ?_⟩
  · have := (hS n l α h).push (tg α h).1 (ρ γ) (by simpa using A.kill_smul γ⁻¹)
    rw [stair_map (c' := (ρ γ).val.det • c) (act (ρ γ)) (γ • ·) _ (act_dbar _) (fun x k => by
      simp only [σ, map_mul, Ga]; ext; simp [act_apply, hm, hg, ← Matrix.mul_assoc]) fun s => ?_,
      ← staircaseLinearMap_apply, _root_.map_smul, inv_smul_smul₀ (ρ γ).det_ne_zero] at this
    · exact (R _).unique (hS _ _ _ (st γ α h)) this
    ext z
    change cf t s = (ρ γ).val.det * cf t _
    rw [cauchyFantappie_map, cf, cf]; split_ifs
    · rw [mul_comm, ← det_submatrix_equiv_self o (ρ γ).val, ← det_mul]
      congr 1; ext i j
      have : ∀ y, t y j = ∑ k, t (Prod.map (γ • ·) id y) k * (ρ γ).val (o k) (o j) := fun y => by
        trans ((ρ (g (γ • y.1)))⁻¹ * ρ γ).val (o y.2) (o j)
        · simp [t, a, act_apply, bs, hg]
        · simp [t, a, act_apply, bs, Matrix.mul_apply, ← o.sum_comp]
      exact this _
    · simp
  · obtain ⟨δ, p, h0⟩ := zero_off A
    have := (lat A).discrete
    filter_upwards [eventually_all.2 fun i => G1 (v i) δ p] with n k
    rw [(hS n _ α h).gauss (Λ := Λ) (g := fun j => G n (v (o.symm j))) (fun j => hH.pos (v (o.symm j))) (isOpen_off (δ := δ) (isClosed_lat (L := A.L)))
      (fun j z hz => k _ z (by simpa using hz 0 A.L.zero_mem)) (fun z => ?_) A.kill_one (tg α h).1 (tg α h).2
      (fun l => (em' _).imp (sp α h l) fun m => ⟨big m, fun a ha => by
        simpa only [dist_eq_norm, zero_sub, sub_neg_eq_add, neg_add'] using h0 _ (per_Z A _ (neg_mem ha) l m)⟩)
      fun a ha z hz b hb => by simpa [dist_sub_eq_dist_add_left] using hz _ (add_mem hb ha), ← Fintype.card_congr o, Fintype.card_fin]
    simp only [stair_head, c, SmoothFunctionRing.algebraMap_apply, cauchyFantappie_ofFn_eq_det]
    rw [sum_det' (fun i k => t (v i, k)) fun i k => σ n (v i, k) z, mul_comm, ← det_mul_column, ← det_submatrix_equiv_self o]
    simp only [t, σa]; simp [submatrix, herm, bs]
  filter_upwards [cl (.inl i :: (List.ofFn (bs o)).map .inr) (by simp) δ p, G1 i δ p] with n k one x hx
  refine ⟨fun j => tr x (G n i * hb (H i) (bs o j)), fun z hz => ?_, 0, zero_mem _, fun z (hz : dist z x < _) => sub_eq_zero.2 ?_⟩
  · have := lin (H i) 1 (z - x) (z - x)
    simp only [one_mulVec] at this
    rw [← one (z - x) (by simpa [dist_eq_norm] using hz.2), hs_apply, ← this]; simp [Finset.mul_sum, mul_assoc]
  refine ((sums α h n _ δ k z).unique (hasSum_single x fun y ne => z0 α h k z y fun hy =>
    not_le.1 fun l => ne (s y hy x hx z (by linarith) hz))).trans ?_
  rw [← tr_apply, ← (tame_poly (tg α h).1 x).ops.2, ← _root_.map_smul]
  refine congrArg (op (α x) · z) (SmoothFunctionRing.ext fun z => (foot_eq (σ := σ n) (c := c) (x := i) (z := z - x) (bs o) (by simp [c])).trans ?_)
  have := res_cauchyFantappie_eq_factorial_mul_jacobian (e := bs o) (z := z - x) (σ := fun k => σ n (i, k)) (t := fun k => t (i, k)) (τ := fun j => G n i * hb (H i) (bs o j)) fun j v => by
    rw [show G n i * hb (H i) (bs o j) = ∑ k, t (i, k) j • σ n (i, k) by ext; simp [← σa, t, mul_comm]]; simp [mul_comm]
  simp only [SmoothFunctionRing.smul_apply, mul_assoc, jac_apply, ← tr_wd, tr_apply, c, cauchyFantappie_map] at this ⊢
  exact congrArg _ this

end ArtinSoluble.Z.K.DolbeaultComparison
