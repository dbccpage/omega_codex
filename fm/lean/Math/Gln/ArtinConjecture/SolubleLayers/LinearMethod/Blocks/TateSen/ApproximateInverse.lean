import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.AlmostOrthogonalBasis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.Orbit
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {I J J' : Ivl} (z : P.Roots p) {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R] {η c : ℝ}

theorem exists_proj {G B M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [NormedCommRing B]
    [NormedAddCommGroup M] [IsUltrametricDist M] [CompleteSpace M] [Module B M] [IsBoundedSMul B M] [Module R M] [IsBoundedSMul R M]
    [SMulCommClass R B M] {σ : G → B → B} (μ : Haar σ c) (a : G → M →L[R] M) (h : ∀ x, Continuous (a · x)) {N : ℝ}
    (b : ∀ g x, ‖a g x‖ ≤ N * ‖x‖) : ∃ P : M →L[R] M, ∀ x, P x = μ.mean (a · x) := by
  let P : M →ₗ[R] M := ⟨⟨fun x => μ.mean (a · x), fun x y => by simpa only [map_add] using μ.mean_add (h x) (h y)⟩, fun r x => by
    simpa using μ.mean_linear (h x) (DistribSMul.toAddMonoidHom M r) (continuous_const_smul r) (smul_comm r)⟩
  exact ⟨⟨P, AddMonoidHomClass.continuous_of_bound P (c * N) fun x => (μ.norm_mean_le (h x) (b · x)).trans_eq (mul_assoc ..).symm⟩, fun _ => rfl⟩

variable (p R) in
def annulusRestrictCLM (h : I ≤ J) : Ann p R J →L[R] Ann p R I := ⟨(res h).toLinearMap, continuous_res h⟩
@[simp] theorem annulusRestrictCLM_apply (h : I ≤ J) (x : Ann p R J) : annulusRestrictCLM p R h x = res h x := rfl

def Fix (x : Ann p R J) : Prop := ∀ g ∈ cycKer p, ia g x = x

structure IsProj (P : Ann p R J →L[R] Ann p R J) (c : ℝ) : Prop where
  fix : ∀ x, Fix (P x)
  near : ∀ x y e, (∀ g ∈ cycKer p, ‖ia g x - y‖ ≤ e) → ‖P x - y‖ ≤ c * e

theorem IsProj.eq {P : Ann p R J →L[R] _} (h : IsProj P c) {x} (k : Fix x) : P x = x := by
  simpa [sub_eq_zero] using h.near x x 0 fun g hg => by simp [k g hg]

theorem IsProj.le {P : Ann p R J →L[R] _} (h : IsProj P c) (x) : ‖P x‖ ≤ c * ‖x‖ := by
  simpa using h.near x 0 ‖x‖ fun g _ => by simp [norm_annulusAction_le]

variable (p R) in
theorem exists_isProj (le : J ≤ J') (c1 : 1 < c) : ∃ (P : Ann p R J →L[R] _) (Q : Ann p R J' →L[R] _),
    IsProj P c ∧ IsProj Q c ∧ ∀ x, P (res le x) = res le (Q x) := by
  have ct {J} (x : Ann p R J) : Continuous fun g : cycKer p => ia g.1 x := continuous_ia₂ (·.2.1) continuous_subtype_val continuous_const
  have k {J} (μ : Haar (fun (g : cycKer p) (x : Ann p R J) => ia g.1 x) c) : ∃ P, IsProj P c ∧ ∀ x : Ann p R J, P x = μ.mean (ia ·.1 x) := by
    obtain ⟨P, e⟩ := exists_proj μ (fun g => annulusActionCLM (R := R) (J := J) g.1) ct (N := 1) (by simp [norm_annulusAction_le])
    simp only [annulusActionCLM_apply] at e
    refine ⟨P, ⟨fun x g hg => ?_, fun x y _ h => ?_⟩, e⟩ <;> rw [e]
    · exact μ.mean_act (ct x) (ia g) (continuous_annulusAction g) ⟨g, hg⟩ (map_mul _) fun v => annulusAction_mul hg.1 v.2.1 x
    · exact μ.norm_mean_sub_le (ct x) fun g => h _ g.2
  obtain ⟨μ⟩ := haar R J' (le_refl (cycKer p)) c1
  obtain ⟨Q, q1, q2⟩ := k μ
  obtain ⟨P, p1, p2⟩ := k (μ.map (res le).toRingHom (norm_mor_le _ _) fun g => res_annulusAction le g.1)
  refine ⟨P, Q, p1, q1, fun x => ?_⟩
  simp only [p2, q2, ← res_annulusAction]
  exact μ.mean_map _ _ _ (ct x) (res le) (continuous_res le) (map_mul _)

variable (J) in
structure Small (η : ℝ) (γ : Weil p) (ϑ : R) : Prop where
  pos : 0 < η
  prime : ‖(p : R)‖ ≤ η
  deg : deg γ = 0
  ne : cyc γ ≠ 1
  lt : ‖(cyc γ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖
  zeta : ∀ y, ‖y‖ ≤ ‖(cyc γ : ℤ_[p]) - 1‖ → gw J ((zeta z y - 1) / pi z) ≤ η
  le : ‖ϑ‖ ≤ 1
  high : ‖ϑ ^ p - 1‖ * cst p J < 1

variable (J) in
def Low (ϑ : R) : Prop := ∃ v, v * (ϑ - 1) = 1 ∧ ‖v‖ ≤ cst p J ∧ ‖v‖ * gw J (pi z) < 1

variable {z} {γ : Weil p} {ϑ : R} (S : Small J z η γ ϑ)
include S

theorem Small.near {u : Cfl p} (h : gw J (u - 1) ≤ η) : ‖tch R J u - 1‖ ≤ η := by
  simpa only [map_one] using (norm_teichmuller_sub_le (R := R) u 1).trans (max_le h (by simpa using S.prime))

theorem Small.pi (m : ℤ) : ‖ia γ (tch R J (pi z ^ m)) - tch R J (pi z ^ m)‖ ≤ gw J (pi z ^ m) * η := by
  obtain ⟨u, e⟩ : ∃ u, γ • Tate.pi z = Tate.pi z * u := (pi_ne z).isUnit.dvd
  have r0 := rho_pos (p := p)
  have u1 : ‖u‖ = 1 := by simpa [norm_smul_zero S.deg, r0.ne'] using congrArg norm e
  have u0 : u ≠ 0 := by rintro rfl; simp at u1
  have k : u - 1 = Tilt.zeta z 1 * ((Tilt.zeta z (((cyc γ : ℤ_[p]) : ℚ_[p]) - 1) - 1) / Tate.pi z) := by
    rw [mul_div, eq_div_iff (pi_ne z), sub_one_mul, mul_comm, ← e, mul_sub_one, ← AddChar.map_add_eq_mul]
    simp [pi_def, smul_sub, smul_zeta z S.deg]
  rw [annulusAction_teichmuller S.deg, show γ • Tate.pi z ^ m = (γ • Tate.pi z) ^ m from map_zpow₀ (MulSemiringAction.toRingHom _ (Cfl p) γ) _ m, e,
    mul_zpow, map_mul, ← mul_sub_one]
  refine norm_mul_le_of_le (norm_teichmuller_le_gw _) (S.near (le_trans (gaussWeight_mono ?_) (S.zeta (((cyc γ : ℤ_[p]) : ℚ_[p]) - 1) le_rfl)))
  refine le_trans (b := ‖u - 1‖) ?_ (by rw [k, norm_mul, norm_zeta, one_mul])
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast]; exact pow_sub_one_le u1.le n
  · rw [norm_sub_rev]
    exact ueq (umul (a := u ^ (-n : ℤ)) (by simp [u1]) (pow_sub_one_le u1.le n)) (by simp [mul_sub, u0])

theorem Small.orbit (h : ‖(p : R)‖ * cst p J < 1) {ε : ℚ_[p]} (he : ((cyc γ : ℤ_[p]) : ℚ_[p]) = ε) : ∃ K : ℚ_[p] → ℕ,
    (∀ x y, ‖y‖ ≤ 1 → K (x + y) = K x) ∧ (∀ x, K (ε * x) = K x) ∧ (∀ x, K x = 0 → ¬Low J z ϑ ∧ ‖x‖ ≤ 1 / ‖ε - 1‖) ∧ ∀ x, K x ≠ 0 →
    ‖(ε ^ K x - 1) * x‖ ≤ 1 ∧ ∃ v, v * (algebraMap R _ ϑ ^ K x * tch R J (Tilt.zeta z ((ε ^ K x - 1) * x)) - 1) = 1 ∧ ‖v‖ ≤ cst p J := by
  classical
  have := hR.ultra
  have c0 := one_pos.trans (one_lt_cst p J)
  have e1 : ‖ε‖ = 1 := he ▸ PadicInt.norm_units _
  have e2 : ‖ε - 1‖ ≤ 1 := usub e1.le norm_one.le
  have e0 : 0 < ‖ε - 1‖ := norm_sub_pos_iff.2 fun e => S.ne (Units.ext (Subtype.ext (he.trans e)))
  refine ⟨fun x => if ‖(ε - 1) * x‖ ≤ 1 then if Low J z ϑ then 1 else 0 else ⌈‖(ε - 1) * x‖⌉₊, fun x y hy => ?_, by simp [e1], fun x => ?_, fun x => ?_⟩
  all_goals beta_reduce
  · rw [mul_add]
    rcases le_or_gt ‖(ε - 1) * x‖ 1 with a | a
    · rw [if_pos a, if_pos (norm_add_le_of_le_of_le₃ a (umul e2 hy))]
    · have := (umul e2 hy).trans_lt a
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
  · split_ifs with a b
    · simp
    · exact fun _ => ⟨b, by rwa [le_div_iff₀' e0, ← norm_mul]⟩
    · exact fun e => absurd ((Nat.ceil_eq_zero.1 e).trans zero_le_one) a
  split_ifs with a b
  · obtain ⟨v, v1, v2, v3⟩ := b
    simp only [pow_one]
    generalize (ε - 1) * x = y at a
    refine fun _ => ⟨a, (exists_inv (v := algebraMap R (Ann p R J) v) (a := algebraMap R _ ϑ - 1) (by simpa using congrArg (algebraMap R (Ann p R J)) v1) ?_).imp
      fun w k => ⟨k.1, k.2.trans (by simpa)⟩⟩
    have k := norm_teichmuller_sub_le (R := R) (J := J) (Tilt.zeta z y) 1
    rw [map_one, gw_one_eq_one, mul_one] at k
    rw [Ann.norm_algebraMap, sub_sub_sub_cancel_right, ← mul_sub_one]
    refine (mul_le_mul_of_nonneg_left (umul (by simpa using S.le) k) (norm_nonneg v)).trans_lt ?_
    rw [mul_max_of_nonneg _ _ (norm_nonneg v)]
    exact max_lt (v3.trans_le' (by gcongr; exact gaussWeight_mono (by simpa using norm_zeta_le z a))) (h.trans_le' (by grw [v2, mul_comm]))
  · simp
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ‖(ε - 1) * x‖ = (p ^ (l + 1) : ℕ) := by
    have e := Padic.norm_eq_zpow_neg_valuation (x := (ε - 1) * x) fun e => a (by rw [e]; simp)
    obtain ⟨l, hl⟩ := Int.eq_succ_of_zero_lt ((one_lt_zpow_iff_right₀ (one_lt_p (p := p))).1 (e ▸ not_le.1 a))
    exact ⟨l, by rw [e, hl]; norm_cast⟩
  rw [hl, Nat.ceil_natCast]
  have y1 : ‖(ε ^ p ^ (l + 1) - 1) * x‖ = 1 := by
    have : ‖ε ^ p ^ (l + 1) - 1‖ = ‖(p : ℤ_[p])‖ ^ (l + 1) * ‖ε - 1‖ := by subst he; exact norm_pow_p_pow S.lt (l + 1)
    rw [norm_mul, this, mul_assoc, ← norm_mul, hl]; simp [hp.out.ne_zero]
  generalize (ε ^ p ^ (l + 1) - 1) * x = y at y1
  have n : ‖Tilt.zeta z y - 1‖ = rho p := by rw [norm_zeta_sub_one z (by rintro rfl; simp at y1), y1]; simp
  have v1 := (norm_teichmuller_le_gw (R := R) (J := J) (Tilt.zeta z y - 1)⁻¹).trans (gw_le_cst_of_norm_le (by rw [norm_inv, n]))
  refine fun _ => ⟨y1.le, (exists_inv (a := tch R J (Tilt.zeta z y - 1)) ?_ ?_).imp fun w k => ⟨k.1, k.2.trans v1⟩⟩
  · rw [← map_mul, inv_mul_cancel₀ (norm_pos_iff.1 (n ▸ rho_pos)), map_one]
  have k := carry_sub (R := R) (J := J) ((norm_zeta z y).trans norm_one.symm).le (le_refl ‖(1 : Cfl p)‖)
  rw [map_one, gw_one_eq_one, mul_one] at k
  refine lt_of_le_of_lt ?_ ((max_mul_of_nonneg _ _ c0.le).trans_lt (max_lt h S.high))
  rw [mul_comm]
  gcongr ?_ * ?_
  exact ueq (norm_add_le_of_le_of_le₃ (le_max_of_le_left k) (le_max_of_le_right (umul (norm_teichmuller_le_one (norm_zeta z y).le) ((norm_algebraMap_le _).trans
    (pow_sub_one_le ((norm_pow_le' _ hp.out.pos).trans (pow_le_one₀ (norm_nonneg _) S.le)) (p ^ l)))))) (by simp only [map_sub, map_pow, map_one]; ring)

omit S in
variable (z η γ ϑ) in
structure Par (le : J ≤ J') (h k : Ann p R J →L[R] Ann p R J) : Prop where
  h_le : ∀ x, ‖h x‖ ≤ cst p J ^ 3 * ‖x‖
  h_fix : ∀ x, Fix (h x)
  k_fix : ∀ x, Fix (k x)
  inv : ∀ x t, ‖x‖ ≤ t → (∀ g ∈ cycKer p, ‖ia g x - x‖ ≤ η * t) → ‖ϑ • ia γ (h x) - h x + k x - x‖ ≤ cst p J ^ 5 * η * t
  comm : ∀ x t, ‖x‖ ≤ t → (∀ g ∈ cycKer p, ‖ia g x - x‖ ≤ η * t) → ‖h (ia γ x) - ia γ (h x)‖ ≤ cst p J ^ 5 * η * t
  zero : Low J z ϑ → k = 0
  left : ∀ I (i : Inner I J), annulusRestrictCLM p R i.le ∘L k ∈ cpt R _ _
  right : Inner J J' → k ∘L annulusRestrictCLM p R le ∈ cpt R _ _

omit S in
theorem cst_mono (le : J.snd ≤ J'.snd) : cst p J ≤ cst p J' := Real.rpow_le_rpow_of_exponent_le one_lt_rho_inv.le (rad_le le)

omit S in
theorem cpt_low (i : Inner I J) (h : ‖(p : R)‖ * cst p J < 1) {P : Ann p R J →L[R] _} (hP : IsProj P c) (F : Ann p R J →L[R] Ann p R I)
    {K : ℚ_[p] → ℕ} {M : ℝ} (b : ∀ x, K x = 0 → ‖x‖ ≤ M) (e : ∀ i, F (line J z R i) = if K i.1 = 0 then line I z R i else 0) : F ∘L P ∈ cpt R _ _ := by
  have := isTate p R; have := hR.ultra; have := hR.complete
  refine (orth z h).cpt (fun i => hP.eq (line_fixed z i)) (fun x => mem_clSpan z h (hP.fix x)) F fun ε e0 => ?_
  filter_upwards [((reps_finite (p := p) M).prod (eventually_cofinite.1 (decay z i e0))).eventually_cofinite_notMem] with j hj
  rw [e]; split_ifs with k
  · exact (ueq (umul (norm_teichmuller_le_one (norm_zeta z _).le) (norm_teichmuller_le_gw _)) (mul_comm ..)).trans (by_contra fun l => hj ⟨b _ k, l⟩)
  · rw [norm_zero]; exact mul_nonneg (gaussWeight_nonneg₂ _) e0.le

theorem Small.exists_par (le : J ≤ J') (h' : ‖(p : R)‖ * cst p J' < 1) : ∃ h k, Par z η γ ϑ le h k := by
  have hJ : ‖(p : R)‖ * cst p J < 1 := h'.trans_le' (by grw [cst_mono le.2])
  have c1 := (one_lt_cst p J).le
  have e0 := S.pos
  obtain ⟨ε, he⟩ : ∃ ε, ((cyc γ : ℤ_[p]) : ℚ_[p]) = ε := ⟨_, rfl⟩
  obtain ⟨K, K1, K2, K0, K3⟩ := S.orbit hJ he
  have z1 (x) : ‖tch R J (Tilt.zeta z x)‖ ≤ 1 := norm_teichmuller_le_one (norm_zeta z x).le
  have gz (x) : ia γ (tch R J (Tilt.zeta z x)) = tch R J (Tilt.zeta z (ε * x)) := by rw [annulusAction_teichmuller S.deg, smul_zeta z S.deg, he]
  have t1 := (norm_algebraMap_le (p := p) (J := J) ϑ).trans S.le
  obtain ⟨φ, hφ⟩ := exists_phi (η := η) (fun x => tch R J (Tilt.zeta z x)) (by simp [AddChar.map_add_eq_mul]) z1 (ε := ε) (he ▸ PadicInt.norm_le_one _) t1 c1
    (fun y hy => S.near ((gaussWeight_mono (by rw [norm_div, norm_pi]; exact le_div_self (norm_nonneg _) rho_pos rho_lt.le)).trans
      (S.zeta y (by subst he; exact hy)))) K K1 K2 K3
  choose f1 f2 f3 f4 using hφ
  obtain ⟨P, Q, hP, hQ, pq⟩ := exists_isProj p R le (one_lt_cst p J)
  have O := orth z hJ
  have P1 (i) := hP.eq (line_fixed z i)
  have P2 (x) := mem_clSpan z hJ (hP.fix x)
  have op (φ : ℚ_[p] → Ann p R J) (b : ∀ x, ‖φ x‖ ≤ cst p J) (f : ∀ x, Fix (φ x)) : ∃ F : Ann p R J →L[R] Ann p R J,
      (∀ i, F (line J z R i) = tch R J (Tate.pi z ^ i.2) * φ i.1) ∧ (∀ x, ‖F (P x)‖ ≤ cst p J ^ 3 * ‖x‖) ∧ ∀ x, Fix (F (P x)) := by
    have b (i : reps p × ℤ) := norm_mul_le_of_le (norm_teichmuller_le_gw (Tate.pi z ^ i.2)) (b i.1)
    obtain ⟨F, e⟩ := O.extend P1 P2 _ (by positivity) b
    refine ⟨F, e, fun x => (O.bound F (by positivity) (fun i => e i ▸ b i) (P2 x)).trans (by grw [hP.le]; apply le_of_eq; ring), fun x g hg => ?_⟩
    simpa [sub_eq_zero] using O.bound (annulusActionCLM g ∘L F - F) le_rfl (fun i => by simp [e, annulusAction_teichmuller hg.1, pi_fixed z hg, f _ g hg]) (P2 x)
  obtain ⟨h, h1, h2, h3⟩ := op φ f1 fun x g hg => by
    simpa using f2 x (ia g).toRingHom 1 ((ia g).commutes ϑ) (by simp [annulusAction_teichmuller hg.1, zeta_fixed z hg]) (by simp)
  obtain ⟨k, k1, k2, k3⟩ := op (fun x => if K x = 0 then tch R J (Tilt.zeta z x) else 0) (fun x => le_trans (by split_ifs <;> simp [z1]) c1)
    fun x g hg => by split_ifs <;> simp [annulusAction_teichmuller hg.1, zeta_fixed z hg]
  have k4 (i) : k (line J z R i) = if K i.1 = 0 then line J z R i else 0 := by rw [k1]; simp [line]
  have ext (E : Ann p R J →L[R] Ann p R J) (b : ∀ x, ‖E x‖ ≤ cst p J ^ 3 * ‖x‖) (l : ∀ i, ‖E (line J z R i)‖ ≤ gw J (Tate.pi z ^ i.2) * (cst p J ^ 3 * η))
      (x t) (xt : ‖x‖ ≤ t) (f : ∀ g ∈ cycKer p, ‖ia g x - x‖ ≤ η * t) : ‖E x‖ ≤ cst p J ^ 5 * η * t := by
    have := (norm_nonneg _).trans xt
    refine ueq (usub (x := E (P x)) (y := E (P x - x)) ?_ ?_) (by simp)
    · grw [O.bound E (by positivity) l (P2 x), hP.le, xt]; apply le_of_eq; ring
    · grw [b, hP.near _ _ _ f, ← pow_le_pow_right₀ c1 (show 4 ≤ 5 by decide)]; apply le_of_eq; ring
  refine ⟨h ∘L P, k ∘L P, h2, h3, k3, ?_, ?_, fun l => ContinuousLinearMap.ext fun x => ?_, fun I i => ?_, fun i => ?_⟩
  · have := ext (ϑ • annulusActionCLM γ ∘L h ∘L P - h ∘L P + k ∘L P - .id _ _)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, annulusActionCLM_apply] at this ⊢
    simp only [Algebra.smul_def, P1, h1, k1, map_mul] at this ⊢
    refine this (fun x => usub (norm_add_le_of_le_of_le₃ (usub (umul t1 ((norm_annulusAction_le _ _).trans (h2 x))) (h2 x)) (k2 x))
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ c1))) fun i => ?_
    have w0 := gaussWeight_nonneg₂ (J := J) (Tate.pi z ^ i.2)
    rw [show ia γ (φ i.1) = _ from f2 i.1 (ia γ).toRingHom ε ((ia γ).commutes ϑ) gz (K2 _)]
    refine ueq (norm_add_le_of_le_of_le₃ ((norm_mul_le_of_le (norm_teichmuller_le_gw (Tate.pi z ^ i.2)) (f4 i.1)).trans (by gcongr; decide))
      (umul t1 ((norm_mul_le_of_le (S.pi i.2) ((f1 (ε * i.1)).trans (le_self_pow₀ c1 three_ne_zero))).trans_eq (by ring)))) (by rw [line]; ring)
  · have := ext (h ∘L P ∘L annulusActionCLM γ - annulusActionCLM γ ∘L h ∘L P)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, annulusActionCLM_apply, P1, h1, map_mul] at this ⊢
    refine this (fun x => usub ((h2 _).trans (by grw [norm_annulusAction_le])) ((norm_annulusAction_le _ _).trans (h2 x))) fun i => ?_
    have w0 := gaussWeight_nonneg₂ (J := J) (Tate.pi z ^ i.2)
    obtain ⟨x, y, n, e, y1, a⟩ := near_line J z e0 S.prime (ε * i.1)
    rw [show ia γ (φ i.1) = _ from f2 i.1 (ia γ).toRingHom ε ((ia γ).commutes ϑ) gz (K2 _), line, map_mul, gz, e, AddChar.map_add_eq_mul, map_mul (tch R J)]
    have q := poly_ind z (P := fun a => h (P (a * tch R J (Tilt.zeta z x))) = a * φ x) (fun _ _ a b => by simp only [add_mul, map_add, a, b])
      (fun m => (congrArg h (P1 (x, m))).trans (h1 _)) i.2 n
    have b := S.pi i.2
    have w1 := norm_teichmuller_le_gw (R := R) (J := J) (Tate.pi z ^ i.2)
    generalize tch R J (Tate.pi z ^ i.2) = ϖ at q b w1
    generalize (1 + tch R J (Tate.pi z)) ^ n = T at q a
    have d : ‖ia γ ϖ * tch R J (Tilt.zeta z y) - ϖ * T‖ ≤ _ := ueq (norm_add_le_of_le_of_le₃ (umul (z1 y) b) (norm_mul_le_of_le w1 a)) (by ring)
    rw [show ia γ ϖ * (tch R J (Tilt.zeta z x) * tch R J (Tilt.zeta z y)) =
      tch R J (Tilt.zeta z x) * (ia γ ϖ * tch R J (Tilt.zeta z y) - ϖ * T) + ϖ * T * tch R J (Tilt.zeta z x) by ring, map_add, map_add, q, add_sub_assoc]
    refine norm_add_le_of_le_of_le₃ (by grw [h2, umul (z1 x) d]; apply le_of_eq; ring) ?_
    rw [norm_sub_rev]
    exact ueq (norm_add_le_of_le_of_le₃ ((norm_mul_le_of_le ((norm_annulusAction_le γ _).trans w1) (f3 x y y1)).trans (by gcongr; decide))
      ((norm_mul_le_of_le d ((f1 x).trans (le_self_pow₀ c1 three_ne_zero))).trans_eq (by ring))) (by ring)
  · simpa using O.bound k le_rfl (fun i => by rw [k4, if_neg fun e => (K0 _ e).1 l]; simp) (P2 x)
  · exact cpt_low (z := z) i hJ hP (annulusRestrictCLM p R i.le ∘L k) (fun x e => (K0 x e).2) fun j => by simp [k4, apply_ite (res i.le), res_line]
  · exact cpt_congr (cpt_low (z := z) i h' hQ (k ∘L annulusRestrictCLM p R le) (fun x e => (K0 x e).2) fun j => by simp [k4, res_line]) (by simp [pq])

end ArtinSoluble.L.Blk.Tate
