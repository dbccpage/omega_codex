import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
namespace PowerClasses
open Module Metric

section Group
variable {G : Type*} [CommGroup G]

theorem index_range_eq (f : G →* G) {W : Subgroup G} (hW : W.index ≠ 0) (hf : W.map f ≤ W) :
    f.range.index = W.relIndex f.ker * (W.map f).relIndex W := by
  have h₁ := Subgroup.relIndex_mul_index hf
  have h₂ := Subgroup.relIndex_mul_index (le_sup_left : W ≤ W ⊔ f.ker)
  rw [Subgroup.relIndex_sup_left] at h₂
  rw [Subgroup.index_map, ← h₂] at h₁
  refine mul_left_cancel₀ (right_ne_zero_of_mul (h₂ ▸ hW)) ?_
  rw [← h₁]
  ring

theorem relIndex_le_card {H W : Subgroup G} {ι : Type*} [Finite ι] (R : G → ι → Prop)
    (hcover : ∀ w ∈ W, ∃ i, R w i) (hR : ∀ a b i, R a i → R b i → a / b ∈ H) :
    H.relIndex W ≠ 0 ∧ H.relIndex W ≤ Nat.card ι := by
  choose φ hφ using fun q : W ⧸ H.subgroupOf W => hcover q.out q.out.2
  have hinj : Function.Injective φ := fun a b h => by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq_iff_div_mem]
    exact hR _ _ _ (hφ a) (h ▸ hφ b)
  have := Finite.of_injective φ hinj
  exact ⟨Subgroup.index_ne_zero_of_finite, Nat.card_le_card_of_injective φ hinj⟩

end Group

section Field
variable {E : Type*} [NormedField E]

theorem index_ne_zero_of_isOpen [ProperSpace E] {W : Subgroup Eˣ} (hW : IsOpen (W : Set Eˣ))
    {q : Eˣ} (hq : q ∈ W) (h : ‖(q : E)‖ < 1) : W.index ≠ 0 := by
  have hq' : 1 < ‖(q : E)⁻¹‖ := by rwa [norm_inv, one_lt_inv₀ q.norm_pos]
  have hc : IsCompact (Units.val ⁻¹' (closedBall (0 : E) ‖(q : E)⁻¹‖ \ ball 0 1)) :=
    Units.isEmbedding_val₀.isInducing.isCompact_preimage'
      ((isCompact_closedBall _ _).diff isOpen_ball)
      fun x hx => ⟨Units.mk0 x (by rintro rfl; simp at hx), rfl⟩
  have := QuotientGroup.discreteTopology hW
  have : Finite (Eˣ ⧸ W) := by
    refine Set.finite_univ_iff.1
      ((hc.image (QuotientGroup.continuous_mk (N := W))).finite_of_discrete.subset fun x _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, h₁, h₂⟩ := exists_mem_Ico_zpow x.norm_pos hq'
    have hpos := one_pos.trans hq'
    have hn : ‖((x * q ^ n : Eˣ) : E)‖ = ‖(x : E)‖ / ‖(q : E)⁻¹‖ ^ n := by simp
    refine ⟨x * q ^ n, ⟨?_, ?_⟩, QuotientGroup.mk_mul_of_mem _ (zpow_mem hq n)⟩
    · rw [mem_closedBall_zero_iff, hn, div_le_iff₀' (zpow_pos hpos n), ← zpow_add_one₀ hpos.ne']
      exact h₂.le
    · rwa [mem_ball_zero_iff, not_lt, hn, one_le_div (zpow_pos hpos n)]
  exact Subgroup.index_ne_zero_of_finite

variable [IsUltrametricDist E]

theorem norm_eq_one {u : E} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  simpa [h.le] using
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by simpa using h.ne)

theorem norm_mul_sub_one_le {u v : E} {r : ℝ} (hr : r < 1) (hu : ‖u - 1‖ ≤ r) (hv : ‖v - 1‖ ≤ r) :
    ‖u * v - 1‖ ≤ r := by
  rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
  exact norm_add_le_of_both (by rwa [norm_mul, norm_eq_one (hu.trans_lt hr), one_mul]) hu

theorem norm_div_sub_one (u : E) {v : E} (hv : ‖v - 1‖ < 1) : ‖u / v - 1‖ = ‖u - v‖ := by
  rw [div_sub_one (by rintro rfl; simp at hv), norm_div, norm_eq_one hv, div_one]

variable (E) in
def principalUnits {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) : Subgroup Eˣ where
  carrier := {u | ‖(u : E) - 1‖ ≤ r}
  one_mem' := by simpa
  mul_mem' := norm_mul_sub_one_le h₁
  inv_mem' {u} (hu : _ ≤ r) := by
    change _ ≤ r
    rwa [Units.val_inv_eq_inv_val, ← one_div, norm_div_sub_one 1 (hu.trans_lt h₁), norm_sub_rev]

theorem norm_binomial_le {x : E} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖(1 + x) ^ n - (1 + n * x)‖ ≤ ‖x‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (1 + x) ^ (n + 1) - (1 + (n + 1 : ℕ) * x) =
      (1 + x) * ((1 + x) ^ n - (1 + n * x)) + n * x ^ 2 by push_cast; ring]
    apply norm_add_le_of_both <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_add_le_of_both norm_one.le hx)).trans ih
    · rw [norm_pow]
      exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one E n)

theorem exists_pow_eq [ProperSpace E] {n : ℕ} {r : ℝ} (h₀ : 0 ≤ r) (hr : r < ‖(n : E)‖) {a : E}
    (ha : ‖a - 1‖ ≤ ‖(n : E)‖ * r) : ∃ u : E, ‖u - 1‖ ≤ r ∧ u ^ n = a := by
  have h₁ := hr.trans_le (IsUltrametricDist.norm_natCast_le_one E n)
  have hn := h₀.trans_lt hr
  obtain ⟨u, hu, hmin⟩ := (isCompact_closedBall (1 : E) r).exists_isMinOn (nonempty_closedBall.2 h₀)
    (f := fun u => ‖a - u ^ n‖) (by fun_prop)
  simp only [isMinOn_iff, mem_closedBall_iff_norm] at hu hmin
  have hu₁ : ‖u ^ n‖ = 1 := by rw [norm_pow, norm_eq_one (hu.trans_lt h₁), one_pow]
  obtain ⟨x, hx⟩ : u ^ n * n ∣ a - u ^ n :=
    (mul_ne_zero (norm_pos_iff.1 (hu₁ ▸ one_pos)) (norm_pos_iff.1 hn)).isUnit.dvd
  rw [hx, norm_mul, norm_mul, hu₁, one_mul] at hmin
  have hxr : ‖x‖ ≤ r := le_of_mul_le_mul_left ((hmin 1 (by simpa)).trans (by simpa)) hn
  have h := hmin (u * (1 + x)) (norm_mul_sub_one_le h₁ hu (by simpa))
  rw [norm_sub_rev, show (u * (1 + x)) ^ n - a = u ^ n * ((1 + x) ^ n - (1 + n * x)) by
    rw [mul_pow]; linear_combination -hx, norm_mul, hu₁, one_mul] at h
  obtain rfl : x = 0 := by
    by_contra hx₀
    nlinarith [norm_pos_iff.2 hx₀, norm_binomial_le (hxr.trans h₁.le) n]
  exact ⟨u, hu, by linear_combination -hx⟩

variable (p : ℕ) [Fact p.Prime] (E) [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]

omit [IsUltrametricDist E] in
theorem exists_integral_basis : ∃ b : Basis (Fin (finrank ℚ_[p] E)) ℚ_[p] E,
    (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ i, ‖b.repr x i‖ ≤ 1 := by
  have := FiniteDimensional.proper ℚ_[p] E
  let e := finBasis ℚ_[p] E
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall 0 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) e.continuous_toMatrix.matrix_det.norm.continuousOn
  simp only [isMaxOn_iff, mem_closedBall_zero_iff, ← Basis.det_apply,
    pi_norm_le_iff_of_nonneg zero_le_one] at hv hmax
  choose c hc₀ hc using fun i =>
    NormedField.exists_norm_lt ℚ_[p] (one_div_pos.2 (norm_pos_iff.2 (e.ne_zero i)))
  have hdet : 0 < ‖e.det v‖ := by
    refine lt_of_lt_of_le ?_ (hmax (fun i => c i • e i) fun i => ?_)
    · rw [AlternatingMap.map_smul_univ, e.det_self, smul_eq_mul, mul_one, norm_prod]
      exact Finset.prod_pos fun i _ => hc₀ i
    · rw [norm_smul, ← le_div_iff₀ (norm_pos_iff.2 (e.ne_zero i))]
      exact (hc i).le
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (norm_pos_iff.1 hdet).isUnit
  refine ⟨.mk hli hsp.ge, by simpa, fun x hx i => (mul_le_iff_le_one_right hdet).1 ?_⟩
  have hcramer : e.det v * (Basis.mk hli hsp.ge).repr x i = e.det (Function.update v i x) :=
    LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) x
  rw [← norm_mul, hcramer]
  exact hmax _ fun j => by rw [Function.update_apply]; split_ifs; exacts [hx, hv j]

theorem exists_representatives : ∃ s : (Fin (finrank ℚ_[p] E) → Fin p) → E,
    ∀ x : E, ‖x‖ ≤ 1 → ∃ c, ‖x - s c‖ ≤ ‖(p : ℚ_[p])‖ := by
  obtain ⟨b, hb, hrepr⟩ := exists_integral_basis E p
  refine ⟨fun c => ∑ i, ((c i : ℕ) : ℚ_[p]) • b i, fun x hx => ?_⟩
  have hdigit (a : ℤ_[p]) : ∃ m : Fin p, ‖(a : ℚ_[p]) - (m : ℕ)‖ ≤ ‖(p : ℚ_[p])‖ := by
    obtain ⟨m, hm, h⟩ := PadicInt.exists_mem_range a
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
    obtain ⟨t, ht⟩ := h
    refine ⟨⟨m, hm⟩, show ‖a - m‖ ≤ ‖(p : ℤ_[p])‖ from ?_⟩
    rw [ht, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) t.2
  choose c hc using fun i => hdigit ⟨_, hrepr x hx i⟩
  refine ⟨c, ?_⟩
  rw [← b.sum_repr x, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← sub_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans (hc i)

theorem exists_subgroup : ∃ W : Subgroup Eˣ, W.index ≠ 0 ∧
    (W.map (powMonoidHom p)).relIndex W ≠ 0 ∧
    (W.map (powMonoidHom p)).relIndex W ≤ p * p ^ finrank ℚ_[p] E := by
  have := FiniteDimensional.proper ℚ_[p] E
  have hp : ‖(p : E)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] E), norm_algebraMap']
  have hp₀ : 0 < ‖(p : E)‖ := hp ▸ norm_pos_iff.2 (NeZero.ne _)
  have hp₁ : ‖(p : E)‖ < 1 := hp ▸ Padic.norm_p_lt_one
  have h₀ : 0 < ‖(p : E) ^ 2‖ := by rw [norm_pow]; positivity
  have hr : ‖(p : E) ^ 2‖ < ‖(p : E)‖ := by rw [norm_pow]; nlinarith
  have h₁ := hr.trans hp₁
  let U := principalUnits E h₀.le h₁
  let q := Units.mk0 _ (norm_pos_iff.1 hp₀)
  have hU : IsOpen (U : Set Eˣ) := by
    convert (IsUltrametricDist.isOpen_closedBall (1 : E) h₀.ne').preimage Units.continuous_val
    exact Set.ext fun u => mem_closedBall_iff_norm.symm
  refine ⟨U ⊔ .zpowers q, index_ne_zero_of_isOpen (Subgroup.isOpen_mono le_sup_left hU)
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers q)) hp₁, ?_⟩
  obtain ⟨s, hs⟩ := exists_representatives E p
  rw [show p * p ^ finrank ℚ_[p] E = Nat.card (ZMod p × (Fin (finrank ℚ_[p] E) → Fin p)) by simp]
  refine relIndex_le_card (fun w i => ∃ u ∈ U, ∃ n : ℤ, w = u * q ^ n ∧ (n : ZMod p) = i.1 ∧
    ‖((u : E) - 1) / p ^ 2 - s i.2‖ ≤ ‖(p : ℚ_[p])‖) (fun w hw => ?_) ?_
  · obtain ⟨u, hu, _, ⟨n, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 hw
    obtain ⟨c, hc⟩ := hs (((u : E) - 1) / p ^ 2) (by rwa [norm_div, div_le_one h₀])
    exact ⟨(n, c), u, hu, n, rfl, rfl, hc⟩
  · rintro _ _ i ⟨u, -, m, rfl, hm, hus⟩ ⟨v, hv : ‖(v : E) - 1‖ ≤ _, n, rfl, hn, hvs⟩
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hn.trans hm.symm)
    have h := norm_add_le_of_both hus ((norm_sub_rev _ _).trans_le hvs)
    rw [sub_add_sub_cancel, ← sub_div, sub_sub_sub_cancel_right, norm_div, div_le_iff₀ h₀, ← hp,
      ← norm_div_sub_one _ (hv.trans_lt h₁)] at h
    obtain ⟨t, ht, htp⟩ := exists_pow_eq h₀.le hr h
    have ht₀ : t ≠ 0 := by rintro rfl; simpa using ht.trans_lt h₁
    refine ⟨Units.mk0 t ht₀ * q ^ k, Subgroup.mul_mem_sup ht (Subgroup.zpow_mem_zpowers q k), ?_⟩
    rw [powMonoidHom_apply, mul_pow, mul_div_mul_comm]
    congr 1
    · exact Units.ext (by simpa using htp)
    · rw [div_eq_mul_inv, ← zpow_sub, hk, zpow_mul', zpow_natCast]

theorem index_range_pow_le : (powMonoidHom p : Eˣ →* Eˣ).range.index ≠ 0 ∧
    (powMonoidHom p : Eˣ →* Eˣ).range.index ≤ p ^ (2 + finrank ℚ_[p] E) := by
  obtain ⟨W, hW, h₀, hle⟩ := exists_subgroup E p
  have hdvd := W.relIndex_dvd_card (rootsOfUnity p E)
  rw [index_range_eq _ hW (by rintro _ ⟨w, hw, rfl⟩; exact pow_mem hw p), pow_add, sq, mul_assoc]
  exact ⟨mul_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' hdvd) h₀,
    Nat.mul_le_mul ((Nat.le_of_dvd Nat.card_pos hdvd).trans (card_rootsOfUnity E p)) hle⟩

end Field
end PowerClasses

theorem powerClassBound {p : ℕ} [Fact p.Prime] : PowerClassBound p := fun E _ _ _ =>
  have h := PowerClasses.index_range_pow_le E p
  ⟨Nat.finite_of_card_ne_zero h.1, h.2⟩

end MainClauses.AnabelianReciprocity.PadicSection.Index
