import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Descent

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_one_lt_one_of_pow_prime_pow₃ {a : ℂ_[p]} {e : ℕ} (h : ‖a ^ p ^ e - 1‖ < 1) : ‖a - 1‖ < 1 := by
  have q : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have o : ‖(1 : ℂ_[p])‖ ≤ 1 := by simp
  have a1 : ‖a‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) q).1 (by rw [← norm_pow]; exact norm_le_one_of_norm_sub_one_lt o h)
  let S : Subring ℂ_[p] := ⟨⟨⟨⟨{y | ‖y‖ ≤ 1}, fun a b => by simpa using norm_mul_le_mul_of_le₂ a b⟩, o⟩, fun a b => ultrametric_norm_add_le₄ a b, by simp⟩, fun a => by simpa using a⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (⟨a - 1, ultrametric_norm_sub_le₄ a1 o⟩ : S) 1 e
  have k : (a - 1) ^ p ^ e = (a ^ p ^ e - 1) - p * ((a - 1) * r) := by
    have := congrArg Subtype.val hr
    push_cast at this
    rw [sub_add_cancel, one_pow] at this
    linear_combination -this
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) q).1 ?_
  rw [← norm_pow, k]
  have := norm_mul_le_mul_of_le₂ (le_refl ‖(p : ℂ_[p])‖) (norm_mul_le_mul_of_le₂ (ultrametric_norm_sub_le₄ a1 o) (show ‖r.1‖ ≤ 1 from r.2))
  exact (ultrametric_norm_sub_le₄ (le_max_left _ _) (this.trans (le_max_right _ _))).trans_lt (max_lt h (by simpa using hm_p))

theorem exists_norm_le_one_linearIndependent_padicComplex (n : ℕ) : ∃ w : Fin n → ℂ_[p], ‖w‖ ≤ 1 ∧ LinearIndependent ℚ_[p] w := by
  obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes n
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) pq.pos
  have ir : Irreducible (Polynomial.X ^ q - Polynomial.C (p : ℚ_[p])) := (X_pow_sub_C_irreducible_iff_of_prime pq).2 fun b hb => by
    have := congrArg Padic.valuation hb
    rw [Padic.valuation_pow, Padic.valuation_p] at this
    exact pq.one_lt.ne' (by exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) this)
  have m := minpoly.eq_of_irreducible_of_monic (x := θ) ir (by simp [hθ]) (Polynomial.monic_X_pow_sub_C _ pq.ne_zero)
  have d : n ≤ (minpoly ℚ_[p] θ).natDegree := by rw [← m, Polynomial.natDegree_X_pow_sub_C]; exact hq
  have t : ‖θ‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) pq.ne_zero).1 (by rw [← norm_pow, hθ]; exact hm_p.le)
  refine ⟨_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_, (linearIndependent_pow (K := ℚ_[p]) θ).comp (Fin.castLE d) (Fin.castLE_injective d)⟩
  simp only [Function.comp, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) t

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {n : ℕ} {x : Fin n → Q} (fr : Fr p O x)
include fr

theorem exists_norm_character_pow_sub_one_lt {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {ε : ℝ} (h : 0 < ε) : ∃ e, ∀ u ∈ O, ‖ψ u ^ p ^ e - 1‖ < ε := by
  have o := z.1.isOpen_inter_preimage fr.1 (Metric.isOpen_ball (x := 1) (ε := ε))
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o ⟨O.one_mem, by simpa [z.2.2.1]⟩
  obtain ⟨e, he⟩ := fr.2.1 K.toOpenSubgroup
  refine ⟨e, fun u hu => ?_⟩
  have k : ∀ m : ℕ, ψ (u ^ m) = ψ u ^ m := fun m => by
    induction m with
    | zero => simp [z.2.2.1]
    | succ m ih => rw [pow_succ, pow_succ, (z.2.2.2 _ (pow_mem hu m) _ hu).1, ih]
  have := K.isNormal'
  have := (hK (K.toOpenSubgroup.toSubgroup.pow_index_mem u)).2
  rwa [he, Set.mem_preimage, k, mem_ball_iff_norm] at this

theorem norm_character_sub_one_lt_one {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ∀ u ∈ O, ‖ψ u - 1‖ < 1 := fun u hu => by
  obtain ⟨e, he⟩ := exists_norm_character_pow_sub_one_lt fr z one_pos
  exact norm_sub_one_lt_one_of_pow_prime_pow₃ (he u hu)

theorem exists_lift_dense_closure_range : ∃ z : Fin n → O, (∀ i, x i = z i) ∧ njF p z ∧ Dense (Subgroup.closure (Set.range z) : Set O) := by
  obtain ⟨o, hp, z, hz, f⟩ := fr
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  refine ⟨z, hz, f, dense_closure_range_of_proP f fun U => ?_⟩
  obtain ⟨e, he⟩ := hp ⟨U.toSubgroup.map O.subtype, o.isOpenMap_subtype_val _ U.isOpen⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 (show U.toSubgroup.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)
  exact ⟨k, hk⟩

theorem closed_induction_on_generators₂ (P : Q → Prop) (hc : IsClosed {a : O | P a}) (h1 : P 1) (hx : ∀ i, P (x i)) (hm : ∀ a ∈ O, ∀ b ∈ O, P a → P b → P (a * b))
    (hi : ∀ a ∈ O, P a → P a⁻¹) : ∀ a ∈ O, P a := by
  obtain ⟨z, hz, -, D⟩ := exists_lift_dense_closure_range fr
  intro a ha
  refine closure_minimal (t := {a : O | P a}) (fun b hb => ?_) hc (D ⟨a, ha⟩)
  induction hb using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact (hz i ▸ hx i : P (z i))
  | one => exact h1
  | mul y z _ _ a b => exact hm _ y.2 _ z.2 a b
  | inv y _ a => exact hi _ y.2 a

theorem cocycle_eq_on_of_eq_on_generators {ψ c ψ' c' : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c') (e : ∀ i, ψ (x i) = ψ' (x i) ∧ c (x i) = c' (x i)) :
    ∀ a ∈ O, ψ a = ψ' a ∧ c a = c' a := by
  refine closed_induction_on_generators₂ fr (fun a => ψ a = ψ' a ∧ c a = c' a) ((isClosed_eq z.1.domRestrict z'.1.domRestrict).inter (isClosed_eq z.2.1.domRestrict z'.2.1.domRestrict))
    ⟨z.2.2.1.trans z'.2.2.1.symm, (dp_one z).trans (dp_one z').symm⟩ e (fun a ha b hb u v => ?_) fun a ha u => ?_
  · rw [(z.2.2.2 a ha b hb).1, (z.2.2.2 a ha b hb).2, (z'.2.2.2 a ha b hb).1, (z'.2.2.2 a ha b hb).2, u.1, u.2, v.1, v.2]
    exact ⟨rfl, rfl⟩
  · have : ψ a⁻¹ = ψ' a⁻¹ := by rw [eq_inv_of_mul_eq_one_left (dp_inv z ha).1, eq_inv_of_mul_eq_one_left (dp_inv z' ha).1, u.1]
    exact ⟨this, by rw [(dp_inv z ha).2, (dp_inv z' ha).2, this, u.2]⟩

theorem norm_cocycle_le_norm_comp_generators {ψ c : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : ∀ a ∈ O, ‖c a‖ ≤ ‖c ∘ x‖ := by
  have b : ∀ u ∈ O, ‖ψ u‖ ≤ 1 := fun u hu => norm_le_one_of_norm_sub_one_lt (by simp) (norm_character_sub_one_lt_one fr z u hu)
  refine closed_induction_on_generators₂ fr (fun a => ‖c a‖ ≤ ‖c ∘ x‖) (isClosed_le z.2.1.domRestrict.norm continuous_const) (by simp [dp_one z]) (norm_le_pi_norm (c ∘ x))
    (fun a ha b' hb u v => ?_) fun a ha u => ?_
  · rw [(z.2.2.2 a ha b' hb).2]
    exact ultrametric_norm_add_le₄ u (by simpa only [one_mul] using norm_mul_le_mul_of_le₂ (b a ha) v)
  · rw [(dp_inv z ha).2, norm_neg]
    simpa only [one_mul] using norm_mul_le_mul_of_le₂ (b _ (inv_mem ha)) u

theorem exists_character_cocycle_comp_generators_eq (d w : Fin n → ℂ_[p]) (hd : ∀ i, ‖d i - 1‖ < 1) : ∃ ψ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ (∀ u ∉ O, ψ u = 0) ∧ ψ ∘ x = d ∧ c ∘ x = w := by
  classical
  obtain ⟨z, hz, f, D⟩ := exists_lift_dense_closure_range fr
  obtain ⟨s, s0, s1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖w‖ + 1)⁻¹) (by positivity)
  have s2 : ∀ i, ‖s * w i‖ < 1 := fun i => by
    rw [← one_div, lt_div_iff₀ (by positivity)] at s1
    have := norm_le_pi_norm w i
    rw [norm_mul]; nlinarith
  replace s0 := norm_pos_iff.1 s0
  have L : ∀ y : Mx (Fin 2) ℂ_[p], (∀ i j, ‖y i j‖ < 1) → ‖y‖ < 1 := fun y h => (Matrix.norm_lt_iff one_pos).2 h
  obtain ⟨ρ, r1, r2⟩ := exists_continuous_hom_of_near_one (R := Mx (Fin 2) ℂ_[p]) (Mx.one_le (by simp)) (L _ fun i j => by
      show ‖(p : Matrix (Fin 2) (Fin 2) ℂ_[p]) i j‖ < 1
      rw [Matrix.natCast_apply]; split_ifs <;> simp [hm_p]) f D (fun i => !![d i, s * w i; 0, 1])
    ((pi_norm_lt_iff one_pos).2 fun i => L _ fun j k => by
      show ‖(!![d i, s * w i; 0, 1] - 1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) j k‖ < 1
      have := s2 i
      fin_cases j <;> fin_cases k <;> simp [hd i, this, -norm_mul])
  let F : Fin 2 → Fin 2 → Q → ℂ_[p] := fun i j u => if h : u ∈ O then ρ ⟨u, h⟩ i j else 0
  have e : ∀ i j (a : O), F i j a = ρ a i j := fun i j a => dif_pos a.2
  have c : ∀ i j, ContinuousOn (F i j) O := fun i j => continuousOn_iff_continuous_domRestrict.2
    ((show Continuous fun a => ρ a i j from (continuous_apply_apply (ρ := fun _ _ => ℂ_[p]) i j).comp r1).congr fun a => (e i j a).symm)
  have m : ∀ i j, ∀ a ∈ O, ∀ b ∈ O, F i j (a * b) = F i 0 a * F 0 j b + F i 1 a * F 1 j b := fun i j a ha b hb => by
    refine (e i j (⟨a, ha⟩ * ⟨b, hb⟩)).trans ?_
    simp only [F, dif_pos ha, dif_pos hb]
    rw [map_mul]
    exact Matrix.mul_apply.trans (Fin.sum_univ_two _)
  have o : ∀ i j, F i j 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ_[p]) i j := fun i j => (e i j 1).trans (congrFun (congrFun (map_one ρ) i) j)
  have v : ∀ i j k, F j k (x i) = !![d i, s * w i; 0, 1] j k := fun i j k => by rw [hz, e]; exact congrFun (congrFun (congrFun r2 i) j) k
  have b := closed_induction_on_generators₂ fr (fun a => F 1 0 a = 0 ∧ F 1 1 a = 1) ((isClosed_eq (c 1 0).domRestrict continuous_const).inter (isClosed_eq (c 1 1).domRestrict continuous_const))
    (by simp [o]) (fun i => by simp [v]) (fun a ha b hb u v => by simp [m _ _ a ha b hb, u, v]) fun a ha u => by
      have h1 := m 1 0 a ha _ (inv_mem ha)
      have h2 := m 1 1 a ha _ (inv_mem ha)
      simp only [mul_inv_cancel, o, u, zero_mul, one_mul, zero_add] at h1 h2
      simp [← h1, ← h2]
  refine ⟨F 0 0, fun u => F 0 1 u / s, ⟨c 0 0, (c 0 1).div_const s, by simp [o], fun a ha a' ha' => ?_⟩, fun u hu => dif_neg hu, funext fun i => by simp [v], funext fun i => by simp [v, s0]⟩
  simp only [m _ _ a ha a' ha', b a' ha']
  constructor <;> ring

omit [Fact p.Prime] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem generator_mem_subgroup₃ (i) : x i ∈ O := by
  obtain ⟨z, hz, -⟩ := fr.2.2
  exact hz i ▸ (z i).2

theorem cocycle_extension_spec {ψ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (w) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ec O x ψ w) ∧ ec O x ψ w ∘ x = w := by
  refine Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w) ?_
  obtain ⟨ψ', c, z', -, a, b⟩ := exists_character_cocycle_comp_generators_eq fr (ψ ∘ x) w fun i => norm_character_sub_one_lt_one fr z _ (generator_mem_subgroup₃ fr i)
  have e := fun u hu => (cocycle_eq_on_of_eq_on_generators fr z (dp_z0 z') (fun i => ⟨(congrFun a i).symm, rfl⟩) u hu).1
  exact ⟨c, ⟨z.1, z'.2.1, z.2.2.1, fun u hu v hv => ⟨(z.2.2.2 u hu v hv).1, by rw [e u hu]; exact (z'.2.2.2 u hu v hv).2⟩⟩, b⟩

theorem log_exists_hb_and_ow_of_ne_two (hp : p ≠ 2) (ψ : CharacterSpace₂ p O) : ∃ l m z, IsBoundedHom O l ∧ IsExponentialOnLine l m z ψ := by
  classical
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  obtain ⟨e, he⟩ := exists_norm_character_pow_sub_one_lt fr ψ.2.1 (inv_pos.2 p0)
  obtain ⟨E, E'⟩ := ex_holds₂ p ℂ_[p] hp (by simp)
  choose! L L1 L2 using fun u hu => E' _ (he u hu).le
  refine ⟨L, e, ((p : ℂ_[p]) ^ e)⁻¹, ⟨⟨continuousOn_const, fun u hu => ?_, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩, fun u hu => (L1 u hu).trans p1⟩, ?_, fun u hu => ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 ((ψ.2.1.1 u hu).pow (p ^ e))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [← (E _ _ (L1 v hv) (L1 u hu)).2.1, L2 v hv, L2 u hu]
    rfl
  · have := (E _ _ (L1 _ (mul_mem ha hb)) (ultrametric_norm_add_le₄ (L1 a ha) (L1 b hb))).2.1
    rw [(E _ _ (L1 a ha) (L1 b hb)).2.2 (Commute.all _ _), L2 a ha, L2 b hb, L2 _ (mul_mem ha hb), (ψ.2.1.2.2.2 a ha b hb).1, mul_pow, sub_self, norm_zero] at this
    simpa [sub_eq_zero] using this.symm
  · rw [norm_inv, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_pow, inv_inv]
  · have q : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast p0.ne'
    rw [pow_add, pow_mul, ← L2 u hu, ← zpow_natCast, ← exp_mul_intCast_eq_zpow ex_holds₂ hp (L1 u hu)]
    congr 1
    push_cast
    field_simp
    ring

omit fr in
theorem exponentialLogarithm_ec_holds : CharactersCocyclesFromValues := by
  intro p _ Q _ _ _ _ _ _ O r x hp _ fr
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  let e : Q → Fin (r + 1) → ℂ_[p] := fun u i => ec O x 1 (Pi.single i 1) u
  have e1 := fun i : Fin (r + 1) => cocycle_extension_spec fr z1 (Pi.single i 1)
  have ex : ∀ j, e (x j) = Pi.single j 1 := fun j => funext fun i => (congrFun (e1 i).2 j).trans (by simp [Pi.single_apply, eq_comm])
  have em : ∀ a ∈ O, ∀ b ∈ O, e (a * b) = e a + e b := fun a ha b hb => funext fun i => by simpa using ((e1 i).1.2.2.2 a ha b hb).2
  have e0 : e 1 = 0 := funext fun i => dp_one (e1 i).1
  have ce : ContinuousOn e O := continuousOn_pi.2 fun i => (e1 i).1.2.1
  have X : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ u ∈ O, l u = ∑ i, e u i * l (x i) := fun l hl u hu => by
    rw [(cocycle_eq_on_of_eq_on_generators fr hl (dp_sum Finset.univ (fun i => l (x i)) hl fun i => (e1 i).1) (fun j => ⟨rfl, ?_⟩) u hu).2]
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · show _ = ∑ i, l (x i) * e (x j) i
      simp [ex, Pi.single_apply]
  let Z : (Fin (r + 1) → ℤ_[p]) →+* _ := (zC p).compLeft (Fin (r + 1))
  have cZ : Continuous Z := continuous_pi fun i => ProPGrothendieck.SurfaceActionWeightCriterion.continuous_zC.comp (continuous_apply i)
  have c6 : ∀ u ∈ O, ∃ n : Fin (r + 1) → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n i) * l (x i) := fun u hu => by
    obtain ⟨n, hn⟩ := closed_induction_on_generators₂ fr (fun u => e u ∈ Z.range) ((isCompact_range cZ).isClosed.preimage ce.domRestrict) (e0 ▸ zero_mem _)
      (fun j => ⟨Pi.single j 1, by rw [ex]; funext i; simp [Z, Pi.single_apply, apply_ite]⟩) (fun a ha b hb u v => em a ha b hb ▸ add_mem u v) (fun a ha u => by
        have := em a ha _ (inv_mem ha)
        rw [mul_inv_cancel, e0] at this
        rw [← neg_eq_of_add_eq_zero_right this.symm]
        exact neg_mem u) u hu
    exact ⟨n, fun l hl => by rw [X l hl u hu, ← hn]; rfl⟩
  refine ⟨fun d => ⟨fun hd => ?_, ?_⟩, log_exists_hb_and_ow_of_ne_two fr hp, ?_, fun ψ w z => ?_, fun n => ?_, c6⟩
  · obtain ⟨ψ, c, z, a, b, -⟩ := exists_character_cocycle_comp_generators_eq fr d 0 hd
    exact ⟨⟨ψ, dp_z0 z, a⟩, b⟩
  · rintro ⟨ψ, rfl⟩ i
    exact norm_character_sub_one_lt_one fr ψ.2.1 _ (generator_mem_subgroup₃ fr i)
  · obtain ⟨w, w1, w2⟩ := exists_norm_le_one_linearIndependent_padicComplex (p := p) (r + 1)
    obtain ⟨a, b⟩ := cocycle_extension_spec fr z1 w
    refine ⟨_, ⟨a, fun u hu => (norm_cocycle_le_norm_comp_generators fr a u hu).trans (b.symm ▸ w1)⟩, fun u hu h m hm => ?_⟩
    obtain ⟨n, hn⟩ := c6 u hu
    have := Fintype.linearIndependent_iff.1 w2 (fun i => n i) (by
      rw [← h, hn _ a]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, ← congrFun b i]; rfl)
    rw [hn m hm]
    exact Finset.sum_eq_zero fun i _ => by rw [PadicInt.coe_eq_zero.1 (this i), map_zero, zero_mul]
  · obtain ⟨a, b⟩ := cocycle_extension_spec fr z w
    refine ⟨a, b, fun u hu => (norm_cocycle_le_norm_comp_generators fr a u hu).trans_eq (congrArg _ b), fun ψ' c z' h h' => ?_⟩
    have := cocycle_eq_on_of_eq_on_generators fr z' a fun i => ⟨congrFun h i, congrFun (h'.trans b.symm) i⟩
    exact ⟨fun u hu => (this u hu).1, fun u hu => (this u hu).2⟩
  · let T : AddSubmonoid (Fin (r + 1) → ℂ_[p]) := ⟨⟨e '' O, by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨_, mul_mem ha hb, em a ha b hb⟩⟩, 1, one_mem O, e0⟩
    obtain ⟨u, hu, h⟩ : Z n ∈ e '' O := by
      refine (DenseRange.piMap fun _ : Fin (r + 1) => PadicInt.denseRange_natCast (p := p)).induction_on n
        (((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn ce).isClosed.preimage cZ) fun m => ?_
      have : Z (Pi.map (fun _ => Nat.cast) m) = ∑ j, m j • e (x j) := funext fun i => by simp [Z, ex, Pi.single_apply]
      rw [this]
      exact T.sum_mem fun j _ => T.nsmul_mem ⟨_, generator_mem_subgroup₃ fr j, rfl⟩ _
    exact ⟨u, hu, fun l hl => by rw [X l hl u hu, h]; rfl⟩
end ProPGrothendieck.HyperbolicCurves
