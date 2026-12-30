import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.BruhatIwahoriDecomposition
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh
theorem idx {G A : Type} [Group G] [AddCommGroup A] (H X : Subgroup G) (f : G → A) (B D : AddSubgroup A)
    (hom : ∀ g ∈ X, ∀ h ∈ X, f (g * h⁻¹) - (f g - f h) ∈ B) (ker : ∀ g ∈ X, g ∈ H ↔ f g ∈ B)
    (r1 : ∀ g ∈ X, ∃ d ∈ D, f g - d ∈ B) (r2 : ∀ d ∈ D, ∃ g ∈ X, f g - d ∈ B) : H.relIndex X = B.relIndex D := by
  choose! x x1 x2 using r2
  have k : ∀ g ∈ X, ∀ h ∈ X, g * h⁻¹ ∈ H ↔ f g - f h ∈ B := fun g a h b => by
    rw [ker _ (mul_mem a (inv_mem b))]
    exact ⟨fun e => by simpa using sub_mem e (hom g a h b), fun e => by simpa using add_mem (hom g a h b) e⟩
  refine UnitaryLift.UnitaryCasselmanShalika₂.relIndex_eq H X (fun c : D ⧸ B.addSubgroupOf D => x c.out.1) (fun c => x1 _ c.out.2) (fun g hg => ?_)
    fun c c' e => ?_
  · obtain ⟨d, d1, d2⟩ := r1 g hg
    refine ⟨((⟨d, d1⟩ : D) :), (k _ hg _ (x1 _ (Subtype.prop _))).2 ?_⟩
    have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' ((⟨d, d1⟩ : D) : D ⧸ B.addSubgroupOf D))
    have := sub_mem (add_mem d2 this) (x2 _ (Subtype.prop (((⟨d, d1⟩ : D) : D ⧸ B.addSubgroupOf D).out)))
    convert this using 1; simp; abel
  · rw [← c.out_eq', ← c'.out_eq', eq_comm, QuotientAddGroup.eq]
    have := add_mem (sub_mem ((k _ (x1 _ c.out.2) _ (x1 _ c'.out.2)).1 e) (x2 _ c.out.2)) (x2 _ c'.out.2)
    rw [AddSubgroup.mem_addSubgroupOf]; convert this using 1; simp; abel
theorem relIndex_eq_relIndex_of_image {A : Type} [AddCommGroup A] (H X : AddSubgroup A) (f : A →+ A) (B D : AddSubgroup A)
    (ker : ∀ g ∈ X, g ∈ H ↔ f g ∈ B) (r1 : ∀ g ∈ X, ∃ d ∈ D, f g - d ∈ B) (r2 : ∀ d ∈ D, ∃ g ∈ X, f g - d ∈ B) :
    H.relIndex X = B.relIndex D := by
  rw [← AddSubgroup.relIndex_toSubgroup]
  exact idx _ _ (fun g : Multiplicative A => f g.toAdd) B D (fun g _ h _ => by simp [sub_eq_add_neg]) ker r1 r2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
variable (v) in
def ball (j : ℤ) : AddSubgroup (SemilocalCompletion v) :=
  ⟨⟨⟨{x | ‖x‖ ≤ residueCardAbove v ^ j}, localAlgebra_norm_add_le⟩, by simpa using (zpow_pos (residueCardAbove_pos₂ v) j).le⟩, by simp⟩
theorem mem_ball' {x : SemilocalCompletion v} {j} : x ∈ ball v j ↔ ‖x‖ ≤ residueCardAbove v ^ j := Iff.rfl
theorem ball_mono {i j : ℤ} (l : i ≤ j) : ball v i ≤ ball v j := fun _ h =>
  le_trans h (zpow_le_zpow_right₀ (one_lt_placeResidueCard v).le l)
theorem ball_mul {x y : SemilocalCompletion v} {i j} (a : x ∈ ball v i) (b : y ∈ ball v j) : x * y ∈ ball v (i + j) :=
  (norm_mul_le _ _).trans ((mul_le_mul a b (norm_nonneg _) (zpow_pos (residueCardAbove_pos₂ v) _).le).trans_eq
    (zpow_add₀ (residueCardAbove_pos₂ v).ne' _ _).symm)
theorem ball_one {x y : SemilocalCompletion v} {j} (a : ‖x‖ ≤ 1) (b : y ∈ ball v j) : x * y ∈ ball v j := by
  simpa using ball_mul (i := 0) (by simpa [mem_ball'] using a) b
theorem ball_star {x : SemilocalCompletion v} {j} (a : x ∈ ball v j) : star x ∈ ball v j := by rwa [mem_ball', norm_star]
variable (v) in
def ResidueCardNat : ℕ := Nat.card (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Rp (chosenPlaceAbove₂ v).1)
theorem cast_QN_eq_qE : (ResidueCardNat v : ℝ) = residueCardAbove v := by
  simpa [ResidueCardNat, residueCardAbove] using (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Rp_residue_representatives (v := (chosenPlaceAbove₂ v).1)).1
theorem ball_idx (h : ¬ Split v) (j : ℤ) : (ball v j).relIndex (ball v (j + 1)) = ResidueCardNat v := by
  let w := chosenPlaceAbove₂ v
  let p := (unif w.1 ^ (-(j + 1))).val
  have np : ‖p‖ = residueCardAbove v ^ (j + 1) := (norm_unif_zpow w.1 _).trans (by rw [neg_neg]; rfl)
  have p0 : 0 < ‖p‖ := np ▸ zpow_pos (residueCardAbove_pos₂ v) _
  have k : ∀ x : SemilocalCompletion v, x ∈ ball v j ↔ ‖evO w x‖ < 1 * ‖p‖ := fun x => by
    rw [mem_ball', ← disc h, one_mul, np, semilocalCompletion_norm_eq_of_not_split h w]
  refine UnitaryLift.UnitaryCasselmanShalika₂.addRelIndex_eq _ _ (fun i : LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Rp w.1 => (avE h w).symm (i.1 * p)) (fun i => ?_) (fun x hx => ?_)
    fun i i' e => Subtype.ext (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Rp_residue_representatives.2.2.1 _ i.2 _ i'.2 ?_)
  · rw [mem_ball', semilocalCompletion_norm_eq_of_not_split h w, evalAt_nonsplitEquiv_symm, norm_mul, np]
    exact mul_le_of_le_one_left (zpow_pos (residueCardAbove_pos₂ v) _).le (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Rp_residue_representatives.2.1 _ i.2)
  · obtain ⟨a, b, c⟩ := LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Rp_residue_representatives.2.2.2 (evO w x / p) (by
      rw [norm_div, div_le_one p0, np, ← semilocalCompletion_norm_eq_of_not_split h]; exact hx)
    refine ⟨⟨a, b⟩, (k _).2 ?_⟩
    rw [map_add, map_neg, evalAt_nonsplitEquiv_symm, show evO w x + -(a * p) = (evO w x / p - a) * p by
      field_simp [norm_pos_iff.1 p0]; ring, norm_mul]
    exact mul_lt_mul_of_pos_right c p0
  · rw [k, map_add, map_neg, evalAt_nonsplitEquiv_symm, evalAt_nonsplitEquiv_symm, ← sub_eq_add_neg, ← sub_mul, norm_mul] at e
    exact lt_of_mul_lt_mul_right e p0.le
variable (v) in
def mj (j : ℤ) : ℕ := (ball v j).relIndex (ball v (j + 1) ⊓ skewAdjoint (SemilocalCompletion v))
variable {ψ : Psi v}
theorem mj_mul_self_eq_QN (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (j : ℤ) : mj v j * mj v j = ResidueCardNat v := by
  obtain ⟨θ, t1, t2⟩ := exists_theta o
  obtain ⟨δ, δ', d1, d2, d3, d4⟩ := exists_delta o
  have d5 : star δ' = -δ' := by
    have := congrArg star d3
    rw [star_mul', d4, star_one] at this
    linear_combination -δ' * this - star δ' * d3
  let tr : SemilocalCompletion v →+ SemilocalCompletion v := AddMonoidHom.id _ + starAddEquiv.toAddMonoidHom
  have e : ∀ x, tr x = x + star x := fun _ => rfl
  rw [← ball_idx h j, ← AddSubgroup.relIndex_mul_relIndex (ball v j) (ball v (j + 1) ⊓ (ball v j).comap tr) _
    (fun x hx => ⟨ball_mono (by omega) hx, add_mem hx (ball_star hx)⟩) inf_le_left]
  congr 1
  · symm
    refine relIndex_eq_relIndex_of_image _ _ (AddMonoidHom.id _) _ (ball v (j + 1) ⊓ skewAdjoint (SemilocalCompletion v)) (fun _ _ => Iff.rfl) (fun x hx => ⟨x - θ * tr x, ⟨(ball v (j + 1)).sub_mem hx.1
      (ball_one t1 (ball_mono (by omega) hx.2)), ?_⟩, by simpa using ball_one t1 hx.2⟩) fun d hd => ⟨d, ⟨hd.1, ?_⟩, by simp⟩
    · show star _ = _
      simp only [e, star_sub, star_mul', star_add, star_star]; linear_combination -(x + star x) * t2
    · show tr d ∈ ball v j
      rw [e, show star d = -d from hd.2]; simp
  · symm
    refine relIndex_eq_relIndex_of_image _ _ ((AddMonoidHom.mulLeft δ).comp tr) (ball v j) (ball v (j + 1) ⊓ skewAdjoint (SemilocalCompletion v)) (fun x hx => ⟨fun a => ball_one d1 a.2, fun a => ⟨hx, ?_⟩⟩)
      (fun x hx => ⟨δ * tr x, ⟨ball_one d1 (add_mem hx (ball_star hx)), ?_⟩, by simp⟩)
      fun d hd => ⟨θ * (δ' * d), ball_one t1 (ball_one d2 hd.1), ?_⟩
    · have := ball_one d2 a
      rwa [show δ' * ((AddMonoidHom.mulLeft δ).comp tr) x = tr x by
        show δ' * (δ * _) = _; rw [← mul_assoc, d3, one_mul]] at this
    · show star _ = _
      simp only [e, star_mul', star_add, star_star, d4]; ring
    · rw [show ((AddMonoidHom.mulLeft δ).comp tr) (θ * (δ' * d)) - d = 0 by
        show δ * (tr _) - d = 0
        simp only [e, star_mul', d5, show star d = -d from hd.2]
        linear_combination δ * δ' * d * t2 + d * d3]
      exact zero_mem _
theorem mj_eq_mj_zero (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (j : ℤ) : mj v j = mj v 0 :=
  Nat.mul_self_inj.1 ((mj_mul_self_eq_QN h o j).trans (mj_mul_self_eq_QN h o 0).symm)
variable (r : SR n)
theorem top_mul {g k : LocalOddUnitary n v} (a : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (b : g ∈ LG v r) (c : k ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) : M (g * k) r.1 r.q =
    M k r.1 r.q + M g r.1 r.q + if (r.1 : ℕ) + 1 = n then M g r.1 (mid n) * M k (mid n) r.q else 0 := by
  rw [M_mul, mul_apply, row_sum r a b, mem_N.1 c _ _ le_rfl, one_apply_eq, mul_one]
theorem top_hom {g k : LocalOddUnitary n v} {j} (a : g ∈ XX v r j) (b : k ∈ XX v r j) : M (g * k⁻¹) r.1 r.q - (M g r.1 r.q - M k r.1 r.q) =
    if (r.1 : ℕ) + 1 = n then (M g r.1 (mid n) - M k r.1 (mid n)) * M k⁻¹ (mid n) r.q else 0 := by
  have x := top_mul r b.1 b.2.1 (inv_mem b.1)
  rw [mul_inv_cancel, M_one, one_apply_ne r.pq.ne] at x
  rw [top_mul r a.1 a.2.1 (inv_mem b.1)]
  split_ifs at * <;> linear_combination -x
theorem exX (d y : SemilocalCompletion v) (e : if (r.1 : ℕ) + 1 = n then star d + d + y * star y = 0 else y = 0) :
    ∃ g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), g ∈ LG v r ∧ M g r.1 r.q = d ∧ M g r.1 (mid n) = y := by
  have a := r.pq.ne; have b := (p_mid r).ne; have c := q_mid r
  obtain ⟨g, g1, g2, g3⟩ := ex (v := v) r (x := Pi.single r.1 1 + Pi.single r.q d + Pi.single (mid n) y) (by
      simp only [Iso, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, rev_mid, rev_eq, a, b, c, b.symm, c.symm, if_false]
      split_ifs at e with l
      · have e2 : r.q.rev = r.1 := by rw [r.q_rev l, Fin.rev_rev]
        simp only [← r.q_rev l, e2, a, a.symm, b, c, if_true, if_false]
        simpa using e
      · have := r.q_val; have := r.q.val_rev; have := r.1.val_rev; have := r.2
        rw [e]; simp only [Fin.ext_iff, mid]; split_ifs at * <;> first | omega | simp)
    (by simp [a, b]) fun x hx => by
      by_cases x1 : x = r.1
      · rw [x1]
      by_cases x2 : x = r.q
      · rw [x2, r.blk_q]
      by_cases x3 : x = mid n
      · subst x3
        split_ifs at e with l
        · exact (r.pairs.2 (by simp [l] : if (r.1 : ℕ) + 1 = n then (r.1 = r.1 ∧ mid n = mid n) ∨ _ else _)).1.symm
        · simp [e, b.symm, c.symm] at hx
      simp [x1, x2, x3] at hx
  exact ⟨g, g1, g2, by simp [g3, a.symm, c], by simp [g3, b.symm, c.symm]⟩
theorem idx_short (h : ¬ Split v) (c : ¬ (r.1 : ℕ) + 1 = n) (j : ℤ) : (XX v r j).relIndex (XX v r (j + 1)) = ResidueCardNat v := by
  rw [← ball_idx h j]
  refine idx _ _ (fun g => M g r.1 r.q) _ _ (fun g a k b => by rw [top_hom r a b, if_neg c]; exact zero_mem _)
    (fun g a => ⟨X_top r, top r h a.1 a.2.1⟩) (fun g a => ⟨_, X_top r a, by simp⟩) fun d hd => ?_
  obtain ⟨g, g1, g2, g3, -⟩ := exX r d 0 (by simp [c])
  exact ⟨g, top r h g1 g2 (g3 ▸ hd), by simp [g3]⟩
theorem mid_mul (c : (r.1 : ℕ) + 1 = n) {g k : LocalOddUnitary n v} (a : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (b : g ∈ LG v r) (e : k ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) :
    M (g * k) r.1 (mid n) = M k r.1 (mid n) + M g r.1 (mid n) := by
  rw [M_mul, mul_apply, row_sum r a b, if_pos c, mem_N.1 e _ _ le_rfl, one_apply_eq, mul_one, mem_N.1 e r.q (mid n) (by
    have := r.q_val; rw [Fin.le_def]; simp only [mid]; split_ifs at *; omega), one_apply_ne (q_mid r), mul_zero, add_zero]
theorem mid_inv (c : (r.1 : ℕ) + 1 = n) {k : LocalOddUnitary n v} (a : k ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (b : k ∈ LG v r) :
    M k⁻¹ r.1 (mid n) = -M k r.1 (mid n) := by
  have x := mid_mul r c a b (inv_mem a)
  rw [mul_inv_cancel, M_one, one_apply_ne (p_mid r).ne] at x; linear_combination -x
def IntermediateChainSubgroup (c : (r.1 : ℕ) + 1 = n) (j k : ℤ) : Subgroup (LocalOddUnitary n v) where
  carrier := {g | g ∈ XX v r j ∧ M g r.1 (mid n) ∈ ball v k}
  one_mem' := ⟨one_mem _, by rw [M_one, one_apply_ne (p_mid r).ne]; exact zero_mem _⟩
  mul_mem' x y := ⟨mul_mem x.1 y.1, by rw [mid_mul r c x.1.1 x.1.2.1 y.1.1]; exact add_mem y.2 x.2⟩
  inv_mem' x := ⟨inv_mem x.1, by rw [mid_inv r c x.1.1 x.1.2.1]; exact neg_mem x.2⟩
theorem X_mid (h : ¬ Split v) (c : (r.1 : ℕ) + 1 = n) {g : LocalOddUnitary n v} {j k} (a : g ∈ XX v r j) (l : j < 2 * (k + 1)) :
    M g r.1 (mid n) ∈ ball v k := by
  have x := a.2.2 r.1 (mid n)
  rw [show (((mid n : ℕ) : ℤ) - (r.1 : ℕ)) = 1 by simp only [mid]; omega, mul_one] at x
  refine (disc h).1 (x.trans_lt ?_)
  rw [← rho_sq r c, ← zpow_add₀ (rho_pos r).ne']; exact zpow_lt_zpow_right₀ (rho_gt r) (by omega)
theorem idx_Y (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (c : (r.1 : ℕ) + 1 = n) {j k : ℤ} (l : k + k ≤ j) :
    (XX v r j).relIndex (IntermediateChainSubgroup (v := v) r c (j + 1) k) = mj v 0 := by
  obtain ⟨θ, t1, t2⟩ := exists_theta o
  rw [← mj_eq_mj_zero h o j]
  refine idx _ _ (fun g => M g r.1 r.q) _ _ (fun g a u b => ?_) (fun g a => ⟨X_top r, top r h a.1.1 a.1.2.1⟩)
    (fun g a => ?_) fun d hd => ?_
  · rw [top_hom r a.1 b.1, if_pos c, (long_rel r c (inv_mem b).1.1 (inv_mem b).1.2.1).2]
    exact ball_mono l (ball_mul (sub_mem a.2 b.2) (neg_mem (ball_star (inv_mem b).2)))
  · have z := ball_mono l (ball_one t1 (ball_mul a.2 (ball_star a.2)))
    refine ⟨_ + _, ⟨add_mem (X_top r a.1) (ball_mono (by omega) z), ?_⟩, by simpa using z⟩
    show star _ = _
    simp only [star_add, star_mul', star_star]
    linear_combination (long_rel r c a.1.1 a.1.2.1).1 + M g r.1 (mid n) * star (M g r.1 (mid n)) * t2
  · obtain ⟨g, g1, g2, g3, g4⟩ := exX r d 0 (by simp [c, show star d = -d from hd.2])
    exact ⟨g, ⟨top r h g1 g2 (g3 ▸ hd.1), g4 ▸ zero_mem _⟩, by simp [g3]⟩
theorem idx_long (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (c : (r.1 : ℕ) + 1 = n) (j : ℤ) :
    (XX v r j).relIndex (XX v r (j + 1)) = if Even j then mj v 0 else mj v 0 * ResidueCardNat v := by
  obtain ⟨θ, t1, t2⟩ := exists_theta o
  split_ifs with e
  · obtain ⟨k, rfl⟩ := e
    rw [show XX v r (k + k + 1) = IntermediateChainSubgroup r c (k + k + 1) k from
      le_antisymm (fun g a => ⟨a, X_mid r h c a (by omega)⟩) fun g a => a.1, idx_Y r h o c le_rfl]
  · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.1 e
    rw [← idx_Y r h o c (j := 2 * k + 1) (k := k) (by omega), ← ball_idx h k, ← Subgroup.relIndex_mul_relIndex (XX v r (2 * k + 1)) (IntermediateChainSubgroup r c (2 * k + 1 + 1) k) _
      (fun g a => ⟨top r h a.1 a.2.1 (ball_mono (i := 2 * k + 1) (by omega) (X_top r a)), X_mid r h c a (by omega)⟩) fun g a => a.1]
    congr 1
    refine idx _ _ (fun g => M g r.1 (mid n)) _ _ (fun g a u b => ?_) (fun g a => ⟨fun x => x.2, fun x => ⟨a, x⟩⟩)
      (fun g a => ⟨_, X_mid r h c a (by omega), by simp⟩) fun y hy => ?_
    · rw [mid_mul r c a.1 a.2.1 (inv_mem b.1), mid_inv r c b.1 b.2.1]; convert (ball v k).zero_mem using 1; ring
    · obtain ⟨g, g1, g2, g3, g4⟩ := exX r (-(θ * (y * star y))) y (by
        simp only [c, if_true, star_neg, star_mul', star_star]; linear_combination -(y * star y) * t2)
      exact ⟨g, top r h g1 g2 (g3 ▸ ball_mono (by omega) (neg_mem (ball_one t1 (ball_mul hy (ball_star hy))))), by simp [g4]⟩
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} (r : SR n)
theorem near_one {U : Set (LocalOddUnitary n v)} (hU : U ∈ 𝓝 1) : ∃ ε > 0, ∀ g, (∀ a b, ‖M g a b - (1 : MM n (SemilocalCompletion v)) a b‖ < ε) → g ∈ U := by
  let f : LocalOddUnitary n v → FlagIndex n × FlagIndex n → SemilocalCompletion v := fun g p => M g p.1 p.2
  have c : @Continuous _ _ (TopologicalSpace.induced f inferInstance) _ (id : LocalOddUnitary n v → LocalOddUnitary n v) :=
    @cont_M _ _ _ _ _ _ _ (TopologicalSpace.induced f inferInstance) _ fun a b =>
      @Continuous.comp _ _ _ (TopologicalSpace.induced f inferInstance) _ _ _ _ (continuous_apply (a, b)) continuous_induced_dom
  have := @Continuous.tendsto _ _ (TopologicalSpace.induced f inferInstance) _ _ c 1 U hU
  rw [mem_map, nhds_induced, mem_comap] at this
  obtain ⟨t, ht, l⟩ := this
  obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1 ht
  exact ⟨ε, e0, fun g hg => l (he ((dist_pi_lt_iff e0).2 fun p => by simpa [f, dist_eq_norm, M_one] using hg p.1 p.2))⟩
theorem X_off {j : ℤ} (l : j ≤ 0) {x : LocalOddUnitary n v} (hx : x ∈ XX v r j) (a b) :
    ‖M x a b - (1 : MM n (SemilocalCompletion v)) a b‖ ≤ rho v r ^ j := by
  by_cases c : b ≤ a
  · rw [mem_N.1 hx.1 a b c, sub_self, norm_zero]; exact (zpow_pos (rho_pos r) _).le
  · rw [one_apply_ne (not_le.1 c).ne, sub_zero]
    refine (hx.2.2 a b).trans (zpow_le_zpow_right₀ (rho_gt r).le ?_)
    have : (1 : ℤ) ≤ (b : ℕ) - (a : ℕ) := by rw [Fin.le_def] at c; omega
    nlinarith
variable (v) in
def mm (j : ℤ) : ℕ := if (r.1 : ℕ) + 1 = n then if Even j then mj v 0 else mj v 0 * ResidueCardNat v else ResidueCardNat v
variable (v) in
def ChainVolume (j : ℤ) : ℂ := (residueCardAbove v : ℂ) ^ j * if (r.1 : ℕ) + 1 = n ∧ ¬ Even j then mj v 0 / (residueCardAbove v : ℂ) else 1
theorem residueCardNat_cast_complex : (ResidueCardNat v : ℂ) = residueCardAbove v := by rw [← cast_QN_eq_qE]; simp
theorem mC (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) : (mj v 0 : ℂ) * mj v 0 = residueCardAbove v := by rw [← residueCardNat_cast_complex, ← mj_mul_self_eq_QN h o 0]; simp
theorem ss' : wp v r.s * wp v r.s = 1 := by rw [wp_wp r.sy r.sy, r.ss, wp_one]
def chn (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) : Ch (LocalOddUnitary n v) where
  s := wp v r.s
  X := XX v r
  ss := ss' r
  cpt j := (ball_cpt (∑ p : FlagIndex n × FlagIndex n, rho v r ^ (j * ((p.2 : ℕ) - (p.1 : ℕ))))).of_isClosed_subset (by
      have : (XX v r j : Set (LocalOddUnitary n v)) = (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) ∩ ((⋂ a, ⋂ b, ⋂ _ : r.blk a ≠ r.blk b, {g | M g a b = 0}) ∩
        ⋂ a, ⋂ b, {g | ‖M g a b‖ ≤ rho v r ^ (j * ((b : ℕ) - (a : ℕ)))}) := by
        ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]; rfl
      rw [this]
      exact (isClosed_unitaryUnipotentRadical _).inter ((isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (M_cont a b) continuous_const).inter (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_le (M_cont a b).norm continuous_const)))
    fun g hg a b => (hg.2.2 a b).trans (Finset.single_le_sum (f := fun p : FlagIndex n × FlagIndex n =>
      rho v r ^ (j * ((p.2 : ℕ) - (p.1 : ℕ)))) (fun _ _ => (zpow_pos (rho_pos r) _).le) (Finset.mem_univ (a, b)))
  mono i j l g a := top r h a.1 a.2.1 (ball_mono l (X_top r a))
  m := mm v r
  m0 j := by
    have a : (mj v 0 : ℂ) ≠ 0 := left_ne_zero_of_mul (mC h o ▸ qC)
    have b : (ResidueCardNat v : ℂ) ≠ 0 := residueCardNat_cast_complex (v := v) ▸ qC
    unfold mm; split_ifs <;> simp_all
  ind j := by
    unfold mm; by_cases c : (r.1 : ℕ) + 1 = n
    · rw [if_pos c, idx_long r h o c]
    · rw [if_neg c, idx_short r h c]
  Vo := ChainVolume v r
  hV j := by
    have := qC (v := v)
    have m := mC h o
    by_cases c : (r.1 : ℕ) + 1 = n <;> by_cases e : Even j <;>
      simp [ChainVolume, mm, c, e, Int.even_add_one, zpow_add_one₀ this, residueCardNat_cast_complex] <;> field_simp
    linear_combination -m
  small U hU := by
    obtain ⟨ε, e0, he⟩ := near_one hU
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one e0 (inv_lt_one_of_one_lt₀ (rho_gt (v := v) r))
    refine ⟨-k, fun x hx => he _ fun a b => ?_⟩
    have := X_off r (by omega) hx (r.s a) (r.s b)
    rw [matrix_reflection_conj_apply]
    simpa [one_apply] using this.trans_lt (by simpa using hk)
theorem be_rev_eq_inv {α : FlagIndex n → ℂ} (h : Sym α) (a) : be v α a.rev = (be v α a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  have := a.2
  rw [be, be, mul_mul_mul_comm, h.1, ← zpow_add₀ qC, a.val_rev, show ((a : ℕ) : ℤ) - n + (((2 * n + 1 - (a + 1) : ℕ) : ℤ) - n) = 0 by omega]
  simp
theorem borelCharacter_comp_reflection {α : FlagIndex n → ℂ} (h : Sym α) {ν : FlagIndex n → ℤ} (hν : ∀ a, ν a.rev = -ν a) :
    cw v α (ν ∘ r.s) = cw v (α ∘ r.s) ν * (residueCardAbove v : ℂ) ^ (ν r.1 - ν r.q) := by
  let g : FlagIndex n → ℂ := fun a => be v α (r.s a) ^ ν a
  have := r.2; have := r.q_val
  have a1 : cw v α (ν ∘ r.s) = ∏ a, if a < mid n then g a else 1 := by
    by_cases c : (r.1 : ℕ) + 1 = n
    · refine Finset.prod_congr rfl fun a _ => ?_
      split_ifs with l; swap; rfl
      by_cases x : a = r.1
      · simp only [x, g, Function.comp, r.s_p]; rw [r.q_rev c, hν, be_rev_eq_inv h]; simp
      · have : r.s a = a := by
          have := r.s_val a; rw [Fin.lt_def] at l; simp only [mid, Fin.ext_iff] at *; split_ifs at * <;> omega
        simp [g, this]
    · rw [← Equiv.prod_comp r.s fun a => if a < mid n then g a else 1]
      refine Finset.prod_congr rfl fun a _ => ?_
      have : r.s a < mid n ↔ a < mid n := by
        have := r.s_val a; have := a.2; simp only [mid, Fin.lt_def] at *; split_ifs at * <;> omega
      simp [this, g, r.s_s]
  have a2 : ν r.1 - ν r.q = ∑ a, if a < mid n then (((r.s a : ℕ) : ℤ) - (a : ℕ)) * ν a else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ {r.1, r.q}) fun a _ ha => by
      split_ifs with l; swap; rfl
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [r.blk_one l ha.1 ha.2 (r.blk_s a)]; simp, Finset.sum_pair r.pq.ne, if_pos (p_mid r), r.s_p, r.s_q]
    simp only [Fin.lt_def, mid]
    by_cases c : (r.1 : ℕ) + 1 = n
    · rw [if_pos c] at this
      rw [if_neg (by omega), show ((r.q : ℕ) : ℤ) - (r.1 : ℕ) = 2 by omega, r.q_rev c, hν]; ring
    · rw [if_neg c] at this
      rw [if_pos (by omega), show ((r.q : ℕ) : ℤ) = (r.1 : ℕ) + 1 by omega]; ring
  have a3 : ∀ (s : Finset (FlagIndex n)) (f : FlagIndex n → ℤ), (residueCardAbove v : ℂ) ^ (∑ a ∈ s, f a) = ∏ a ∈ s, (residueCardAbove v : ℂ) ^ f a := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ qC, ih]
  rw [a1, a2, cw, a3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  split_ifs; swap; simp
  simp only [g, be, Function.comp]
  rw [_root_.zpow_mul, ← mul_zpow, mul_assoc, ← zpow_add₀ qC]; congr 3; ring
theorem cw_eq_cw_comp_s_mul_zpow {α : FlagIndex n → ℂ} (h : Sym α) (ν : FlagIndex n → ℤ) :
    cw v α ν = cw v α (ν ∘ r.s) * cw v α (dl r) ^ (ν r.1 - ν r.q) := by
  rw [← borelCharacter_zsmul, ← borelCharacter_add₂ h]
  refine borelCharacter_congr fun a l => ?_
  by_cases a1 : a = r.1
  · simp [a1, dl, r.s_p, r.pq.ne]
  by_cases a2 : a = r.q
  · simp [a2, dl, r.s_q, r.pq.ne']
  simp [dl, a1, a2, r.blk_one l a1 a2 (r.blk_s a)]
theorem xi_eq {α : FlagIndex n → ℂ} (h : Sym α) : (residueCardAbove v : ℂ) * cw v α (dl r) =
    if (r.1 : ℕ) + 1 = n then α r.1 else α r.1 * α r.q.rev := by
  rw [cw, ← Finset.prod_subset (Finset.subset_univ {r.1, r.q}) fun a _ ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [dl, ha], Finset.prod_pair r.pq.ne, if_pos (p_mid r)]
  have := r.2; have q := qC (v := v); have := r.q_val
  simp only [Fin.lt_def, mid, dl, r.pq.ne, r.pq.ne', if_true, if_false, sub_zero, zero_sub, zpow_one, be]
  by_cases c : (r.1 : ℕ) + 1 = n
  · rw [if_pos c] at this
    rw [if_neg (by omega), if_pos c, show ((r.1 : ℕ) : ℤ) - n = -1 by omega]; field_simp
  · rw [if_neg c] at this
    rw [if_pos (by omega), if_neg c, show ((r.q : ℕ) : ℤ) - n = ((r.1 : ℕ) : ℤ) - n + 1 by omega, zpow_add_one₀ q, eq_inv_of_mul_eq_one_right (h.1 r.q)]
    have := h.ne r.q; have := zpow_ne_zero (((r.1 : ℕ) : ℤ) - n) q
    field_simp
theorem M_conj {t : LocalOddUnitary n v} (S : ∀ a, Sg t a a) (x : LocalOddUnitary n v) (a b) :
    M (t⁻¹ * x * t) a b = star (M t a.rev a.rev) * M x a b * M t b b := by
  rw [mul_assoc, (S a).inv.row, M_inv_apply, M_mul, mul_apply, Finset.sum_eq_single b
    (fun c _ e => by rw [S c b e.symm, mul_zero]) (by simp), mul_assoc]
theorem diagonal_conj_mem_chain (h : ¬ Split v) {t : LocalOddUnitary n v} (S : ∀ a, Sg t a a) {j x} (hx : x ∈ XX v r j) :
    t⁻¹ * x * t ∈ XX v r (j + (nv t r.1 - nv t r.q)) := by
  have tB := mem_BG_of_Sg_diagonal S
  refine top r h (mem_N.2 fun a b l => ?_) (fun a b e => by rw [M_conj S, hx.2.1 a b e]; simp) ?_
  · rw [M_conj S, mem_N.1 hx.1 a b l, one_apply]
    split_ifs with e
    · rw [e, mul_one, mul_comm, B_diag tB]
    · simp
  · rw [M_conj S, add_sub, show j + nv t r.1 - nv t r.q = -nv t r.1.rev + j + -nv t r.q by rw [nv_rev_eq_neg h tB]; ring]
    exact ball_mul (ball_mul (ball_star (nu_spec h (B_ne tB _)).le) (X_top r hx)) (nu_spec h (B_ne tB _)).le
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} (r : SR n)
variable (v) in
def ChainStepCoefficient (ξ : ℂ) (j : ℤ) : ℂ := ChainVolume v r j * ((mm v r j - 1) * ξ ^ (j + 1))
variable (v) in
def RR' (ξ : ℂ) (j : ℤ) : ℂ := if (r.1 : ℕ) + 1 = n then ChainStepCoefficient v r ξ j + ChainStepCoefficient v r ξ (j + 1) else ChainStepCoefficient v r ξ j
theorem Vo_add_eq_zpow_mul {e : ℤ} (he : (r.1 : ℕ) + 1 = n → Even e) (j) : ChainVolume v r (j + e) = (residueCardAbove v : ℂ) ^ e * ChainVolume v r j := by
  by_cases c : (r.1 : ℕ) + 1 = n <;> simp [ChainVolume, c, zpow_add₀ (qC (v := v)), Int.even_add, he] <;> ring
theorem SS_add_eq_zpow_mul {ξ : ℂ} (x : ξ ≠ 0) {e : ℤ} (he : (r.1 : ℕ) + 1 = n → Even e) (j) :
    ChainStepCoefficient v r ξ (j + e) = (residueCardAbove v * ξ) ^ e * ChainStepCoefficient v r ξ j := by
  have : mm v r (j + e) = mm v r j := by by_cases c : (r.1 : ℕ) + 1 = n <;> simp [mm, c, Int.even_add, he]
  rw [ChainStepCoefficient, ChainStepCoefficient, this, Vo_add_eq_zpow_mul r he, add_right_comm, zpow_add₀ x, mul_zpow]; ring
theorem RR_add_eq_zpow_mul {ξ : ℂ} (x : ξ ≠ 0) {e : ℤ} (he : (r.1 : ℕ) + 1 = n → Even e) (j) :
    RR' v r ξ (j + e) = (residueCardAbove v * ξ) ^ e * RR' v r ξ j := by
  unfold RR'; split_ifs
  · rw [add_right_comm j e, SS_add_eq_zpow_mul r x he, SS_add_eq_zpow_mul r x he, mul_add]
  · rw [SS_add_eq_zpow_mul r x he]
def cF (v : V E) (α : FlagIndex n → ℂ) (i j : FlagIndex n) : ℂ :=
  if j = i.rev then (1 - α i / residueCardAbove v) * (1 + mj v 0 * α i / residueCardAbove v) else 1 - α i * α j.rev / residueCardAbove v
theorem q_ne (c : ¬ (r.1 : ℕ) + 1 = n) : r.q ≠ r.1.rev := by
  have := r.q_val; have := r.1.val_rev; have := r.2; simp only [Ne, Fin.ext_iff]; split_ifs at *; omega
variable {I : Subgroup (LocalOddUnitary n v)} (hI : IsIwahoriSubgroup₂ I)
include hI in
theorem cjI {x : LocalOddUnitary n v} (hx : x ∈ XX v r 0) {τ} (hτ : CommutesWithReversal τ) (H : x ∈ XX v r (-1) ∨ τ r.1 < τ r.q) :
    (wp v τ)⁻¹ * x * wp v τ ∈ I := by
  refine (hI _).2 ⟨mul_mem (mul_mem (inv_mem (wp_K τ)) (mem_K.2 fun a b => by simpa using hx.2.2 a b)) (wp_K τ),
    fun a b l => ?_⟩
  obtain ⟨a, rfl⟩ := τ.surjective a; obtain ⟨b, rfl⟩ := τ.surjective b
  have ne : a ≠ b := fun e => l.ne' (congrArg τ e)
  rw [conj_wp hτ]
  rcases H with H | H
  · have := X_off r (by omega) H a b
    rw [one_apply_ne ne, sub_zero] at this
    exact this.trans_lt (zpow_lt_one_of_neg₀ (rho_gt r) (by omega))
  · by_cases e : r.blk a = r.blk b
    · rw [mem_N.1 hx.1 a b (not_lt.1 fun c => l.not_gt (r.inc hτ H e c)), one_apply_ne ne]; simp
    · rw [hx.2.1 a b e]; simp
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ (LocalOddUnitary n v) Y}
include hI in
theorem step (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (hs : Smooth π) {α : FlagIndex n → ℂ} (hα : Sym α) {L : Y →ₗ[ℂ] ℂ} (e : Eig π α L) :
    ∃ L', Eig π (α ∘ r.s) L' ∧ (∀ y, (∀ k ∈ OddUnitaryIntegralPoints n v, π k y = y) → L' y = cF v α r.1 r.q * L y) ∧
      ∀ y, (∀ i ∈ I, π i y = y) → ∀ τ, CommutesWithReversal τ → (τ r.1 < τ r.q → L (π (wp v τ) y) = 0 →
        L' (π (wp v τ) y) = (1 - α r.1 * α r.q.rev) * L (π (wp v (τ * r.s)) y)) ∧
      (L (π (wp v τ) y) = 0 → L (π (wp v (τ * r.s)) y) = 0 → L' (π (wp v τ) y) = 0) := by
  let c := chn r h o
  let ξ := cw v α (dl r)
  have x0 : ξ ≠ 0 := borelCharacter_ne_zero hα _
  have xe := xi_eq (v := v) r hα
  have d : c.Dec L ξ π := fun j u a b => by
    obtain ⟨u', h1, b, h2, h3, h4⟩ := dec r h a b
    exact ⟨u', h1, fun y => by rw [show c.s * u = _ from h4, pi_mul, e b h2, borelCharacter_congr h3, borelCharacter_zsmul]; rfl⟩
  obtain ⟨L', H⟩ := c.exL hs (u := 1 - α r.1 * α r.q.rev) (R := RR' v r ξ) d fun j => by
    show _ * ChainStepCoefficient v r ξ j = _
    unfold RR'; split_ifs at xe ⊢ with l
    · rw [add_assoc, SS_add_eq_zpow_mul r x0 (e := 1 + 1) fun _ => ⟨1, rfl⟩, xe, r.q_rev l, Fin.rev_rev, show (1 + 1 : ℤ) = (2 : ℕ) from rfl,
        zpow_natCast]; ring
    · rw [SS_add_eq_zpow_mul r x0 fun k => (l k).elim, xe]; simp [sub_mul]
  have V0 : c.Vo 0 = 1 := by simp [c, chn, ChainVolume]
  have far : ∀ y, (∀ i ∈ I, π i y = y) → ∀ τ, CommutesWithReversal τ → ∀ x ∈ XX v r 0, x ∈ XX v r (-1) ∨ (τ * r.s) r.1 < (τ * r.s) r.q →
      π (c.s * x * c.s) (π (wp v τ) y) = π (wp v τ) y := fun y hy τ hτ x a b => by
    have := hy _ (cjI r hI a (hτ.mul r.sy) b)
    rw [← wp_wp hτ r.sy, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (ss' r)] at this
    rw [← pi_mul, show c.s * x * c.s * wp v τ = wp v τ * ((wp v τ)⁻¹ * wp v r.s * x * (wp v r.s * wp v τ)) by
      simp only [mul_assoc, mul_inv_cancel_left]; rfl, pi_mul, this]
  have fix : ∀ y, (∀ i ∈ I, π i y = y) → ∀ τ, CommutesWithReversal τ → ∀ x ∈ XX v r 0, x ∈ XX v r (-1) ∨ τ r.1 < τ r.q →
      π x (π (wp v τ) y) = π (wp v τ) y := fun y hy τ hτ x a b => by
    rw [← pi_mul, show x * wp v τ = wp v τ * ((wp v τ)⁻¹ * x * wp v τ) by group, pi_mul, hy _ (cjI r hI a hτ b)]
  have F0 : ∀ y, (∀ i ∈ I, π i y = y) → ∀ τ, CommutesWithReversal τ → c.Far π (π (wp v τ) y) 0 := fun y hy τ hτ x hx =>
    far y hy τ hτ x (c.mono (by omega) hx) (.inl hx)
  have F1 : ∀ y, (∀ i ∈ I, π i y = y) → ∀ τ, CommutesWithReversal τ → τ r.1 < τ r.q → L' (π (wp v τ) y) =
      (1 - α r.1 * α r.q.rev) * L (π (wp v (τ * r.s)) y) + RR' v r ξ 0 * L (π (wp v τ) y) := fun y hy τ hτ l => by
    rw [c.fixed hs H (F0 y hy τ hτ) fun x hx => fix y hy τ hτ x hx (.inr l), V0, mul_one, ← pi_mul, ← wp_wp hτ r.sy]; rfl
  refine ⟨L', Eig.of h (fun u hu y => ?_) fun t S y => ?_, fun y hy => ?_, fun y hy τ hτ => ⟨fun l z => ?_, fun z z' => ?_⟩⟩
  · obtain ⟨x, x1, x2, u', u1, rfl, k⟩ := N_dec r hu
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖M x r.1 r.q‖ (one_lt_placeResidueCard v)
    rw [pi_mul, c.inv_X hs H (j := j) (top r h x1 x2 (by simpa using hj.le)) (e.N x1),
      c.inv_N hs H (e.N u1) fun j x hx => e.N (k x hx.1)]
  · have tB := mem_BG_of_Sg_diagonal S
    have S' : ∀ a, Sg (c.s * t * c.s) a a := fun a b l => (matrix_reflection_conj_apply r t a b).trans (S _ _ (r.s.injective.ne l))
    have ev : (r.1 : ℕ) + 1 = n → Even (nv t r.1 - nv t r.q) := fun l => ⟨nv t r.1, by rw [r.q_rev l, nv_rev_eq_neg h tB]; ring⟩
    have k1 := borelCharacter_comp_reflection (v := v) r hα (nv_rev_eq_neg h tB)
    refine c.intertwinedFunctional_equivariant hs H (e := nv t r.1 - nv t r.q) (χ' := cw v α (nv t ∘ r.s)) (fun j x => diagonal_conj_mem_chain r h S) (fun j x hx => ?_)
      (e t tB) (fun y => ?_) (fun j => ?_) (fun j => ?_) y
    · have := diagonal_conj_mem_chain r h (fun a => (S a).inv) hx
      have i := borelValuation_mul h (inv_mem tB) tB
      rw [inv_mul_cancel, nv_eq_zero_of_mem_NG (one_mem _)] at i
      have i1 := congrFun i r.1; have i2 := congrFun i r.q
      simp only [Pi.zero_apply, Pi.add_apply] at i1 i2
      rwa [inv_inv, show j + (nv t r.1 - nv t r.q) + (nv t⁻¹ r.1 - nv t⁻¹ r.q) = j by omega] at this
    · rw [← pi_mul, show c.s * t = c.s * t * c.s * c.s by rw [mul_assoc, c.ss, mul_one], pi_mul, e _ (mem_BG_of_Sg_diagonal S')]
      congr 2; funext a; exact congrArg nu (matrix_reflection_conj_apply r t a a)
    · show ChainVolume v r j * _ = _ * ChainVolume v r _
      rw [Vo_add_eq_zpow_mul r ev, k1]; ring
    · rw [RR_add_eq_zpow_mul r x0 ev, cw_eq_cw_comp_s_mul_zpow r hα (nv t), k1, mul_zpow]; ring
  · have := F1 y (fun i hi => hy i ((hI i).1 hi).1) 1 (fun _ => rfl) r.pq
    rw [hy _ (wp_K _), hy _ (wp_K _)] at this
    rw [this, ← add_mul]; congr 1
    have q := qC (v := v)
    have m := mC h o
    unfold RR' cF
    by_cases l : (r.1 : ℕ) + 1 = n
    · rw [if_pos l] at xe
      rw [if_pos l, if_pos (r.q_rev l), r.q_rev l, Fin.rev_rev, ← xe]
      simp [ChainStepCoefficient, ChainVolume, mm, l, residueCardNat_cast_complex, zpow_ofNat]; field_simp
      linear_combination (cw v α (dl r)) ^ 2 * residueCardAbove v * m
    · rw [if_neg l] at xe
      rw [if_neg l, if_neg (q_ne r l), ← xe]
      simp [ChainStepCoefficient, ChainVolume, mm, l, residueCardNat_cast_complex]; field_simp; ring
  · rw [F1 y hy τ hτ l, z]; simp
  · by_cases l : τ r.1 < τ r.q
    · rw [F1 y hy τ hτ l, z, z']; simp
    refine c.zero hs H (F0 y hy τ hτ) z fun x hx => ?_
    by_cases b : x ∈ XX v r (-1)
    · rw [fix y hy τ hτ x hx (.inl b), ← pi_mul, ← z', ← wp_wp hτ r.sy]; rfl
    · obtain ⟨u', h1, k⟩ := d 0 x hx b
      rw [← pi_mul, k, far y hy τ hτ u' h1 (.inr (desc r l)), z, mul_zero]
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
def PP (i j : FlagIndex n) : Prop := (i : ℕ) + j ≤ 2 * n ∧ j ≠ mid n
instance (i j : FlagIndex n) : Decidable (PP i j) := inferInstanceAs (Decidable (_ ∧ _))
def ConditionalPairFactor (f : FlagIndex n → FlagIndex n → ℂ) (i j : FlagIndex n) : ℂ := if PP i j then f i j else 1
theorem HP_step {f : FlagIndex n → FlagIndex n → ℂ} (hf : ∀ i j, j ≠ i.rev → f j.rev i.rev = f i j) (r : SR n) {π} (hπ : CommutesWithReversal π)
    (l : π r.1 < π r.q) : InversionProduct (ConditionalPairFactor f) (π * r.s) = InversionProduct (ConditionalPairFactor f) π * f (π r.1) (π r.q) := by
  rw [Pr_mul_s_eq_mul_ite _ r hπ l]; congr 1
  have a : π r.1 ≠ mid n := fun e => (p_mid r).ne (π.injective (e.trans hπ.mid.symm))
  have b : π r.q ≠ mid n := fun e => q_mid r (π.injective (e.trans hπ.mid.symm))
  have := (π r.1).val_rev; have := (π r.q).val_rev; have := (π r.1).2; have := (π r.q).2
  split_ifs with c
  · have e : π r.q = (π r.1).rev := by rw [r.q_rev c, hπ]
    have e' := congrArg Fin.val e
    rw [Fin.lt_def] at l
    rw [ConditionalPairFactor, ConditionalPairFactor, ConditionalPairFactor, if_neg (by simp [PP]), if_pos ⟨by omega, b⟩, if_neg (by simp only [PP, mid]; omega), one_mul, mul_one]
  · have e : π r.q ≠ (π r.1).rev := by rw [← hπ]; exact π.injective.ne (q_ne r c)
    rw [ConditionalPairFactor, ConditionalPairFactor, hf _ _ e]
    simp only [PP, Ne, Fin.ext_iff, mid] at *
    split_ifs <;> first | omega | simp
theorem inversionProduct_one {R : Type} [CommMonoid R] (h : FlagIndex n → FlagIndex n → R) : InversionProduct h 1 = 1 :=
  Finset.prod_eq_one fun x _ => if_neg fun e => e.1.not_gt e.2
abbrev w0 (n : ℕ) : Equiv.Perm (FlagIndex n) := Fin.revPerm
theorem sy0 : CommutesWithReversal (w0 n) := fun _ => rfl
def PS' (n : ℕ) : Finset (FlagIndex n × FlagIndex n) := Finset.univ.filter fun x => x.1 < x.2 ∧ PP x.1 x.2
theorem Pr_HP_w0_eq_prod (f : FlagIndex n → FlagIndex n → ℂ) : InversionProduct (ConditionalPairFactor f) (w0 n) = ∏ x ∈ PS' n, f x.1 x.2 := by
  rw [InversionProduct, PS', Finset.prod_filter, ← ((Equiv.prodComm _ _).trans ((w0 n).prodCongr (w0 n))).prod_comp]
  refine Finset.prod_congr rfl fun ⟨a, b⟩ _ => ?_
  by_cases l : a < b <;> simp [ConditionalPairFactor, l]
def uF (α : FlagIndex n → ℂ) (i j : FlagIndex n) : ℂ := 1 - α i * α j.rev
variable (v) in
def PSa (α : FlagIndex n → ℂ) : Submodule ℂ (LocalOddUnitary n v → ℂ) where
  carrier := {f | FSmooth f ∧ ∀ b ∈ UpperTriangularSubgroup₂ n v, ∀ g, f (b * g) = cw v α (nv b) * f g}
  zero_mem' := ⟨by simp [FSmooth, funext_iff, rt], by simp⟩
  add_mem' {f g} x y := ⟨x.1.add y.1, fun b hb z => by simp [x.2 b hb, y.2 b hb, mul_add]⟩
  smul_mem' c f x := ⟨x.1.smul c, fun b hb z => by simp [x.2 b hb, mul_left_comm]⟩
theorem principalSeries_rightInvariant₂ (α : FlagIndex n → ℂ) : IsRightInvariantSpace (PSa v α) := fun h f x => ⟨x.1.rt h, fun b hb g => by simp [rt, mul_assoc, x.2 b hb]⟩
variable (v) in
abbrev πP (α : FlagIndex n → ℂ) : Representation ℂ (LocalOddUnitary n v) (PSa v α) := (AutomorphicComparison.invariantSubrepresentation _ (principalSeries_rightInvariant₂ α)).π
theorem principalSeriesRep_smooth (α : FlagIndex n → ℂ) : Smooth (πP v α) := fun f => by
  have : {g | πP v α g f = f} = {g | rt g f.1 = f.1} := Set.ext fun g => Subtype.ext_iff
  rw [this]; exact f.2.1
theorem πP_apply {α : FlagIndex n → ℂ} (g : LocalOddUnitary n v) (f : PSa v α) (x) : (πP v α g f).1 x = f.1 (x * g) := rfl
def ev1 (α : FlagIndex n → ℂ) : PSa v α →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ (PSa v α).subtype
theorem evalOne_eigenfunctional (α : FlagIndex n → ℂ) : Eig (πP v α) α (ev1 α) := fun b hb f => by
  have := f.2.2 b hb 1
  rw [mul_one] at this
  show f.1 (1 * b) = _ * f.1 1
  rw [one_mul, this]
variable {I : Subgroup (LocalOddUnitary n v)} (hI : IsIwahoriSubgroup₂ I)
include hI in
theorem triangular_functionals (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) {α : FlagIndex n → ℂ} (hα : Sym α) {π} (hπ : CommutesWithReversal π) :
    ∃ L : PSa v α →ₗ[ℂ] ℂ, Eig (πP v α) (α ∘ π) L ∧
      (∀ y, (∀ k ∈ OddUnitaryIntegralPoints n v, πP v α k y = y) → L y = InversionProduct (ConditionalPairFactor (cF v α)) π * y.1 1) ∧
      ∀ φ : PSa v α, (∀ i ∈ I, πP v α i φ = φ) → (∀ τ, CommutesWithReversal τ → τ ≠ w0 n → φ.1 (wp v τ) = 0) →
        L (πP v α (wp v (w0 n * π)) φ) = InversionProduct (ConditionalPairFactor (uF α)) π * φ.1 (wp v (w0 n)) ∧
        ∀ τ, CommutesWithReversal τ → L (πP v α (wp v τ) φ) ≠ 0 → τ = w0 n * π ∨ TwoPowInversionCount (w0 n * π) < TwoPowInversionCount τ := by
  revert π
  refine @ind n _ ⟨ev1 α, evalOne_eigenfunctional α, fun y _ => by rw [inversionProduct_one, one_mul]; rfl, fun φ _ z => ⟨?_, fun τ a b => ?_⟩⟩
    fun r π hπ l ⟨L, e1, e2, e3⟩ => ?_
  · rw [inversionProduct_one, one_mul, mul_one]; exact congrArg φ.1 (one_mul _)
  · exact .inl (not_not.1 fun c => b ((congrArg φ.1 (one_mul _)).trans (z τ a c)))
  obtain ⟨L', a1, a2, a3⟩ := step r hI h o (principalSeriesRep_smooth α) (hα.comp hπ) e1
  have sx := (sy0.mul hπ).mul r.sy
  have as : (w0 n * π * r.s) r.1 < (w0 n * π * r.s) r.q := desc r (Fin.rev_lt_rev.2 l).not_gt
  have b : w0 n * π * r.s * r.s = w0 n * π := by rw [mul_assoc, r.ss, mul_one]
  have ln := Ln_mul_s_of_lt r sx as
  rw [b] at ln
  have lt : TwoPowInversionCount (w0 n * π * r.s) < TwoPowInversionCount (w0 n * π) := ln ▸ lt_mul_of_one_lt_right (Ln_perm_pos _) r.d_gt
  refine ⟨L', a1, fun y hy => ?_, fun φ x z => ⟨?_, fun τ a c => ?_⟩⟩
  · rw [a2 y hy, e2 y hy, HP_step (fun i j e => by
      rw [cF, cF, if_neg e, if_neg (by simpa [eq_comm] using e), Fin.rev_rev, mul_comm (α _)]) r hπ l]
    have : r.q = r.1.rev ↔ π r.q = (π r.1).rev := by rw [← hπ, π.injective.eq_iff]
    simp only [cF, Function.comp, this, hπ r.q]; ring
  · rw [← mul_assoc, (a3 φ x _ sx).1 as (not_not.1 fun c => by
      rcases (e3 φ x z).2 _ sx c with k | k
      exacts [lt.ne (congrArg TwoPowInversionCount k), lt.not_gt k]), b, (e3 φ x z).1,
      HP_step (fun i j _ => by simp [uF, mul_comm]) r hπ l]
    simp only [uF, Function.comp, hπ r.q]; ring
  · rw [← mul_assoc]
    by_cases c1 : L (πP v α (wp v τ) φ) = 0
    · rcases (e3 φ x z).2 _ (a.mul r.sy) fun c2 => c ((a3 φ x τ a).2 c1 c2) with k | k
      · exact .inl (by rw [← k, mul_assoc, r.ss, mul_one])
      · refine .inr (lt_of_mul_lt_mul_right (ln ▸ k.trans_le ?_) (Nat.zero_le r.d))
        by_cases u : τ r.1 < τ r.q
        · exact (Ln_mul_s_of_lt r a u).le
        · have := Ln_mul_s_of_lt r (a.mul r.sy) (desc r u)
          rw [mul_assoc, r.ss, mul_one] at this
          have d := r.d_gt
          rw [this]; nlinarith [Nat.zero_le (TwoPowInversionCount (τ * r.s)), Nat.mul_le_mul d.le d.le]
    · rcases (e3 φ x z).2 _ a c1 with k | k
      exacts [.inr (k ▸ lt), .inr (lt.trans k)]
open Classical in
def nw (g : LocalOddUnitary n v) : FlagIndex n → ℤ := nv (Classical.epsilon fun b => b ∈ UpperTriangularSubgroup₂ n v ∧ b⁻¹ * g ∈ OddUnitaryIntegralPoints n v)
include hI
theorem exists_iwasawa_decomposition_of_not_split (h : ¬ Split v) (g : LocalOddUnitary n v) : ∃ b, b ∈ UpperTriangularSubgroup₂ n v ∧ b⁻¹ * g ∈ OddUnitaryIntegralPoints n v :=
  let ⟨b, a, π, _, i, c, e⟩ := bruhat_iwahori_decomposition h hI g
  ⟨b, a, by rw [e, mul_assoc, inv_mul_cancel_left]; exact mul_mem (wp_K π) ((hI i).1 c).1⟩
theorem iwasawaValuation_borel_mul (h : ¬ Split v) {b k : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (hk : k ∈ OddUnitaryIntegralPoints n v) : nw (b * k) = nv b := by
  obtain ⟨x, y⟩ := Classical.epsilon_spec (exists_iwasawa_decomposition_of_not_split hI h (b * k))
  unfold nw
  generalize Classical.epsilon (fun c => c ∈ UpperTriangularSubgroup₂ n v ∧ c⁻¹ * (b * k) ∈ OddUnitaryIntegralPoints n v) = c at x y
  rw [show b = c * (c⁻¹ * b) by group, borelValuation_mul h x (mul_mem (inv_mem x) hb),
    nv_eq_zero_of_mem_KG h (mul_mem (inv_mem x) hb) (by simpa [← mul_assoc] using mul_mem y (inv_mem hk)), add_zero]
theorem iwasawaValuation_mul_mul (h : ¬ Split v) {b k : LocalOddUnitary n v} (hb : b ∈ UpperTriangularSubgroup₂ n v) (hk : k ∈ OddUnitaryIntegralPoints n v) (g) : nw (b * g * k) = nv b + nw g := by
  obtain ⟨c, x, y⟩ := exists_iwasawa_decomposition_of_not_split hI h g
  rw [show b * g * k = b * c * (c⁻¹ * g * k) by group, iwasawaValuation_borel_mul hI h (mul_mem hb x) (mul_mem y hk), borelValuation_mul h hb x,
    ← iwasawaValuation_borel_mul hI h x y, mul_inv_cancel_left]
theorem iwasawaValuation_eq_zero_of_mem (h : ¬ Split v) {k : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) : nw k = 0 := by
  rw [← one_mul k, iwasawaValuation_borel_mul hI h (one_mem _) hk, nv_eq_zero_of_mem_NG (one_mem _)]
theorem I_open : IsOpen (I : Set (LocalOddUnitary n v)) := by
  have : (I : Set (LocalOddUnitary n v)) = (OddUnitaryIntegralPoints n v : Set (LocalOddUnitary n v)) ∩ ⋂ a, ⋂ b, ⋂ _ : b < a, {g | ‖M g a b‖ < 1} := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]; exact hI g
  rw [this]
  exact isOpen_oddIntegralSubgroup.inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (M_cont a b).norm continuous_const)
theorem smooth_of_rightInvariant {f : LocalOddUnitary n v → ℂ} (hf : ∀ i ∈ I, ∀ g, f (g * i) = f g) : FSmooth f :=
  isOpen_iff_mem_nhds.2 fun x hx => mem_of_superset
    (((I_open hI).preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)) fun y hy => funext fun g => by
      have := hf _ hy (g * x)
      rw [show g * x * (x⁻¹ * y) = g * y by group] at this
      exact this.trans (congrFun hx g)
omit hI
variable (I) in
def PrincipalSeriesIwahoriFixed (α : FlagIndex n → ℂ) : Submodule ℂ (LocalOddUnitary n v → ℂ) where
  carrier := {f | f ∈ PSa v α ∧ ∀ i ∈ I, ∀ g, f (g * i) = f g}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' x y := ⟨add_mem x.1 y.1, fun i hi g => by simp [x.2 i hi, y.2 i hi]⟩
  smul_mem' c f x := ⟨Submodule.smul_mem _ c x.1, fun i hi g => by simp [x.2 i hi]⟩
def pw (γ : FlagIndex n → ℂ) (ν : FlagIndex n → ℤ) : ℂ := ∏ a, if a < mid n then γ a ^ ν a else 1
theorem borelCharacter_mul_param (α γ : FlagIndex n → ℂ) (ν) : cw v (α * γ) ν = pw γ ν * cw v α ν := by
  rw [cw, cw, pw, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  split_ifs <;> simp [be, mul_zpow]; ring
theorem powProduct_add {γ : FlagIndex n → ℂ} (h : Sym γ) (μ ν) : pw γ (μ + ν) = pw γ μ * pw γ ν := by
  rw [pw, pw, pw, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by split_ifs <;> simp [zpow_add₀ (h.ne a)]
def tw (γ : FlagIndex n → ℂ) (f : LocalOddUnitary n v → ℂ) : LocalOddUnitary n v → ℂ := fun g => pw γ (nw g) * f g
include hI
theorem tw_mem (h : ¬ Split v) {α γ : FlagIndex n → ℂ} (hγ : Sym γ) {f} (hf : f ∈ PrincipalSeriesIwahoriFixed I α) : tw γ f ∈ PrincipalSeriesIwahoriFixed I (α * γ) := by
  have a : ∀ i ∈ I, ∀ g, tw γ f (g * i) = tw γ f g := fun i hi g => by
    have := iwasawaValuation_mul_mul hI h (one_mem _) ((hI i).1 hi).1 g
    rw [one_mul, nv_eq_zero_of_mem_NG (one_mem _), zero_add] at this
    rw [tw, tw, this, hf.2 i hi]
  refine ⟨⟨smooth_of_rightInvariant hI a, fun b hb g => ?_⟩, a⟩
  have := iwasawaValuation_mul_mul hI h hb (one_mem _) g
  rw [mul_one] at this
  rw [tw, tw, this, hf.1.2 b hb, powProduct_add hγ, borelCharacter_mul_param]; ring
theorem tw_K (h : ¬ Split v) (γ : FlagIndex n → ℂ) (f) {k} (hk : k ∈ OddUnitaryIntegralPoints n v) : tw γ f k = f k := by
  simp [tw, iwasawaValuation_eq_zero_of_mem hI h hk, pw]
theorem ex_sph (h : ¬ Split v) {α : FlagIndex n → ℂ} (hα : Sym α) :
    ∃ e ∈ PrincipalSeriesIwahoriFixed I α, e 1 = 1 ∧ ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ g, e (g * k) = e g := by
  have a : ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ g, cw v α (nw (g * k)) = cw v α (nw g) := fun k hk g => by
    have := iwasawaValuation_mul_mul hI h (one_mem _) hk g
    rw [one_mul, nv_eq_zero_of_mem_NG (one_mem _), zero_add] at this
    rw [this]
  refine ⟨fun g => cw v α (nw g), ⟨⟨smooth_of_rightInvariant hI fun i hi => a i ((hI i).1 hi).1, fun b hb g => ?_⟩,
    fun i hi => a i ((hI i).1 hi).1⟩, by simp only [iwasawaValuation_eq_zero_of_mem hI h (one_mem _), cw_zero_eq_one], a⟩
  have := iwasawaValuation_mul_mul hI h hb (one_mem _) g
  rw [mul_one] at this
  simp only [this, borelCharacter_add₂ hα]
theorem principalSeriesIwahoriFixed_eq_zero (h : ¬ Split v) {α : FlagIndex n → ℂ} {f} (hf : f ∈ PrincipalSeriesIwahoriFixed I α) (z : ∀ τ, CommutesWithReversal τ → f (wp v τ) = 0) : f = 0 :=
  funext fun g => by
    obtain ⟨b, a, π, x, i, c, rfl⟩ := bruhat_iwahori_decomposition h hI g
    rw [hf.2 i c, hf.1.2 b a, z π x, mul_zero]; rfl
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
