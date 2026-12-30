import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F]

theorem x0_chr (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) (q : F) (hq : q ≠ 1) :
    ∃ (O : OpenSubgroup F) (L : F → ℤ_[p]), Continuous L ∧ (∀ x ∈ O, ∀ y ∈ O, L (x * y) = L x + L y) ∧ q ∈ O ∧ L q ≠ 0 := by
  obtain ⟨k, Q, _, _, _, S, i, hi⟩ := exists_injective_closed_proPSurfaceGroup finiteOrderExponent_DB_holds g n F S h
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup Q, QuotientGroup.mk' V.toSubgroup (i q) ≠ QuotientGroup.mk' V.toSubgroup 1 := by
    by_contra! h
    exact hq (hi ((eq_of_forall_openNormal_quotient_eq h).trans (map_one i).symm))
  rw [map_one] at hV
  have hc := isLocallyConstant_quotient_mk_openNormalSubgroup V
  generalize QuotientGroup.mk' V.toSubgroup = φ at hV hc
  let O : OpenSubgroup Q := ⟨(Subgroup.zpowers (φ (i q))).comap φ, hc _⟩
  have hP : Pf O := ((finite_quotients_auxiliary_lemma_holds p Q S.pro O.toSubgroup).2 O.isClosed).1
  obtain ⟨h, T, -⟩ := finiteOrderExponent_OS_holds p k Q S O
  let x : O := ⟨i q, Subgroup.mem_zpowers _⟩
  let j : O →ₜ* Q := ⟨O.toSubgroup.subtype, continuous_subtype_val⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_character_zmod_trivial_on_proper_closed surfaceGroupBasicProperties_holds T.pro (φ.comp j.toMonoidHom).ker
    ((hc.comp_continuous j.continuous_toFun).isClosed_fiber 1) (fun h => hV (show x ∈ (φ.comp j.toMonoidHom).ker from h ▸ Subgroup.mem_top _))
  have hx : c x ≠ 1 := fun h => c3 (by
    ext1 y
    obtain ⟨n, hn⟩ := y.2
    have := c2 ((x ^ n)⁻¹ * y) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, inv_mul_eq_one]
      exact hn)
    simpa [h] using this)
  obtain ⟨e, he⟩ := exists_padic_lift_character_zmod surfaceGroupBasicProperties_holds T c c1
  let L : Q → ℤ_[p] := fun y => if h : y ∈ O then toAdd (e ⟨y, h⟩) else 0
  have L1 : ∀ y h, L y = toAdd (e ⟨y, h⟩) := fun y h => dif_pos h
  have Lc : Continuous L := by
    refine continuousOn_univ.1 ((Set.union_compl_self (O : Set Q)) ▸ ContinuousOn.union_of_isClosed ?_ ?_ O.isClosed O.isOpen.isClosed_compl)
    · exact continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp e.continuous).congr fun y => (L1 y y.2).symm)
    · exact continuousOn_const.congr fun y hy => dif_neg hy
  refine ⟨O.comap i.toMonoidHom i.continuous, L ∘ i, Lc.comp i.continuous, fun a ha b hb => ?_, x.2, fun o => hx ?_⟩
  · simp only [Function.comp, map_mul]
    rw [L1 (i a) ha, L1 (i b) hb, L1 (i a * i b) (O.mul_mem ha hb)]
    exact congrArg toAdd (map_mul e ⟨i a, ha⟩ ⟨i b, hb⟩)
  · have := he x
    rw [← L1 _ x.2, show L x = 0 from o, map_zero] at this
    exact this.symm

theorem x0_loc (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) (d : F) (hd : d ≠ 1) : ∃ z : F × F → ℤ_[p], Continuous z ∧
    (∀ x y d, z (x * y, d) = z (x, y * d * y⁻¹) + z (y, d)) ∧ z (d, d) ≠ 0 := by
  obtain ⟨c, c1, c2, -⟩ := finiteOrderExponent_CZ_holds p g n F S d h hd
  obtain ⟨O, L, l1, l2, l3, l4⟩ := x0_chr S h (c (ofAdd 1)) fun o => one_ne_zero (α := ℤ_[p]) (c1 (o.trans (map_one c).symm))
  have cm := padicHom_mem_openSubgroup_of_one_mem O c l3
  obtain ⟨t, ht⟩ := (c2 d).1 (.refl _)
  have l5 : L d ≠ 0 := by
    have := map_apply_ofAdd_eq_conj_of_one (.id _) (.id _) (MonoidHom.mk' (fun s => ofAdd (L (c s))) fun a b => by rw [map_mul, l2 _ (cm _) _ (cm _)]; rfl)
      (continuous_ofAdd.comp (l1.comp c.continuous)) (L (c (ofAdd 1))) 1 (by simp) (toAdd t)
    rw [one_mul, inv_one, mul_one] at this
    rw [ht]
    exact fun o => mul_ne_zero l4 (fun o => hd (ht.trans ((congrArg c o).trans (map_one c)))) (Eq.trans this.symm o)
  obtain ⟨Q, hQ⟩ := gr_sep O.isOpen.isClosed_compl.isCompact (fun x => x * d * x⁻¹) (fun _ => d) (by fun_prop) continuous_const fun x hx e => by
    obtain ⟨t, rfl⟩ := (c2 x).1 (mul_inv_eq_iff_eq_mul.1 e)
    exact hx (cm t)
  obtain ⟨Y, _, _, π, p1, -, p3, p4⟩ := @profiniteActionLemma2_holds F F _ _ _ _ _ _ _ _ (MulAction.compHom F (MulAut.conj (G := F)))
    (@ContinuousSMul.mk _ _ (_) _ _ (show Continuous fun y : F × F => y.1 * y.2 * y.1⁻¹ by fun_prop)) _ Q.proj_isLocallyConstant
  replace p3 : ∀ x t, π (x * t * x⁻¹) = x • π t := p3
  have st : ∀ x : F, x • π d = π d → x ∈ O := fun x e => not_not.1 fun o => hQ x o (p4 _ _ ((p3 _ _).trans e))
  choose! s hs using fun y (h : y ∈ MulAction.orbit F (π d)) => MulAction.mem_orbit_iff.1 h
  have m : ∀ (x : F), ∀ y ∈ MulAction.orbit F (π d), (s (x • y))⁻¹ * x * s y ∈ O := fun x y hy => st _ (by
    rw [mul_smul, mul_smul, hs _ hy, inv_smul_eq_iff, hs _ (MulAction.mem_orbit_of_mem_orbit x hy)])
  let ι : Y → ℤ_[p] := fun y => if y ∈ MulAction.orbit F (π d) then 1 else 0
  have s1 := (p1.comp s).continuous
  refine ⟨fun y => (ι ∘ π) y.2 * L (((s ∘ π) (y.1 * y.2 * y.1⁻¹))⁻¹ * y.1 * (s ∘ π) y.2), ((p1.comp ι).continuous.comp continuous_snd).mul (l1.comp (((s1.comp (by fun_prop)).inv.mul continuous_fst).mul (s1.comp continuous_snd))),
    fun x y t => ?_, ?_⟩
  · have : y • π t ∈ MulAction.orbit F (π d) ↔ π t ∈ MulAction.orbit F (π d) :=
      ⟨fun o => by simpa using MulAction.mem_orbit_of_mem_orbit y⁻¹ o, MulAction.mem_orbit_of_mem_orbit y⟩
    simp only [Function.comp, p3, ι, this, mul_smul]
    split_ifs with o
    · rw [one_mul, one_mul, one_mul, ← l2 _ (m _ _ (MulAction.mem_orbit_of_mem_orbit y o)) _ (m _ _ o)]
      congr 1; group
    · simp
  · have o := MulAction.mem_orbit_self (M := F) (π d)
    have o1 := st _ (hs _ o)
    have o2 : d ∈ O := ht ▸ cm t
    simp only [Function.comp, mul_inv_cancel_right, ι, if_pos o, one_mul]
    rwa [l2 _ (mul_mem (inv_mem o1) o2) _ o1, add_comm, ← l2 _ o1 _ (mul_mem (inv_mem o1) o2), mul_inv_cancel_left]

theorem X0_of : X0 := by
  intro p _ g n F _ _ _ S U h _
  have cl : ∀ z : F × F → ℤ_[p], (∀ x y d, z (x * y, d) = z (x, y * d * y⁻¹) + z (y, d)) → ∀ y d, z (y * d * y⁻¹, y * d * y⁻¹) = z (d, d) := fun z h y d => by
    have := h (y * d * y⁻¹) y d
    rw [inv_mul_cancel_right, h, mul_inv_cancel_right, add_comm] at this
    exact (add_right_cancel this).symm
  have co : ∀ ε : ℝ, IsClopen {w : ℤ_[p] | ε ≤ ‖w‖} := fun ε => by
    convert (IsUltrametricDist.isClopen_ball (0 : ℤ_[p]) ε).compl using 1
    ext; simp
  obtain ⟨ε, z, e0, z1, z2, z3⟩ := U.isOpen.isClosed_compl.isCompact.induction_on (p := fun s => ∃ (ε : ℝ) (z : F × F → ℤ_[p]), 0 < ε ∧ Continuous z ∧
      (∀ x y d, z (x * y, d) = z (x, y * d * y⁻¹) + z (y, d)) ∧ ∀ d ∈ s, ε ≤ ‖z (d, d)‖) ⟨1, 0, one_pos, continuous_const, by simp, by simp⟩
    (fun s t l ⟨ε, z, a, b, c, e⟩ => ⟨ε, z, a, b, c, fun d hd => e d (l hd)⟩) (fun s t ⟨ε, z, a, b, c, e⟩ ⟨ε', z', a', b', c', e'⟩ =>
      ⟨min ε ε', fun y => if ε ≤ ‖z (y.2, y.2)‖ then z y else z' y, lt_min a a', b.if (fun y hy => 
        (((co ε).preimage (f := fun y : F × F => z (y.2, y.2)) (by fun_prop)).frontier_eq.le hy).elim) b', fun x y d => by
        simp only [cl z c]
        split_ifs
        exacts [c _ _ _, c' _ _ _], fun d hd => by
        dsimp only
        split_ifs with o
        exacts [(min_le_left _ _).trans o, (min_le_right _ _).trans (e' d (hd.resolve_left fun o' => o (e d o')))]⟩) fun d hd => by
      obtain ⟨z, a, b, c⟩ := x0_loc S h d fun o => hd (o ▸ one_mem _)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (((co ‖z (d, d)‖).preimage (f := fun y : F => z (y, y)) (by fun_prop)).isOpen.mem_nhds (le_refl ‖z (d, d)‖)),
        _, z, norm_pos_iff.2 c, a, b, fun _ => id⟩
  obtain ⟨a, ha⟩ := PadicInt.exists_pow_neg_lt p e0
  rw [← PadicInt.norm_p_pow] at ha
  have ne : ∀ w : ℤ_[p], ε ≤ ‖w‖ → (w : ℚ_[p]) ≠ 0 := fun w o => norm_pos_iff.1 (e0.trans_le o)
  let f : ℤ_[p] → ℤ_[p] := fun w => ⟨if ε ≤ ‖w‖ then ((p : ℤ_[p]) ^ a : ℤ_[p]) / (w : ℚ_[p]) else 0, by
    split_ifs with o
    · rw [norm_div]; exact div_le_one_of_le₀ (ha.le.trans o) (norm_nonneg _)
    · simp⟩
  have fc : Continuous f := Continuous.subtype_mk (continuous_if (fun y hy => by rw [(co ε).frontier_eq] at hy; exact hy.elim)
    (by rw [(co ε).isClosed.closure_eq]; exact continuousOn_const.div continuous_subtype_val.continuousOn ne) continuousOn_const) _
  refine ⟨a, fun y => f (z (y.2, y.2)) * z y, by fun_prop, fun x y d => by simp only [cl z z2]; rw [z2, mul_add], fun d hd => Subtype.ext ?_⟩
  change ite _ _ _ * _ = _
  rw [if_pos (z3 d hd), div_mul_cancel₀ _ (ne _ (z3 d hd))]
end ProPGrothendieck.CuspidalExtension
