import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaussPoint.InvariantsAsLimitsOfFractions
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.AxLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Gauss
open Filter Topology Polynomial Forms.Rigidity.MochizukiProPIsomorphism
open AnabelianReciprocityLaw.DeRham (LocalGroup cyclotomic)

variable {K G : Type} [NormedField K] [Group G] [MulSemiringAction G K] {t x : K} {δ : ℝ}

theorem exists_mul_out_eq (U : Subgroup G) (g : G) (q : G ⧸ U) : ∃ u ∈ U, g * q.out = (g • q).out * u :=
  ⟨(g • q).out⁻¹ * (g * q.out), QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans
    (MulAction.Quotient.mk_smul_out U g q).symm), (mul_inv_cancel_left ..).symm⟩

theorem exists_corestriction [IsUltrametricDist K] [CharZero K] (norm : ∀ (g : G) (x : K), ‖g • x‖ = ‖x‖)
    (U : Subgroup G) [hU : U.FiniteIndex] {c : G → K} (mul : ∀ g h, c (g * h) = c g + g • c h)
    (small : ∀ g ∈ U, ‖c g‖ ≤ δ) : ∃ b : K, ∀ g, ‖c g + (g • b - b)‖ ≤ ‖(U.index : K)‖⁻¹ * δ := by
  let := Fintype.ofFinite (G ⧸ U)
  refine ⟨(U.index : K)⁻¹ * ∑ q : G ⧸ U, c q.out, fun g => ?_⟩
  have : ‖∑ q : G ⧸ U, (c (g * q.out) - c (g • q).out)‖ ≤ δ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun q _ => by
      obtain ⟨u, hu, e⟩ := exists_mul_out_eq U g q
      simpa [e, mul, norm] using small u hu
  rw [Finset.sum_sub_distrib, (MulAction.bijective g).sum_comp fun q : G ⧸ U => c q.out] at this
  simp only [mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← U.index_eq_card, nsmul_eq_mul, ← Finset.smul_sum] at this
  grw [← this, ← norm_inv, ← norm_mul]
  rw [smul_mul', smul_inv'', show g • (U.index : K) = U.index from map_natCast (MulSemiringAction.toRingHom G K g) _,
    mul_sub, mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hU.1), add_sub_assoc]

variable {p : ℕ} [hp : Fact p.Prime] [Algebra (PadicAlgCl p) K]

theorem isGaussValuation_root (hv : IsGaussValuation (PadicAlgCl p) t (NormedField.toAbsoluteValue K)) {n : ℕ}
    (hx : x ^ p ^ n = t) : IsGaussValuation (PadicAlgCl p) x (NormedField.toAbsoluteValue K) :=
  GaussPoint.isGaussValuation_root (n := p ^ n - 1) (by rwa [Nat.sub_add_cancel NeZero.one_le, hx])

theorem exists_aeval_root_eq {z : ℕ → K} (hz : ∀ n, z (n + 1) ^ p = z n)
    (hx : x ∈ Algebra.adjoin (PadicAlgCl p) (Set.range z)) : ∃ (n : ℕ) (P : (PadicAlgCl p)[X]), aeval (z n) P = x := by
  have mono : Monotone fun n => Algebra.adjoin (PadicAlgCl p) {z n} := monotone_nat_of_le_succ fun n =>
    Algebra.adjoin_singleton_le (hz n ▸ Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton (PadicAlgCl p) _) p)
  rw [← Set.iUnion_singleton_eq_range, Algebra.adjoin_iUnion, ← SetLike.mem_coe,
    Subalgebra.coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at hx
  exact hx.imp fun n => Algebra.adjoin_mem_exists_aeval _ _

variable [NormedAlgebra ℚ_[p] K] [IsScalarTower ℚ_[p] (PadicAlgCl p) K] [SMulCommClass G ℚ_[p] K]

theorem smul_aeval_eq (g : G) (P : (PadicAlgCl p)[X]) :
    g • aeval x P = aeval (g • x) (P.map (res p K g : PadicAlgCl p →+* PadicAlgCl p)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n c => simp [smul_mul', smul_const]

namespace IsGaussAction
variable [TopologicalSpace G] (h : IsGaussAction p G t)
include h

section kummer
variable [IsAlgClosed K] {R : RootSystem p (PadicAlgCl p)} {η : G → ℤ_[p]} (hη : IsKummerCocycle R t η)
include hη

theorem exists_kummer_ne_zero : ∃ g, res p K g = 1 ∧ η g ≠ 0 := by
  by_contra! zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ 1))
  obtain ⟨P, Q, i, hi, -, near⟩ := h.exists_rational (x := z)
    (fun g hg => by rw [hη.smul_root hg hz, zero g hg, R.pow_zero, one_smul]) one_half_pos
  have := norm_coeff_le (isGaussValuation_root h.isGauss hz)
    (expand _ p (Q.map (algebraMap _ _)) * X - expand _ p P) (i * p + 1)
  rw [pow_one] at hz
  rw [coeff_sub, coeff_mul_X, coeff_expand_mul hp.out.pos, coeff_expand hp.out.pos,
    ite_eq_right ((Nat.dvd_add_right (dvd_mul_left p i)).not.2 hp.out.not_dvd_one)] at this
  simp only [coeff_map, hi, map_one, sub_zero, norm_one, map_sub, map_mul, expand_aeval, hz, aeval_X,
    aeval_map_algebraMap] at this
  linarith

theorem exists_norm_kummer_le : ∃ A > 0, ∀ x : K, ∀ δ > 0,
    (∀ g, res p K g = 1 → ‖g • x - x - algebraMap ℚ_[p] K (η g)‖ ≤ δ) → ∀ g, res p K g = 1 → ‖η g‖ ≤ A * δ := by
  obtain ⟨A, hA, ax⟩ := h.ax
  refine ⟨2 * A + 3, by positivity, fun x δ hδ hx g hg => ?_⟩
  obtain ⟨z, succ, hz⟩ := exists_roots p t
  obtain ⟨y, hy, fixed⟩ := ax x δ hδ
  obtain ⟨a, ha, Q, i, hi, one, near⟩ := h.exists_geometric_fraction (x := y) (Set.range z) ⟨0, by simpa using hz 0⟩
    (Set.forall_mem_range.2 fun n => ⟨n, hz n⟩) (fun g hg e => fixed g <| by
      have : η g = 0 := PadicInt.ext_of_toZModPow.1 fun n => R.pow_eq_iff.1 <|
        smul_left_injective _ (ne_zero_pow (NeZero.ne (p ^ n)) ((hz n).trans_ne h.ne_zero)) <| by
          simpa [hη.smul_root hg (hz n)] using e _ ⟨n, rfl⟩
      simpa [this] using hx g hg) hδ
  replace near : ‖aeval t Q * x - a‖ ≤ A * δ + δ := by
    grw [norm_sub_le_norm_sub_add_norm_sub _ (aeval t Q * y), near, ← mul_sub, norm_mul, one, one_mul, hy]
  calc ‖η g‖ ≤ ‖g • a - a - algebraMap ℚ_[p] K (η g) * aeval t Q‖ := by
        obtain ⟨n, P, rfl⟩ := exists_aeval_root_eq succ ha
        refine le_trans (le_of_eq ?_) ((norm_coeff_le (isGaussValuation_root h.isGauss (hz n))
          (P.comp (C (R.pow n (η g)) * X) - P - (C (η g : ℚ_[p]) * expand _ (p ^ n) Q).map (algebraMap _ _))
          (p ^ n * i)).trans_eq ?_)
        · rw [coeff_sub, coeff_sub, comp_C_mul_X_coeff, pow_mul, R.pow_pow, coeff_map, coeff_C_mul,
            coeff_expand_mul' (NeZero.pos _), hi]
          simp
        · rw [map_sub, map_sub, aeval_map_algebraMap, smul_aeval_eq, hη.smul_root hg (hz n), hg,
            show P.map ((1 : LocalGroup p) : PadicAlgCl p →+* PadicAlgCl p) = P from P.map_id]
          simp [aeval_comp, hz, Algebra.smul_def]
    _ = ‖aeval t Q * (g • x - x - algebraMap ℚ_[p] K (η g)) + (aeval t Q * x - a) - g • (aeval t Q * x - a)‖ := by
        rw [smul_sub, smul_mul', h.smul_aeval]; congr 1; ring
    _ ≤ _ := by
        grw [norm_sub_le, norm_add_le, h.norm_smul, near, norm_mul, one, hx g hg]
        linarith

theorem tate [IsUltrametricDist K] [CharZero K] (U : Subgroup G) [U.FiniteIndex] : ∃ A > 0, ∀ w x : K, ∀ δ > 0,
    (∀ g ∈ U, res p K g = 1 → g • w = w ∧ ‖g • x - x - (η g : ℚ_[p]) • w‖ ≤ δ) → ‖w‖ ≤ A * δ := by
  obtain ⟨A, hA, bound⟩ := h.exists_norm_kummer_le hη
  obtain ⟨γ, hγ, ne⟩ := h.exists_kummer_ne_zero hη
  let V := U.subgroupOf (res p K).ker
  have index : (V.index : K) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  refine ⟨A * ‖(V.index : K)‖⁻¹ / ‖η γ‖, by positivity, fun w x δ hδ hx => ?_⟩
  obtain rfl | hw := eq_or_ne w 0
  · rw [norm_zero]; positivity
  obtain ⟨b, hb⟩ := exists_corestriction (K := K) (δ := δ / ‖w‖) (fun g => h.norm_smul g.1) V
    (c := fun g => g.1 • (x / w) - x / w - algebraMap ℚ_[p] K (η g)) (fun g g' => by
      simp only [Subgroup.coe_mul, hη.map_mul, MonoidHom.mem_ker.1 g.2, AnabelianReciprocityLaw.DeRham.cyclotomic_one, one_mul, map_add,
        Subgroup.smul_def, mul_smul, smul_sub, _root_.smul_algebraMap]
      ring) fun g hg => by
      obtain ⟨fixed, near⟩ := hx g hg g.2
      grw [← near]
      rw [← norm_div, smul_div₀', fixed, Algebra.smul_def (η g : ℚ_[p]), sub_div, sub_div, mul_div_cancel_right₀ _ hw]
  have := bound (x / w + b) (‖(V.index : K)‖⁻¹ * (δ / ‖w‖)) (by positivity) (fun g hg => by
    refine le_trans (congrArg norm ?_).le (hb ⟨g, MonoidHom.mem_ker.2 hg⟩)
    simp only [smul_add, Subgroup.mk_smul]
    ring) γ hγ
  have pos := norm_pos_iff.2 ne
  field_simp at this ⊢
  linarith

end kummer

variable [IsTopologicalGroup G] [CompactSpace G] (hT : AnabelianReciprocityLaw.DeRham.AxSenTate p) {n : ℕ} (hn : n ≠ 0)
include hT hn

theorem eq_zero_of_forall_twist (hx : ∀ g : G, cyclotomic (res p K g) ^ n • g • x = x) : x = 0 := by
  obtain ⟨A, hA, closed⟩ := hT.closedRange ⊤ n
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε hε => ?_)
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε (2 * A + 1)
  obtain ⟨P, Q, -, -, one, near⟩ := h.exists_rational (x := x) (fun g hg => by simpa [hg] using hx g) hδ
  obtain ⟨i, hi⟩ := exists_norm_coeff_eq h.isGauss P
  obtain ⟨y, hy, small⟩ := closed (P.coeff i) (δ + δ) fun σ _ => by
    obtain ⟨g, rfl⟩ := h.surjective_res σ
    calc _ = ‖(cyclotomic (res p K g) ^ n • P.map (res p K g : PadicAlgCl p →+* PadicAlgCl p) - P).coeff i‖ := by
          rw [← PadicComplex.norm_extends, coeff_sub, coeff_smul, coeff_map, UniformSpace.Completion.coe_sub,
            UniformSpace.Completion.coe_smul, AnabelianReciprocityLaw.DeRham.act_coe, zpow_natCast]
          rfl
      _ ≤ ‖aeval t Q * x - aeval t P - cyclotomic (res p K g) ^ n • g • (aeval t Q * x - aeval t P)‖ := by
          refine (norm_coeff_le h.isGauss _ i).trans_eq ?_
          rw [smul_sub, smul_sub, smul_mul', h.smul_aeval, ← mul_smul_comm, hx, sub_sub_sub_cancel_left,
            smul_aeval_eq, h.smul_t, map_sub, AlgHom.map_smul_of_tower]
      _ ≤ _ := _root_.norm_sub_le_of_le near (by
          rwa [_root_.norm_smul, h.norm_smul, norm_pow, AnabelianReciprocityLaw.DeRham.norm_cyclotomic, one_pow, one_mul])
  rw [hT.twisted ⊤ n y (by simpa) hy, sub_zero, PadicComplex.norm_extends] at small
  have := norm_sub_norm_le (aeval t Q * x) (aeval t P)
  rw [norm_mul, one] at this
  linarith

theorem twist (U : Subgroup G) [U.FiniteIndex] (hx : ∀ g ∈ U, cyclotomic (res p K g) ^ n • g • x = x) : x = 0 := by
  let := Fintype.ofFinite (G ⧸ U)
  let f (g : G) := cyclotomic (res p K g) ^ n • g • x
  have mul (g g' : G) : f (g * g') = cyclotomic (res p K g) ^ n • g • f g' := by
    simp only [f, map_mul, AnabelianReciprocityLaw.DeRham.cyclotomic_mul, mul_pow, mul_smul, smul_comm (N := ℚ_[p]) g]
  have : ∏ q : G ⧸ U, f q.out = 0 :=
    h.eq_zero_of_forall_twist hT (mul_ne_zero hn (Fintype.card_ne_zero (α := G ⧸ U))) fun g => by
      rw [Finset.smul_prod', pow_mul, ← Finset.card_univ, Finset.smul_prod]
      refine Fintype.prod_bijective _ (MulAction.bijective g) _ _ fun q => ?_
      obtain ⟨u, hu, e⟩ := exists_mul_out_eq U g q
      rw [← mul, e, mul, show f u = x from hx u hu]
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 this
  simpa [f, smul_eq_zero_iff_eq] using hq

end IsGaussAction
end MainClauses.AnabelianReciprocity.ProP.Two.Gauss
