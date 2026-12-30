import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.ClassCount
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ} {ϖ : x.Kˣ} {M : ℕ} {hM : 1 ≤ M} {m : Fin n → ℤ}
  {C C0 : Fin n → (x.Kˣ →* ℂˣ)}

variable (x) in
def qp (z : ℂ) : ℂ := Complex.exp (Complex.log (x.q : ℂ) * z)

theorem residueCardPow_add₂ (a b : ℂ) : qp x (a + b) = qp x a * qp x b := by rw [qp, mul_add, Complex.exp_add]; rfl

theorem qp_sum_eq_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) : qp x (∑ i ∈ s, f i) = ∏ i ∈ s, qp x (f i) := by
  rw [qp, Finset.mul_sum, Complex.exp_sum]; rfl

theorem residueCardPow_natCast (k : ℕ) : ((x.q ^ k : ℕ) : ℂ) = qp x k := by
  have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ArtinGaloisProofs.f42.q_pos (x := x)).ne'
  rw [qp, mul_comm, Complex.exp_nat_mul, Complex.exp_log hq, Nat.cast_pow]

theorem norm_uniformizer_zpow_cpow (hu : RamanujanSelberg.Unif x.v ϖ) (k : ℤ) (r : ℂ) :
    (‖((ϖ ^ k : x.Kˣ) : x.K)‖ : ℂ) ^ r = qp x (-(k : ℂ) * r) := by
  have hq : (0 : ℝ) < x.q := lt_trans one_pos (ArtinGaloisProofs.l4.q_gt x)
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.l4.norm_unif ϖ hu, ← _root_.zpow_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (zpow_ne_zero _ hq.ne')),
    ← Complex.ofReal_log (zpow_nonneg hq.le _), Real.log_zpow, qp, Complex.ofReal_mul, Complex.ofReal_log hq.le]
  push_cast
  ring_nf

def gap (m : Fin n → ℤ) : ℂ := ∑ a, ∑ b, if a < b then ((m a : ℂ) - m b) else 0

theorem count_above (a : Fin n) :
    (∑ b : Fin n, ((if a < b then (1 : ℂ) else 0) - if b < a then 1 else 0)) = 2 * rho a := by
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    show (Finset.univ.filter fun b => a < b) = Finset.Ioi a by ext; simp,
    show (Finset.univ.filter fun b => b < a) = Finset.Iio a by ext; simp, Fin.card_Ioi, Fin.card_Iio, rho]
  have hlt := a.isLt
  rw [Nat.cast_sub (show a.val ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
  push_cast; ring

theorem gap_eq (w : Equiv.Perm (Fin n)) :
    (∑ a, ∑ b, if OrderPreservedPairs w a b then ((m a : ℂ) - m b) else 0) - ∑ a, (m a : ℂ) * rho (w a) = gap m / 2 := by
  set X := ∑ a, ∑ b, if b < a ∧ w a < w b then ((m a : ℂ) - m b) else 0 with hX
  have h1 : 2 * ∑ a, (m a : ℂ) * rho (w a) = (∑ a, ∑ b, if OrderPreservedPairs w a b then ((m a : ℂ) - m b) else 0) + X := by
    have e1 : 2 * ∑ a, (m a : ℂ) * rho (w a) = ∑ a, ∑ b, if w a < w b then ((m a : ℂ) - m b) else 0 := by
      have e2 : ∀ a, 2 * ((m a : ℂ) * rho (w a)) =
          (∑ b, if w a < w b then (m a : ℂ) else 0) - ∑ b, if w b < w a then (m a : ℂ) else 0 := fun a => by
        rw [mul_left_comm, ← count_above, ← Equiv.sum_comp w, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
      rw [Finset.mul_sum]
      simp only [e2, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun a b => if w b < w a then (m a : ℂ) else 0), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [e1, hX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp [OrderPreservedPairs, h, not_lt.2 h.le]
    · subst h; simp [OrderPreservedPairs]
    · simp [OrderPreservedPairs, h, not_lt.2 h.le]
  have h2 : gap m = (∑ a, ∑ b, if OrderPreservedPairs w a b then ((m a : ℂ) - m b) else 0) - X := by
    rw [hX, Finset.sum_comm (f := fun a b => if b < a ∧ w a < w b then ((m a : ℂ) - m b) else 0), gap,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a < b
    · rcases lt_trichotomy (w a) (w b) with h' | h' | h'
      · simp [OrderPreservedPairs, h, h', not_lt.2 h'.le]
      · exact absurd (w.injective h') (ne_of_lt h)
      · simp [OrderPreservedPairs, h, h', not_lt.2 h'.le]
    · simp [OrderPreservedPairs, h]
  rw [h2]
  linear_combination (-1 / 2 : ℂ) * h1

variable [Fintype (FixedVectorBasisIndex x n M)] [Fintype (TorusClasses x n M hM)] [Fintype (UnipotentClasses x n M m)]

theorem trace_main (hu : RamanujanSelberg.Unif x.v ϖ) (hC : Triv C M) (hC0 : Triv C0 M) (hm : StrictAnti m)
    (T : Module.End ℂ (PrincipalSeriesFixedVectors C M))
    (hT : ∀ f : PrincipalSeriesFixedVectors C M, ∀ y, (T f).1 y = ∑ g ∈ CosetRepresentativeSet hM ϖ m, cx ϖ C0 M m g * f.1 (y * g)) :
    LinearMap.trace ℂ (PrincipalSeriesFixedVectors C M) T = (Fintype.card (TorusClasses x n M hM) : ℂ) * qp x (gap m / 2) *
      ∑ w : Equiv.Perm (Fin n) with (∀ i (z : x.Kˣ), Valued.v (z : x.K) = 1 → C (w i) z = C0 i z),
        ∏ i, ((C (w i) ϖ : ℂ)) ^ m i := by
  rw [trace_Wf hM hC _ _ T hT]
  let ω : Equiv.Perm (Fin n) → FixedVectorBasisIndex x n M := fun w => Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w, Pm_mem_Kc_zero w⟩
  have hω : Function.Injective ω := fun w w' h => perm_eq_of_mk_Pm_eq hM h
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ω)), Finset.sum_image fun w _ w' _ h => hω h]
  swap
  · intro o _ ho
    rw [sum_Rset_eq_sum_sum hu]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun q _ => ?_
    rw [phi_zero, mul_zero]
    rintro ⟨b, hb, u, hu', e⟩
    apply ho
    obtain ⟨w, b', hb', v, hv, e'⟩ := flag hM hm.injective (e := fun i => d.out.1 i * ϖ ^ m i)
      (fun i => by rw [Units.val_mul, map_mul, d.out.2 i, one_mul, valuation_uniformizer_zpow₃ hu]) (rp_mem_Kc_zero o)
      (u1 := dg d.out.1 * q.out.1 * (dg d.out.1)⁻¹) (u := u) (β := b)
      (shapeSubgroup_le_principalCongruenceSubgroup _ M (dg_conj_mem_Hs _ d.out.2 q.out.2)) hu' hb (by
        rw [← e, rep]
        have : dg (fun i => d.out.1 i * ϖ ^ m i) = dg d.out.1 * tt ϖ m := Units.ext (by simp [tt, diagonalGL_val₆])
        rw [this]; group)
    refine Finset.mem_image.2 ⟨w, Finset.mem_univ _, ?_⟩
    rw [← mk_doubleCosetRep o]
    exact Quotient.sound ⟨b', hb', v, hv, e'⟩
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [ω, rp_mk_Pm hM]
  rw [sum_Rset_eq_sum_sum hu]
  let ψ0 : T0 x n →* ℂ :=
    { toFun := fun d => ∏ i, ((C (w i) (d.1 i) * (C0 i (d.1 i))⁻¹ : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun d e => by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
        rw [Subgroup.coe_mul, Pi.mul_apply, map_mul, map_mul, ← Units.val_mul]; congr 1
        rw [_root_.mul_inv_rev]; ac_rfl }
  let ψ : TorusClasses x n M hM →* ℂ := QuotientGroup.lift _ ψ0 fun d hd => by
    show (∏ i, ((C (w i) (d.1 i) * (C0 i (d.1 i))⁻¹ : ℂˣ) : ℂ)) = 1
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hC _ _ (Subgroup.mem_subgroupOf.1 hd i), hC0 _ _ (Subgroup.mem_subgroupOf.1 hd i), inv_one, mul_one, Units.val_one]
  set V := chi C (PermutationMatrix₃ w * tt ϖ m * (PermutationMatrix₃ w)⁻¹) with hV
  let P := fun q : UnipotentClasses x n M m => ∃ a ∈ ShiftedLevelSubgroup (OrderPreservedPairs w) (sh_Qw w) M 0, a⁻¹ * q.out.1 ∈ ShiftedLevelSubgroup (up n) (up_sh n) M m
  have hterm : ∀ d q, cx ϖ C0 M m (rep ϖ m (d, q)) * phi C M (PermutationMatrix₃ w) (PermutationMatrix₃ w * rep ϖ m (d, q)) =
      ψ d * if P q then V else 0 := by
    intro d q
    have hB : PermutationMatrix₃ w * dg d.out.1 * (PermutationMatrix₃ w)⁻¹ ∈ BorelSubgroup₂ := by rw [Pm_mul_dg_mul_inv]; exact dg_mem_Bor _
    have h := phi_mem hM hC (Pm_mem_Kc_zero w) _ hB (PermutationMatrix₃ w * q.out.1 * tt ϖ m) 1 (one_mem _)
    rw [mul_one, phi_q hu hM hC hm w q.out.2] at h
    have e : PermutationMatrix₃ w * rep ϖ m (d, q) = PermutationMatrix₃ w * dg d.out.1 * (PermutationMatrix₃ w)⁻¹ * (PermutationMatrix₃ w * q.out.1 * tt ϖ m) := by
      rw [rep]; group
    rw [e, h, coeff_rep_eq_prod_inv hu hC0, chi_Pdg, ← mul_assoc, ← Finset.prod_mul_distrib,
      show ψ d = ψ0 d.out from (congrArg ψ (QuotientGroup.out_eq' d)).symm.trans (QuotientGroup.lift_mk _ _ _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_one_of_v (d.out.2 i), Complex.ofReal_one, Complex.one_cpow, mul_one, Units.val_mul, mul_comm]
  simp only [hterm, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_hom_units]
  have hψ : ψ = 1 ↔ ∀ i (z : x.Kˣ), Valued.v (z : x.K) = 1 → C (w i) z = C0 i z := by
    constructor
    · intro h i z hz
      let d : T0 x n := ⟨Function.update 1 i z, fun j => by by_cases hj : j = i <;> simp [hj, hz]⟩
      have h1 : ψ0 d = 1 := DFunLike.congr_fun h (QuotientGroup.mk d)
      simp only [ψ0, MonoidHom.coe_mk, OneHom.coe_mk, d] at h1
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Function.update_self] at h1
      exact mul_inv_eq_one.1 (Units.ext h1)
    · intro h
      refine MonoidHom.ext fun d => ?_
      induction d using QuotientGroup.induction_on with | H d =>
        show (∏ i, ((C (w i) (d.1 i) * (C0 i (d.1 i))⁻¹ : ℂˣ) : ℂ)) = 1
        exact Finset.prod_eq_one fun i _ => by rw [h i _ (d.2 i), mul_inv_cancel, Units.val_one]
  rw [if_congr hψ rfl rfl]
  split_ifs with hw
  swap
  · simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, count_q hu hm w, hV, tt, chi_Pdg,
    Nat.cast_prod]
  simp only [residueCardPow_natCast, norm_uniformizer_zpow_cpow hu, Finset.prod_mul_distrib, ← qp_sum_eq_prod]
  have hpow : ∀ i, ((C (w i) (ϖ ^ m i) : ℂˣ) : ℂ) = (C (w i) ϖ : ℂ) ^ m i := fun i => by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  simp only [hpow]
  rw [← gap_eq w, sub_eq_add_neg, residueCardPow_add₂]
  have e1 : ∀ p : {p : Fin n × Fin n // OrderPreservedPairs w p.1 p.2}, (((m p.1.1 - m p.1.2).toNat : ℕ) : ℂ) =
      (m p.1.1 : ℂ) - m p.1.2 := fun p => by
    have := hm p.2.1
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
  have e2 : (∑ p : {p : Fin n × Fin n // OrderPreservedPairs w p.1 p.2}, ((m p.1.1 : ℂ) - m p.1.2)) =
      ∑ a, ∑ b, if OrderPreservedPairs w a b then ((m a : ℂ) - m b) else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter,
      Finset.sum_subtype (p := fun p : Fin n × Fin n => OrderPreservedPairs w p.1 p.2) _ (by simp) fun p => (m p.1 : ℂ) - m p.2]
  simp only [e1, e2, neg_mul, Finset.sum_neg_distrib]
  ring

end ArtinGaloisProofs.loctrin
