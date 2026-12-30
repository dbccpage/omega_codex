import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.CosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
open ArtinGalois.PrincipalSeriesJacquet (cK)
variable {x : LocalCorrespondence.LF} {n : ℕ} {ϖ : x.Kˣ} {M : ℕ} {m : Fin n → ℤ}
  {C C0 : Fin n → (x.Kˣ →* ℂˣ)}

def OrderPreservedPairs (w : Equiv.Perm (Fin n)) : Fin n → Fin n → Prop := fun a b => a < b ∧ w a < w b

theorem sh_Qw (w : Equiv.Perm (Fin n)) : IsTransitiveUpperPositions (OrderPreservedPairs w) :=
  ⟨fun _ _ h => h.1, fun _ _ _ h h' => ⟨lt_trans h.1 h'.1, lt_trans h.2 h'.2⟩⟩

theorem Pm_mul_dg_mul_inv (w : Equiv.Perm (Fin n)) (d : Fin n → x.Kˣ) :
    PermutationMatrix₃ w * dg d * (PermutationMatrix₃ w)⁻¹ = dg (fun i => d (w.symm i)) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [permutationMatrix_conj_apply, diagonalGL_val₆, diagonalGL_val₆, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem chi_Pdg (w : Equiv.Perm (Fin n)) (d : Fin n → x.Kˣ) :
    chi C (PermutationMatrix₃ w * dg d * (PermutationMatrix₃ w)⁻¹) = ∏ i, ((C (w i) (d i) : ℂ) * (‖(d i : x.K)‖ : ℂ) ^ rho (w i)) := by
  rw [Pm_mul_dg_mul_inv, chi, normalisedDiagonalCharacter, ← Equiv.prod_comp w]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [diagonalGL_val₆, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, cK_coe_units]

theorem perm_eq_of_mk_Pm_eq (hM : 1 ≤ M) {w w' : Equiv.Perm (Fin n)}
    (h : Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w, Pm_mem_Kc_zero w⟩ = Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w', Pm_mem_Kc_zero w'⟩) : w = w' := by
  obtain ⟨b, hb, u, hu, e⟩ := Quotient.exact h
  have hb' : (PermutationMatrix₃ w' : GL (Fin n) x.K)⁻¹ * b * PermutationMatrix₃ w ∈ PrincipalCongruenceSubgroup₈ M := by
    rw [show (PermutationMatrix₃ w' : GL (Fin n) x.K)⁻¹ * b * PermutationMatrix₃ w = (PermutationMatrix₃ w')⁻¹ * (b * PermutationMatrix₃ w * u) * u⁻¹ by group,
      ← show PermutationMatrix₃ w' = b * PermutationMatrix₃ w * u from e, inv_mul_cancel, one_mul]
    exact inv_mem hu
  have hle : ∀ a, w' a ≤ w a := fun a => by
    by_contra hlt
    have h1 := hb'.2.2 a a
    rw [Matrix.sub_apply, mul_permutationMatrix_apply, Pm_inv_mul_apply₂, BorelSubgroup₂.zero hb (not_le.1 hlt), Matrix.one_apply_eq, zero_sub,
      Valuation.map_neg, map_one] at h1
    exact absurd h1 (not_le.2 (ee_lt_one_of_pos (by omega)))
  refine Equiv.ext fun a => ?_
  have hs : ∑ a, (w' a).val = ∑ a, (w a).val :=
    (Equiv.sum_comp w' (fun a : Fin n => (a : ℕ))).trans (Equiv.sum_comp w (fun a : Fin n => (a : ℕ))).symm
  exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (f := fun a => (w' a).val) (g := fun a => (w a).val) fun a _ => hle a).1 hs a (Finset.mem_univ a)).symm

theorem rp_mk_Pm (hM : 1 ≤ M) (w : Equiv.Perm (Fin n)) :
    rp (Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w, Pm_mem_Kc_zero w⟩) = PermutationMatrix₃ w := by
  have h : ∃ w' : Equiv.Perm (Fin n), Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w', Pm_mem_Kc_zero w'⟩ =
      Quotient.mk (omS x n M) ⟨PermutationMatrix₃ w, Pm_mem_Kc_zero w⟩ := ⟨w, rfl⟩
  rw [rp, dif_pos h, perm_eq_of_mk_Pm_eq hM h.choose_spec]

theorem phi_q (hu : RamanujanSelberg.Unif x.v ϖ) (hM : 1 ≤ M) (hC : Triv C M) (hm : StrictAnti m) (w : Equiv.Perm (Fin n))
    {q : GL (Fin n) x.K} (hq : q ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0) :
    phi C M (PermutationMatrix₃ w) (PermutationMatrix₃ w * q * tt ϖ m) =
      if ∃ a ∈ ShiftedLevelSubgroup (OrderPreservedPairs w) (sh_Qw w) M 0, a⁻¹ * q ∈ ShiftedLevelSubgroup (up n) (up_sh n) M m then
        chi C (PermutationMatrix₃ w * tt ϖ m * (PermutationMatrix₃ w)⁻¹) else 0 := by
  have hP : (PermutationMatrix₃ w : GL (Fin n) x.K) ∈ PrincipalCongruenceSubgroup₈ 0 := Pm_mem_Kc_zero w
  have hb : ∀ {a : GL (Fin n) x.K}, a ∈ ShiftedLevelSubgroup (OrderPreservedPairs w) (sh_Qw w) M 0 → PermutationMatrix₃ w * a * (PermutationMatrix₃ w)⁻¹ ∈ BorelSubgroup₂ ∧
      chi C (PermutationMatrix₃ w * a * (PermutationMatrix₃ w)⁻¹) = 1 := by
    intro a ha
    have ha' : HasShiftedLevelShape (OrderPreservedPairs w) M 0 a.val := ha
    refine ⟨fun i j (h : j < i) => ?_, chi_one hM hC (conj_mem_Kc hP (shapeSubgroup_le_principalCongruenceSubgroup _ M ha))⟩
    rw [permutationMatrix_conj_apply, ha'.2.1 _ _ (fun e => (ne_of_lt h) (w.symm.injective e.symm)) fun hq => ?_]
    have := hq.2
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact lt_asymm h this
  have hval : ∀ {a c : GL (Fin n) x.K}, a ∈ ShiftedLevelSubgroup (OrderPreservedPairs w) (sh_Qw w) M 0 → q = a * c →
      phi C M (PermutationMatrix₃ w) (PermutationMatrix₃ w * q * tt ϖ m) =
        chi C (PermutationMatrix₃ w * tt ϖ m * (PermutationMatrix₃ w)⁻¹) * phi C M (PermutationMatrix₃ w) (PermutationMatrix₃ w * ((tt ϖ m)⁻¹ * c * tt ϖ m)) := by
    intro a c ha e
    have hB2 : PermutationMatrix₃ w * tt ϖ m * (PermutationMatrix₃ w)⁻¹ ∈ BorelSubgroup₂ := by rw [tt, Pm_mul_dg_mul_inv]; exact dg_mem_Bor _
    have h := phi_mem hM hC hP _ (mul_mem (hb ha).1 hB2) (PermutationMatrix₃ w * ((tt ϖ m)⁻¹ * c * tt ϖ m)) 1 (one_mem _)
    rw [chi_mul C (hb ha).1 hB2, (hb ha).2, one_mul, mul_one] at h
    rw [← h, e]; congr 1; group
  split_ifs with h
  · obtain ⟨a, ha, hc⟩ := h
    rw [hval ha (mul_inv_cancel_left a q).symm,
      phi_eq hM hC hP (one_mem _) (Gt_conj hu hM hc) (by rw [one_mul]), chi_id, mul_one]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ a b : Fin n, m a - m b ≤ T :=
    ⟨(Finset.univ : Finset (Fin n × Fin n)).sup fun p => (m p.1 - m p.2).toNat, fun a b => by
      have := Finset.le_sup (f := fun p : Fin n × Fin n => (m p.1 - m p.2).toNat) (Finset.mem_univ (a, b))
      simp only at this; omega⟩
  obtain ⟨a, ha, -, hsmall⟩ := clear (sh_Qw w) hM (shapeSubgroup_le_principalCongruenceSubgroup _ M hq) T
  set c := a⁻¹ * q with hc
  rw [hval ha (mul_inv_cancel_left a q).symm, ← hc, phi_zero, mul_zero]
  rintro ⟨β, hβ, u, hu', e⟩
  have hcU : c ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0 := mul_mem (inv_mem (show a ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0 from
    HasShiftedLevelShape.mono (show HasShiftedLevelShape (OrderPreservedPairs w) M 0 a.val from ha) (up_sh n) fun _ _ h => h.1)) hq
  have hcS : HasShiftedLevelShape (up n) M 0 c.val := hcU
  set c' := (tt ϖ m)⁻¹ * c * tt ϖ m with hc'
  have hL := lowerL hM (L := PermutationMatrix₃ w * c' * (PermutationMatrix₃ w)⁻¹) (β := β⁻¹) (k := PermutationMatrix₃ w * u * (PermutationMatrix₃ w)⁻¹)
    (fun p => by rw [permutationMatrix_conj_apply, hc', conj_diag]; exact hcS.1 _) (fun p r hpr => ?_) (inv_mem hβ) (conj_mem_Kc hP hu')
    (by rw [e]; group)
  · apply h
    refine ⟨a, ha, hcS.1, hcS.2.1, fun p r hpr => ?_⟩
    have h1 := hL (w p) (w r)
    rw [Matrix.sub_apply, permutationMatrix_conj_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.one_apply_ne (w.injective.ne (ne_of_lt hpr)), sub_zero, hc', v_conj hu] at h1
    have h2 := mul_le_mul' (le_refl (ee (m p - m r))) h1
    rw [← mul_assoc, valuationPower_mul, valuationPower_mul, show m p - m r + (m r - m p) = 0 by omega, valuationPower_zero, one_mul] at h2
    exact h2.trans (valuationPower_le_iff.2 (by omega))
  · rw [permutationMatrix_conj_apply, hc', v_conj hu]
    have hpq : w (w.symm p) < w (w.symm r) := by simpa using hpr
    rcases lt_trichotomy (w.symm p) (w.symm r) with hlt | heq | hgt
    · refine (mul_le_mul' le_rfl (hsmall _ _ ⟨hlt, hpq⟩)).trans ?_
      rw [valuationPower_mul, valuationPower_le_iff]; have := hT (w.symm p) (w.symm r); omega
    · exact absurd (w.symm.injective heq) (ne_of_lt hpr)
    · rw [hcS.2.1 _ _ (ne_of_gt hgt) (fun h => lt_asymm h hgt), map_zero, mul_zero]; exact zero_le'

theorem count_q (hu : RamanujanSelberg.Unif x.v ϖ) (hm : StrictAnti m) (w : Equiv.Perm (Fin n)) [Fintype (UnipotentClasses x n M m)] :
    (Finset.univ.filter fun q : UnipotentClasses x n M m =>
      ∃ a ∈ ShiftedLevelSubgroup (OrderPreservedPairs w) (sh_Qw w) M 0, a⁻¹ * q.out.1 ∈ ShiftedLevelSubgroup (up n) (up_sh n) M m).card =
      ∏ p : {p : Fin n × Fin n // OrderPreservedPairs w p.1 p.2}, x.q ^ (m p.1.1 - m p.1.2).toNat := by
  rw [← shapeSubgroup_relIndex hu (sh_Qw w) hm (M := M), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let H := ShiftedLevelSubgroup (x := x) (up n) (up_sh n) M 0
  let A := ShiftedLevelSubgroup (x := x) (OrderPreservedPairs w) (sh_Qw w) M 0
  have hAH : A ≤ H := fun g hg => HasShiftedLevelShape.mono hg (up_sh n) fun _ _ h => h.1
  have hint : ∀ g ∈ A, (g ∈ ShiftedLevelSubgroup (x := x) (up n) (up_sh n) M m ↔ g ∈ ShiftedLevelSubgroup (x := x) (OrderPreservedPairs w) (sh_Qw w) M m) := by
    intro g hg
    have hg' : HasShiftedLevelShape (OrderPreservedPairs w) M 0 g.val := hg
    exact ⟨fun h => ⟨hg'.1, hg'.2.1, fun a b hq => (show HasShiftedLevelShape (up n) M m g.val from h).2.2 a b hq.1⟩,
      fun h => HasShiftedLevelShape.mono (show HasShiftedLevelShape (OrderPreservedPairs w) M m g.val from h) (up_sh n) fun _ _ h => h.1⟩
  let f : A ⧸ (ShiftedLevelSubgroup (x := x) (OrderPreservedPairs w) (sh_Qw w) M m).subgroupOf A → UnipotentClasses x n M m :=
    Quotient.lift (fun a => QuotientGroup.mk ⟨a.1, hAH a.2⟩) fun a b h => QuotientGroup.eq.2
      (Subgroup.mem_subgroupOf.2 ((hint _ (a⁻¹ * b).2).2 (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h))))
  show _ = Nat.card (A ⧸ (ShiftedLevelSubgroup (x := x) (OrderPreservedPairs w) (sh_Qw w) M m).subgroupOf A)
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun z => ⟨f z, ?_⟩) ⟨?_, ?_⟩)
  · induction z using QuotientGroup.induction_on with | H a =>
      refine ⟨a.1, a.2, ?_⟩
      exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (f (QuotientGroup.mk a))).symm)
  · intro z z' h
    induction z using QuotientGroup.induction_on with | H a =>
      induction z' using QuotientGroup.induction_on with | H b =>
        refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ((hint _ (a⁻¹ * b).2).1 ?_))
        exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (ShiftedLevelSubgroup (up n) (up_sh n) M m).subgroupOf H)
          (a := ⟨a.1, hAH a.2⟩) (b := ⟨b.1, hAH b.2⟩)).1 (congrArg Subtype.val h))
  · rintro ⟨q, a, ha, hq⟩
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, Subtype.ext ?_⟩
    show QuotientGroup.mk _ = q
    rw [← QuotientGroup.out_eq' q]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hq)

end ArtinGaloisProofs.loctrin
