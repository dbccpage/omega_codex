import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.ShearsWithMultiplicity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q Setup PeriodBoundGradedLattices.Arena HeightLimitLattices.Ca Tower.Sight
namespace Ca
variable {K : IntermediateField ℚ ℂ} {nn : ℕ} {Δ : Cusped K nn} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier nn j} {s : ℕ}
section
variable {E : Low Cr s} {Pl : Plain E.S}
theorem extend_top_apply_spare_row {F : Type} [_root_.Zero F] (w : Idx nn j → F) (k) : Function.extend Cr.top w 0 (Cr.sp k) = 0 :=
  Function.extend_apply' _ _ _ fun ⟨x, e⟩ => (Cr.top_co x).2 ⟨k, e.symm⟩
theorem update_extend_top_eq_self {F : Type} [_root_.Zero F] (w : Idx nn j → F) (k) :
    Function.update (Function.extend Cr.top w 0) (Cr.sp k) 0 = Function.extend Cr.top w 0 :=
  Function.update_eq_self_iff.2 (extend_top_apply_spare_row w k).symm
theorem spare_row_ne {a b : Fin 3} (h : a ≠ b) : Cr.sp a ≠ Cr.sp b := Cr.sp.injective.ne h

theorem nu_dvd (E : Low Cr s) (i r) : E.D.ν i r ∣ E.S.N i := ((E.D.num i).2.2.2 r).1
theorem mem_R₁ {r} : r ∈ E.D.R₁ ↔ r ≠ Cr.sp 1 ∧ r ≠ Cr.sp 2 := by rw [E.R₁]; rfl
theorem out_R₁ {r} (h : r ∉ E.D.R₁) : Cr.lv r = 0 ∧ r ≠ Cr.sp 0 ∧ r ∈ Set.range Cr.sp := by
  rw [mem_R₁, not_and_or, not_not, not_not] at h
  rcases h with rfl | rfl <;> exact ⟨Cr.level_sp_eq_zero _, spare_row_ne (by decide), _, rfl⟩
theorem sum_abs (i : Cr.ι) (b : Fin nn → ℤ) {x : ℤ} (h : ∀ l, |b l| ≤ x) (r r') :
    |(∑ l, b l • Cr.A i l) r r'| ≤ (nn : ℕ) * x := by
  obtain ⟨k, hk⟩ := Cr.supp i
  rw [Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ x fun l _ => ?_).trans (by simp))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hk l r r').1).trans (h l)
theorem sum_ne (i : Cr.ι) (b : Fin nn → ℤ) {r r'} (h : (∑ l, b l • Cr.A i l) r r' ≠ 0) : ∃ l, Cr.A i l r r' ≠ 0 := by
  by_contra! n
  exact h (by simp only [Matrix.sum_apply, Matrix.smul_apply, n, _root_.smul_zero, Finset.sum_const_zero])


theorem sq0 (i : Cr.ι) (b b' : Fin nn → ℤ) : (∑ l, b l • Cr.A i l) * ∑ l, b' l • Cr.A i l = 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Cr.sq, _root_.smul_zero, Finset.sum_const_zero]
def sh (E : Low Cr s) (i : Cr.ι) (b : Fin nn → ℤ) : E.S.IntegralAffineSequences := fun n => letterShear Cr (E.S.C n) i b
theorem pol_const {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] (S : Setup R Kd) {ι : Type} [Fintype ι] (x : ι → ℤ) :
    S.Pol fun _ a => x a := pol_of_le _ (∑ a, (x a).natAbs) fun n a => by
  have h : (x a).natAbs ≤ ∑ a, (x a).natAbs := Finset.single_le_sum (f := fun a => (x a).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))
theorem sh_mem (i) (b : Fin nn → ℤ) : sh E i b ∈ E.S.BoundedTranslationShearSubgroup := by
  obtain ⟨k, hk⟩ := Cr.supp i
  refine nilpotent_mem_elementary _ {r | Cr.lv r = k + 1} (fun _ => sq0 i b b) (pol_const _ _) fun n r r' e => ?_
  obtain ⟨l, hl⟩ := sum_ne i _ e
  obtain ⟨-, -, a, b, -⟩ := (hk l r r').2 hl
  exact ⟨a, fun (e : Cr.lv r' = k + 1) => by omega⟩
theorem sh_add' (i) (b b' : Fin nn → ℤ) : sh E i (b + b') = sh E i b * sh E i b' := funext fun n => Units.ext (Aff.ext (by
  change 1 + ∑ l, (b + b') l • Cr.A i l = (1 + ∑ l, b l • Cr.A i l) * (1 + ∑ l, b' l • Cr.A i l)
  have := sq0 i b b'
  simp only [Pi.add_apply, _root_.add_smul, Finset.sum_add_distrib, Matrix.add_mul, Matrix.mul_add, this, Matrix.one_mul,
    Matrix.mul_one, add_zero, add_assoc]) (by
  change 0 = (1 + ∑ l, b l • Cr.A i l) * (0 : Matrix _ _ ℤ) + 0
  simp))
theorem sh_span (H : Subgroup E.S.IntegralAffineSequences) (i) {T : Set (Fin nn → ℤ)} (e : Submodule.span ℤ T = ⊤) (h : ∀ b ∈ T, sh E i b ∈ H) (b) :
    sh E i b ∈ H := by
  let f : (Fin nn → ℤ) →+ Additive E.S.IntegralAffineSequences := AddMonoidHom.mk' (fun b => Additive.ofMul (sh E i b)) (sh_add' i)
  have : Submodule.span ℤ T ≤ AddSubgroup.toIntSubmodule ((Subgroup.toAddSubgroup H).comap f) := Submodule.span_le.2 h
  exact this (e ▸ Submodule.mem_top)

theorem tr1_mem (E : Low Cr s) (r k a) : trc (S := E.S) (fun _ => Pi.single r 1) k a ∈ E.S.BoundedTranslationShearSubgroup :=
  translation_mem_of_abs_le _ k a (single_le r (fun _ => 1) one_le_N)

theorem fix_tr (Kl : KapLaws Pl) (r₀ k a) (h : ∀ n, E.S.M n k ≤ E.D.ν n r₀) :
    Pl.m (dg (trc (fun _ => Pi.single r₀ 1) k a)) (trc (fun _ => Pi.single r₀ 1) k a) (Pl.pt E.D.κ) = Pl.pt E.D.κ := by
  classical
  refine Kl.fix _ _ 2 _ (tr1_mem E _ _ _) (nu_dvd E) (.of_forall fun n h' hh r hr => ?_)
  have key : h'.1.a = 1 ∧ ∀ x, |h'.1.b r x| = |vecMulVec (Pi.single r₀ (1 : ℤ)) (Pi.single (E.S.cl k a n) 1) r x| := by
    rcases hh with rfl | rfl
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => abs_neg _⟩
  rw [key.1]
  refine ⟨fun r' h₁ => Matrix.one_apply_ne (by rintro rfl; exact h₁ hr), ?_⟩
  rw [one_sum, Nat.cast_two, two_mul, add_le_add_iff_left, Finset.sum_eq_single (E.S.cl k a n)
    (fun x _ e => by rw [key.2, vecMulVec_apply, Pi.single_eq_of_ne e]; simp) (by simp), key.2, vecMulVec_apply,
    Pi.single_eq_same, Pi.single_apply]
  split_ifs with e
  · subst e; simpa [Setup.cl] using h n
  · simp

theorem one_dvd' (n r) : (1 : ℕ → Cr.R → ℕ) n r ∣ E.S.N n := one_dvd _

theorem gen_mem (H : Subgroup E.S.IntegralAffineSequences) (h₁ : ∀ i a, sh E i a ∈ H)
    (h₂ : ∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ n, E.S.M n k ≤ E.D.ν n r) → trc (fun _ => Pi.single r 1) k a ∈ H)
    (k a) (l : ℕ) : ∀ r, Cr.lv r = l → r ≠ Cr.sp 0 → (∀ n, E.S.M n k * E.l ^ (Cr.lv r + Cr.co r) = E.S.N n) → ∀ c ≤ l,
      trc (fun n => Pi.single r ((E.l : ℤ) ^ c)) k a ∈ H := by
  induction l with
  | zero =>
    intro r e e₀ hM c hc
    obtain rfl := Nat.le_zero.1 hc
    refine h₂ r k a e e₀ fun n => le_of_eq ?_
    have e₁ := ((E.num n).2 r).1 e₀
    exact mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ NeZero.ne (E.S.N n))) (by rw [e₁, ← hM n, e, zero_add])
  | succ l ih =>
    intro r e e₀ hM c hc
    obtain ⟨i, α, r', hA⟩ := (Cr.gen r).resolve_left (by omega)
    obtain ⟨q, hq⟩ := Cr.supp i
    obtain ⟨-, a₂, a₃, a₄, a₅⟩ := (hq α r r').2 (by
      have := congrFun hA r
      rw [mulVec_single_one, Matrix.col_apply, Pi.single_eq_same] at this
      rw [this]; exact one_ne_zero)
    have t := ih r' (by omega) (fun e => a₂ ⟨0, e.symm⟩) (fun n => by
      rw [← hM n]; congr 2; omega) (c - 1) (by omega)
    have u := h₁ i (frequencyVector E.l (α, decide (c ≠ 0)))
    convert mul_mem (mul_mem (mul_mem u t) (inv_mem u)) (inv_mem t) using 1
    funext n
    refine Eq.trans ?_ (comm_tr _ (sq0 i _ _) _).symm
    rw [mul_vecMulVec, Finset.sum_eq_single α (fun b _ hb => by simp [frequencyVector, hb]) (by simp), smul_mulVec]
    have : ∀ z : ℤ, Cr.A i α *ᵥ Pi.single r' z = Pi.single r z := fun z => by
      have := congrArg (z • ·) hA
      simpa only [← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using this
    rw [this, ← Pi.single_smul]
    unfold trc
    congr 3
    cases c <;> simp [frequencyVector, pow_succ']

open Classical in
def bb (E : Low Cr s) (a : ℕ) : ∀ n, Matrix Cr.R (E.S.C n) ℤ := ∑ r ∈ Finset.univ.erase (Cr.sp 0),
  ∑ c ∈ Finset.range (Cr.lv r + 1), fun n => vecMulVec (Pi.single r ((E.l : ℤ) ^ c)) (Pi.single (E.S.cl (E.k r c) a n) 1)

theorem translation_mem_of_shears_mem (H : Subgroup E.S.IntegralAffineSequences) (h₁ : ∀ i a, sh E i a ∈ H)
    (h₂ : ∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ n, E.S.M n k ≤ E.D.ν n r) → trc (fun _ => Pi.single r 1) k a ∈ H) (a) :
    (fun n => Aff.tr (bb E a n)) ∈ H := by
  let p : (∀ n, Matrix Cr.R (E.S.C n) ℤ) → Prop := fun b => (fun n => Aff.tr (b n)) ∈ H
  have add : ∀ b b', p b → p b' → p (b + b') := fun b b' x y => by
    have := mul_mem x y
    rwa [show ((fun n => Aff.tr (b n)) * fun n => Aff.tr (b' n) : E.S.IntegralAffineSequences) = fun n => Aff.tr ((b + b') n) from
      funext fun n => (tr_add _ _).symm] at this
  have zero : p 0 := one_mem H
  refine Finset.sum_induction _ p add zero fun r hr => Finset.sum_induction _ p add zero fun c hc => ?_
  have hc' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  exact gen_mem H h₁ h₂ _ a _ r rfl (Finset.ne_of_mem_erase hr) (fun n => (((E.num n).2 r).2 c hc').2) c hc'

theorem dotProduct_eq_digit_expansion (a n r) (ξ : E.S.C n → ℤ) : bb E a n r ⬝ᵥ ξ = if r = Cr.sp 0 then 0 else
    ∑ c ∈ Finset.range (Cr.lv r + 1), (E.l : ℤ) ^ c * ξ (E.S.cl (E.k r c) a n) := by
  classical
  change (bb E a n *ᵥ ξ) r = _
  simp only [bb, Finset.sum_apply, sum_mulVec, vecMulVec_mulVec, single_one_dotProduct, Pi.smul_apply, Pi.single_apply]
  split_ifs with e
  · exact Finset.sum_eq_zero fun r' hr => Finset.sum_eq_zero fun c _ => by
      rw [if_neg (e ▸ (Finset.ne_of_mem_erase hr).symm)]; simp
  · rw [Finset.sum_eq_single r (fun r' _ hr => Finset.sum_eq_zero fun c _ => by rw [if_neg hr.symm]; simp)
      (fun h => absurd (by simpa using e) h)]
    simp


theorem mu_eq (n r) : (if r = Cr.sp 0 then 1 else E.S.M n (E.k r 0) * E.l ^ Cr.lv r) = E.D.ν n r := by
  split_ifs with e
  · rw [e, (E.num n).1]
  have e₁ := ((E.num n).2 r).1 e
  exact mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ NeZero.ne (E.S.N n)))
    (by rw [e₁, ← (((E.num n).2 r).2 0 (Nat.zero_le _)).2]; ring)

variable {A : Arith} {Ar : Arena A E.S} {V : Ar.Sight} {Lk : Ar.Lk V} (Ls : SubLaws Lk)
include Ls
theorem both_iso {h} (e : h ∈ E.S.BoundedTranslationShearSubgroup) : Iso (both Lk h) := Ls.iso _ _ (Ls.pol.1 _ e)
theorem both_fam {h} (e : h ∈ E.S.BoundedTranslationShearSubgroup) {y} (hy : y ∈ Ar.Pl.K) : Lk.φ.In (fun _ => Ar.Pl.m (dg h) h y) ∧
    both Lk h (Lk.φ.fam fun _ => y) = Lk.φ.fam fun _ => Ar.Pl.m (dg h) h y := Ls.fam (fun n _ => dg h n) _ e _ (Lk.φ.const _ hy)
theorem both_mul {h h'} (e : h ∈ E.S.BoundedTranslationShearSubgroup) (e' : h' ∈ E.S.BoundedTranslationShearSubgroup) (y) : both Lk (h * h') y = both Lk h' (both Lk h y) := by
  refine Eq.trans ?_ (Ls.mul _ _ _ _ (Ls.pol.1 _ e) (Ls.pol.1 _ e') y)
  unfold both
  congr 1
  · exact funext fun n => funext fun _ => map_mul (Units.map _) _ _
  · exact funext fun n => map_mul (Units.map _) _ _
theorem both_one (y) : both Lk 1 y = y := by
  refine Eq.trans ?_ (Ls.one y)
  unfold both
  congr 1
  · exact funext fun n => funext fun _ => map_one (Units.map _)
  · exact funext fun n => map_one (Units.map _)
def St (p : Lk.Y) : Subgroup E.S.IntegralAffineSequences where
  carrier := {h | h ∈ E.S.BoundedTranslationShearSubgroup ∧ both Lk h p = p}
  one_mem' := ⟨one_mem _, both_one Ls p⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [both_mul Ls a.1 b.1, a.2, b.2]⟩
  inv_mem' {h} a := ⟨inv_mem a.1, by
    have := both_mul Ls a.1 (inv_mem a.1) p
    rw [mul_inv_cancel, both_one Ls, a.2] at this
    exact this.symm⟩

theorem upper (Kl : KapLaws Ar.Pl) (U : UpperP Ar.Pl) (p : Lk.Y)
    (h₁ : ∀ i a, both Lk (sh E i a) p = p)
    (h₂ : ∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ n, E.S.M n k ≤ E.D.ν n r) →
      both Lk (trc (fun _ => Pi.single r 1) k a) p = p) :
    ip p (c Lk (kap E.D.R₁ 1)) ≤ nrm p * nrm (Ar.Pl.pt E.D.κ) := by
  have hb := translation_mem_of_shears_mem (St Ls p) (fun i a => ⟨sh_mem i a, h₁ i a⟩) fun r k a x y z => ⟨tr1_mem E _ _ _, h₂ r k a x y z⟩
  obtain ⟨C, hC⟩ := U E.D.R₁ (Cr.sp 0) Cr.lv E.k (fun _ => E.l) (fun a n => Aff.tr (bb E a n))
    (fun r _ r' _ _ _ => E.k_inj r r') (fun n => ⟨E.two, fun r _ e => ⟨(if_neg e).symm.trans (mu_eq n r) ▸ nu_dvd E n r,
      (((E.num n).2 r).2 0 (Nat.zero_le _)).1, fun c hc => by
        have e₁ := (((E.num n).2 r).2 c hc).2
        exact mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ NeZero.ne (E.S.N n)))
          (e₁.trans (((E.num n).2 r).2 0 (Nat.zero_le _)).2.symm)⟩⟩)
    fun a => ⟨(hb a).1, fun n => ⟨rfl, fun r _ ξ => dotProduct_eq_digit_expansion a n r ξ⟩⟩
  have m := (Kl.kap E.D.R₁ 1 one_dvd').2.1
  refine mean_fix (C := C) (nrm_nonneg _) (fun a => both_iso Ls (hb a).1) (fun a => (hb a).2) fun n => ?_
  obtain ⟨x, y⟩ := Lk.φ.boxSum Ar.Pl.cn (n := n) fun a _ => (both_fam Ls (hb a).1 m).1
  rw [c, boxSum_congr fun a _ => (both_fam Ls (hb a).1 m).2, ← y, Lk.φ.nrm_eq Ar.Pl.cn x fun _ => rfl]
  simp only [mu_eq] at hC
  exact hC n

end
end Ca
end PeriodBoundGradedLattices
