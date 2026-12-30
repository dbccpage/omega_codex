import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.TranslationsRationalRows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms Setup Arena
universe u v
namespace Ca
variable {K : IntermediateField ℚ ℂ} {g : ℕ} {Δ : PolarisedTorusThetaData K g} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier (g + g) j}
  {s : ℕ} {gap : ℝ} {E : Big Δ Cr s gap} {A : Arith} {Ar : Arena A E.S}

theorem nu_dvd (E : Big Δ Cr s gap) (i r) : E.D.ν i r ∣ E.S.N i := ((E.D.num i).2.2.2 r).1
theorem mem_R₁ {r} : r ∈ E.D.R₁ ↔ r ≠ Cr.sp 1 ∧ r ≠ Cr.sp 2 := by rw [E.R₁]; rfl
theorem out_R₁ {r} (h : r ∉ E.D.R₁) : Cr.lv r = 0 ∧ r ≠ Cr.sp 0 ∧ r ∈ Set.range Cr.sp := by
  rw [mem_R₁, not_and_or, not_not, not_not] at h
  rcases h with rfl | rfl <;> exact ⟨Cr.level_sp_eq_zero _, extraIndex_ne_of_ne (by decide), _, rfl⟩
theorem m_le (E : Big Δ Cr s gap) (i) : E.m i ≤ E.S.N i :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
    ((((E.num i).2.2.2.2 (Cr.sp 0)).2 0 (Nat.zero_le _)).1.trans (E.S.M_ge i _).2)

theorem sum_abs (i : Cr.ι) (b : Fin (g + g) → ℤ) {x : ℤ} (h : ∀ l, |b l| ≤ x) (r r') :
    |(∑ l, b l • Cr.A i l) r r'| ≤ (g + g : ℕ) * x := by
  obtain ⟨k, hk⟩ := Cr.supp i
  rw [Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ x fun l _ => ?_).trans (by simp))
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hk l r r').1).trans (h l)
theorem sum_ne (i : Cr.ι) (b : Fin (g + g) → ℤ) {r r'} (h : (∑ l, b l • Cr.A i l) r r' ≠ 0) : ∃ l, Cr.A i l r r' ≠ 0 := by
  by_contra! n
  exact h (by simp only [Matrix.sum_apply, Matrix.smul_apply, n, _root_.smul_zero, Finset.sum_const_zero])

theorem sh_mem {V} {Lk : Ar.Lk V} (Ls : SubLaws Lk) (i) (b : ℕ → Fin (g + g) → ℤ) (h : ∀ n l, |b n l| ≤ E.S.N n) :
    E.sh i b ∈ E.S.BoundedTranslationShearSubgroup := by
  obtain ⟨k, hk⟩ := Cr.supp i
  refine Ls.el _ {r | Cr.lv r = k + 1} _ (pol_of_le _ (g + g) fun n a => sum_abs i _ (h n) _ _) fun n r r' e => ?_
  obtain ⟨l, hl⟩ := sum_ne i _ e
  obtain ⟨-, -, a, b, -⟩ := (hk l r r').2 hl
  exact ⟨a, fun (e : Cr.lv r' = k + 1) => by omega⟩

theorem one_sum {R : Type} [Fintype R] [DecidableEq R] (r : R) (ν : R → ℕ) :
    ∑ r', |(1 : Matrix R R ℤ) r r'| * (ν r' : ℤ) = ν r := by
  simp [Matrix.one_apply, apply_ite]

theorem fix_sh (Kl : KapLaws Ar.Pl) {V} {Lk : Ar.Lk V} (Ls : SubLaws Lk) (i) (b : ℕ → Fin (g + g) → ℤ)
    (h : ∀ n l, |b n l| ≤ E.ϱ n) : Ar.Pl.m (dg (E.sh i b)) (E.sh i b) (Ar.Pl.pt E.D.κ) = Ar.Pl.pt E.D.κ := by
  obtain ⟨k, hk⟩ := Cr.supp i
  refine Kl.fix _ _ (1 + card Cr.R * (g + g)) _ (sh_mem Ls i b fun n l => (h n l).trans (by exact_mod_cast E.ϱ_le n))
    (nu_dvd E) (.of_forall fun n h' hh r hr => ?_)
  have key : h'.1.b = 0 ∧ ∀ r', |h'.1.a r r'| ≤ |(1 : Matrix _ _ ℤ) r r'| + |(∑ l, b n l • Cr.A i l) r r'| := by
    rcases hh with rfl | rfl
    · exact ⟨rfl, fun r' => abs_add_le _ _⟩
    · exact ⟨rfl, fun r' => abs_sub _ _⟩
  refine ⟨fun r' h₁ => ?_, ?_⟩
  · have := key.2 r'
    rw [Matrix.one_apply_ne (by rintro rfl; exact h₁ hr), show (∑ l, b n l • Cr.A i l) r r' = 0 from by
      by_contra e
      obtain ⟨l, hl⟩ := sum_ne i _ e
      exact ((hk l r r').2 hl).2.1 (out_R₁ h₁).2.2] at this
    simpa using this
  · have t : ∀ r', |h'.1.a r r'| * (E.D.ν n r' : ℤ) ≤ |(1 : Matrix _ _ ℤ) r r'| * E.D.ν n r' + (g + g : ℕ) * E.D.ν n r := fun r' => by
      refine (mul_le_mul_of_nonneg_right (key.2 r') (Nat.cast_nonneg _)).trans ?_
      rw [add_mul, add_le_add_iff_left]
      by_cases e : (∑ l, b n l • Cr.A i l) r r' = 0
      · rw [e, abs_zero, zero_mul]; positivity
      obtain ⟨l, hl⟩ := sum_ne i _ e
      obtain ⟨a₁, a₂, -, -, a₃⟩ := (hk l r r').2 hl
      have e₁ := ((E.num n).2.2.2.2 r).1 fun e => a₁ ⟨0, e.symm⟩
      have e₂ := ((E.num n).2.2.2.2 r').1 fun e => a₂ ⟨0, e.symm⟩
      have e₃ : E.ϱ n * E.D.ν n r' = E.D.ν n r :=
        mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ NeZero.ne (E.S.N n))) (by rw [e₁, ← e₂, a₃]; ring)
      refine (mul_le_mul_of_nonneg_right (sum_abs i _ (h n) r r') (Nat.cast_nonneg _)).trans_eq ?_
      rw [← e₃]; push_cast; ring
    have := Finset.sum_le_sum (s := Finset.univ) fun r' _ => t r'
    rw [Finset.sum_add_distrib, one_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    simp only [key.1, Matrix.zero_apply, abs_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine this.trans_eq ?_
    push_cast; ring

theorem tr1_mem (E : Big Δ Cr s gap) (r k a) : trc (S := E.S) (fun _ => Pi.single r 1) k a ∈ E.S.BoundedTranslationShearSubgroup :=
  translation_mem_of_abs_le _ k a (single_le r (fun _ => 1) one_le_N)

theorem fix_tr (Kl : KapLaws Ar.Pl) (r₀ k a) (h : ∀ n, E.S.M n k ≤ E.D.ν n r₀) :
    Ar.Pl.m (dg (trc (fun _ => Pi.single r₀ 1) k a)) (trc (fun _ => Pi.single r₀ 1) k a) (Ar.Pl.pt E.D.κ) = Ar.Pl.pt E.D.κ := by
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

variable (O : E.Eye) {Lk : Ar.Lk O.V} (Ls : SubLaws Lk)
include Ls
theorem red_F (Kl : KapLaws Ar.Pl) : O.red Lk (Ar.io (Ar.Pl.pt (kap E.D.R₁ 1))) = c Lk (kap E.D.R₁ 1) := by
  have m := (Kl.kap E.D.R₁ 1 one_dvd').2.1
  have p1 := Ls.pol.1 1 (one_mem _)
  have e : cx (1 : E.S.IntegralAffineSequences) * E.S.gl O.a = E.S.gl O.a := funext fun n => by
    rw [Pi.mul_apply, cx, Pi.one_apply, map_one, one_mul]
  have ne : ∀ {r r'}, r ∈ E.D.R₁ → r' ∉ E.D.R₁ → r ≠ r' := fun a b e => b (e ▸ a)
  rw [Big.Eye.red, Lk.reduce_inclusion _ m, ← mul_one O.k, ← e, Ls.mul _ _ _ _ p1 (Ls.pol.2.1 _),
    (Ls.fam _ _ (one_mem _) _ (Lk.φ.const _ m)).2, Lk.φ.congr (z := fun _ => Ar.Pl.pt (kap E.D.R₁ 1)) fun p =>
      Kl.full _ _ _ (one_mem _) fun n r hr => ⟨by rw [O.k_eq]; rfl, rfl, fun r' h' => ⟨by
        rw [O.k_eq]
        exact (Cr.θ_zero _ _ _ _ (.inr (out_R₁ h').1)).trans (Matrix.one_apply_ne (ne hr h')), Matrix.one_apply_ne (ne hr h')⟩⟩]
  refine Ls.sl _ E.D.R₁ _ (Lk.φ.const _ m) (fun _ r₁ h₁ r₂ h₂ e z hz => ?_) O.a_det ?_
  · refine Kl.full _ _ _ (Subgroup.subset_closure (.inr ⟨r₁, r₂, e, z, hz, rfl⟩)) fun n r hr =>
      ⟨rfl, rfl, fun r' h' => ⟨Matrix.one_apply_ne (ne hr h'), ?_⟩⟩
    change (1 + Matrix.single r₁ r₂ (z n) : Matrix _ _ ℤ) r r' = 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne hr h'), Matrix.single_apply_of_col_ne _ _ (ne h₂ h'), add_zero]
  · rintro r r' (h | h)
    · exact a_row O (out_R₁ h).1 (out_R₁ h).2.1 _
    · exact a_col O (out_R₁ h).1 (out_R₁ h).2.1 _
theorem red_nrm (x) : nrm (O.red Lk x) = nrm x := ((Ls.iso _ _ (Ls.pol.2.1 _)).nrm_eq _).trans (Lk.red_nrm x)
theorem red_lip : LipschitzWith 1 (O.red Lk) := .of_dist_le_mul fun x y =>
  ((Ls.iso _ _ (Ls.pol.2.1 _)).dist_eq _ _).trans_le (Lk.red_lip.dist_le_mul x y)
theorem red_on (h : O.Deep) : IsoOn Ar.W.K (O.red Lk) :=
  have a := Ls.iso O.k _ (Ls.pol.2.1 O.a)
  have b := Lk.red_iso h.2.2
  ⟨fun t x hx => by rw [Big.Eye.red, b.smul t hx, a.smul]; rfl, fun x hx y hy =>
    ⟨(a.dist_eq _ _).trans (b.dist_eq hx hy), by rw [Big.Eye.red, b.box hx hy, a.box]; rfl⟩⟩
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
  one_mem' := ⟨one_mem _, both_one O Ls p⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [both_mul O Ls a.1 b.1, a.2, b.2]⟩
  inv_mem' {h} a := ⟨inv_mem a.1, by
    have := both_mul O Ls a.1 (inv_mem a.1) p
    rw [mul_inv_cancel, both_one O Ls, a.2] at this
    exact this.symm⟩

end Ca
end HeightLimitLattices
