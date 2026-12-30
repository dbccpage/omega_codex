import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.BookerTwists

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.BookerConverse
open Classes Cusps
variable {κ : ArchimedeanType} (h3 : St_four κ) (h1 : ForAllData St_series) (h2 : ForAllData St_cauchy) {D : Datum κ} {N : ℕ} (h : D.Level N)

lemma det_eq (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.det_coe
lemma det_mod {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : (γ 0 0 * γ 1 1 : ZMod N) = 1 := by
  simpa [Gamma0_mem.1 hγ] using congrArg (Int.cast (R := ZMod N)) (det_eq γ)
include h3
lemma fix_up {f c} (a : Expands κ f c) (j : ℤ) : act κ f (up j) = f :=
  ex_uniq ((h3.1 _ _ a).2.1 j) (ex_congr a fun n => by rw [Rat.cast_intCast, ← Int.cast_mul, ex_int, one_mul])
lemma co_uniq {f c d} (a : Expands κ f c) (b : Expands κ f d) (n : ℤ) : c n = d n := by
  rw [← (h3.1 _ _ a).1, (h3.1 _ _ b).1]
include h1
lemma slash_upperUnipotent_eq_self (j : ℤ) : D.f ∣[κ.k] sl 1 j 0 1 (by simp) = D.f := by
  rw [← act_int]; simpa [up] using fix_up h3 (h1 κ D).1 j
include h2 h
lemma slash_lowerUnipotent_eq_self (j : ℤ) : D.f ∣[κ.k] sl 1 0 (N * j) 1 (by simp) = D.f := by
  have N0 : (om N).det ≠ 0 := by simpa using (level_pos h).ne'
  refine act_inj (κ := κ) N0 ?_
  rw [← act_int, ← act_mul κ _ (by simp) N0, ← fix_up h3 (fricke h3 h1 h2 D h.1) (-j), ← act_mul κ _ N0 (by simp)]
  congr 1; simp [om, up]
lemma reduce {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : ∃ q : ℕ, q.Prime ∧ ¬q ∣ N ∧ (q : ZMod N) = γ 0 0 ∧
    ∃ δ ∈ Gamma0 N, δ 0 0 = q ∧ D.f ∣[κ.k] δ = D.f ∣[κ.k] γ := by
  have N0 := level_pos h
  wlog c : γ 1 0 ≠ 0 generalizing γ
  · have a : γ 0 0 ≠ 0 := fun a => by simpa [a, not_not.1 c] using det_eq γ
    have := this (γ := sl 1 0 (N * 1) 1 (by simp) * γ) (mul_mem (by simp [Gamma0_mem]) hγ) (by simp [Matrix.mul_apply, not_not.1 c, a, N0.ne'])
    rw [SlashAction.slash_mul, slash_lowerUnipotent_eq_self h3 h1 h2 h] at this
    simpa [Matrix.mul_apply] using this
  obtain ⟨q, q1, q2, q3⟩ := Nat.forall_exists_prime_gt_and_zmodEq N (q := (γ 1 0).natAbs) (a := γ 0 0) (by simpa using c) (by
    rw [Int.natCast_natAbs]; exact IsCoprime.abs_right ⟨γ 1 1, -γ 0 1, by linear_combination det_eq γ⟩)
  obtain ⟨j, hj⟩ := Int.natAbs_dvd.1 q3.symm.dvd
  have e : (q : ℤ) = γ 0 0 + j * γ 1 0 := by linear_combination hj
  refine ⟨q, q2, Nat.not_dvd_of_pos_of_lt N0 q1, ?_, sl 1 j 0 1 (by simp) * γ, mul_mem (by simp [Gamma0_mem]) hγ, by simp [Matrix.mul_apply, e],
    by rw [SlashAction.slash_mul, slash_upperUnipotent_eq_self h3 h1]⟩
  simpa [Gamma0_mem.1 hγ] using congrArg (Int.cast (R := ZMod N)) e
lemma fix_one {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (e : (γ 0 0 : ZMod N) = 1) : D.f ∣[κ.k] γ = D.f := by
  obtain ⟨q, hq, hN, a, δ, hδ, b, c⟩ := reduce h3 h1 h2 h hγ
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨S, s1, s2⟩ := row h3 h1 h2 h hN
  obtain ⟨j, hj⟩ : (N : ℤ) ∣ q - 1 := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [a, e]
  have x := s2 (sl 1 1 0 1 (by simp) * sl 1 0 (N * j) 1 (by simp)) (mul_mem (by simp [Gamma0_mem]) (by simp [Gamma0_mem])) (by simp [← hj])
  rw [SlashAction.slash_mul, slash_upperUnipotent_eq_self h3 h1, slash_lowerUnipotent_eq_self h3 h1 h2 h] at x
  have u : ∀ y ≠ 0, S y = 1 := fun y hy => by
    obtain ⟨n, rfl, hn⟩ := s_classes κ D N q h hq hN y hy
    have := c_nat D (by rintro rfl; simp at hy) hn
    simpa [this] using co_uniq h3 x (h1 κ D).1 n
  rw [← c]
  exact ex_uniq (s2 δ hδ b) (ex_congr (h1 κ D).1 fun n => by rw [s1 1 u, ← s1 1 u 1, u 1 one_ne_zero, one_mul])
lemma same {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (hδ : δ ∈ Gamma0 N) (e : (γ 0 0 : ZMod N) = δ 0 0) : D.f ∣[κ.k] γ = D.f ∣[κ.k] δ := by
  rw [← inv_mul_cancel_right γ δ, SlashAction.slash_mul, fix_one h3 h1 h2 h (mul_mem hγ (inv_mem hδ))]
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, e, det_mod hδ, Gamma0_mem.1 hδ]
lemma scalar {q : ℕ} (hq : q.Prime) (hN : ¬q ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (e : (γ 1 1 : ZMod N) = q) :
    D.f ∣[κ.k] γ = (D.β q).prod • D.f := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨S, s1, s2⟩ := row h3 h1 h2 h hN
  have x : ∀ y ≠ 0, Expands κ (D.f ∣[κ.k] γ⁻¹) fun n => S (y * n) * D.c n := fun y hy => by
    obtain ⟨u, v, huv⟩ : IsCoprime (q : ℤ) (y.val * N) := by
      rw [← ZMod.coe_int_isUnit_iff_isCoprime]
      simp [hy, ZMod.natCast_eq_zero_iff, hN]
    have m : sl q y.val (-(N * v)) u (by linear_combination huv) ∈ Gamma0 N := by simp [Gamma0_mem]
    rw [same h3 h1 h2 h (inv_mem hγ) m (by simp [Matrix.SpecialLinearGroup.SL2_inv_expl, e])]
    simpa using s2 _ m (by simp)
  have u := s1 (S 1) fun y hy => by simpa [c_one] using co_uniq h3 (x y hy) (x 1 one_ne_zero) 1
  have := ex_uniq (x 1 one_ne_zero) (ex_congr (ex_smul (D.β q).prod⁻¹ (h1 κ D).1) fun n => by rw [u]; rfl)
  apply_fun (· ∣[κ.k] γ) at this
  simp only [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one, ModularForm.SL_smul_slash] at this
  exact ((eq_inv_smul_iff₀ (prod_ne h hq hN)).1 this).symm
end BookerConverse
open BookerConverse Classes Cusps

theorem bookerConverseModularity₂ (h3 : ∀ κ, St_four κ) (h1 : ForAllData St_series) (h2 : ForAllData St_cauchy) : ForAllData BookerConverseModularity := by
  intro κ D N h
  have N0 := level_pos h
  have : NeZero N := ⟨N0.ne'⟩
  have f0 : D.f ≠ 0 := fun e => one_ne_zero ((c_one D).symm.trans (co_uniq (h3 κ) (h1 κ D).1 (e ▸ ex_zero) 1))
  have inj := smul_left_injective ℂ f0
  have a : ∀ u : (ZMod N)ˣ, ∃ x : ℂ, ∀ γ ∈ Gamma0 N, (γ 1 1 : ZMod N) = u → D.f ∣[κ.k] γ = x • D.f := fun u => by
    obtain ⟨q, q1, q2, q3⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit N
    exact ⟨_, fun γ hγ e => scalar (h3 κ) h1 h2 h q2 (Nat.not_dvd_of_pos_of_lt N0 q1) hγ (e.trans q3.symm)⟩
  have b : ∀ u : (ZMod N)ˣ, ∃ γ ∈ Gamma0 N, (γ 1 1 : ZMod N) = u := fun u => by
    obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 (ZMod.val_coe_unit_coprime u)
    exact ⟨sl x (-y) N (u : ZMod N).val (by linear_combination e), by simp [Gamma0_mem], by simp⟩
  choose l hl using a
  let L : (ZMod N)ˣ →* ℂ :=
    { toFun := l
      map_one' := inj (by simpa using (hl 1 1 (one_mem _) (by simp)).symm)
      map_mul' := fun u v => by
        obtain ⟨γ, hγ, e⟩ := b u
        obtain ⟨δ, hδ, e'⟩ := b v
        have := hl (u * v) (γ * δ) (mul_mem hγ hδ) (by simp [Matrix.mul_apply, e, e', Gamma0_mem.1 hγ])
        rw [SlashAction.slash_mul, hl u γ hγ e, ModularForm.SL_smul_slash, hl v δ hδ e', smul_smul] at this
        exact inj this.symm }
  have c : ∀ u : (ZMod N)ˣ, MulChar.ofUnitHom L.toHomUnits u = l u := fun u => by rw [MulChar.ofUnitHom_coe]; rfl
  refine ⟨MulChar.ofUnitHom L.toHomUnits, fun γ hγ => ?_, fun q hq hN => ?_⟩
  · obtain ⟨u, e⟩ := IsUnit.of_mul_eq_one_right _ (det_mod hγ)
    rw [← e, c, hl u γ hγ e.symm]
  · obtain ⟨u, e⟩ := (ZMod.isUnit_prime_iff_not_dvd hq).2 hN
    obtain ⟨γ, hγ, e'⟩ := b u
    rw [← e, c]
    exact inj ((hl u γ hγ e').symm.trans (scalar (h3 κ) h1 h2 h hq hN hγ (e'.trans e)))

end GeneralLinearForms.ClassicalNewforms
