import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CongruenceSubgroupTorsion
variable {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

theorem nat_le (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Bd (r : Γ) (y : Matrix ι ι F) : Prop := ∀ i j, v (y i j) ≤ r

variable {v}

theorem Bd.mul {r s : Γ} {y z : Matrix ι ι F} (hy : Bd v r y) (hz : Bd v s z) : Bd v (r * s) (y * z) := by
  intro i j
  rw [mul_apply]
  refine Valuation.map_sum_le v fun k _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hy i k) (hz k j)

theorem Bd.add {r : Γ} {y z : Matrix ι ι F} (hy : Bd v r y) (hz : Bd v r z) : Bd v r (y + z) :=
  fun i j => (v.map_add _ _).trans (max_le (hy i j) (hz i j))

theorem Bd.nsmul {r : Γ} {y : Matrix ι ι F} (n : ℕ) (hy : Bd v r y) : Bd v r (n • y) := by
  intro i j
  rw [Matrix.smul_apply, nsmul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' (nat_le v n)).trans (hy i j)

theorem bd_one : Bd v 1 (1 : Matrix ι ι F) := by
  intro i j
  rw [one_apply]
  split_ifs <;> simp

theorem expand {y : Matrix ι ι F} (hy : Bd v 1 y) (n : ℕ) :
    ∃ W, Bd v 1 W ∧ (1 + y) ^ n = 1 + n • y + (n.choose 2) • (y * y) + y * y * y * W := by
  induction n with
  | zero => exact ⟨0, fun i j => by simp, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW, e⟩ := ih
    refine ⟨(n.choose 2) • 1 + W + W * y, ?_, ?_⟩
    · exact ((bd_one.nsmul _).add hW).add (by simpa using hW.mul hy)
    · have : (n + 1).choose 2 = n + n.choose 2 := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      rw [pow_succ, e, this]
      noncomm_ring
      simp only [add_smul, one_smul]
      abel

theorem core {c : Γ} {y : Matrix ι ι F} {n : ℕ} (hn : (1 + y) ^ n = 1) (h1 : ∀ i j, v (y i j) < 1)
    (hd : ∀ a : F, v a < 1 → v a ≤ c) (hC : v ((n.choose 2 : ℕ) : F) ≤ v (n : F)) (hr : c * c < v (n : F)) :
    y = 0 := by
  by_contra hy
  obtain ⟨i1, j1, hij⟩ : ∃ i j, y i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (Matrix.ext h)
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι)) (fun q => v (y q.1 q.2))
    ⟨(i1, j1), Finset.mem_univ _⟩
  set r := v (y i j) with hrdef
  have hB : Bd v r y := fun a b => hm (a, b) (Finset.mem_univ _)
  have hr0 : 0 < r := lt_of_lt_of_le (zero_lt_iff.2 ((v.ne_zero_iff).2 hij)) (hB i1 j1)
  have hr1 : r < 1 := h1 i j
  have hrc : r ≤ c := hd _ hr1
  have hB1 : Bd v 1 y := fun a b => (h1 a b).le
  obtain ⟨W, hW, e⟩ := expand hB1 n
  rw [hn] at e
  have e2 : n • y = -((n.choose 2) • (y * y) + y * y * y * W) := by
    rw [eq_neg_iff_add_eq_zero]
    have h0 : (1 : Matrix ι ι F) + (n • y + ((n.choose 2) • (y * y) + y * y * y * W)) = 1 := by
      rw [← add_assoc, ← add_assoc]; exact e.symm
    exact add_eq_left.1 h0
  have e3 := congrFun (congrFun e2 i) j
  simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply] at e3
  simp only [nsmul_eq_mul] at e3
  have hrr : r * r < v (n : F) := lt_of_le_of_lt (mul_le_mul' hrc hrc) hr
  have hn0 : 0 < v (n : F) := lt_of_le_of_lt zero_le hrr
  have l1 : v ((n.choose 2 : ℕ) : F) * v ((y * y) i j) < v (n : F) * r := by
    calc _ ≤ v (n : F) * (r * r) := mul_le_mul' hC ((hB.mul hB) i j)
      _ < v (n : F) * r := by
        apply mul_lt_mul_of_pos_left _ hn0
        simpa using mul_lt_mul_of_pos_left hr1 hr0
  have l2 : v ((y * y * y * W) i j) < v (n : F) * r := by
    calc _ ≤ r * r * r * 1 := (((hB.mul hB).mul hB).mul hW) i j
      _ = r * (r * r) := by rw [mul_one, mul_comm]
      _ < r * v (n : F) := mul_lt_mul_of_pos_left hrr hr0
      _ = _ := mul_comm _ _
  have : v (n : F) * r < v (n : F) * r := by
    conv_lhs => rw [hrdef, ← map_mul, e3, Valuation.map_neg]
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ l2)
    rwa [map_mul]
  exact lt_irrefl _ this

theorem val_ne {c : Γ} {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (h : l ≠ p) (hc1 : c < 1)
    (hvp : v (p : F) = c) : v (l : F) = 1 := by
  have hcop : Nat.Coprime l p := (Nat.coprime_primes hl hp).2 h
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have e : ((l * m : ℕ) : F) = 1 + (p : F) * ((l * m / p : ℕ) : F) := by
    have := Nat.div_add_mod (l * m) p
    rw [hm.2] at this
    nth_rw 1 [← this]
    push_cast
    ring
  have v1 : v ((l * m : ℕ) : F) = 1 := by
    rw [e]
    refine Valuation.map_one_add_of_lt v ?_
    rw [map_mul, hvp]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (nat_le v _)) hc1
  refine le_antisymm (nat_le v l) ?_
  by_contra hlt
  push Not at hlt
  push_cast at v1
  rw [map_mul] at v1
  have := lt_of_le_of_lt (mul_le_of_le_one_right' (nat_le v m)) hlt
  exact absurd v1 this.ne

theorem ell {c : Γ} {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : l.Prime) (hc0 : 0 < c) (hc1 : c < 1)
    (hvp : v (p : F) = c) : v ((l.choose 2 : ℕ) : F) ≤ v (l : F) ∧ c * c < v (l : F) := by
  have hcc : c * c < c := by simpa using mul_lt_mul_of_pos_left hc1 hc0
  by_cases h : l = p
  · subst h
    refine ⟨?_, by rwa [hvp]⟩
    obtain ⟨m, hm⟩ := hp.dvd_choose_self (k := 2) (by norm_num) (by have := hp.two_le; omega)
    rw [hm]
    push_cast
    rw [map_mul]
    exact mul_le_of_le_one_right' (nat_le v m)
  · rw [val_ne hp hl h hc1 hvp]
    exact ⟨nat_le v _, hcc.trans hc1⟩

theorem add_le1 {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a + b) ≤ 1 := (v.map_add _ _).trans (max_le ha hb)
theorem mul_le1 {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem scal_pow {y : Matrix (Fin 2) (Fin 2) F} {D : F} (hD : y * y = D • 1) (hv : v D ≤ 1) (n : ℕ) :
    ∃ S T : F, v S ≤ 1 ∧ v T ≤ 1 ∧ (1 + y) ^ n = (1 + D * S) • (1 : Matrix (Fin 2) (Fin 2) F) + ((n : F) + D * T) • y := by
  induction n with
  | zero => exact ⟨0, 0, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨S, T, hS, hT, e⟩ := ih
    refine ⟨S + n + D * T, S + T, add_le1 (add_le1 hS (nat_le v n)) (mul_le1 hv hT), add_le1 hS hT, ?_⟩
    rw [pow_succ, e]
    simp only [add_mul, mul_add, smul_mul_assoc, one_mul, mul_one, hD, smul_smul]
    push_cast
    module

theorem core2 {c : Γ} {x : Matrix (Fin 2) (Fin 2) F} {l : ℕ} {s : F} (hx : x ^ l = s • 1)
    (h1 : ∀ i j, v (x i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) < 1) (hd : ∀ a : F, v a < 1 → v a ≤ c)
    (hc1 : c < 1) (h2 : v (2 : F) = 1) (hl : c * c < v (l : F)) : ∃ t : F, x = t • 1 := by
  have h20 : (2 : F) ≠ 0 := fun h => by simp [h] at h2
  set t : F := (x 0 0 + x 1 1) / 2 with htdef
  have ht1 : v (t - 1) < 1 := by
    have e : t - 1 = ((x 0 0 - 1) + (x 1 1 - 1)) * 2⁻¹ := by rw [htdef]; field_simp; ring
    have a0 := h1 0 0
    have a1 := h1 1 1
    simp only [one_apply_eq] at a0 a1
    rw [e, map_mul, map_inv₀, h2, inv_one, mul_one]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt a0 a1)
  have hvt : v t = 1 := by
    have := Valuation.map_one_add_of_lt v ht1
    rwa [add_sub_cancel] at this
  have ht0 : t ≠ 0 := fun h => by simp [h] at hvt
  obtain ⟨y, hy⟩ : ∃ y, y = t⁻¹ • x - 1 := ⟨_, rfl⟩
  have hye : ∀ i j, y i j = t⁻¹ * ((x i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) - (t - 1) * (1 : Matrix (Fin 2) (Fin 2) F) i j) := by
    intro i j
    rw [hy, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hy1 : ∀ i j, v (y i j) < 1 := by
    intro i j
    rw [hye, map_mul, map_inv₀, hvt, inv_one, one_mul]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (h1 i j) ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (bd_one i j)) ht1
  have hyc : ∀ i j, v (y i j) ≤ c := fun i j => hd _ (hy1 i j)
  have htr : y 1 1 = - y 0 0 := by
    have e0 := hye 0 0
    have e1 := hye 1 1
    simp only [one_apply_eq] at e0 e1
    rw [e0, e1, htdef]
    field_simp
    ring
  obtain ⟨D, hDd⟩ : ∃ D, D = y 0 0 * y 0 0 + y 0 1 * y 1 0 := ⟨_, rfl⟩
  have hD : y * y = D • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, htr, hDd] <;> ring
  have hDc : v D ≤ c * c := by
    rw [hDd]
    refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul] <;> exact mul_le_mul' (hyc _ _) (hyc _ _)
  have hcc : c * c ≤ 1 := mul_le_one' hc1.le hc1.le
  obtain ⟨S, T, hS, hT, e⟩ := scal_pow hD (hDc.trans hcc) l
  have hxy : 1 + y = t⁻¹ • x := by rw [hy]; abel
  rw [hxy, smul_pow, hx, smul_smul] at e
  obtain ⟨b, hb⟩ : ∃ b, b = (l : F) + D * T := ⟨_, rfl⟩
  rw [← hb] at e
  have hb0 : b ≠ 0 := by
    intro h
    have : (l : F) = - (D * T) := by rw [hb] at h; exact eq_neg_of_add_eq_zero_left h
    have h3 : v (l : F) ≤ c * c := by
      rw [this, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_right' hT).trans hDc
    exact absurd hl (not_lt.2 h3)
  have e01 := congrFun (congrFun e 0) 1
  have e10 := congrFun (congrFun e 1) 0
  have e00 := congrFun (congrFun e 0) 0
  have e11 := congrFun (congrFun e 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq, htr] at e00 e11
  simp at e01 e10
  have y00 : y 0 0 = 0 := by
    have : (2 * b) * y 0 0 = 0 := by linear_combination e11 - e00
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h20 hb0)
  have y01 : y 0 1 = 0 := by tauto
  have y10 : y 1 0 = 0 := by tauto
  have hy0 : y = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [htr, y00, y01, y10]
  refine ⟨t, ?_⟩
  have : t⁻¹ • x = 1 := by rw [← hxy, hy0, add_zero]
  rw [← this, smul_smul, mul_inv_cancel₀ ht0, one_smul]

end ModularityOverCMFields.CongruenceSubgroupTorsion
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.CongruenceSubgroupTorsion

theorem neat_of_no_prime_torsion {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢)
    (h : ∀ (g : 𝒢) (γ : Γ) (l : ℕ), l.Prime → g⁻¹ * ι γ * g ∈ K → γ ^ l = 1 → γ = 1) : ArithmeticGroupCohomology.IsTorsionFreeLevel ι K := by
  intro g γ hg hf
  by_contra hne
  have hm0 : 0 < orderOf γ := hf.orderOf_pos
  have hm1 : orderOf γ ≠ 1 := fun e => hne (orderOf_eq_one_iff.1 e)
  have hl := Nat.minFac_prime hm1
  obtain ⟨d, hd⟩ := Nat.minFac_dvd (orderOf γ)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · rw [mul_zero] at hd; omega
    · exact h0
  have h1 : γ ^ d = 1 := by
    refine h g (γ ^ d) _ hl ?_ ?_
    · have : g⁻¹ * ι (γ ^ d) * g = (g⁻¹ * ι γ * g) ^ d := by
        simpa using (conj_pow (a := g⁻¹) (b := ι γ) (i := d)).symm
      rw [this]
      exact K.pow_mem hg d
    · rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]
  have h2 := Nat.le_of_dvd hd0 (orderOf_dvd_of_pow_eq_one h1)
  have h3 := hl.two_le
  nlinarith

theorem z_le {z : WithZero (Multiplicative ℤ)} (h : z < 1) : z ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

variable {E : Type} [Field E] [NumberField E]

theorem val_p (w : Pl E) {p : ℕ} (h1 : (p : 𝓞 E) ∈ w.asIdeal) (h2 : (p : 𝓞 E) ∉ w.asIdeal ^ 2) :
    Valued.v ((p : ℕ) : Fv E w) = WithZero.exp (-1 : ℤ) := by
  have e : ((p : ℕ) : Fv E w) = algebraMap (𝓞 E) (Fv E w) (p : 𝓞 E) := by simp
  rw [e]
  have e2 := w.valuedAdicCompletion_eq_valuation (K := E) (p : 𝓞 E)
  rw [HeightOneSpectrum.valuation_of_algebraMap] at e2
  have a1 := (w.intValuation_le_pow_iff_mem (p : 𝓞 E) 1).2 (by simpa using h1)
  have a2 := (w.intValuation_le_pow_iff_mem (p : 𝓞 E) 2).not.2 h2
  refine Eq.trans e2 ?_
  set z := w.intValuation (p : 𝓞 E)
  have h0 : z ≠ 0 := by
    rintro h
    rw [h] at a2
    exact a2 (by simp)
  rw [← WithZero.exp_log h0] at a1 a2 ⊢
  rw [WithZero.exp_le_exp] at a1 a2
  congr 1
  push_cast at a1 a2
  omega

theorem gl_inj {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {g : GL ι A} (h : GeneralLinearGroup.map f g = 1) : g = 1 := by
  have M : g.val.map f = (1 : Matrix ι ι A).map f := by
    refine (congrArg Units.val h).trans ?_
    simp
  exact Units.ext (Matrix.map_injective hf M)

theorem cen_of_smul {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] {x : GL ι A} {t : A}
    (h : x.val = t • 1) : x ∈ Subgroup.center (GL ι A) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  simp [Units.val_mul, h]

theorem smul_of_cen {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] {x : GL ι A}
    (h : x ∈ Subgroup.center (GL ι A)) : ∃ t : A, x.val = t • 1 := by
  rw [GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, rfl⟩ := h
  refine ⟨u, ?_⟩
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply, Matrix.scalar_apply]

theorem smul_of_map {A B : Type} [Field A] [CommRing B] [Nontrivial B] (f : A →+* B) {x : GL (Fin 2) A} {t : B}
    (h : (GeneralLinearGroup.map f x).val = t • 1) : ∃ s : A, x.val = s • 1 := by
  have hf := f.injective
  have e : ∀ i j, f (x.val i j) = t * (1 : Matrix (Fin 2) (Fin 2) B) i j := fun i j => by
    simpa using congrFun (congrFun h i) j
  have e01 : x.val 0 1 = 0 := hf (by simpa using e 0 1)
  have e10 : x.val 1 0 = 0 := hf (by simpa using e 1 0)
  have e00 : x.val 0 0 = x.val 1 1 := hf (by simpa using (e 0 0).trans (e 1 1).symm)
  refine ⟨x.val 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01, e10, e00]

variable [IsCMField E]

theorem cong_one {F Γ₀ ι : Type} [Field F] [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] [DecidableEq ι]
    {v : Valuation F Γ₀} {c : Γ₀} {l : ℕ} {x : GL ι F} (hx : x ^ l = 1)
    (h1 : ∀ i j, v (x.val i j - (1 : Matrix ι ι F) i j) < 1) (hd : ∀ a : F, v a < 1 → v a ≤ c)
    (hC : v ((l.choose 2 : ℕ) : F) ≤ v (l : F)) (hr : c * c < v (l : F)) : x = 1 := by
  have hy := core (v := v) (y := x.val - 1) (n := l)
    (by rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, hx, Units.val_one]) h1 hd hC hr
  exact Units.ext (sub_eq_zero.1 hy)

theorem conj_one {G H : Type} [Group G] [Group H] (f : G →* H) {g x : G} (h : f (g⁻¹ * x * g) = 1) : f x = 1 := by
  rw [map_mul, map_mul, map_inv] at h
  have := congrArg (fun t => f g * t * (f g)⁻¹) h
  simpa [mul_assoc] using this

theorem conj_pow_one {G : Type} [Group G] {g x : G} {l : ℕ} (h : x ^ l = 1) : (g⁻¹ * x * g) ^ l = 1 := by
  have := conj_pow (a := g⁻¹) (b := x) (i := l)
  rw [inv_inv] at this
  rw [this, h]
  simp

theorem rat_inj (w : Pl E) {γ : ArithmeticGroupCohomology.UUq E} (hX : ArithmeticGroupCohomology.unitaryComponent w (ArithmeticGroupCohomology.unitaryRationalToAdelic E γ) = 1) : γ = 1 := by
  have hY : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.unitaryRationalToAdelic E γ).1 = 1 := ArithmeticGroupCohomology.reindexGLFour.map_eq_one_iff.1 hX
  have hinj : Function.Injective ((AutomorphicRepresentationsGL.ev w).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := RingHom.injective _
  exact Subtype.ext (gl_inj hinj hY)

theorem exp_lt : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem eq_one_of_conj_mem_of_pow_prime_eq_one (K : Subgroup (ArithmeticGroupCohomology.UUa E)) (w : Pl E) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h1 : (p : 𝓞 E) ∈ w.asIdeal) (h2 : (p : 𝓞 E) ∉ w.asIdeal ^ 2)
    (hK : ∀ k ∈ K, ∀ i j, Valued.v ((ArithmeticGroupCohomology.unitaryComponent w k).val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv E w)) i j) < 1)
    (g : ArithmeticGroupCohomology.UUa E) (γ : ArithmeticGroupCohomology.UUq E) (l : ℕ) (hl : l.Prime) (hg : g⁻¹ * ArithmeticGroupCohomology.unitaryRationalToAdelic E γ * g ∈ K) (hγ : γ ^ l = 1) :
    γ = 1 := by
  have hvp := val_p w h1 h2
  obtain ⟨hC, hr⟩ := ell (F := Fv E w) (v := Valued.v) hp hp2 hl (WithZero.exp_pos) exp_lt hvp
  have hk1 : (g⁻¹ * ArithmeticGroupCohomology.unitaryRationalToAdelic E γ * g) ^ l = 1 := conj_pow_one (by rw [← map_pow, hγ, map_one])
  have hx : (ArithmeticGroupCohomology.unitaryComponent w (g⁻¹ * ArithmeticGroupCohomology.unitaryRationalToAdelic E γ * g)) ^ l = 1 := by rw [← map_pow, hk1, map_one]
  exact rat_inj w (conj_one _ (cong_one hx (hK _ hg) (fun a ha => z_le ha) hC hr))

theorem neatLevelUnitary_holds : ArithmeticGroupCohomology.NeatLevelUnitary := fun E _ _ _ K w p hp hp2 h1 h2 hK =>
  neat_of_no_prime_torsion _ _ fun g γ l hl hg hγ => eq_one_of_conj_mem_of_pow_prime_eq_one K w p hp hp2 h1 h2 hK g γ l hl hg hγ

theorem neatLevelPGL_holds : ArithmeticGroupCohomology.NeatLevelPGL := by
  intro E _ _ _ J w p hp hp2 h1 h2 hJ _
  refine neat_of_no_prime_torsion _ _ fun g γ l hl hg hγ => ?_
  have hvp := val_p w h1 h2
  have hc1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  obtain ⟨-, hr⟩ := ell (F := Fv E w) (v := Valued.v) hp hp2 hl (WithZero.exp_pos) hc1 hvp
  have h2v : Valued.v (2 : Fv E w) = 1 := by
    exact_mod_cast val_ne (F := Fv E w) (v := Valued.v) hp Nat.prime_two (Ne.symm hp2) hc1 hvp
  have hg' : g⁻¹ * ArithmeticGroupCohomology.rationalToAdelicPGL E γ * g ∈ (ArithmeticGroupCohomology.prodGL J).map ProjGenLinGroup.mk := hg
  obtain ⟨k, hkJ, hk⟩ := Subgroup.mem_map.1 hg'
  have hkw : ArithmeticGroupCohomology.localComponentGL w k ∈ J w := Subgroup.mem_iInf.1 hkJ w
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ProjGenLinGroup.map (n := Fin 2) (AutomorphicRepresentationsGL.ev w) := ⟨_, rfl⟩
  have hP : ProjGenLinGroup.mk (ArithmeticGroupCohomology.localComponentGL w k) = (φ g)⁻¹ * φ (ArithmeticGroupCohomology.rationalToAdelicPGL E γ) * φ g := by
    rw [← map_inv, ← map_mul, ← map_mul, ← hk, hφ]
    rfl
  have hPl : ProjGenLinGroup.mk ((ArithmeticGroupCohomology.localComponentGL w k) ^ l) = 1 := by
    have := conj_pow (a := (φ g)⁻¹) (b := φ (ArithmeticGroupCohomology.rationalToAdelicPGL E γ)) (i := l)
    rw [inv_inv] at this
    rw [map_pow, hP, this, ← map_pow, ← map_pow, hγ]
    simp
  obtain ⟨s, hs⟩ := smul_of_cen (ProjGenLinGroup.mk_eq_one.1 hPl)
  obtain ⟨t, ht⟩ := core2 (v := Valued.v) (x := (ArithmeticGroupCohomology.localComponentGL w k).val) (l := l) (s := s)
    (by simpa using hs) (hJ _ hkw) (fun a ha => z_le ha) hc1 h2v hr
  have hm1 : ProjGenLinGroup.mk (ArithmeticGroupCohomology.localComponentGL w k) = 1 := ProjGenLinGroup.mk_eq_one.2 (cen_of_smul ht)
  have hψ : φ (ArithmeticGroupCohomology.rationalToAdelicPGL E γ) = 1 := by
    rw [hP] at hm1
    have := congrArg (fun t => φ g * t * (φ g)⁻¹) hm1
    simpa [mul_assoc] using this
  induction γ using ProjGenLinGroup.induction_on with
  | mk a =>
    rw [hφ] at hψ
    have h3 : GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a) ∈
        Subgroup.center (GL (Fin 2) (Fv E w)) := ProjGenLinGroup.mk_eq_one.1 hψ
    obtain ⟨u, hu⟩ := smul_of_cen h3
    obtain ⟨s', hs'⟩ := smul_of_map ((AutomorphicRepresentationsGL.ev w).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (x := a) (t := u) hu
    exact ProjGenLinGroup.mk_eq_one.2 (cen_of_smul hs')

end ModularityOverCMFields.CongruenceSubgroupTorsion
namespace ArithmeticGroupCohomology
theorem neatLevelUnitary₂ : ArithmeticGroupCohomology.NeatLevelUnitary := ModularityOverCMFields.CongruenceSubgroupTorsion.neatLevelUnitary_holds
theorem neatLevelPGL₂ : ArithmeticGroupCohomology.NeatLevelPGL := ModularityOverCMFields.CongruenceSubgroupTorsion.neatLevelPGL_holds
end ArithmeticGroupCohomology
end
end
