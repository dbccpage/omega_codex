import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.HermitianNorms
import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Reduction
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → ℤ}
theorem qv_inv_pow_nonneg (ℓ : ℕ) : 0 ≤ (qv v)⁻¹ ^ ℓ := pow_nonneg (inv_residueCard_pos₂ v).le ℓ
theorem principalCongruenceSubgroupGL_conj {ℓ : ℕ} {g x : GL ι (Fv F v)} (hg : g ∈ IntegralGLSubgroup v ι) (hx : x ∈ PrincipalCongruenceSubgroupGL v ι ℓ) :
    g * x * g⁻¹ ∈ PrincipalCongruenceSubgroupGL v ι ℓ := by
  rw [mem_principalCongruenceSubgroupGL_iff] at hx ⊢
  refine ⟨mul_mem (mul_mem hg hx.1) (inv_mem hg), fun a b => ?_⟩
  have e : (g * x * g⁻¹).val - 1 = g.val * (x.val - 1) * (g⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul, ← Units.val_mul, Units.mul_inv]
  rw [e]
  exact (norm_mul_entry_le_nonarchimedean (mul_nonneg zero_le_one (qv_inv_pow_nonneg ℓ)) zero_le_one
    (norm_mul_entry_le_nonarchimedean zero_le_one (qv_inv_pow_nonneg ℓ) (mem_integralGLSubgroup.1 hg).1 hx.2) (mem_integralGLSubgroup.1 hg).2 a b).trans_eq (by ring)
theorem rad_entries {ℓ : ℕ} {a b : GL ι (Fv F v)} (ha : a ∈ unipotentRadicalGL (-ν) (Fv F v)) (hai : IsIntegralMatrix₃ v a.val)
    (hbl : b ∈ PrincipalCongruenceSubgroupGL v ι ℓ) (x c : ι) (e : ν c < ν x) :
    ‖(a * b).val x c‖ ≤ (qv v)⁻¹ ^ ℓ := by
  rw [Units.val_mul, mul_apply]
  refine norm_sum_le_of_le_local _ _ (qv_inv_pow_nonneg ℓ) fun y _ => ?_
  by_cases hy : y = x
  · subst hy
    have h1 : ‖a.val y y‖ ≤ 1 := hai y y
    have h2 : ‖b.val y c‖ ≤ (qv v)⁻¹ ^ ℓ := by
      have := hbl.1 y c; rwa [Matrix.sub_apply, one_apply_ne (by rintro rfl; omega), sub_zero] at this
    rw [norm_mul]; exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rcases lt_or_ge (ν x) (ν y) with h | h
    · have h2 : ‖b.val y c‖ ≤ (qv v)⁻¹ ^ ℓ := by
        have := hbl.1 y c; rwa [Matrix.sub_apply, one_apply_ne (by rintro rfl; omega), sub_zero] at this
      rw [norm_mul]; exact (mul_le_mul (hai x y) h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · have := (mem_unipotentRadicalGL.1 ha) x y (by simp only [Pi.neg_apply]; omega)
      rw [this, one_apply_ne (Ne.symm hy), zero_mul, norm_zero]; exact qv_inv_pow_nonneg ℓ
theorem lev_part {ℓ : ℕ} {m n' : GL ι (Fv F v)} (hm : m ∈ weightLeviGL v ν) (hn : n' ∈ unipotentRadicalGL (-ν) (Fv F v))
    (h : m * n' ∈ PrincipalCongruenceSubgroupGL v ι ℓ) (hK : m ∈ IntegralGLSubgroup v ι) : m ∈ PrincipalCongruenceSubgroupGL v ι ℓ ∧ n' ∈ PrincipalCongruenceSubgroupGL v ι ℓ := by
  have e : leviPartMatrix ν (m * n').val = m.val := by
    rw [← levM_neg, leviPartMatrix_mul (by rw [← weightLeviGL_neg] at hm; exact hm.1) (rad_le_par hn), (rad_iff.1 hn).2,
      Matrix.mul_one, levM_neg, leviPartMatrix_of_mem_levi hm]
  have hm' : m ∈ PrincipalCongruenceSubgroupGL v ι ℓ := mem_principalCongruenceSubgroupGL_iff.2 ⟨hK, e ▸ leviPartMatrix_congruence (mem_principalCongruenceSubgroupGL_iff.1 h).2⟩
  refine ⟨hm', ?_⟩
  have : n' = m⁻¹ * (m * n') := by group
  rw [this]; exact mul_mem (inv_mem hm') h
theorem dgI_inv (τ : ι → (Fv F v)ˣ) : (dgI τ)⁻¹ = dgI fun a => (τ a)⁻¹ := Units.ext (by simp [dgI])
theorem conj_mem_principalCongruence_succ {ℓ : ℕ} (τ : ι → (Fv F v)ˣ) (hτ : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ ≤ (qv v)⁻¹)
    {n : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL ν (Fv F v)) (hl : n ∈ PrincipalCongruenceSubgroupGL v ι ℓ) (hK : dgI τ * n * (dgI τ)⁻¹ ∈ IntegralGLSubgroup v ι) :
    dgI τ * n * (dgI τ)⁻¹ ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) := by
  refine mem_principalCongruenceSubgroupGL_iff.2 ⟨hK, fun a b => ?_⟩
  rw [norm_dgI_conj_sub_one]
  rcases lt_or_ge (ν b) (ν a) with e | e
  · calc _ = ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ * ‖(n.val - 1) a b‖ := by ring
      _ ≤ (qv v)⁻¹ * (qv v)⁻¹ ^ ℓ := mul_le_mul (hτ a b e) ((mem_principalCongruenceSubgroupGL_iff.1 hl).2 a b) (norm_nonneg _) (inv_residueCard_pos₂ v).le
      _ = _ := by ring
  · rw [Matrix.sub_apply, (mem_unipotentRadicalGL.1 hn) a b e, sub_self, norm_zero, mul_zero, zero_mul]; exact qv_inv_pow_nonneg _
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → ℤ}
theorem iwahori_factorisation_congruence₂ {J : Subgroup (GL ι (Fv F v))} (hJ : J ≤ IntegralGLSubgroup v ι) {μ : ι → ℤ}
    (hP : ∀ g ∈ J, ∀ a b, μ a < μ b → ‖g.val a b‖ ≤ (qv v)⁻¹) {r : ℝ}
    (hU : ∀ u ∈ unipotentRadicalGL μ (Fv F v), (∀ a b, ‖(u.val - 1) a b‖ ≤ r) → u ∈ J)
    (hL : ∀ p ∈ J, ∀ l : GL ι (Fv F v), l.val = leviPartMatrix μ p.val → (l⁻¹).val = leviPartMatrix μ (p⁻¹).val → l ∈ J)
    {j : GL ι (Fv F v)} (hj : j ∈ J) {ℓ : ℕ} (hℓ : (qv v)⁻¹ ^ ℓ ≤ r)
    (hjl : ∀ a c, μ c < μ a → ‖j.val a c‖ ≤ (qv v)⁻¹ ^ ℓ) :
    ∃ n ∈ J ⊓ unipotentRadicalGL μ (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v μ, ∃ n' ∈ J ⊓ unipotentRadicalGL (-μ) (Fv F v),
      n ∈ PrincipalCongruenceSubgroupGL v ι ℓ ∧ j = n * m * n' := by
  obtain ⟨u, hu, hur, hp⟩ := fac_core hJ hP hj (qv_inv_pow_nonneg ℓ) hjl
  have huJ := hU u hu fun a b => (hur a b).trans hℓ
  have huK : u ∈ PrincipalCongruenceSubgroupGL v ι ℓ := mem_principalCongruenceSubgroupGL_iff.2 ⟨hJ huJ, hur⟩
  have hpJ : u * j ∈ J := mul_mem huJ hj
  obtain ⟨l, hl, el, el', hpl⟩ := exists_lev hp
  rw [levM_neg] at el el'
  have hlJ := hL _ hpJ l el el'
  refine ⟨u⁻¹, Subgroup.mem_inf.2 ⟨inv_mem huJ, inv_mem hu⟩, l, Subgroup.mem_inf.2 ⟨hlJ, by rwa [weightLeviGL_neg] at hl⟩,
    l⁻¹ * (u * j), Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hlJ) hpJ, ?_⟩, inv_mem huK, by group⟩
  have := par_norm (inv_mem hl.1) hpl
  have e : l⁻¹ * (u * j) = l⁻¹ * (u * j * l⁻¹) * l⁻¹⁻¹ := by group
  rw [e]; exact this
structure Ctx (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ) (τ : ι → (Fv F v)ˣ) : Prop where
  le : J ≤ IntegralGLSubgroup v ι
  cpt : IsCompact (J : Set (GL ι (Fv F v)))
  facS : ∀ ℓ : ℕ, ∀ j ∈ J, (∀ a c, ν c < ν a → ‖j.val a c‖ ≤ (qv v)⁻¹ ^ ℓ) →
    ∃ n ∈ J ⊓ unipotentRadicalGL ν (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v ν, ∃ n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v), n ∈ PrincipalCongruenceSubgroupGL v ι ℓ ∧ j = n * m * n'
  conN : ∀ n ∈ J ⊓ unipotentRadicalGL ν (Fv F v), dgI τ * n * (dgI τ)⁻¹ ∈ J
  conN' : ∀ n ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v), (dgI τ)⁻¹ * n * dgI τ ∈ J
  ctr : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ ≤ (qv v)⁻¹
  blk : ∀ a b, ν a = ν b → τ a = τ b
structure Act (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ) (L : GL ι (Fv F v) → GL ι (Fv F v)) : Prop where
  anti : ∀ x y, L (x * y) = L y * L x
  invol : ∀ x, L (L x) = x
  cont : Continuous L
  memN : ∀ ℓ : ℕ, ∀ n ∈ J ⊓ unipotentRadicalGL ν (Fv F v), n ∈ PrincipalCongruenceSubgroupGL v ι ℓ → L n ∈ J ⊓ unipotentRadicalGL ν (Fv F v) ∧ L n ∈ PrincipalCongruenceSubgroupGL v ι ℓ
  memN' : ∀ ℓ : ℕ, ∀ n ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v), n ∈ PrincipalCongruenceSubgroupGL v ι ℓ →
    L n ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v) ∧ L n ∈ PrincipalCongruenceSubgroupGL v ι ℓ
variable {J : Subgroup (GL ι (Fv F v))} {τ : ι → (Fv F v)ˣ} {L : GL ι (Fv F v) → GL ι (Fv F v)}
theorem Act.one (A : Act J ν L) : L 1 = 1 := by
  have := A.anti 1 1; rw [one_mul] at this
  exact (mul_eq_left.1 this.symm)
theorem Act.inv (A : Act J ν L) (x : GL ι (Fv F v)) : L x⁻¹ = (L x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← A.anti, mul_inv_cancel, A.one])
theorem conj_inv_rad (τ : ι → (Fv F v)ˣ) {n : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL (-ν) (Fv F v)) :
    (dgI τ)⁻¹ * n * dgI τ ∈ unipotentRadicalGL (-ν) (Fv F v) := by
  have := conj_rad (fun a => (τ a)⁻¹) hn; rwa [← dgI_inv, inv_inv] at this
theorem inv_conj_mem_principalCongruence_succ (C : Ctx J ν τ) {ℓ : ℕ} {n : GL ι (Fv F v)} (hn : n ∈ unipotentRadicalGL (-ν) (Fv F v)) (hl : n ∈ PrincipalCongruenceSubgroupGL v ι ℓ)
    (hK : (dgI τ)⁻¹ * n * dgI τ ∈ IntegralGLSubgroup v ι) : (dgI τ)⁻¹ * n * dgI τ ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) := by
  have e : (dgI τ)⁻¹ * n * dgI τ = dgI (fun a => (τ a)⁻¹) * n * (dgI fun a => (τ a)⁻¹)⁻¹ := by
    rw [← dgI_inv, inv_inv]
  rw [e] at hK ⊢
  refine conj_mem_principalCongruence_succ _ (fun a b h => ?_) hn hl hK
  have := C.ctr b a (by simp only [Pi.neg_apply] at h; omega)
  rw [inv_inv, mul_comm]; exact this
theorem step (C : Ctx J ν τ) (A : Act J ν L) {ℓ : ℕ} {n m n' : GL ι (Fv F v)} (hn : n ∈ J ⊓ unipotentRadicalGL ν (Fv F v))
    (hnl : n ∈ PrincipalCongruenceSubgroupGL v ι ℓ) (hm : m ∈ J ⊓ weightLeviGL v ν) (hn' : n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v)) (hn'l : n' ∈ PrincipalCongruenceSubgroupGL v ι ℓ) :
    ∃ y ∈ J, ∃ n₁ ∈ J ⊓ unipotentRadicalGL ν (Fv F v), ∃ m₁ ∈ J ⊓ weightLeviGL v ν, ∃ n₁' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v),
      n₁ ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) ∧ n₁' ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) ∧
      L y * (n * dgI τ * m * n') * y = n₁ * dgI τ * m₁ * n₁' := by
  set c := dgI τ
  obtain ⟨hnJ, hnr⟩ := Subgroup.mem_inf.1 hn
  obtain ⟨hmJ, hml⟩ := Subgroup.mem_inf.1 hm
  obtain ⟨hn'J, hn'r⟩ := Subgroup.mem_inf.1 hn'
  obtain ⟨hy1, hy1l⟩ := A.memN ℓ _ (inv_mem hn) (inv_mem hnl)
  set y₁ := L n⁻¹
  have eLy1 : L y₁ = n⁻¹ := A.invol _
  obtain ⟨hy1J, hy1r⟩ := Subgroup.mem_inf.1 hy1
  have hx : n' * y₁ ∈ J := mul_mem hn'J hy1J
  obtain ⟨n₂, hn₂, m₂, hm₂, n₂', hn₂', hn₂l, ex⟩ := C.facS ℓ _ hx fun a c' e =>
    rad_entries hn'r (mem_integralGLSubgroup.1 (C.le hn'J)).1 hy1l a c' e
  have hxl : n' * y₁ ∈ PrincipalCongruenceSubgroupGL v ι ℓ := mul_mem hn'l hy1l
  have hmn : m₂ * n₂' ∈ PrincipalCongruenceSubgroupGL v ι ℓ := by
    have : m₂ * n₂' = n₂⁻¹ * (n' * y₁) := by rw [ex]; group
    rw [this]; exact mul_mem (inv_mem hn₂l) hxl
  obtain ⟨-, hn₂'l⟩ := lev_part (Subgroup.mem_inf.1 hm₂).2 (Subgroup.mem_inf.1 hn₂').2 hmn
    (C.le (Subgroup.mem_inf.1 hm₂).1)
  have hmn₂ : m * n₂ * m⁻¹ ∈ J ⊓ unipotentRadicalGL ν (Fv F v) := Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem hmJ (Subgroup.mem_inf.1 hn₂).1) (inv_mem hmJ), par_norm hml.1 (Subgroup.mem_inf.1 hn₂).2⟩
  have hn₃J : c * (m * n₂ * m⁻¹) * c⁻¹ ∈ J := C.conN _ hmn₂
  have hn₃ : c * (m * n₂ * m⁻¹) * c⁻¹ ∈ J ⊓ unipotentRadicalGL ν (Fv F v) :=
    Subgroup.mem_inf.2 ⟨hn₃J, conj_rad τ (Subgroup.mem_inf.1 hmn₂).2⟩
  have hn₃l : c * (m * n₂ * m⁻¹) * c⁻¹ ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) :=
    conj_mem_principalCongruence_succ τ C.ctr (Subgroup.mem_inf.1 hmn₂).2 (principalCongruenceSubgroupGL_conj (C.le hmJ) hn₂l) (C.le hn₃J)
  set n₃ := c * (m * n₂ * m⁻¹) * c⁻¹
  set m₃ := m * m₂
  have hm₃ : m₃ ∈ J ⊓ weightLeviGL v ν := mul_mem hm hm₂
  have e1 : L y₁ * (n * c * m * n') * y₁ = n₃ * c * m₃ * n₂' := by
    rw [eLy1]
    calc n⁻¹ * (n * c * m * n') * y₁ = c * m * (n' * y₁) := by group
      _ = n₃ * c * m₃ * n₂' := by rw [ex]; simp only [n₃, m₃]; group
  obtain ⟨hLn, hLnl⟩ := A.memN' ℓ _ hn₂' hn₂'l
  set y₂ := n₂'⁻¹
  have eLy2 : L y₂ = (L n₂')⁻¹ := A.inv _
  have hLy : L y₂ ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v) := eLy2 ▸ inv_mem hLn
  have hLyl : L y₂ ∈ PrincipalCongruenceSubgroupGL v ι ℓ := eLy2 ▸ inv_mem hLnl
  have hz : L y₂ * n₃ ∈ J := mul_mem (Subgroup.mem_inf.1 hLy).1 hn₃J
  obtain ⟨n₄, hn₄, m₄, hm₄, n₄', hn₄', hn₄l, ez⟩ := C.facS (ℓ + 1) _ hz fun a c' e =>
    rad_entries (Subgroup.mem_inf.1 hLy).2 (mem_integralGLSubgroup.1 (C.le (Subgroup.mem_inf.1 hLy).1)).1 hn₃l a c' e
  have hzl : L y₂ * n₃ ∈ PrincipalCongruenceSubgroupGL v ι ℓ := mul_mem hLyl (principalCongruenceSubgroupGL_anti (Nat.le_succ ℓ) hn₃l)
  have hmn4 : m₄ * n₄' ∈ PrincipalCongruenceSubgroupGL v ι ℓ := by
    have : m₄ * n₄' = n₄⁻¹ * (L y₂ * n₃) := by rw [ez]; group
    rw [this]; exact mul_mem (inv_mem (principalCongruenceSubgroupGL_anti (Nat.le_succ ℓ) hn₄l)) hzl
  obtain ⟨-, hn₄'l⟩ := lev_part (Subgroup.mem_inf.1 hm₄).2 (Subgroup.mem_inf.1 hn₄').2 hmn4
    (C.le (Subgroup.mem_inf.1 hm₄).1)
  have hwJ : c⁻¹ * n₄' * c ∈ J := C.conN' _ hn₄'
  have hwr : c⁻¹ * n₄' * c ∈ unipotentRadicalGL (-ν) (Fv F v) := conj_inv_rad τ (Subgroup.mem_inf.1 hn₄').2
  have hwl : c⁻¹ * n₄' * c ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) := inv_conj_mem_principalCongruence_succ C (Subgroup.mem_inf.1 hn₄').2 hn₄'l (C.le hwJ)
  have hm₃' : m₃ ∈ weightLeviGL v (-ν) := by rw [weightLeviGL_neg]; exact (Subgroup.mem_inf.1 hm₃).2
  have hn₁' : m₃⁻¹ * (c⁻¹ * n₄' * c) * m₃⁻¹⁻¹ ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v) := Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem (inv_mem (Subgroup.mem_inf.1 hm₃).1) hwJ) (inv_mem (inv_mem (Subgroup.mem_inf.1 hm₃).1)),
      par_norm (inv_mem hm₃'.1) hwr⟩
  have hn₁'l : m₃⁻¹ * (c⁻¹ * n₄' * c) * m₃⁻¹⁻¹ ∈ PrincipalCongruenceSubgroupGL v ι (ℓ + 1) :=
    principalCongruenceSubgroupGL_conj (C.le (inv_mem (Subgroup.mem_inf.1 hm₃).1)) hwl
  have hc : m₄ * c = c * m₄ := (dgI_comm_of_mem_levGL τ C.blk (Subgroup.mem_inf.1 hm₄).2).symm
  refine ⟨y₁ * y₂, mul_mem hy1J (inv_mem (Subgroup.mem_inf.1 hn₂').1), n₄, hn₄, m₄ * m₃, mul_mem hm₄ hm₃, _, hn₁',
    hn₄l, hn₁'l, ?_⟩
  calc L (y₁ * y₂) * (n * c * m * n') * (y₁ * y₂) = L y₂ * (L y₁ * (n * c * m * n') * y₁) * y₂ := by
        rw [A.anti]; group
    _ = (L y₂ * n₃) * c * m₃ := by rw [e1]; simp only [y₂]; group
    _ = n₄ * (m₄ * c) * (c⁻¹ * n₄' * c) * m₃ := by rw [ez]; group
    _ = n₄ * (c * m₄) * (c⁻¹ * n₄' * c) * m₃ := by rw [hc]
    _ = _ := by group
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → ℤ}
  {J : Subgroup (GL ι (Fv F v))} {τ : ι → (Fv F v)ˣ} {L : GL ι (Fv F v) → GL ι (Fv F v)}
theorem iter (C : Ctx J ν τ) (A : Act J ν L) {n m n' : GL ι (Fv F v)} (hn : n ∈ J ⊓ unipotentRadicalGL ν (Fv F v))
    (hm : m ∈ J ⊓ weightLeviGL v ν) (hn' : n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v)) (k : ℕ) :
    ∃ y ∈ J, ∃ n₁ ∈ J ⊓ unipotentRadicalGL ν (Fv F v), ∃ m₁ ∈ J ⊓ weightLeviGL v ν, ∃ n₁' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v),
      n₁ ∈ PrincipalCongruenceSubgroupGL v ι k ∧ n₁' ∈ PrincipalCongruenceSubgroupGL v ι k ∧ L y * (n * dgI τ * m * n') * y = n₁ * dgI τ * m₁ * n₁' := by
  induction k with
  | zero => exact ⟨1, one_mem _, n, hn, m, hm, n', hn', by rw [principalCongruenceSubgroupGL_zero]; exact C.le (Subgroup.mem_inf.1 hn).1,
      by rw [principalCongruenceSubgroupGL_zero]; exact C.le (Subgroup.mem_inf.1 hn').1, by rw [A.one]; group⟩
  | succ k ih =>
    obtain ⟨y, hy, n₁, hn₁, m₁, hm₁, n₁', hn₁', h1, h2, e⟩ := ih
    obtain ⟨y', hy', n₂, hn₂, m₂, hm₂, n₂', hn₂', h3, h4, e'⟩ := step C A hn₁ h1 hm₁ hn₁' h2
    exact ⟨y * y', mul_mem hy hy', n₂, hn₂, m₂, hm₂, n₂', hn₂', h3, h4, by rw [← e', ← e, A.anti]; group⟩
theorem contr (C : Ctx J ν τ) (A : Act J ν L) {n m n' : GL ι (Fv F v)} (hn : n ∈ J ⊓ unipotentRadicalGL ν (Fv F v))
    (hm : m ∈ J ⊓ weightLeviGL v ν) (hn' : n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v)) :
    ∃ y ∈ J, ∃ m₀ ∈ J ⊓ weightLeviGL v ν, L y * (n * dgI τ * m * n') * y = dgI τ * m₀ := by
  choose Y hY N1 hN1 M1 hM1 N2 hN2 hK1 hK2 e using iter C A hn hm hn'
  have hS : IsCompact ((J : Set (GL ι (Fv F v))) ×ˢ ((J ⊓ weightLeviGL v ν : Subgroup _) : Set (GL ι (Fv F v)))) := by
    rw [Subgroup.coe_inf]; exact C.cpt.prod (C.cpt.inter_right isClosed_weightLeviGL)
  obtain ⟨⟨y, m₀⟩, hym, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := fun k => (Y k, M1 k)) fun k => ⟨hY k, hM1 k⟩
  have hc : ∀ N : ℕ → GL ι (Fv F v), (∀ k, N k ∈ PrincipalCongruenceSubgroupGL v ι k) → Tendsto (fun i => N (φ i)) atTop (𝓝 1) :=
    fun N hN => (principalCongruenceSubgroupGL_basis.tendsto_right_iff).2 fun m _ =>
      Filter.eventually_atTop.2 ⟨m, fun i hi => principalCongruenceSubgroupGL_anti (hi.trans (hφ.id_le i)) (hN (φ i))⟩
  have hy : Tendsto (fun i => Y (φ i)) atTop (𝓝 y) := (continuous_fst.tendsto _).comp hlim
  have hm0 : Tendsto (fun i => M1 (φ i)) atTop (𝓝 m₀) := (continuous_snd.tendsto _).comp hlim
  have lhs : Tendsto (fun i => L (Y (φ i)) * (n * dgI τ * m * n') * Y (φ i)) atTop
      (𝓝 (L y * (n * dgI τ * m * n') * y)) := (((A.cont.tendsto y).comp hy).mul_const _).mul hy
  have rhs : Tendsto (fun i => N1 (φ i) * dgI τ * M1 (φ i) * N2 (φ i)) atTop (𝓝 (1 * dgI τ * m₀ * 1)) :=
    (((hc N1 hK1).mul_const _).mul hm0).mul (hc N2 hK2)
  simp only [← e] at rhs
  refine ⟨y, hym.1, m₀, hym.2, ?_⟩
  have := tendsto_nhds_unique lhs rhs
  rw [this]; group
theorem Ctx.exists_iwahori_factorisation (C : Ctx J ν τ) {j : GL ι (Fv F v)} (hj : j ∈ J) :
    ∃ n ∈ J ⊓ unipotentRadicalGL ν (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v ν, ∃ n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v), j = n * m * n' := by
  obtain ⟨n, hn, m, hm, n', hn', -, e⟩ := C.facS 0 j hj fun a c _ => by
    rw [pow_zero]; exact (mem_integralGLSubgroup.1 (C.le hj)).1 a c
  exact ⟨n, hn, m, hm, n', hn', e⟩
theorem decomp (C : Ctx J ν τ) {j₁ j₂ : GL ι (Fv F v)} (h₁ : j₁ ∈ J) (h₂ : j₂ ∈ J) :
    ∃ n ∈ J ⊓ unipotentRadicalGL ν (Fv F v), ∃ m ∈ J ⊓ weightLeviGL v ν, ∃ n' ∈ J ⊓ unipotentRadicalGL (-ν) (Fv F v),
      j₁ * dgI τ * j₂ = n * dgI τ * m * n' := by
  obtain ⟨n, hn, m, hm, n', hn', e1⟩ := C.exists_iwahori_factorisation h₁
  have hw : (dgI τ)⁻¹ * n' * dgI τ ∈ J := C.conN' _ hn'
  obtain ⟨n₃, hn₃, m₃, hm₃, n₃', hn₃', e3⟩ := C.exists_iwahori_factorisation (mul_mem hw h₂)
  have hmn : m * n₃ * m⁻¹ ∈ J ⊓ unipotentRadicalGL ν (Fv F v) := Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem (Subgroup.mem_inf.1 hm).1 (Subgroup.mem_inf.1 hn₃).1) (inv_mem (Subgroup.mem_inf.1 hm).1),
      par_norm (Subgroup.mem_inf.1 hm).2.1 (Subgroup.mem_inf.1 hn₃).2⟩
  have hn₀ : dgI τ * (m * n₃ * m⁻¹) * (dgI τ)⁻¹ ∈ J ⊓ unipotentRadicalGL ν (Fv F v) :=
    Subgroup.mem_inf.2 ⟨C.conN _ hmn, conj_rad τ (Subgroup.mem_inf.1 hmn).2⟩
  have hc : m * dgI τ = dgI τ * m := (dgI_comm_of_mem_levGL τ C.blk (Subgroup.mem_inf.1 hm).2).symm
  refine ⟨n * (dgI τ * (m * n₃ * m⁻¹) * (dgI τ)⁻¹), mul_mem hn hn₀, m * m₃, mul_mem hm hm₃, n₃', hn₃', ?_⟩
  calc j₁ * dgI τ * j₂ = n * (m * dgI τ) * ((dgI τ)⁻¹ * n' * dgI τ * j₂) := by rw [e1]; group
    _ = n * (dgI τ * m) * (n₃ * m₃ * n₃') := by rw [hc, e3]
    _ = _ := by group
theorem claimA (C : Ctx J ν τ) (A : Act J ν L) {j₁ j₂ : GL ι (Fv F v)} (h₁ : j₁ ∈ J) (h₂ : j₂ ∈ J) :
    ∃ y ∈ J, ∃ m₀ ∈ J ⊓ weightLeviGL v ν, L y * (j₁ * dgI τ * j₂) * y = dgI τ * m₀ := by
  obtain ⟨n, hn, m, hm, n', hn', e⟩ := decomp C h₁ h₂
  rw [e]; exact contr C A hn hm hn'
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → ℤ}
theorem zero_of_bound {x : Fv F v} {B r : ℝ} (hr : r < 1) (h : ∀ k : ℕ, ‖x‖ ≤ r ^ k * B) : x = 0 := by
  by_contra hx
  have hp : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hB : 0 < B := by have := h 0; rw [pow_zero, one_mul] at this; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hp hB) hr
  have := h k
  rw [lt_div_iff₀ hB] at hk; linarith
theorem dgI_pow (τ : ι → (Fv F v)ˣ) (k : ℕ) : dgI τ ^ k = dgI fun a => τ a ^ k := by
  induction k with
  | zero => exact Units.ext (by simp [dgI])
  | succ k ih => rw [pow_succ, ih]; exact Units.ext (by simp [dgI, pow_succ])
theorem entry_bound (w : Matrix ι ι (Fv F v)) {x y : GL ι (Fv F v)} (hx : x ∈ IntegralGLSubgroup v ι) (hy : y ∈ IntegralGLSubgroup v ι) (a b) :
    ‖(x.val * w * y.val) a b‖ ≤ ∑ a, ∑ b, ‖w a b‖ := by
  have hB : ∀ a b, ‖w a b‖ ≤ ∑ a, ∑ b, ‖w a b‖ := fun a b =>
    (Finset.single_le_sum (f := fun b => ‖w a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖w a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ a))
  have h0 : 0 ≤ ∑ a, ∑ b, ‖w a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact (norm_mul_entry_le_nonarchimedean (mul_nonneg zero_le_one h0) zero_le_one (norm_mul_entry_le_nonarchimedean zero_le_one h0 (mem_integralGLSubgroup.1 hx).1 hB) (mem_integralGLSubgroup.1 hy).1 a b).trans_eq
    (by ring)
theorem dgI_matrix_conj_apply (τ : ι → (Fv F v)ˣ) (X : Matrix ι ι (Fv F v)) (a b) :
    ((dgI τ).val * X * ((dgI τ)⁻¹).val) a b = (τ a).val * X a b * (τ b)⁻¹.val := by
  rw [dgI_inv]; simp [dgI, diagonal_mul, mul_diagonal]
theorem conj_bound (τ : ι → (Fv F v)ˣ) (k : ℕ) (w : Matrix ι ι (Fv F v)) {x y : GL ι (Fv F v)} (hx : x ∈ IntegralGLSubgroup v ι)
    (hy : y ∈ IntegralGLSubgroup v ι) (a b) : ‖((dgI τ ^ k).val * (x.val * w * y.val) * ((dgI τ ^ k)⁻¹).val) a b‖ ≤
      (‖(τ a).val‖ * ‖(τ b)⁻¹.val‖) ^ k * ∑ a, ∑ b, ‖w a b‖ := by
  rw [dgI_pow, dgI_matrix_conj_apply, norm_mul, norm_mul, mul_pow]
  simp only [Units.val_pow_eq_pow_val, norm_pow]
  have h1 := entry_bound w hx hy a b
  have e : ‖((τ b) ^ k)⁻¹.val‖ = ‖(τ b)⁻¹.val‖ ^ k := by rw [← inv_pow, Units.val_pow_eq_pow_val, norm_pow]
  rw [e]
  calc ‖(τ a).val‖ ^ k * ‖(x.val * w * y.val) a b‖ * ‖(τ b)⁻¹.val‖ ^ k
      = ‖(τ a).val‖ ^ k * ‖(τ b)⁻¹.val‖ ^ k * ‖(x.val * w * y.val) a b‖ := by ring
    _ ≤ ‖(τ a).val‖ ^ k * ‖(τ b)⁻¹.val‖ ^ k * ∑ a, ∑ b, ‖w a b‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
theorem semi_pow {A B : GL ι (Fv F v)} {w : Matrix ι ι (Fv F v)} (e : w * A.val = B.val * w) (k : ℕ) :
    w * (A ^ k).val = (B ^ k).val * w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, e,
      ← Matrix.mul_assoc]
theorem sylvester_offBlock_eq_zero {τ : ι → (Fv F v)ˣ} (hτ : ∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖(τ b)⁻¹.val‖ ≤ (qv v)⁻¹)
    (hblk : ∀ a b, ν a = ν b → τ a = τ b) {m₁ m₂ : GL ι (Fv F v)} (h₁ : m₁ ∈ IntegralGLSubgroup v ι) (h₁' : m₁ ∈ weightLeviGL v ν)
    (h₂ : m₂ ∈ IntegralGLSubgroup v ι) (h₂' : m₂ ∈ weightLeviGL v ν) {w : Matrix ι ι (Fv F v)}
    (e : w * (dgI τ * m₁).val = (dgI τ * m₂).val * w) (a b : ι) (hab : ν a ≠ ν b) : w a b = 0 := by
  have hc1 : Commute (dgI τ) m₁ := dgI_comm_of_mem_levGL τ hblk h₁'
  have hc2 : Commute (dgI τ) m₂ := dgI_comm_of_mem_levGL τ hblk h₂'
  have hpow : ∀ k : ℕ, w * ((dgI τ * m₁) ^ k).val = ((dgI τ * m₂) ^ k).val * w := semi_pow e
  have hq := inv_residueCard_lt_one₂ v
  have hB : 0 ≤ ∑ a, ∑ b, ‖w a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases lt_or_gt_of_ne hab with h | h
  ·
    refine zero_of_bound (B := ∑ a, ∑ b, ‖w a b‖) hq fun k => ?_
    have hk := hpow k
    rw [hc1.mul_pow, hc2.mul_pow] at hk
    have hcm : dgI τ ^ k * m₂ ^ k = m₂ ^ k * dgI τ ^ k := (hc2.pow_pow k k).eq
    have ew : w = ((dgI τ ^ k)⁻¹).val * ((m₂ ^ k)⁻¹.val * w * (m₁ ^ k).val) * (((dgI τ ^ k)⁻¹)⁻¹).val := by
      rw [inv_inv]
      calc w = ((dgI τ ^ k * m₂ ^ k)⁻¹ * (dgI τ ^ k * m₂ ^ k)).val * w := by rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
        _ = ((dgI τ ^ k * m₂ ^ k)⁻¹).val * (w * (dgI τ ^ k * m₁ ^ k).val) := by rw [Units.val_mul, Matrix.mul_assoc, ← hk]
        _ = _ := by
          rw [hcm, _root_.mul_inv_rev, (hc1.pow_pow k k).eq]
          simp only [Units.val_mul, Matrix.mul_assoc]
    nth_rewrite 1 [ew]; rw [← inv_pow, dgI_inv]
    refine (conj_bound _ k w (inv_mem (pow_mem h₂ k)) (pow_mem h₁ k) a b).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ k) hB)
    have := hτ b a h
    rw [inv_inv, mul_comm]; exact this
  ·
    refine zero_of_bound (B := ∑ a, ∑ b, ‖w a b‖) hq fun k => ?_
    have hk := hpow k
    rw [hc1.mul_pow, hc2.mul_pow] at hk
    have ew : w = (dgI τ ^ k).val * ((m₂ ^ k).val * w * (m₁ ^ k)⁻¹.val) * ((dgI τ ^ k)⁻¹).val := by
      calc w = w * ((dgI τ ^ k * m₁ ^ k) * (dgI τ ^ k * m₁ ^ k)⁻¹).val := by rw [mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = (dgI τ ^ k * m₂ ^ k).val * w * ((dgI τ ^ k * m₁ ^ k)⁻¹).val := by rw [Units.val_mul, ← Matrix.mul_assoc, hk]
        _ = _ := by
          rw [_root_.mul_inv_rev]
          simp only [Units.val_mul, Matrix.mul_assoc]
    nth_rewrite 1 [ew]
    exact (conj_bound _ k w (pow_mem h₂ k) (inv_mem (pow_mem h₁ k)) a b).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hτ a b h) k) hB)
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] {ν : ι → ℤ}
def Blk (ν : ι → ℤ) (X : Matrix ι ι R) : Prop := ∀ a b, ν a ≠ ν b → X a b = 0
def Sat (ν : ι → ℤ) (S : ι → Prop) : Prop := ∀ a b, ν a = ν b → (S a ↔ S b)
def pp (S : ι → Prop) (X Y : Matrix ι ι R) : Matrix ι ι R := of fun a b => if S a then X a b else Y a b
theorem Blk.one : Blk ν (1 : Matrix ι ι R) := fun a b e => one_apply_ne (by rintro rfl; exact e rfl)
theorem Blk.mul {X Y : Matrix ι ι R} (hX : Blk ν X) (hY : Blk ν Y) : Blk ν (X * Y) := fun a b e => by
  rw [mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : ν a = ν c
  · rw [hY c b (by rw [← h]; exact e), mul_zero]
  · rw [hX a c h, zero_mul]
theorem Blk.add {X Y : Matrix ι ι R} (hX : Blk ν X) (hY : Blk ν Y) : Blk ν (X + Y) := fun a b e => by
  rw [Matrix.add_apply, hX a b e, hY a b e, add_zero]
theorem Blk.diag (f : ι → R) : Blk ν (diagonal f) := fun a b e => diagonal_apply_ne _ (by rintro rfl; exact e rfl)
theorem Blk.pp {S : ι → Prop} {X Y : Matrix ι ι R} (hX : Blk ν X) (hY : Blk ν Y) : Blk ν (pp S X Y) := fun a b e => by
  simp only [UnitaryBaseChange.LocalDoubleCosetMatching.pp, of_apply]; split_ifs; exacts [hX a b e, hY a b e]
theorem pp_mul_eq_pp_mul_mul (S : ι → Prop) (X Y Z : Matrix ι ι R) : pp S X Y * Z = pp S (X * Z) (Y * Z) := by
  ext a b; simp only [pp, of_apply, mul_apply]; split_ifs <;> rfl
theorem mul_piecewiseMatrix {S : ι → Prop} (hS : Sat ν S) {Z : Matrix ι ι R} (hZ : Blk ν Z) (X Y : Matrix ι ι R) :
    Z * pp S X Y = pp S (Z * X) (Z * Y) := by
  ext a b; simp only [pp, of_apply, mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e : ν a = ν c
    · rw [if_pos ((hS a c e).1 h)]
    · rw [hZ a c e, zero_mul, zero_mul]
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e : ν a = ν c
    · rw [if_neg (fun h' => h ((hS a c e).2 h'))]
    · rw [hZ a c e, zero_mul, zero_mul]
theorem pp_mul_pp_of_block {S : ι → Prop} (hS : Sat ν S) {X Y X' Y' : Matrix ι ι R} (hX : Blk ν X) (hY : Blk ν Y) :
    pp S X Y * pp S X' Y' = pp S (X * X') (Y * Y') := by
  rw [pp_mul_eq_pp_mul_mul]
  ext a b; simp only [pp, of_apply, mul_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e : ν a = ν c
    · rw [if_pos ((hS a c e).1 h)]
    · rw [hX a c e, zero_mul, zero_mul]
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e : ν a = ν c
    · rw [if_neg (fun h' => h ((hS a c e).2 h'))]
    · rw [hY a c e, zero_mul, zero_mul]
theorem aux_self (S : ι → Prop) (X : Matrix ι ι R) : pp S X X = X := by ext a b; simp [pp]
theorem pp_apply_of_mem {S : ι → Prop} {X Y : Matrix ι ι R} {a : ι} (h : S a) (b) : pp S X Y a b = X a b := by
  simp [pp, h]
theorem pp_apply_of_not_mem {S : ι → Prop} {X Y : Matrix ι ι R} {a : ι} (h : ¬ S a) (b) : pp S X Y a b = Y a b := by
  simp [pp, h]
section st
variable [StarRing R] {s : IndexInvolution ι}
def mi (s : IndexInvolution ι) (X : Matrix ι ι R) : PermutedInvolutionMatrix s R := X
theorem m_mi_eq_self (X : Matrix ι ι R) : (mi s X).m = X := rfl
theorem stE (x : PermutedInvolutionMatrix s R) (a b : ι) : (star x).m a b = star (x.m (s.σ b) (s.σ a)) := by
  have hb : ∀ j, (b = s.σ j ↔ s.σ b = j) := fun j => ⟨fun h => by rw [h, s.inv], fun h => by rw [← h, s.inv]⟩
  rw [PermutedInvolutionMatrix.star_def]; simp [InvolutionPermutationMatrix, mul_apply, conjTranspose_apply, hb]
theorem Blk.star (hν : ∀ a, ν (s.σ a) = -ν a) {X : PermutedInvolutionMatrix s R} (hX : Blk ν X.m) : Blk ν (star X).m := fun a b e => by
  rw [stE, hX _ _ (by rw [hν, hν]; omega), star_zero]
theorem star_piecewiseMatrix (hν : ∀ a, ν (s.σ a) = -ν a) {S : ι → Prop} (hS : Sat ν S) {X Y : PermutedInvolutionMatrix s R} (hX : Blk ν X.m)
    (hY : Blk ν Y.m) : (star (mi s (pp S X.m Y.m))).m = pp (fun a => S (s.σ a)) (star X).m (star Y).m := by
  refine Matrix.ext fun a b => ?_
  rw [stE, m_mi_eq_self]
  by_cases e : ν a = ν b
  · have e' : S (s.σ b) ↔ S (s.σ a) := hS _ _ (by rw [hν, hν, e])
    simp only [pp, of_apply, stE]
    by_cases h : S (s.σ a)
    · rw [if_pos (e'.2 h), if_pos h]
    · rw [if_neg (fun h' => h (e'.1 h')), if_neg h]
  · have e' : ν (s.σ b) ≠ ν (s.σ a) := by rw [hν, hν]; omega
    rw [(Blk.pp (S := S) hX hY) _ _ e', star_zero]
    simp only [pp, of_apply, stE, hX _ _ e', hY _ _ e', star_zero, ite_self]
end st
abbrev I0 (ν : ι → ℤ) : Type := {a : ι // ν a = 0}
def zeroWeightInvolution (s : IndexInvolution ι) (hν : ∀ a, ν (s.σ a) = -ν a) : IndexInvolution (I0 ν) :=
  ⟨fun a => ⟨s.σ a, by rw [hν, a.2, neg_zero]⟩, fun a => Subtype.ext (s.inv a)⟩
def res (ν : ι → ℤ) (X : Matrix ι ι R) : Matrix (I0 ν) (I0 ν) R := X.submatrix Subtype.val Subtype.val
def ext (ν : ι → ℤ) (Z : Matrix (I0 ν) (I0 ν) R) : Matrix ι ι R :=
  of fun a b => if h : ν a = 0 ∧ ν b = 0 then Z ⟨a, h.1⟩ ⟨b, h.2⟩ else (1 : Matrix ι ι R) a b
theorem res_mul {X : Matrix ι ι R} (hX : Blk ν X) (Y : Matrix ι ι R) : res ν (X * Y) = res ν X * res ν Y := by
  ext a b
  simp only [res, submatrix_apply, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => ν c = 0), Finset.sum_eq_zero
    (s := (Finset.univ : Finset {c // ¬ ν c = 0})) fun c _ => by rw [hX a.1 c.1 (by rw [a.2]; exact Ne.symm c.2), zero_mul],
    add_zero]
theorem res_one : res ν (1 : Matrix ι ι R) = 1 := by
  ext a b; simp [res, one_apply, Subtype.ext_iff]
theorem Blk.ext (Z : Matrix (I0 ν) (I0 ν) R) : Blk ν (ext ν Z) := fun a b e => by
  simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply]
  rw [dif_neg (fun h => e (h.1.trans h.2.symm)), one_apply_ne (by rintro rfl; exact e rfl)]
theorem res_ext (Z : Matrix (I0 ν) (I0 ν) R) : res ν (ext ν Z) = Z := by
  ext a b; simp [res, UnitaryBaseChange.LocalDoubleCosetMatching.ext, a.2, b.2]
theorem ext_one : ext ν (1 : Matrix (I0 ν) (I0 ν) R) = 1 := by
  ext a b; simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply]; split_ifs with h
  · simp [one_apply, Subtype.ext_iff]
  · rfl
theorem mid_eq {A B : Matrix ι ι R} (hA : Blk ν A) (hB : Blk ν B) (h : res ν A = res ν B) (a b : ι) (ha : ν a = 0) :
    A a b = B a b := by
  by_cases hb : ν b = 0
  · exact congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩
  · rw [hA a b (by rw [ha]; exact Ne.symm hb), hB a b (by rw [ha]; exact Ne.symm hb)]
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → ℤ}
  {J : Subgroup (GL ι (Fv F v))}
theorem act_inv : Act J ν (fun g : GL ι (Fv F v) => g⁻¹) where
  anti x y := _root_.mul_inv_rev x y
  invol x := inv_inv x
  cont := continuous_inv
  memN ℓ n hn hl := ⟨inv_mem hn, inv_mem hl⟩
  memN' ℓ n hn hl := ⟨inv_mem hn, inv_mem hl⟩
variable [StarRing (Fv F v)] (s : IndexInvolution ι)
def TransportedInvolutionGL (g : GL ι (Fv F v)) : GL ι (Fv F v) := tg s (star ((tg s).symm g))
variable {s}
theorem cont_star_k (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) : Continuous (star : Fv F v → Fv F v) := by
  have : Isometry (starAddEquiv : Fv F v ≃+ Fv F v) :=
    AddMonoidHomClass.isometry_of_norm _ fun x => hst x
  exact this.continuous
theorem cont_stM (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) :
    Continuous fun X : Matrix ι ι (Fv F v) => (star (mi s X)).m := by
  have hc := cont_star_k hst
  refine continuous_pi fun a => continuous_pi fun b => ?_
  have e : (fun X : Matrix ι ι (Fv F v) => (star (mi s X)).m a b) = fun X => star (X (s.σ b) (s.σ a)) :=
    funext fun X => stE _ a b
  rw [e]
  exact hc.comp ((continuous_apply (s.σ a)).comp (continuous_apply (s.σ b)))
theorem act_star (hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖) (hν : ∀ a, ν (s.σ a) = -ν a)
    (hJ : ∀ g : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s g ∈ J → tg s (star g) ∈ J) : Act J ν (TransportedInvolutionGL s) where
  anti x y := by simp only [TransportedInvolutionGL, map_mul, star_mul]
  invol x := by simp only [TransportedInvolutionGL, MulEquiv.symm_apply_apply, star_star, MulEquiv.apply_symm_apply]
  cont := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (cont_stM hst).comp Units.continuous_val
    · have : (fun x : GL ι (Fv F v) => ((TransportedInvolutionGL s x)⁻¹ : GL ι (Fv F v)).val) =
          fun x => (star (mi s (x⁻¹).val)).m := by
        funext x; simp only [TransportedInvolutionGL, ← map_inv, ← star_inv]; rfl
      rw [this]; exact (cont_stM hst).comp Units.continuous_coe_inv
  memN ℓ n hn hl := ⟨Subgroup.mem_inf.2 ⟨hJ _ (Subgroup.mem_inf.1 hn).1, star_rad hν (Subgroup.mem_inf.1 hn).2⟩,
    star_K hst hl⟩
  memN' ℓ n hn hl := ⟨Subgroup.mem_inf.2 ⟨hJ _ (Subgroup.mem_inf.1 hn).1,
    star_rad (ν := -ν) (fun a => by simp [hν]) (Subgroup.mem_inf.1 hn).2⟩, star_K hst hl⟩
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
def UUg [StarRing (Fv F v)] (s : IndexInvolution ι) : Subgroup (GL ι (Fv F v)) := (UnitarySubgroupOfUnits (PermutedInvolutionMatrix s (Fv F v))).map (tg s).toMonoidHom
def ContractionCongruenceSubgroup : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι]
  (j : ℕ), 1 ≤ j → ∀ (ν : ι → ℤ) (τ : ι → (Fv F v)ˣ), (∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv v)⁻¹) →
  (∀ a b, ν a = ν b → τ a = τ b) → Ctx (PrincipalCongruenceSubgroupGL v ι j) ν τ
def ContractionIwahori : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι]
  (o ν : ι → ℤ) (τ : ι → (Fv F v)ˣ), (∀ a b, o a ≤ o b → ν b ≤ ν a) →
  (∀ a b, ν b < ν a → ‖(τ a).val‖ * ‖((τ b)⁻¹).val‖ ≤ (qv v)⁻¹) → (∀ a b, ν a = ν b → τ a = τ b) → Ctx (OrderedIwahoriSubgroup v o) ν τ
def ContractionUnitary : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] (ι : Type) [Fintype ι]
  [DecidableEq ι] (s : IndexInvolution ι) (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ) (τ : ι → (Fv F v)ˣ),
  (∀ x : Fv F v, ‖star x‖ = ‖x‖) → (∀ a, ν (s.σ a) = -ν a) → (∀ g : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s g ∈ J → tg s (star g) ∈ J) →
  star ((tg s).symm (dgI τ)) * (tg s).symm (dgI τ) = 1 → Ctx J ν τ → Ctx (J ⊓ UUg s) ν τ
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R] {ν : ι → ℤ}
def pp3 (ν : ι → ℤ) (A B C : Matrix ι ι R) : Matrix ι ι R := pp (fun a => 0 < ν a) A (pp (fun a => ν a = 0) B C)
theorem sat_pos : Sat ν (fun a => 0 < ν a) := fun a b e => by show 0 < ν a ↔ 0 < ν b; rw [e]
theorem satZ : Sat ν (fun a => ν a = 0) := fun a b e => by show ν a = 0 ↔ ν b = 0; rw [e]
theorem pp3_apply_of_pos {A B C : Matrix ι ι R} {a : ι} (h : 0 < ν a) (b) : pp3 ν A B C a b = A a b :=
  pp_apply_of_mem (S := fun a => 0 < ν a) h b
theorem pp3_apply_of_eq_zero {A B C : Matrix ι ι R} {a : ι} (h : ν a = 0) (b) : pp3 ν A B C a b = B a b := by
  rw [pp3, pp_apply_of_not_mem (S := fun a => 0 < ν a) (by simp [h]), pp_apply_of_mem (S := fun a => ν a = 0) h]
theorem pp3_apply_of_neg {A B C : Matrix ι ι R} {a : ι} (h : ν a < 0) (b) : pp3 ν A B C a b = C a b := by
  rw [pp3, pp_apply_of_not_mem (S := fun a => 0 < ν a) (by show ¬ 0 < ν a; omega),
    pp_apply_of_not_mem (S := fun a => ν a = 0) (by show ¬ ν a = 0; omega)]
theorem eq_pp3_of_rows {X A B C : Matrix ι ι R} (hA : ∀ a, 0 < ν a → ∀ b, X a b = A a b) (hB : ∀ a, ν a = 0 → ∀ b, X a b = B a b)
    (hC : ∀ a, ν a < 0 → ∀ b, X a b = C a b) : X = pp3 ν A B C := by
  ext a b
  rcases lt_trichotomy (ν a) 0 with h | h | h
  · rw [pp3_apply_of_neg h, hC a h]
  · rw [pp3_apply_of_eq_zero h, hB a h]
  · rw [pp3_apply_of_pos h, hA a h]
theorem pp3_self (X : Matrix ι ι R) : pp3 ν X X X = X := (eq_pp3_of_rows (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl).symm
theorem Blk.pp3 {A B C : Matrix ι ι R} (hA : Blk ν A) (hB : Blk ν B) (hC : Blk ν C) : Blk ν (pp3 ν A B C) :=
  hA.pp (hB.pp hC)
theorem pp3_mul_pp3 {A B C A' B' C' : Matrix ι ι R} (hA : Blk ν A) (hB : Blk ν B) (hC : Blk ν C) :
    pp3 ν A B C * pp3 ν A' B' C' = pp3 ν (A * A') (B * B') (C * C') := by
  rw [pp3, pp3, pp_mul_pp_of_block sat_pos hA (hB.pp hC), pp_mul_pp_of_block satZ hB hC]; rfl
theorem mul_pp3 {Z : Matrix ι ι R} (hZ : Blk ν Z) (A B C : Matrix ι ι R) :
    Z * pp3 ν A B C = pp3 ν (Z * A) (Z * B) (Z * C) := by
  rw [pp3, pp3, mul_piecewiseMatrix sat_pos hZ, mul_piecewiseMatrix satZ hZ]
theorem pp3_mul_right (A B C Z : Matrix ι ι R) : pp3 ν A B C * Z = pp3 ν (A * Z) (B * Z) (C * Z) := by
  rw [pp3, pp3, pp_mul_eq_pp_mul_mul, pp_mul_eq_pp_mul_mul]
section st
variable [StarRing R] (s : IndexInvolution ι)
def stM (X : Matrix ι ι R) : Matrix ι ι R := (star (mi s X)).m
variable {s}
theorem stM_apply (X : Matrix ι ι R) (a b : ι) : stM s X a b = star (X (s.σ b) (s.σ a)) := stE _ a b
theorem stM_mul (X Y : Matrix ι ι R) : stM s (X * Y) = stM s Y * stM s X :=
  congrArg PermutedInvolutionMatrix.m (star_mul (mi s X) (mi s Y))
theorem stM_stM (X : Matrix ι ι R) : stM s (stM s X) = X := congrArg PermutedInvolutionMatrix.m (star_star (mi s X))
theorem stM_one : stM s (1 : Matrix ι ι R) = 1 := congrArg PermutedInvolutionMatrix.m (star_one (PermutedInvolutionMatrix s R))
theorem stM_val (g : (PermutedInvolutionMatrix s R)ˣ) : (star g).val.m = stM s g.val.m := rfl
theorem Blk.stM (hν : ∀ a, ν (s.σ a) = -ν a) {X : Matrix ι ι R} (hX : Blk ν X) : Blk ν (stM s X) :=
  Blk.star (X := mi s X) hν hX
theorem stM_pp3 (hν : ∀ a, ν (s.σ a) = -ν a) {A B C : Matrix ι ι R} (hA : Blk ν A) (hB : Blk ν B) (hC : Blk ν C) :
    stM s (pp3 ν A B C) = pp3 ν (stM s C) (stM s B) (stM s A) := by
  have hP := hA.pp3 hB hC
  refine eq_pp3_of_rows (fun a h b => ?_) (fun a h b => ?_) fun a h b => ?_ <;> rw [stM_apply, stM_apply]
  · by_cases e : ν b = ν a
    · rw [pp3_apply_of_neg (by rw [hν, e]; omega)]
    · rw [hP _ _ (by rw [hν, hν]; omega), hC _ _ (by rw [hν, hν]; omega)]
  · by_cases e : ν b = ν a
    · rw [pp3_apply_of_eq_zero (by rw [hν, e, h, neg_zero])]
    · rw [hP _ _ (by rw [hν, hν]; omega), hB _ _ (by rw [hν, hν]; omega)]
  · by_cases e : ν b = ν a
    · rw [pp3_apply_of_pos (by rw [hν, e]; omega)]
    · rw [hP _ _ (by rw [hν, hν]; omega), hA _ _ (by rw [hν, hν]; omega)]
end st
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
structure Setup [StarRing (Fv F v)] (s : IndexInvolution ι) (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ)
    (hν : ∀ a, ν (s.σ a) = -ν a) (τ τs : ι → (Fv F v)ˣ) (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) (j₀ : ℕ) : Prop where
  hst : ∀ x : Fv F v, ‖star x‖ = ‖x‖
  ht : tg s t = dgI τ
  hs : tg s (twistedNorm₂ t) = dgI τs
  C : Ctx J ν τ
  Cs : Ctx J ν τs
  Js : ∀ g : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s g ∈ J → tg s (star g) ∈ J
  patch : ∀ A B C : GL ι (Fv F v), A ∈ J ⊓ weightLeviGL v ν → B ∈ J ⊓ weightLeviGL v ν → C ∈ J ⊓ weightLeviGL v ν →
    ∃ X ∈ J, X.val = pp3 ν A.val B.val C.val
  mid : ∀ Z : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ, Z ∈ NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val ↔ ∃ X ∈ J, X.val = ext ν Z.val.m
  exists_middleBlock : ∀ X ∈ J ⊓ weightLeviGL v ν, ∃ Z ∈ NormCongruenceLevel (zeroWeightInvolution s hν) (fun _ _ => j₀) (unif v).val, Z.val.m = res ν X.val
  sep : ∀ X : GL ι (Fv F v), X ∈ weightLeviGL v ν → (dgI τs * X).val.charpoly.Separable → (res ν X.val).charpoly.Separable
def MainC [StarRing (Fv F v)] (s : IndexInvolution ι) (J : Subgroup (GL ι (Fv F v))) (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) : Prop :=
  ∀ γ : (PermutedInvolutionMatrix s (Fv F v))ˣ, γ.val.m.charpoly.Separable → (∃ h, star h = h ∧ star γ * h * γ = h) →
  ∃ d, MatchingRealisedBy (J.comap (tg s).toMonoidHom)
    (fun g => if g ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t) then 1 else 0)
    (fun x => if x ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom) t then 1 else 0) γ d
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {s : IndexInvolution ι} {J : Subgroup (GL ι (Fv F v))} {ν : ι → ℤ} {hν : ∀ a, ν (s.σ a) = -ν a} {τ τs : ι → (Fv F v)ˣ}
  {t : (PermutedInvolutionMatrix s (Fv F v))ˣ} {j₀ : ℕ}
theorem tg_mem_UUg_iff {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} : tg s g ∈ UUg s ↔ g ∈ UnitarySubgroupOfUnits (PermutedInvolutionMatrix s (Fv F v)) := by
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨g, h, rfl⟩⟩
  have : x = g := (tg s).injective e
  rwa [← this]
theorem exists_twisted_conj_eq_mul_levi (S : Setup s J ν hν τ τs t j₀) {δ : (PermutedInvolutionMatrix s (Fv F v))ˣ}
    (hδ : δ ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom) t) :
    ∃ y ∈ J.comap (tg s).toMonoidHom, ∃ m₀ : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s m₀ ∈ J ⊓ weightLeviGL v ν ∧ star y * δ * y = t * m₀ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hδ
  obtain ⟨y, hy, m₀, hm₀, e⟩ := claimA S.C (act_star S.hst hν S.Js) (j₁ := tg s a) (j₂ := tg s b) ha hb
  refine ⟨(tg s).symm y, hy, (tg s).symm m₀, hm₀, ?_⟩
  rw [← S.ht] at e
  exact e
theorem exists_unitary_conj_eq_nrmT_mul_levi (S : Setup s J ν hν τ τs t j₀) (CU : Ctx (J ⊓ UUg s) ν τs) {γ : (PermutedInvolutionMatrix s (Fv F v))ˣ}
    (hγ : γ ∈ DoubleCosetSet₃ (J.comap (tg s).toMonoidHom ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t)) :
    ∃ u ∈ J.comap (tg s).toMonoidHom ⊓ UnitarySubgroupOfUnits _, ∃ m : (PermutedInvolutionMatrix s (Fv F v))ˣ, tg s m ∈ (J ⊓ UUg s) ⊓ weightLeviGL v ν ∧
      u⁻¹ * γ * u = twistedNorm₂ t * m := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hγ
  have hm : ∀ g : (PermutedInvolutionMatrix s (Fv F v))ˣ, g ∈ J.comap (tg s).toMonoidHom ⊓ UnitarySubgroupOfUnits _ → tg s g ∈ J ⊓ UUg s := fun g hg =>
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, tg_mem_UUg_iff.2 (Subgroup.mem_inf.1 hg).2⟩
  obtain ⟨y, hy, m, hm', e⟩ := claimA CU act_inv (j₁ := tg s a) (j₂ := tg s b) (hm a ha) (hm b hb)
  refine ⟨(tg s).symm y, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hy).1, tg_mem_UUg_iff.1 (Subgroup.mem_inf.1 hy).2⟩,
    (tg s).symm m, hm', ?_⟩
  rw [← S.hs] at e
  exact e
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {s : IndexInvolution ι} {J : Subgroup (GL ι (Fv F v))} {ν : ι → ℤ} {hν : ∀ a, ν (s.σ a) = -ν a} {τ τs : ι → (Fv F v)ˣ}
  {t : (PermutedInvolutionMatrix s (Fv F v))ˣ} {j₀ : ℕ}
theorem mem_doubleCoset_one_iff {G : Type} [Group G] {U : Subgroup G} {g : G} : g ∈ DoubleCosetSet₃ U 1 ↔ g ∈ U :=
  ⟨fun ⟨a, ha, b, hb, e⟩ => by rw [e, mul_one]; exact mul_mem ha hb, fun h => ⟨g, h, 1, one_mem _, by group⟩⟩
theorem diag_comm {f : ι → Fv F v} (hf : ∀ a b, ν a = ν b → f a = f b) {X : Matrix ι ι (Fv F v)} (hX : Blk ν X) :
    diagonal f * X = X * diagonal f := by
  ext a b; rw [diagonal_mul, mul_diagonal]
  by_cases e : ν a = ν b
  · rw [hf a b e, mul_comm]
  · rw [hX a b e, mul_zero, zero_mul]
theorem dgI_val_eq_diagonal (τ : ι → (Fv F v)ˣ) : (dgI τ).val = diagonal fun a => (τ a).val := rfl
variable (S : Setup s J ν hν τ τs t j₀)
include S
theorem Setup.t_val : t.val.m = diagonal fun a => (τ a).val := congrArg Units.val S.ht
theorem Setup.s_val : (twistedNorm₂ t).val.m = diagonal fun a => (τs a).val := congrArg Units.val S.hs
theorem Setup.st_val : (star t).val.m = diagonal fun a => star (τ (s.σ a)).val := by
  rw [stM_val, S.t_val]; ext a b; rw [stM_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [diagonal_apply_ne _ (fun e => h (by rw [← s.inv a, ← e, s.inv])), star_zero, diagonal_apply_ne _ h]
theorem Setup.blkτ : ∀ a b, ν a = ν b → (τ a).val = (τ b).val := fun a b e => by rw [S.C.blk a b e]
theorem Setup.blkτs : ∀ a b, ν a = ν b → (τs a).val = (τs b).val := fun a b e => by rw [S.Cs.blk a b e]
theorem Setup.star_eq_on_blocks : ∀ a b, ν a = ν b → star (τ (s.σ a)).val = star (τ (s.σ b)).val := fun a b e => by
  rw [S.C.blk (s.σ a) (s.σ b) (by rw [hν, hν, e])]
theorem Setup.t_comm {X : Matrix ι ι (Fv F v)} (hX : Blk ν X) : t.val.m * X = X * t.val.m := by
  rw [S.t_val]; exact diag_comm S.blkτ hX
theorem Setup.s_comm {X : Matrix ι ι (Fv F v)} (hX : Blk ν X) : (twistedNorm₂ t).val.m * X = X * (twistedNorm₂ t).val.m := by
  rw [S.s_val]; exact diag_comm S.blkτs hX
theorem Setup.st_comm {X : Matrix ι ι (Fv F v)} (hX : Blk ν X) : (star t).val.m * X = X * (star t).val.m := by
  rw [S.st_val]; exact diag_comm S.star_eq_on_blocks hX
theorem Setup.blk_t : Blk ν t.val.m := by rw [S.t_val]; exact Blk.diag _
theorem Setup.blk_s : Blk ν (twistedNorm₂ t).val.m := by rw [S.s_val]; exact Blk.diag _
theorem Setup.blk_st : Blk ν (star t).val.m := by rw [S.st_val]; exact Blk.diag _
theorem Setup.blk_val_inv : Blk ν (t⁻¹).val.m := by
  have e : tg s t⁻¹ = dgI fun a => (τ a)⁻¹ := by rw [map_inv, S.ht, dgI_inv]
  have : (t⁻¹).val.m = diagonal fun a => ((τ a)⁻¹).val := congrArg Units.val e
  rw [this]; exact Blk.diag _
theorem star_mul_nrmT (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) : star t * twistedNorm₂ t = t := by simp [twistedNorm₂]
theorem Setup.s_unit : star (twistedNorm₂ t) * twistedNorm₂ t = 1 := by
  have hc : (star t).val.m * t.val.m = t.val.m * (star t).val.m := S.t_comm S.blk_st |>.symm
  have hc' : star t * t = t * star t := Units.ext hc
  simp only [twistedNorm₂, star_mul, star_inv, star_star]
  calc star t * t⁻¹ * ((star t)⁻¹ * t) = star t * (t⁻¹ * (star t)⁻¹) * t := by group
    _ = star t * (star t * t)⁻¹ * t := by rw [_root_.mul_inv_rev]
    _ = 1 := by rw [hc']; group
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer AdelicSymplecticBasics
def LocalMatchingReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] (ι : Type) [Fintype ι]
  [DecidableEq ι] (s : IndexInvolution ι) (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ) (hν : ∀ a, ν (s.σ a) = -ν a)
  (τ τs : ι → (Fv F v)ˣ) (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) (j₀ : ℕ), Setup s J ν hν τ τs t j₀ →
  T1 (zeroWeightInvolution s hν) (Fv F v) (unif v).val j₀ → T1 s (Fv F v) (unif v).val 0 → MainC s J t
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
def PartOneP : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] (ι : Type) [Fintype ι]
  [DecidableEq ι] (s : IndexInvolution ι) (J : Subgroup (GL ι (Fv F v))) (ν : ι → ℤ) (hν : ∀ a, ν (s.σ a) = -ν a)
  (τ τs : ι → (Fv F v)ˣ) (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) (j₀ : ℕ), Setup s J ν hν τ τs t j₀ →
  ∀ (m₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ), tg s m₁ ∈ J ⊓ weightLeviGL v ν → ∀ (γ₀ d₀ : (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ),
  γ₀.val.m = res ν m₁.val.m → Commute d₀ γ₀ →
  (∀ h, star h = h → star γ₀ * h * γ₀ = h → star (h * d₀) * γ₀ = h * d₀) →
  ∀ d₁ : (PermutedInvolutionMatrix s (Fv F v))ˣ, d₁.val.m = pp3 ν ((star t).val.m * (twistedNorm₂ t * m₁).val.m) (t.val.m * ext ν d₀.val.m) t.val.m →
  Commute d₁ (twistedNorm₂ t * m₁) ∧ ∀ h : (PermutedInvolutionMatrix s (Fv F v))ˣ, star h = h → Blk ν h.val.m →
    star (twistedNorm₂ t * m₁) * h * (twistedNorm₂ t * m₁) = h → star (h * d₁) * (twistedNorm₂ t * m₁) = h * d₁
end UnitaryBaseChange.LocalDoubleCosetMatching
end
end
section
open Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryBaseChange.LocalDoubleCosetMatching
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → ℤ}

theorem ext_apply' (Z : Matrix (I0 ν) (I0 ν) R) (a b : ι) :
    ext ν Z a b = if h : ν a = 0 ∧ ν b = 0 then Z ⟨a, h.1⟩ ⟨b, h.2⟩ else (1 : Matrix ι ι R) a b := rfl

theorem ext_mul (Z Z' : Matrix (I0 ν) (I0 ν) R) : ext ν Z * ext ν Z' = ext ν (Z * Z') := by
  ext a b
  rw [mul_apply]
  by_cases ha : ν a = 0
  · by_cases hb : ν b = 0
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun c => ν c = 0), Finset.sum_eq_zero (s := Finset.univ)
        (f := fun c : {c // ¬ ν c = 0} => ext ν Z a c.1 * ext ν Z' c.1 b) fun c _ => by
          rw [ext_apply', dif_neg (fun h => c.2 h.2), one_apply_ne (fun e => c.2 (by rw [← e]; exact ha)), zero_mul], add_zero,
        ext_apply', dif_pos ⟨ha, hb⟩, mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ext_apply', ext_apply', dif_pos ⟨ha, c.2⟩, dif_pos ⟨c.2, hb⟩]
    · have hab : a ≠ b := fun e => hb (e ▸ ha)
      rw [ext_apply' (Z * Z'), dif_neg (fun h => hb h.2), one_apply_ne hab]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ext_apply' Z', dif_neg (fun h => hb h.2)]
      by_cases hc : c = b
      · subst hc; rw [ext_apply', dif_neg (fun h => hb h.2), one_apply_ne hab, zero_mul]
      · rw [one_apply_ne hc, mul_zero]
  · rw [ext_apply' (Z * Z'), dif_neg (fun h => ha h.1), Finset.sum_eq_single a]
    · rw [ext_apply', dif_neg (fun h => ha h.1), one_apply_eq, one_mul, ext_apply', dif_neg (fun h => ha h.1)]
    · intro c _ hc; rw [ext_apply', dif_neg (fun h => ha h.1), one_apply_ne (Ne.symm hc), zero_mul]
    · simp

def middleBlockExtensionUnit (Z : (Matrix (I0 ν) (I0 ν) R)ˣ) : (Matrix ι ι R)ˣ :=
  ⟨ext ν Z.val, ext ν (Z⁻¹).val, by rw [ext_mul, Z.mul_inv, ext_one], by rw [ext_mul, Z.inv_mul, ext_one]⟩

def restrictBlockUnit (X : (Matrix ι ι R)ˣ) (hX : Blk ν X.val) (hX' : Blk ν (X⁻¹).val) : (Matrix (I0 ν) (I0 ν) R)ˣ :=
  ⟨res ν X.val, res ν (X⁻¹).val, by rw [← res_mul hX, X.mul_inv, res_one], by rw [← res_mul hX', X.inv_mul, res_one]⟩

def threeBlockUnit (A B C : (Matrix ι ι R)ˣ) (hA : Blk ν A.val) (hB : Blk ν B.val) (hC : Blk ν C.val) (hA' : Blk ν (A⁻¹).val)
    (hB' : Blk ν (B⁻¹).val) (hC' : Blk ν (C⁻¹).val) : (Matrix ι ι R)ˣ :=
  ⟨pp3 ν A.val B.val C.val, pp3 ν (A⁻¹).val (B⁻¹).val (C⁻¹).val,
    by rw [pp3_mul_pp3 hA hB hC, A.mul_inv, B.mul_inv, C.mul_inv, pp3_self],
    by rw [pp3_mul_pp3 hA' hB' hC', A.inv_mul, B.inv_mul, C.inv_mul, pp3_self]⟩

theorem threeBlockMatrix_entry_rel_one (A B C : Matrix ι ι R) (a b : ι) (P : R → R → Prop) (hA : P (A a b) ((1 : Matrix ι ι R) a b))
    (hB : P (B a b) ((1 : Matrix ι ι R) a b)) (hC : P (C a b) ((1 : Matrix ι ι R) a b)) :
    P (pp3 ν A B C a b) ((1 : Matrix ι ι R) a b) := by
  rcases lt_trichotomy (ν a) 0 with h | h | h
  · rw [pp3_apply_of_neg h]; exact hC
  · rw [pp3_apply_of_eq_zero h]; exact hB
  · rw [pp3_apply_of_pos h]; exact hA

theorem res_charpoly_dvd {K : Type} [Field K] {Y : Matrix ι ι K} (hY : Blk ν Y) :
    (res ν Y).charpoly ∣ Y.charpoly := by
  let e := Equiv.sumCompl (fun a : ι => ν a = 0)
  have h1 : (Y.submatrix e e).charpoly = Y.charpoly := by
    rw [← charpoly_reindex e.symm]; rfl
  have h2 : Y.submatrix e e = fromBlocks (res ν Y) (Y.submatrix e e).toBlocks₁₂ 0 (Y.submatrix e e).toBlocks₂₂ := by
    rw [← fromBlocks_toBlocks (Y.submatrix e e)]
    congr 1
    all_goals first | rfl | (ext a b; exact hY _ _ (fun h => a.2 (h.trans b.2)))
  rw [← h1, h2, charpoly_fromBlocks_zero₂₁]
  exact dvd_mul_right _ _

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
section
open Matrix Polynomial NumberField
open scoped Classical
open UnitaryLift (OddUnitaryIndex ixE)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalMatchingReduction₂
open UnitaryBaseChange.LocalDoubleCosetMatching SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonalUnit_mul_diagonalUnit (f g : ι → (Fv F v)ˣ) : dgI f * dgI g = dgI (f * g) :=
  Units.ext (by simp [dgI, diagonal_mul_diagonal])

theorem diagonalUnit_inv₂ (f : ι → (Fv F v)ˣ) : (dgI f)⁻¹ = dgI f⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [diagonalUnit_mul_diagonalUnit, mul_inv_cancel]; exact Units.ext (by simp [dgI]))

theorem normElement_eq_diagonal_of_diagonal [StarRing (Fv F v)] (s : IndexInvolution ι) (τ : ι → (Fv F v)ˣ) (t : (PermutedInvolutionMatrix s (Fv F v))ˣ) (ht : tg s t = dgI τ) :
    tg s (twistedNorm₂ t) = dgI (fun a => τ a * (star (τ (s.σ a)))⁻¹) := by
  have hs : tg s (star t) = dgI (fun a => star (τ (s.σ a))) := Units.ext (by
    ext a b
    rw [toGeneralLinear_val₂, star_val, ← toGeneralLinear_val₂, ht]
    simp only [dgI, diagonal_apply, Units.coe_star]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (fun e => h (by simpa [s.inv] using congrArg s.σ e.symm)), if_neg h, star_zero])
  rw [twistedNorm₂, map_mul, map_inv, hs, ht, diagonalUnit_inv₂, diagonalUnit_mul_diagonalUnit]
  congr 1; funext a; simp [mul_comm]

theorem mem_congruenceGL_of_entries {j : ℕ} (X : GL ι (Fv F v)) (h1 : ∀ a b, ‖X.val a b‖ ≤ 1) (h2 : ∀ a b, ‖(X⁻¹).val a b‖ ≤ 1)
    (h3 : ∀ a b, ‖X.val a b - (1 : Matrix ι ι (Fv F v)) a b‖ ≤ (qv v)⁻¹ ^ j) : X ∈ PrincipalCongruenceSubgroupGL v ι j :=
  mem_principalCongruenceSubgroupGL_iff.2 ⟨mem_integralGLSubgroup.2 ⟨h1, h2⟩, fun a b => by rw [Matrix.sub_apply]; exact h3 a b⟩

theorem entries_of_mem_congruenceGL {j : ℕ} {X : GL ι (Fv F v)} (h : X ∈ PrincipalCongruenceSubgroupGL v ι j) : (∀ a b, ‖X.val a b‖ ≤ 1) ∧
    (∀ a b, ‖(X⁻¹).val a b‖ ≤ 1) ∧ ∀ a b, ‖X.val a b - (1 : Matrix ι ι (Fv F v)) a b‖ ≤ (qv v)⁻¹ ^ j := by
  obtain ⟨h1, h2⟩ := mem_principalCongruenceSubgroupGL_iff.1 h
  exact ⟨(mem_integralGLSubgroup.1 h1).1, (mem_integralGLSubgroup.1 h1).2, fun a b => by rw [← Matrix.sub_apply]; exact h2 a b⟩

end UnitaryBaseChange.LocalMatchingReduction₂
end
end
