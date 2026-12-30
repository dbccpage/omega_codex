import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
variable {Γ : Type} [Group Γ]

theorem coeff_o (g h : Γ) : (o g).coeff h = if g = h then 1 else 0 := by
  simp [o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem coeff_o_mul (g : Γ) (x : IntegralGroupRing₂ Γ) (h : Γ) : (o g * x).coeff h = x.coeff (g⁻¹ * h) := by
  simp [o, MonoidAlgebra.of_apply]
theorem coeff_mul_o (x : IntegralGroupRing₂ Γ) (g h : Γ) : (x * o g).coeff h = x.coeff (h * g⁻¹) := by
  simp [o, MonoidAlgebra.of_apply]
theorem coeff_o_smul (g : Γ) (x : IntegralGroupRing₂ Γ) (h : Γ) : (o g • x).coeff h = x.coeff (g⁻¹ * h) :=
  coeff_o_mul g x h
theorem integralGroupRing_ext {x y : IntegralGroupRing₂ Γ} (h : ∀ γ, x.coeff γ = y.coeff γ) : x = y :=
  MonoidAlgebra.coeff_injective (Finsupp.ext h)
theorem coeff_add' (x y : IntegralGroupRing₂ Γ) (γ : Γ) : (x + y).coeff γ = x.coeff γ + y.coeff γ := rfl
theorem coeff_sub' (x y : IntegralGroupRing₂ Γ) (γ : Γ) : (x - y).coeff γ = x.coeff γ - y.coeff γ := rfl
theorem coeff_zsmul (n : ℤ) (x : IntegralGroupRing₂ Γ) (γ : Γ) : (n • x).coeff γ = n * x.coeff γ := by
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
theorem coeff_one' (γ : Γ) : (1 : IntegralGroupRing₂ Γ).coeff γ = if (1 : Γ) = γ then 1 else 0 := by
  rw [← map_one (o (Γ := Γ)), coeff_o]

variable [Fintype Γ]
theorem groupRing_coeff_finset_sum₂ {ι : Type} (s : Finset ι) (f : ι → IntegralGroupRing₂ Γ) (γ : Γ) : (∑ g ∈ s, f g).coeff γ = ∑ g ∈ s, (f g).coeff γ := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
theorem coeff_sum_o (s : Finset Γ) (c : Γ → ℤ) (γ : Γ) :
    (∑ g ∈ s, c g • o g).coeff γ = if γ ∈ s then c γ else 0 := by
  rw [groupRing_coeff_finset_sum₂]
  simp only [coeff_zsmul, coeff_o, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

def RightInvariantSubmodule (δ : Γ) : Submodule (IntegralGroupRing₂ Γ) (IntegralGroupRing₂ Γ) where
  carrier := {x | x * o δ = x}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, hx, hy]
  zero_mem' := by simp
  smul_mem' c x hx := by simp only [Set.mem_ofPred_eq, smul_eq_mul] at *; rw [mul_assoc, hx]
theorem mem_Ad {δ : Γ} {x : IntegralGroupRing₂ Γ} : x ∈ RightInvariantSubmodule δ ↔ x * o δ = x := Iff.rfl

def ord (g : Γ) : ℕ := (Fintype.equivFin Γ g : ℕ)
theorem ord_inj {g h : Γ} (e : ord g = ord h) : g = h :=
  (Fintype.equivFin Γ).injective (Fin.ext e)

section
variable {δ : Γ}
def half (x : IntegralGroupRing₂ Γ) : IntegralGroupRing₂ Γ := ∑ g ∈ Finset.univ.filter (fun g : Γ => ord g < ord (g * δ)), x.coeff g • o g

theorem coeff_half (x : IntegralGroupRing₂ Γ) (γ : Γ) :
    (half (δ := δ) x).coeff γ = if ord γ < ord (γ * δ) then x.coeff γ else 0 := by
  rw [half, coeff_sum_o]; simp

variable (hδ : δ * δ = 1) (hδ1 : δ ≠ 1)
include hδ
theorem inv_d : δ⁻¹ = δ := inv_eq_of_mul_eq_one_right hδ
theorem mul_d_d (g : Γ) : g * δ * δ = g := by rw [mul_assoc, hδ, mul_one]
include hδ1
theorem ne_d (g : Γ) : g ≠ g * δ := fun h => hδ1 (by simpa using h)

theorem ad_eq {x : IntegralGroupRing₂ Γ} (hx : x ∈ RightInvariantSubmodule δ) : x = half (δ := δ) x * (1 + o δ) := by
  refine integralGroupRing_ext fun γ => ?_
  have hc : x.coeff (γ * δ) = x.coeff γ := by
    have := congrArg (fun z : IntegralGroupRing₂ Γ => z.coeff γ) (mem_Ad.1 hx)
    simp only [coeff_mul_o, inv_d hδ] at this; exact this
  rw [mul_add, mul_one, coeff_add', coeff_mul_o, inv_d hδ, coeff_half, coeff_half, mul_d_d hδ, hc]
  have hne : ord γ ≠ ord (γ * δ) := fun e => ne_d hδ hδ1 γ (ord_inj e)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
  · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]

theorem ker_eq {x : IntegralGroupRing₂ Γ} (hx : x * (1 + o δ) = 0) : x = half (δ := δ) x * (1 - o δ) := by
  refine integralGroupRing_ext fun γ => ?_
  have hc : x.coeff (γ * δ) = - x.coeff γ := by
    have := congrArg (fun z : IntegralGroupRing₂ Γ => z.coeff γ) hx
    simp only [mul_add, mul_one, coeff_add', coeff_mul_o, inv_d hδ] at this
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    linarith
  rw [mul_sub, mul_one, coeff_sub', coeff_mul_o, inv_d hδ, coeff_half, coeff_half, mul_d_d hδ, hc]
  have hne : ord γ ≠ ord (γ * δ) := fun e => ne_d hδ hδ1 γ (ord_inj e)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), sub_zero]
  · rw [if_neg (not_lt.2 h.le), if_pos h, zero_sub, neg_neg]
end
end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace NBGluingOverComponents
open MulAction Finset
variable {Γ : Type} [Group Γ] [Fintype Γ] {A Y : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A]
  [MulAction Γ Y]

theorem o_smul_smul (g h : Γ) (x : A) : o g • o h • x = o (g * h) • x := by
  rw [map_mul, mul_smul]

theorem o_inv_smul (g : Γ) (x : A) : o g⁻¹ • o g • x = x := by
  rw [o_smul_smul, inv_mul_cancel, map_one, one_smul]

theorem o_smul_inv (g : Γ) (x : A) : o g • o g⁻¹ • x = x := by
  rw [o_smul_smul, mul_inv_cancel, map_one, one_smul]

theorem normElement_mul_of_mem₂ (P : Subgroup Γ) {g : Γ} (hg : g ∈ P) : GroupRingNormElement₂ P * o g = GroupRingNormElement₂ P := by
  rw [GroupRingNormElement₂, Finset.sum_mul]
  refine Finset.sum_nbij' (fun h => h * g) (fun h => h * g⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hh).2 hg⟩
  · intro h hh
    exact mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hh).2 (inv_mem hg)⟩
  · intro h _; simp
  · intro h _; simp
  · intro h _; rw [map_mul]

theorem exists_rep (P : Subgroup Γ) (Y : Type) [MulAction Γ Y] : ∃ (rep : Y → Y) (e : Y → Γ),
    (∀ y, e y ∈ P ∧ e y • rep y = y) ∧ ∀ g ∈ P, ∀ y, rep (g • y) = rep y := by
  let s := orbitRel P Y
  have h : ∀ y, ∃ g : Γ, g ∈ P ∧ g • (Quotient.mk s y).out = y := fun y => by
    have h0 : (Quotient.mk s y).out ∈ orbit P y :=
      orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk s y)))
    obtain ⟨g, hg⟩ := h0
    refine ⟨(g : Γ)⁻¹, inv_mem g.2, ?_⟩
    rw [← hg]
    show (g : Γ)⁻¹ • (g : Γ) • y = y
    exact inv_smul_smul _ _
  choose e he using h
  refine ⟨fun y => (Quotient.mk s y).out, e, he, fun g hg y => ?_⟩
  have : Quotient.mk s (g • y) = Quotient.mk s y :=
    Quotient.sound (orbitRel_apply.2 ⟨⟨g, hg⟩, rfl⟩)
  show (Quotient.mk s (g • y)).out = _
  rw [this]

variable (pr : Y → A →+ A)

theorem eq_of_forall_pr_eq (sep : ∀ a, (∀ y, pr y a = 0) → a = 0) {a b : A} (h : ∀ y, pr y a = pr y b) :
    a = b :=
  sub_eq_zero.1 (sep _ fun y => by rw [map_sub, h y, sub_self])

variable {pr}

theorem pr_of_smul (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) (g : Γ) (y : Y) (a : A) :
    pr y (o g • a) = o g • pr (g⁻¹ • y) a := by
  rw [h1 g (g⁻¹ • y) a, smul_inv_smul]

theorem pr_normElement_smul (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) (P : Subgroup Γ) (y : Y)
    (a : A) : pr y (GroupRingNormElement₂ P • a) = ∑ g ∈ univ.filter (· ∈ P), o g • pr (g⁻¹ • y) a := by
  rw [GroupRingNormElement₂, Finset.sum_smul, map_sum]
  exact Finset.sum_congr rfl fun g _ => pr_of_smul h1 g y a

theorem pr_normElement_smul_eq_stabilizer (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) {P : Subgroup Γ}
    {rep : Y → Y} {e : Y → Γ} (he : ∀ y, e y ∈ P ∧ e y • rep y = y)
    (hr : ∀ g ∈ P, ∀ y, rep (g • y) = rep y) (y : Y) (b : A) (hb : ∀ y, rep y ≠ y → pr y b = 0) :
    pr y (GroupRingNormElement₂ P • b) = o (e y) • (GroupRingNormElement₂ (P ⊓ stabilizer Γ (rep y)) • pr (rep y) b) := by
  rw [pr_normElement_smul h1, GroupRingNormElement₂, Finset.sum_smul, Finset.smul_sum]
  have hsub : ∑ g ∈ (univ.filter (· ∈ P)).filter (fun g => g⁻¹ • y = rep y), o g • pr (g⁻¹ • y) b =
      ∑ g ∈ univ.filter (· ∈ P), o g • pr (g⁻¹ • y) b := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hn => ?_
    have hg' := (mem_filter.1 hg).2
    have hne : g⁻¹ • y ≠ rep y := fun h => hn (mem_filter.2 ⟨hg, h⟩)
    rw [hb (g⁻¹ • y) (by rw [hr _ (inv_mem hg')]; exact hne.symm), smul_zero]
  rw [← hsub]
  have hey : (e y)⁻¹ • y = rep y := inv_smul_eq_iff.2 (he y).2.symm
  have hst : ∀ h ∈ stabilizer Γ (rep y), (e y * h)⁻¹ • y = rep y := fun h hh => by
    rw [mul_inv_rev, mul_smul, hey, inv_smul_eq_iff]
    exact (mem_stabilizer_iff.1 hh).symm
  refine Finset.sum_nbij' (fun g => (e y)⁻¹ * g) (fun h => e y * h) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    have hg1 := mem_filter.1 hg
    have hP := (mem_filter.1 hg1.1).2
    refine mem_filter.2 ⟨mem_univ _, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (he y).1) hP, ?_⟩⟩
    rw [mem_stabilizer_iff, mul_smul, ← hg1.2, smul_inv_smul, hey]
    exact hg1.2.symm
  · intro h hh
    have hh' := Subgroup.mem_inf.1 (mem_filter.1 hh).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, mul_mem (he y).1 hh'.1⟩, hst h hh'.2⟩
  · intro g _; simp
  · intro h _; simp
  · intro g hg
    have hg1 := mem_filter.1 hg
    rw [o_smul_smul, mul_inv_cancel_left, hg1.2]

theorem rep_closure (w : Y) (S : Subgroup Γ) (x : A)
    (hx : x ∈ AddSubgroup.closure {z | ∃ g ∈ S, ∃ b : A, pr w b = b ∧ z = o g • b - b}) :
    ∃ c : Γ → A, (∀ h, pr w (c h) = c h) ∧ (∀ h, h ∉ S → c h = 0) ∧
      x = ∑ h, (o h • c h - c h) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hb, rfl⟩ := hx
    refine ⟨fun h => if h = g then b else 0, fun h => ?_, fun h hh => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hb
      · exact map_zero _
    · dsimp only
      rw [if_neg]
      rintro rfl
      exact hh hg
    · rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hne
        simp [hne]
      · simp
  | zero => exact ⟨0, by simp, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, c1, c2, c3⟩ := hx
    obtain ⟨d, d1, d2, d3⟩ := hy
    refine ⟨c + d, fun h => ?_, fun h hh => ?_, ?_⟩
    · simp [c1, d1]
    · simp [c2 h hh, d2 h hh]
    · rw [c3, d3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Pi.add_apply, smul_add]
      abel
  | neg x _ hx =>
    obtain ⟨c, c1, c2, c3⟩ := hx
    refine ⟨-c, fun h => ?_, fun h hh => ?_, ?_⟩
    · simp [c1]
    · simp [c2 h hh]
    · rw [c3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Pi.neg_apply, smul_neg]
      abel

theorem of_comp (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a))
    (sep : ∀ a, (∀ y, pr y a = 0) → a = 0)
    (glue : ∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) (P : Subgroup Γ) (x : A)
    (hx : ∀ y, pr y x ∈ AddSubgroup.closure
      {z | ∃ g ∈ P ⊓ stabilizer Γ y, ∃ b : A, pr y b = b ∧ z = o g • b - b}) :
    x ∈ AddSubgroup.closure {z | ∃ g ∈ P, ∃ b : A, z = o g • b - b} := by
  choose c c1 c2 c3 using fun y => rep_closure y (P ⊓ stabilizer Γ y) _ (hx y)
  choose d hd using fun h => glue (fun y => c y h) (fun y => c1 y h)
  have key : x = ∑ h ∈ univ.filter (· ∈ P), (o h • d h - d h) := eq_of_forall_pr_eq pr sep fun y => by
    rw [c3 y, map_sum, ← Finset.sum_filter_of_ne (p := (· ∈ P))]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_sub, pr_of_smul h1, hd, hd]
      congr 1
      by_cases hs : h ∈ stabilizer Γ y
      · have : h⁻¹ • y = y := inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hs).symm
        rw [this]
      · have e1 : c y h = 0 := c2 y h fun hh => hs (Subgroup.mem_inf.1 hh).2
        have e2 : c (h⁻¹ • y) h = 0 := c2 _ h fun hh => hs (by
          have h3 := mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hh).2
          rw [smul_inv_smul] at h3
          rw [mem_stabilizer_iff]
          exact (inv_smul_eq_iff.1 h3.symm).symm)
        rw [e1, e2]
    · intro h _ hne
      by_contra hP
      exact hne (by rw [c2 y h fun hh => hP (Subgroup.mem_inf.1 hh).1]; simp)
  rw [key]
  exact sum_mem fun h hh => AddSubgroup.subset_closure ⟨h, (mem_filter.1 hh).2, d h, rfl⟩

theorem rep_rep {P : Subgroup Γ} {rep : Y → Y} {e : Y → Γ} (he : ∀ y, e y ∈ P ∧ e y • rep y = y)
    (hr : ∀ g ∈ P, ∀ y, rep (g • y) = rep y) (y : Y) : rep (rep y) = rep y := by
  have := hr (e y) (he y).1 (rep y)
  rw [(he y).2] at this
  exact this.symm

theorem part1 (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a))
    (h2 : ∀ y a, pr y (pr y a) = pr y a) (sep : ∀ a, (∀ y, pr y a = 0) → a = 0)
    (glue : ∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) (P : Subgroup Γ)
    (hI : ∀ y, ∀ a, pr y a = a → (∀ g ∈ P ⊓ stabilizer Γ y, o g • a = a) →
      ∃ b, pr y b = b ∧ a = GroupRingNormElement₂ (P ⊓ stabilizer Γ y) • b)
    (a : A) (ha : ∀ g ∈ P, o g • a = a) : ∃ b, a = GroupRingNormElement₂ P • b := by
  obtain ⟨rep, e, he, hr⟩ := exists_rep P Y
  have hb0 : ∀ y, ∃ b, pr y b = b ∧ pr y a = GroupRingNormElement₂ (P ⊓ stabilizer Γ y) • b := fun y =>
    hI y _ (h2 y a) fun g hg => by
      have hg' := Subgroup.mem_inf.1 hg
      rw [h1 g y a, ha g hg'.1, mem_stabilizer_iff.1 hg'.2]
  choose b0 hb1 hb2 using hb0
  obtain ⟨b, hb⟩ := glue (fun y => if rep y = y then b0 y else 0) (fun y => by
    split_ifs
    · exact hb1 y
    · exact map_zero _)
  refine ⟨b, eq_of_forall_pr_eq pr sep fun y => ?_⟩
  have hz : ∀ y, rep y ≠ y → pr y b = 0 := fun y hy => by rw [hb, if_neg hy]
  rw [pr_normElement_smul_eq_stabilizer h1 he hr y b hz, hb (rep y), if_pos (rep_rep he hr y), ← hb2, h1, ha _ (he y).1,
    (he y).2]

theorem part2 (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a))
    (h2 : ∀ y a, pr y (pr y a) = pr y a) (sep : ∀ a, (∀ y, pr y a = 0) → a = 0)
    (glue : ∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) (P : Subgroup Γ)
    (hII : ∀ y, ∀ a, pr y a = a → GroupRingNormElement₂ (P ⊓ stabilizer Γ y) • a = 0 → a ∈ AddSubgroup.closure
      {x | ∃ g ∈ P ⊓ stabilizer Γ y, ∃ b : A, pr y b = b ∧ x = o g • b - b})
    (a : A) (ha : GroupRingNormElement₂ P • a = 0) :
    a ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : A, x = o g • b - b} := by
  obtain ⟨rep, e, he, hr⟩ := exists_rep P Y
  have hf : ∀ g : Γ, ∃ b, ∀ y, pr y b =
      if rep y = y ∧ e (g • y) = g then o g⁻¹ • pr (g • y) a else 0 := fun g => glue _ fun y => by
    split_ifs
    · rw [pr_of_smul h1, inv_inv, h2]
    · exact map_zero _
  choose b hb using hf
  have hA : a = ∑ g ∈ univ.filter (· ∈ P), o g • b g := eq_of_forall_pr_eq pr sep fun y => by
    rw [map_sum, Finset.sum_eq_single (e y)]
    · have h3 : (e y)⁻¹ • y = rep y := inv_smul_eq_iff.2 (he y).2.symm
      rw [pr_of_smul h1, hb, if_pos, smul_inv_smul, o_smul_inv]
      rw [h3, (he y).2]
      exact ⟨rep_rep he hr y, rfl⟩
    · intro g _ hne
      rw [pr_of_smul h1, hb, if_neg, smul_zero]
      rintro ⟨_, h⟩
      rw [smul_inv_smul] at h
      exact hne h.symm
    · intro hn
      exact absurd (mem_filter.2 ⟨mem_univ _, (he y).1⟩) hn
  obtain ⟨a', ha'⟩ : ∃ a', a' = ∑ g ∈ univ.filter (· ∈ P), b g := ⟨_, rfl⟩
  have hsum : a - a' = ∑ g ∈ univ.filter (· ∈ P), (o g • b g - b g) := by
    rw [Finset.sum_sub_distrib, ← hA, ha']
  have hd : a - a' ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : A, x = o g • b - b} := by
    rw [hsum]
    exact sum_mem fun g hg => AddSubgroup.subset_closure ⟨g, (mem_filter.1 hg).2, b g, rfl⟩
  have hN : GroupRingNormElement₂ P • a' = 0 := by
    have h3 : GroupRingNormElement₂ P • (a - a') = 0 := by
      rw [hsum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [smul_sub, smul_smul, normElement_mul_of_mem₂ P (mem_filter.1 hg).2, sub_self]
    rwa [smul_sub, ha, zero_sub, neg_eq_zero] at h3
  have hsupp : ∀ y, rep y ≠ y → pr y a' = 0 := fun y hy => by
    rw [ha', map_sum]
    exact Finset.sum_eq_zero fun g _ => by rw [hb, if_neg fun h => hy h.1]
  have hcl : ∀ y, pr y a' ∈ AddSubgroup.closure
      {z | ∃ g ∈ P ⊓ stabilizer Γ y, ∃ b : A, pr y b = b ∧ z = o g • b - b} := fun y => by
    by_cases hy : rep y = y
    · refine hII y _ (h2 y a') ?_
      have h3 := pr_normElement_smul_eq_stabilizer h1 he hr y a' hsupp
      rw [hN, map_zero, hy] at h3
      have h4 := congrArg (fun z => o (e y)⁻¹ • z) h3
      simp only [smul_zero, o_inv_smul] at h4
      exact h4.symm
    · rw [hsupp y hy]
      exact zero_mem _
  have hfin := of_comp h1 sep glue P a' hcl
  have : a = (a - a') + a' := by abel
  rw [this]
  exact add_mem hd hfin
end NBGluingOverComponents

open NBGluingOverComponents in
theorem nBperm : T.NBGluingOverComponents := by
  intro Γ _ _ P A Y _ _ _ pr h1 h2 sep glue hl
  exact ⟨fun a ha => part1 h1 h2 sep glue P (fun y => (hl y).1) a ha,
    fun a ha => part2 h1 h2 sep glue P (fun y => (hl y).2) a ha⟩
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open MulAction Finset
variable {Γ : Type} [Group Γ] [Fintype Γ] {δ : Γ}

theorem mem_zpowers_involution_iff₂ (hδ : δ * δ = 1) {g : Γ} : g ∈ Subgroup.zpowers δ ↔ g = 1 ∨ g = δ := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      simp only [zpow_add, zpow_one] at ih ⊢
      rcases ih with h | h <;> rw [h] <;> simp [hδ]
    | pred n ih =>
      simp only [zpow_sub, zpow_one, inv_d hδ] at ih ⊢
      rcases ih with h | h <;> rw [h] <;> simp [hδ]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

abbrev CyclicLeftCosets (δ : Γ) : Type := Γ ⧸ Subgroup.zpowers δ

theorem coset_eq (hδ : δ * δ = 1) (a b : Γ) : ((a : CyclicLeftCosets δ) = (b : CyclicLeftCosets δ)) ↔ b = a ∨ b = a * δ := by
  rw [QuotientGroup.eq, mem_zpowers_involution_iff₂ hδ]
  constructor
  · rintro (h | h)
    · left; rw [inv_mul_eq_one] at h; exact h.symm
    · right; rw [← h]; group
  · rintro (rfl | rfl)
    · left; group
    · right; group

theorem smul_mk (g γ : Γ) : g • (γ : CyclicLeftCosets δ) = ((g * γ : Γ) : CyclicLeftCosets δ) := rfl

def prL (y : CyclicLeftCosets δ) : IntegralGroupRing₂ Γ →+ IntegralGroupRing₂ Γ :=
  AddMonoidHom.mk' (fun x => ∑ g ∈ univ.filter (fun g : Γ => (g : CyclicLeftCosets δ) = y), x.coeff g • o g)
    fun x x' => by simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, sum_add_distrib]

theorem coeff_prL (y : CyclicLeftCosets δ) (x : IntegralGroupRing₂ Γ) (γ : Γ) :
    (prL y x).coeff γ = if (γ : CyclicLeftCosets δ) = y then x.coeff γ else 0 := by
  change (∑ g ∈ univ.filter (fun g : Γ => (g : CyclicLeftCosets δ) = y), x.coeff g • o g).coeff γ = _
  rw [coeff_sum_o]; simp

theorem smul_prL (g : Γ) (y : CyclicLeftCosets δ) (x : IntegralGroupRing₂ Γ) : o g • prL y x = prL (g • y) (o g • x) := by
  refine integralGroupRing_ext fun h => ?_
  rw [coeff_o_smul, coeff_prL, coeff_prL, coeff_o_smul]
  have : ((g⁻¹ * h : Γ) : CyclicLeftCosets δ) = y ↔ (h : CyclicLeftCosets δ) = g • y := by
    rw [← smul_mk, inv_smul_eq_iff]
  by_cases e : (h : CyclicLeftCosets δ) = g • y
  · rw [if_pos (this.2 e), if_pos e]
  · rw [if_neg (fun e' => e (this.1 e')), if_neg e]

theorem prL_idem (y : CyclicLeftCosets δ) (x : IntegralGroupRing₂ Γ) : prL y (prL y x) = prL y x :=
  integralGroupRing_ext fun h => by rw [coeff_prL, coeff_prL]; split_ifs <;> rfl

theorem prL_prL_of_ne {y y' : CyclicLeftCosets δ} (hne : y ≠ y') (x : IntegralGroupRing₂ Γ) : prL y (prL y' x) = 0 :=
  integralGroupRing_ext fun h => by
    rw [coeff_prL, coeff_prL, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) hne

theorem coeff_prL_self (x : IntegralGroupRing₂ Γ) (γ : Γ) : (prL (γ : CyclicLeftCosets δ) x).coeff γ = x.coeff γ := by
  rw [coeff_prL, if_pos rfl]

theorem coeff_Ad (hδ : δ * δ = 1) {x : IntegralGroupRing₂ Γ} (hx : x ∈ RightInvariantSubmodule δ) (γ : Γ) : x.coeff (γ * δ) = x.coeff γ := by
  have := congrArg (fun z : IntegralGroupRing₂ Γ => z.coeff γ) (mem_Ad.1 hx)
  simp only [coeff_mul_o, inv_d hδ] at this; exact this

theorem prL_mem_rightInvariantSubmodule (hδ : δ * δ = 1) (y : CyclicLeftCosets δ) {x : IntegralGroupRing₂ Γ} (hx : x ∈ RightInvariantSubmodule δ) : prL y x ∈ RightInvariantSubmodule δ := by
  refine mem_Ad.2 (integralGroupRing_ext fun h => ?_)
  rw [coeff_mul_o, inv_d hδ, coeff_prL, coeff_prL, coeff_Ad hδ hx]
  have : ((h * δ : Γ) : CyclicLeftCosets δ) = (h : CyclicLeftCosets δ) := ((coset_eq hδ h (h * δ)).2 (Or.inr rfl)).symm
  rw [this]

theorem fix_stab (hδ : δ * δ = 1) (y : CyclicLeftCosets δ) {x : IntegralGroupRing₂ Γ} (hx : x ∈ RightInvariantSubmodule δ) (hy : prL y x = x) {g : Γ}
    (hg : g • y = y) : o g • x = x := by
  refine integralGroupRing_ext fun h => ?_
  rw [coeff_o_smul, ← hy, coeff_prL, coeff_prL]
  have e1 : ((g⁻¹ * h : Γ) : CyclicLeftCosets δ) = g⁻¹ • (h : CyclicLeftCosets δ) := rfl
  have e2 : g⁻¹ • y = y := inv_smul_eq_iff.2 hg.symm
  by_cases hh : (h : CyclicLeftCosets δ) = y
  · have h3 : ((g⁻¹ * h : Γ) : CyclicLeftCosets δ) = y := by rw [e1, hh, e2]
    rw [if_pos h3, if_pos hh]
    rcases (coset_eq hδ h (g⁻¹ * h)).1 (hh.trans h3.symm) with e | e
    · rw [e]
    · rw [e, coeff_Ad hδ hx]
  · have h3 : ((g⁻¹ * h : Γ) : CyclicLeftCosets δ) ≠ y := by
      rw [e1]; intro e; exact hh (by rw [← hg, ← e, smul_inv_smul])
    rw [if_neg h3, if_neg hh]

theorem sum_prL (x : IntegralGroupRing₂ Γ) : ∑ y : CyclicLeftCosets δ, prL y x = x :=
  integralGroupRing_ext fun h => by
    rw [groupRing_coeff_finset_sum₂]; simp only [coeff_prL]
    rw [Finset.sum_ite_eq]; simp

end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace GroupRingCoefficients₂
open MulAction Finset NBGluingOverComponents
variable {Γ : Type} [Group Γ] [Fintype Γ] {δ : Γ}

theorem part1' {A Y : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] [MulAction Γ Y] {pr : Y → A →+ A}
    (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a))
    (sep : ∀ a, (∀ y, pr y a = 0) → a = 0)
    (glue : ∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) (P : Subgroup Γ)
    (a : A) (ha : ∀ g ∈ P, o g • a = a)
    (hI : ∀ y, ∃ b, pr y b = b ∧ pr y a = GroupRingNormElement₂ (P ⊓ stabilizer Γ y) • b) : ∃ b, a = GroupRingNormElement₂ P • b := by
  obtain ⟨rep, e, he, hr⟩ := exists_rep P Y
  choose b0 hb1 hb2 using hI
  obtain ⟨b, hb⟩ := glue (fun y => if rep y = y then b0 y else 0) (fun y => by
    split_ifs
    · exact hb1 y
    · exact map_zero _)
  refine ⟨b, eq_of_forall_pr_eq pr sep fun y => ?_⟩
  have hz : ∀ y, rep y ≠ y → pr y b = 0 := fun y hy => by rw [hb, if_neg hy]
  rw [pr_normElement_smul_eq_stabilizer h1 he hr y b hz, hb (rep y), if_pos (rep_rep he hr y), ← hb2, h1, ha _ (he y).1,
    (he y).2]

section
variable (hδ : δ * δ = 1)
def prA (y : CyclicLeftCosets δ) : RightInvariantSubmodule δ →+ RightInvariantSubmodule δ :=
  AddMonoidHom.mk' (fun a => ⟨prL y a, prL_mem_rightInvariantSubmodule hδ y a.2⟩) fun a b => Subtype.ext (map_add (prL y) (a : IntegralGroupRing₂ Γ) b)
theorem prA_coe (y : CyclicLeftCosets δ) (a : RightInvariantSubmodule δ) : ((prA hδ y a : RightInvariantSubmodule δ) : IntegralGroupRing₂ Γ) = prL y a := rfl

theorem smul_prA (g : Γ) (y : CyclicLeftCosets δ) (a : RightInvariantSubmodule δ) : o g • prA hδ y a = prA hδ (g • y) (o g • a) :=
  Subtype.ext (by rw [Submodule.coe_smul, prA_coe, prA_coe, Submodule.coe_smul]; exact smul_prL g y a)
theorem prA_idem (y : CyclicLeftCosets δ) (a : RightInvariantSubmodule δ) : prA hδ y (prA hδ y a) = prA hδ y a :=
  Subtype.ext (prL_idem y a)
theorem eq_zero_of_prA_eq_zero (a : RightInvariantSubmodule δ) (h : ∀ y, prA hδ y a = 0) : a = 0 :=
  Subtype.ext (integralGroupRing_ext fun γ => by
    have := congrArg (fun z : RightInvariantSubmodule δ => (z : IntegralGroupRing₂ Γ).coeff γ) (h (γ : CyclicLeftCosets δ))
    simp only [prA_coe, coeff_prL_self] at this
    exact this)
theorem exists_prA_eq_of_idem (f : CyclicLeftCosets δ → RightInvariantSubmodule δ) (hf : ∀ y, prA hδ y (f y) = f y) :
    ∃ a, ∀ y, prA hδ y a = f y := by
  refine ⟨∑ y, f y, fun y => ?_⟩
  rw [map_sum, Finset.sum_eq_single y]
  · exact hf y
  · intro y' _ hne
    rw [← hf y']
    exact Subtype.ext (prL_prL_of_ne (Ne.symm hne) _)
  · intro h; exact absurd (mem_univ y) h

include hδ in
theorem mem_stab (γ g : Γ) : g ∈ stabilizer Γ (γ : CyclicLeftCosets δ) ↔ g = 1 ∨ g = γ * δ * γ⁻¹ := by
  rw [mem_stabilizer_iff, smul_mk, coset_eq hδ]
  refine or_congr ⟨fun h => by simpa using h.symm, fun h => by rw [h, one_mul]⟩ ⟨fun h => ?_, fun h => ?_⟩
  · calc g = g * γ * δ * δ * γ⁻¹ := by rw [mul_d_d hδ, mul_inv_cancel_right]
      _ = γ * δ * γ⁻¹ := by rw [← h]
  · subst h; simp [mul_assoc, hδ]
end

variable (hδ : δ * δ = 1) (hδ1 : δ ≠ 1)
include hδ hδ1

theorem R1 (P : Subgroup Γ) {x : IntegralGroupRing₂ Γ} (hx : x ∈ RightInvariantSubmodule δ) (hN : GroupRingNormElement₂ P • x = 0) :
    x ∈ AddSubgroup.closure {z | ∃ g ∈ P, ∃ ν : IntegralGroupRing₂ Γ, z = o g • (ν * (1 + o δ)) - ν * (1 + o δ)} := by
  have key := part2 (smul_prA hδ) (prA_idem hδ) (eq_zero_of_prA_eq_zero hδ) (exists_prA_eq_of_idem hδ) P (fun y a ha hNa => by
    have hfix : ∀ g ∈ P ⊓ stabilizer Γ y, o g • a = a := fun g hg => Subtype.ext (by
      rw [Submodule.coe_smul]
      exact fix_stab hδ y a.2 (congrArg Subtype.val ha) (mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).2))
    rw [TateCohomologyHigman.normElement_smul_of_fixed₂ hfix] at hNa
    have h3 : Nat.card ↥(P ⊓ stabilizer Γ y) • (a : IntegralGroupRing₂ Γ) = 0 := by
      have := congrArg Subtype.val hNa; simpa using this
    have h4 : a = 0 := Subtype.ext (TateCohomologyHigman.groupRing_eq_zero_of_nsmul_eq_zero Nat.card_pos.ne' _ h3)
    rw [h4]; exact zero_mem _) ⟨x, hx⟩ (Subtype.ext (by rw [Submodule.coe_smul]; exact hN))
  have key' : ∀ a : RightInvariantSubmodule δ, a ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : RightInvariantSubmodule δ, x = o g • b - b} →
      (a : IntegralGroupRing₂ Γ) ∈ AddSubgroup.closure
        {z | ∃ g ∈ P, ∃ ν : IntegralGroupRing₂ Γ, z = o g • (ν * (1 + o δ)) - ν * (1 + o δ)} := fun a ha => by
    induction ha using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨g, hg, b, rfl⟩ := hz
      refine AddSubgroup.subset_closure ⟨g, hg, half (δ := δ) b, ?_⟩
      rw [← ad_eq hδ hδ1 b.2, Submodule.coe_sub, Submodule.coe_smul]
    | zero => exact zero_mem _
    | add a b _ _ ha hb => rw [Submodule.coe_add]; exact add_mem ha hb
    | neg a _ ha => rw [Submodule.coe_neg]; exact neg_mem ha
  exact key' _ key

theorem conj_ne (γ : Γ) : γ * δ * γ⁻¹ ≠ 1 := fun h => hδ1 (by
  have := congrArg (fun z => γ⁻¹ * z * γ) h
  simpa [mul_assoc] using this)

theorem R0 (P : Subgroup Γ) {x : IntegralGroupRing₂ Γ} (hx : x ∈ RightInvariantSubmodule δ) (hP : ∀ g ∈ P, o g • x = x)
    (hev : ∀ γ : Γ, γ * δ * γ⁻¹ ∈ P → (2 : ℤ) ∣ x.coeff γ) : ∃ ν, x = GroupRingNormElement₂ P • (ν * (1 + o δ)) := by
  have hI : ∀ y, ∃ b, prA hδ y b = b ∧ prA hδ y ⟨x, hx⟩ = GroupRingNormElement₂ (P ⊓ stabilizer Γ y) • b := by
    intro y
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective y
    by_cases hc : γ * δ * γ⁻¹ ∈ P
    · have hfilt : univ.filter (· ∈ P ⊓ stabilizer Γ (γ : CyclicLeftCosets δ)) = {1, γ * δ * γ⁻¹} := by
        ext g
        rw [mem_filter, mem_insert, mem_singleton, Subgroup.mem_inf, mem_stab hδ]
        simp only [mem_univ, true_and]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨one_mem _, Or.inl rfl⟩
          · exact ⟨hc, Or.inr rfl⟩
      let hv : IntegralGroupRing₂ Γ := ∑ g ∈ univ, (x.coeff g / 2) • o g
      have hvc : ∀ h, hv.coeff h = x.coeff h / 2 := fun h => by
        simp only [hv]; rw [coeff_sum_o, if_pos (mem_univ h)]
      have hvm : hv ∈ RightInvariantSubmodule δ :=
        mem_Ad.2 (integralGroupRing_ext fun h => by rw [coeff_mul_o, inv_d hδ, hvc, hvc, coeff_Ad hδ hx])
      refine ⟨prA hδ γ ⟨hv, hvm⟩, prA_idem hδ _ _, Subtype.ext ?_⟩
      have hfx : o (γ * δ * γ⁻¹) • prL (γ : CyclicLeftCosets δ) hv = prL (γ : CyclicLeftCosets δ) hv :=
        fix_stab hδ _ (prL_mem_rightInvariantSubmodule hδ _ hvm) (prL_idem _ _)
          (mem_stabilizer_iff.1 ((mem_stab hδ γ _).2 (Or.inr rfl)))
      rw [Submodule.coe_smul, GroupRingNormElement₂, hfilt, sum_pair (conj_ne hδ hδ1 γ).symm, add_smul, map_one, one_smul,
        prA_coe, prA_coe, hfx]
      refine integralGroupRing_ext fun h => ?_
      rw [coeff_add', coeff_prL, coeff_prL]
      dsimp only
      split_ifs with hh
      · have h2 : (2 : ℤ) ∣ x.coeff h := by
          rcases (coset_eq hδ h γ).1 hh with e | e
          · rw [← e]; exact hev γ hc
          · have : h = γ * δ := by rw [e, mul_d_d hδ]
            rw [this, coeff_Ad hδ hx]; exact hev γ hc
        rw [hvc]
        obtain ⟨k, hk⟩ := h2
        rw [hk]; omega
      · rfl
    · have hfilt : univ.filter (· ∈ P ⊓ stabilizer Γ (γ : CyclicLeftCosets δ)) = {1} := by
        ext g
        rw [mem_filter, mem_singleton, Subgroup.mem_inf, mem_stab hδ]
        simp only [mem_univ, true_and]
        constructor
        · rintro ⟨hg, h | h⟩
          · exact h
          · exact absurd (h ▸ hg) hc
        · rintro rfl; exact ⟨one_mem _, Or.inl rfl⟩
      refine ⟨prA hδ γ ⟨x, hx⟩, prA_idem hδ _ _, ?_⟩
      rw [GroupRingNormElement₂, hfilt, sum_singleton, map_one, one_smul]
  obtain ⟨b, hb⟩ := part1' (smul_prA hδ) (eq_zero_of_prA_eq_zero hδ) (exists_prA_eq_of_idem hδ) P ⟨x, hx⟩
    (fun g hg => Subtype.ext (by rw [Submodule.coe_smul]; exact hP g hg)) hI
  refine ⟨half (δ := δ) b, ?_⟩
  rw [← ad_eq hδ hδ1 b.2]
  have := congrArg Subtype.val hb
  rwa [Submodule.coe_smul] at this
end GroupRingCoefficients₂
end PolarisedDeformation.GreenbergWilesCohomology
end
end
