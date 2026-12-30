import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part18
namespace ComplementsTheory
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal WeilGroupLocal.F NumberField
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace T
def DualZ : Prop := ∀ (l : ℕ) (E : Dat l) (k M M' : Type) [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] (a : G → M ≃ₗ[k] M) (a' : G → M' ≃ₗ[k] M')
  (B : M →ₗ[k] M' →ₗ[k] k) (Q : Finset (Ideal AlgebraicIntegers₂)) (e : Ideal AlgebraicIntegers₂ → M) (w : Ideal AlgebraicIntegers₂ → IdelicClassFields.Pl E.K),
  Setup l E.F k M M' a a' B E.T → (∀ g ∈ Gal E.K, a g = 1) →
  (∀ P ∈ Q, P.IsMaximal ∧ Out E.F E.T P ∧ P.under (𝓞 E.K) = (w P).asIdeal) →
  (∀ P ∈ Q, TC9.loc E.F P ≤ Gal (cyc l)) → (∀ P ∈ Q, ∀ g ∈ TC9.loc E.F P, a g (e P) = e P) →
  (∀ P ∈ Q, ∀ g ∈ TC9.loc E.F P, ∃ n : ℕ, ¬ l ∣ n ∧ g ^ n ∈ Gal E.K) →
  ∃ Θ : (Gal E.F → M →+ Additive Qbˣ) → Gal E.F → M',
    let S := {φ : Gal E.F → M →+ Additive Qbˣ |
      (∀ g h m, ((φ (g * h) m).toMul : Qb) = (φ g m).toMul * (g : G) ((φ h ((a g)⁻¹ m)).toMul : Qbˣ)) ∧
      (∀ g m, l • φ g m = 0) ∧ ∀ m, ∃ (α : Qbˣ) (b : E.Kˣ), (α : Qb) ^ l = ((b : E.K) : Qb) ∧
        (∀ g : Gal E.F, (g : G) ∈ Gal E.K → ((φ g m).toMul : Qb) * α = (g : G) α) ∧
        (∀ v : IdelicClassFields.Pl E.K, (∀ P (γ : E.Γ), γ • E.y P ≠ v) → (l : ℤ) ∣ od (evI v (principalIdele₃ E.K b))) ∧
        ∀ P ∈ Q, (∃ t : k, m = t • e P) → ∃ z, evI (w P) (principalIdele₃ E.K b) = z ^ l}
    Set.InjOn Θ S ∧ Set.MapsTo Θ S (DualSelmerCocycles E.F a' E.T Q fun P => B (e P))
def ClassFormationCriterion : Prop := ∀ (l : ℕ) (Γ H : Type) [Group Γ] [Group H] [Fintype Γ] (p : H →* Γ)
  (X J Kx Y T R : Type) [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J]
  [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx] [MulAction Γ Y] [Fintype T] [Fintype R] (r : H → X)
  (Φ : J →ₗ[IntGroupRing Γ] X) (κ : Kx →ₗ[IntGroupRing Γ] J) (pr : Y → J →+ J) (U : Submodule (IntGroupRing Γ) J)
  (D : T → Subgroup H) (y : T → Y) (ρ : T → H → J) (c : R → H), Form l p r Φ κ pr U D y ρ c →
  ∀ P : Sylow l Γ, TateCohomologyVanishes (P : Subgroup Γ) (BB p r c T)
end T
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace NBGluingOverComponents
open MulAction Finset
variable {Γ : Type} [Group Γ] [Fintype Γ] {A Y : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A]
  [MulAction Γ Y]
theorem o_smul_smul (g h : Γ) (x : A) : o g • o h • x = o (g * h) • x := by
  rw [map_mul, mul_smul]
theorem o_inv_smul (g : Γ) (x : A) : o g⁻¹ • o g • x = x := by
  rw [o_smul_smul, inv_mul_cancel, map_one, one_smul]
theorem o_smul_inv (g : Γ) (x : A) : o g • o g⁻¹ • x = x := by
  rw [o_smul_smul, mul_inv_cancel, map_one, one_smul]
theorem normElement_mul_of_mem (P : Subgroup Γ) {g : Γ} (hg : g ∈ P) : SubgroupNormElement P * o g = SubgroupNormElement P := by
  rw [SubgroupNormElement, Finset.sum_mul]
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
theorem eq_of_forall_projection_eq (sep : ∀ a, (∀ y, pr y a = 0) → a = 0) {a b : A} (h : ∀ y, pr y a = pr y b) :
    a = b :=
  sub_eq_zero.1 (sep _ fun y => by rw [map_sub, h y, sub_self])
variable {pr}
theorem projection_smul_eq_smul_projection_inv (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) (g : Γ) (y : Y) (a : A) :
    pr y (o g • a) = o g • pr (g⁻¹ • y) a := by
  rw [h1 g (g⁻¹ • y) a, smul_inv_smul]
theorem projection_normElement_smul (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) (P : Subgroup Γ) (y : Y)
    (a : A) : pr y (SubgroupNormElement P • a) = ∑ g ∈ univ.filter (· ∈ P), o g • pr (g⁻¹ • y) a := by
  rw [SubgroupNormElement, Finset.sum_smul, map_sum]
  exact Finset.sum_congr rfl fun g _ => projection_smul_eq_smul_projection_inv h1 g y a
theorem projection_normElement_smul_of_supported_on_reps (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a)) {P : Subgroup Γ}
    {rep : Y → Y} {e : Y → Γ} (he : ∀ y, e y ∈ P ∧ e y • rep y = y)
    (hr : ∀ g ∈ P, ∀ y, rep (g • y) = rep y) (y : Y) (b : A) (hb : ∀ y, rep y ≠ y → pr y b = 0) :
    pr y (SubgroupNormElement P • b) = o (e y) • (SubgroupNormElement (P ⊓ stabilizer Γ (rep y)) • pr (rep y) b) := by
  rw [projection_normElement_smul h1, SubgroupNormElement, Finset.sum_smul, Finset.smul_sum]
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
  have key : x = ∑ h ∈ univ.filter (· ∈ P), (o h • d h - d h) := eq_of_forall_projection_eq pr sep fun y => by
    rw [c3 y, map_sum, ← Finset.sum_filter_of_ne (p := (· ∈ P))]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_sub, projection_smul_eq_smul_projection_inv h1, hd, hd]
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
      ∃ b, pr y b = b ∧ a = SubgroupNormElement (P ⊓ stabilizer Γ y) • b)
    (a : A) (ha : ∀ g ∈ P, o g • a = a) : ∃ b, a = SubgroupNormElement P • b := by
  obtain ⟨rep, e, he, hr⟩ := exists_rep P Y
  have hb0 : ∀ y, ∃ b, pr y b = b ∧ pr y a = SubgroupNormElement (P ⊓ stabilizer Γ y) • b := fun y =>
    hI y _ (h2 y a) fun g hg => by
      have hg' := Subgroup.mem_inf.1 hg
      rw [h1 g y a, ha g hg'.1, mem_stabilizer_iff.1 hg'.2]
  choose b0 hb1 hb2 using hb0
  obtain ⟨b, hb⟩ := glue (fun y => if rep y = y then b0 y else 0) (fun y => by
    split_ifs
    · exact hb1 y
    · exact map_zero _)
  refine ⟨b, eq_of_forall_projection_eq pr sep fun y => ?_⟩
  have hz : ∀ y, rep y ≠ y → pr y b = 0 := fun y hy => by rw [hb, if_neg hy]
  rw [projection_normElement_smul_of_supported_on_reps h1 he hr y b hz, hb (rep y), if_pos (rep_rep he hr y), ← hb2, h1, ha _ (he y).1,
    (he y).2]
theorem part2 (h1 : ∀ (g : Γ) y a, o g • pr y a = pr (g • y) (o g • a))
    (h2 : ∀ y a, pr y (pr y a) = pr y a) (sep : ∀ a, (∀ y, pr y a = 0) → a = 0)
    (glue : ∀ f : Y → A, (∀ y, pr y (f y) = f y) → ∃ a, ∀ y, pr y a = f y) (P : Subgroup Γ)
    (hII : ∀ y, ∀ a, pr y a = a → SubgroupNormElement (P ⊓ stabilizer Γ y) • a = 0 → a ∈ AddSubgroup.closure
      {x | ∃ g ∈ P ⊓ stabilizer Γ y, ∃ b : A, pr y b = b ∧ x = o g • b - b})
    (a : A) (ha : SubgroupNormElement P • a = 0) :
    a ∈ AddSubgroup.closure {x | ∃ g ∈ P, ∃ b : A, x = o g • b - b} := by
  obtain ⟨rep, e, he, hr⟩ := exists_rep P Y
  have hf : ∀ g : Γ, ∃ b, ∀ y, pr y b =
      if rep y = y ∧ e (g • y) = g then o g⁻¹ • pr (g • y) a else 0 := fun g => glue _ fun y => by
    split_ifs
    · rw [projection_smul_eq_smul_projection_inv h1, inv_inv, h2]
    · exact map_zero _
  choose b hb using hf
  have hA : a = ∑ g ∈ univ.filter (· ∈ P), o g • b g := eq_of_forall_projection_eq pr sep fun y => by
    rw [map_sum, Finset.sum_eq_single (e y)]
    · have h3 : (e y)⁻¹ • y = rep y := inv_smul_eq_iff.2 (he y).2.symm
      rw [projection_smul_eq_smul_projection_inv h1, hb, if_pos, smul_inv_smul, o_smul_inv]
      rw [h3, (he y).2]
      exact ⟨rep_rep he hr y, rfl⟩
    · intro g _ hne
      rw [projection_smul_eq_smul_projection_inv h1, hb, if_neg, smul_zero]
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
  have hN : SubgroupNormElement P • a' = 0 := by
    have h3 : SubgroupNormElement P • (a - a') = 0 := by
      rw [hsum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [smul_sub, smul_smul, normElement_mul_of_mem P (mem_filter.1 hg).2, sub_self]
    rwa [smul_sub, ha, zero_sub, neg_eq_zero] at h3
  have hsupp : ∀ y, rep y ≠ y → pr y a' = 0 := fun y hy => by
    rw [ha', map_sum]
    exact Finset.sum_eq_zero fun g _ => by rw [hb, if_neg fun h => hy h.1]
  have hcl : ∀ y, pr y a' ∈ AddSubgroup.closure
      {z | ∃ g ∈ P ⊓ stabilizer Γ y, ∃ b : A, pr y b = b ∧ z = o g • b - b} := fun y => by
    by_cases hy : rep y = y
    · refine hII y _ (h2 y a') ?_
      have h3 := projection_normElement_smul_of_supported_on_reps h1 he hr y a' hsupp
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
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingStabilizerAction
open SplittingModuleAugmentation₂
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
def oH {A : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] (g : Γ) : A →+ A := DistribSMul.toAddMonoidHom A (o g)
theorem groupElementAddHom_apply {A : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] (g : Γ) (a : A) : oH g a = o g • a := rfl
theorem p_stab (F : Form l p r Φ κ pr U D y ρ c) (i : T) (g : D i) : p g • y i = y i := by
  have : p g ∈ MulAction.stabilizer Γ (y i) := by
    rw [F.stab]; exact Subgroup.mem_map_of_mem p g.2
  exact this
theorem projection_smul_localReciprocity_self (F : Form l p r Φ κ pr U D y ρ c) (i : T) (γ : Γ) (n : D i) (h : p n = 1) :
    pr (γ • y i) (o γ • ρ i n) = o γ • ρ i n := by
  rw [← F.projectionSmul, (F.ρ_range i (ρ i n)).2 ⟨n, n.2, h, rfl⟩]
theorem exists_place_projection (F : Form l p r Φ κ pr U D y ρ c) (w : Y) : ∃ f : Sp p D ρ →+ Sp p D ρ,
    (∀ a, f (inJ p D ρ a) = inJ p D ρ (pr w a)) ∧
    ∀ (γ : Γ) i g, f (o γ • dd p D ρ i g) = if γ • y i = w then o γ • dd p D ρ i g else 0 := by
  refine Sp.exists_addHom_from_splittingModule (p := p) (D := D) (ρ := ρ) ((inJ p D ρ).toAddMonoidHom.comp (pr w))
    (fun (γ : Γ) i g => if γ • y i = w then o γ • dd p D ρ i g else 0) (fun γ i g h => ?_) (fun γ i n h => ?_)
  · have e : (γ * p g) • y i = γ • y i := by rw [mul_smul, p_stab F]
    simp only [e]
    split_ifs
    · rw [localSplittingCocycle_mul, smul_add, o_smul_smul]
    · simp
  · have h3 := projection_smul_localReciprocity_self F i γ n h
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    split_ifs with e
    · rw [← e, h3, localSplittingCocycle_of_mem_ker i n h, map_smul]
    · rw [← h3, F.projectionOrthogonal w _ _ (Ne.symm e), map_zero]
def prS (F : Form l p r Φ κ pr U D y ρ c) (w : Y) : Sp p D ρ →+ Sp p D ρ := (exists_place_projection F w).choose
variable (F : Form l p r Φ κ pr U D y ρ c)
theorem splittingProjection_inclusion (w : Y) (a : J) : prS F w (inJ p D ρ a) = inJ p D ρ (pr w a) := (exists_place_projection F w).choose_spec.1 a
theorem splittingProjection_smul_localCocycle (w : Y) (γ : Γ) (i : T) (g : D i) :
    prS F w (o γ • dd p D ρ i g) = if γ • y i = w then o γ • dd p D ρ i g else 0 :=
  (exists_place_projection F w).choose_spec.2 γ i g
theorem smul_splittingProjection (g : Γ) (w : Y) (z : Sp p D ρ) : o g • prS F w z = prS F (g • w) (o g • z) := by
  refine Sp.extA (f := (oH g).comp (prS F w)) (g := (prS F (g • w)).comp (oH g)) (fun a => ?_) (fun γ i s => ?_) z
  · simp only [AddMonoidHom.comp_apply, groupElementAddHom_apply, splittingProjection_inclusion, ← map_smul]
    rw [F.projectionSmul]
  · simp only [AddMonoidHom.comp_apply, groupElementAddHom_apply, splittingProjection_smul_localCocycle, o_smul_smul, mul_smul, smul_left_cancel_iff]
    split_ifs <;> simp_all [o_smul_smul]
theorem splittingProjection_idempotent (w : Y) (z : Sp p D ρ) : prS F w (prS F w z) = prS F w z := by
  refine Sp.extA (f := (prS F w).comp (prS F w)) (g := prS F w) (fun a => ?_) (fun γ i s => ?_) z
  · simp only [AddMonoidHom.comp_apply, splittingProjection_inclusion, F.projectionIdempotent]
  · simp only [AddMonoidHom.comp_apply, splittingProjection_smul_localCocycle]
    split_ifs
    · rw [splittingProjection_smul_localCocycle, if_pos ‹_›]
    · simp
theorem splittingProjection_orthogonal {w w' : Y} (h : w ≠ w') (z : Sp p D ρ) : prS F w (prS F w' z) = 0 := by
  refine Sp.extA (f := (prS F w).comp (prS F w')) (g := 0) (fun a => ?_) (fun γ i s => ?_) z
  · simp only [AddMonoidHom.comp_apply, splittingProjection_inclusion, F.projectionOrthogonal _ _ _ h, map_zero, AddMonoidHom.zero_apply]
  · simp only [AddMonoidHom.comp_apply, splittingProjection_smul_localCocycle, AddMonoidHom.zero_apply]
    split_ifs with e
    · rw [splittingProjection_smul_localCocycle, if_neg (by rw [e]; exact Ne.symm h)]
    · simp
def PlaceOrbits (y : T → Y) : Finset Y := Finset.univ.image fun q : Γ × T => q.1 • y q.2
theorem mem_Wf {w : Y} : w ∈ PlaceOrbits (Γ := Γ) y ↔ ∃ (γ : Γ) (i : T), γ • y i = w := by
  simp [PlaceOrbits]
theorem smul_mem_Wf (γ : Γ) (i : T) : γ • y i ∈ PlaceOrbits (Γ := Γ) y := mem_Wf.2 ⟨γ, i, rfl⟩
theorem ne_W {w w' : Y} (hw : w ∉ PlaceOrbits (Γ := Γ) y) (hw' : w' ∈ PlaceOrbits (Γ := Γ) y) : w' ≠ w := fun e => hw (e ▸ hw')
theorem sub_sum_splittingProjection (z : Sp p D ρ) : z - ∑ w ∈ PlaceOrbits (Γ := Γ) y, prS F w z ∈ LinearMap.range (inJ p D ρ) := by
  let V : AddSubgroup (Sp p D ρ) := (LinearMap.range (inJ p D ρ)).toAddSubgroup.comap
    (AddMonoidHom.id _ - ∑ w ∈ PlaceOrbits (Γ := Γ) y, prS F w)
  have hV : ∀ z, z ∈ V ↔ z - ∑ w ∈ PlaceOrbits (Γ := Γ) y, prS F w z ∈ LinearMap.range (inJ p D ρ) := fun z => by
    simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.finsetSum_apply, Submodule.mem_toAddSubgroup]
  refine (hV z).1 (Sp.topA V (fun a => (hV _).2 ?_) (fun γ i g => (hV _).2 ?_) z)
  · simp only [splittingProjection_inclusion, ← map_sum, ← map_sub]; exact ⟨_, rfl⟩
  · simp only [splittingProjection_smul_localCocycle]
    rw [Finset.sum_ite_eq, if_pos (smul_mem_Wf γ i), sub_self]; exact Submodule.zero_mem _
theorem eq_zero_of_forall_splittingProjection_zero (z : Sp p D ρ) (h : ∀ w, prS F w z = 0) : z = 0 := by
  obtain ⟨a, ha⟩ := sub_sum_splittingProjection F z
  simp only [h, Finset.sum_const_zero, sub_zero] at ha
  subst ha
  have : a = 0 := F.sep a fun w => splittingInclusion_injective F (by rw [← splittingProjection_inclusion F, h, map_zero])
  rw [this, map_zero]
theorem splittingProjection_mem_of_mem_placeOrbits {w : Y} (hw : w ∈ PlaceOrbits (Γ := Γ) y) (z : Sp p D ρ) : prS F w z ∈ SpU p D ρ U := by
  obtain ⟨γ, i, rfl⟩ := mem_Wf.1 hw
  let V : AddSubgroup (Sp p D ρ) := (SpU p D ρ U).toAddSubgroup.comap (prS F (γ • y i))
  refine Sp.topA V (fun a => ?_) (fun γ' i' g => ?_) z
  · change prS F _ _ ∈ SpU p D ρ U
    rw [splittingProjection_inclusion, inclusion_mem_unitSplittingSubmodule_iff F]; exact F.full i γ a
  · change prS F _ _ ∈ SpU p D ρ U
    rw [splittingProjection_smul_localCocycle]
    split_ifs
    · exact Submodule.smul_mem _ _ (localCocycle_mem_unitSplittingSubmodule _ _)
    · exact Submodule.zero_mem _
theorem splittingProjection_mem_unitSubmodule (w : Y) {z : Sp p D ρ} (hz : z ∈ SpU p D ρ U) : prS F w z ∈ SpU p D ρ U := by
  by_cases hw : w ∈ PlaceOrbits (Γ := Γ) y
  · exact splittingProjection_mem_of_mem_placeOrbits F hw z
  obtain ⟨a, ha⟩ := sub_sum_splittingProjection F z
  have hs : ∑ w ∈ PlaceOrbits (Γ := Γ) y, prS F w z ∈ SpU p D ρ U :=
    Submodule.sum_mem _ fun w hw => splittingProjection_mem_of_mem_placeOrbits F hw z
  have ha' : a ∈ U := (inclusion_mem_unitSplittingSubmodule_iff F a).1 (by rw [ha]; exact Submodule.sub_mem _ hz hs)
  have e : prS F w z = inJ p D ρ (pr w a) := by
    rw [← splittingProjection_inclusion F, ha, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    exact fun w' hw' => splittingProjection_orthogonal F (ne_W hw hw').symm z
  rw [e, inclusion_mem_unitSplittingSubmodule_iff F]; exact F.projection_on_subgroup w a ha'
theorem off_W {w : Y} (hw : w ∉ PlaceOrbits (Γ := Γ) y) {z : Sp p D ρ} (hz : z ∈ SpU p D ρ U) (h : prS F w z = z) :
    ∃ a ∈ U, pr w a = a ∧ z = inJ p D ρ a := by
  obtain ⟨a, ha⟩ := sub_sum_splittingProjection F z
  have h0 : ∑ w' ∈ PlaceOrbits (Γ := Γ) y, prS F w' z = 0 := Finset.sum_eq_zero fun w' hw' => by
    rw [← h, splittingProjection_orthogonal F (ne_W hw hw') z]
  rw [h0, sub_zero] at ha
  subst ha
  refine ⟨a, (inclusion_mem_unitSplittingSubmodule_iff F a).1 hz, splittingInclusion_injective F ?_, rfl⟩
  rw [← splittingProjection_inclusion F, h]
theorem exists_glue_splittingProjection (f : Y → Sp p D ρ) (h1 : ∀ w, f w ∈ SpU p D ρ U) (h2 : ∀ w, prS F w (f w) = f w) :
    ∃ z ∈ SpU p D ρ U, ∀ w, prS F w z = f w := by
  have hoff := fun w (hw : w ∉ PlaceOrbits (Γ := Γ) y) => off_W F hw (h1 w) (h2 w)
  let b : Y → J := fun w => if hw : w ∈ PlaceOrbits (Γ := Γ) y then 0 else (hoff w hw).choose
  obtain ⟨a, ha, hb⟩ := F.glue b fun w => by
    by_cases hw : w ∈ PlaceOrbits (Γ := Γ) y
    · simp [b, hw]
    · simp only [b, hw, dif_neg, not_false_eq_true]
      exact ⟨(hoff w hw).choose_spec.2.1, (hoff w hw).choose_spec.1⟩
  refine ⟨∑ w ∈ PlaceOrbits (Γ := Γ) y, f w + inJ p D ρ a, Submodule.add_mem _ (Submodule.sum_mem _ fun w _ => h1 w)
    ((inclusion_mem_unitSplittingSubmodule_iff F a).2 ha), fun w => ?_⟩
  rw [map_add, map_sum, splittingProjection_inclusion, hb]
  by_cases hw : w ∈ PlaceOrbits (Γ := Γ) y
  · rw [Finset.sum_eq_single w (fun w' _ e => by rw [← h2 w', splittingProjection_orthogonal F (Ne.symm e)])
      (fun h => absurd hw h), h2]
    simp [b, hw]
  · have h0 : ∑ w' ∈ PlaceOrbits (Γ := Γ) y, prS F w (f w') = 0 := Finset.sum_eq_zero fun w' hw' => by
      rw [← h2 w', splittingProjection_orthogonal F (ne_W hw hw').symm]
    rw [h0, zero_add]
    simp only [b, hw, dif_neg, not_false_eq_true]
    exact (hoff w hw).choose_spec.2.2.symm
end GroupRingStabilizerAction
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingStabilizerAction
open SplittingModuleAugmentation₂
section
variable {Γ : Type} [Group Γ] [Fintype Γ] {M : Type} [AddCommGroup M]
def cf (f : Γ → M) : IntGroupRing Γ →+ M :=
  AddMonoidHom.mk' (fun x => ∑ γ : Γ, x.coeff γ • f γ) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem groupRingAddLift_of (f : Γ → M) (γ : Γ) : cf f (o γ) = f γ := by
  simp [cf, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem groupRing_addMonoidHom_ext {f g : IntGroupRing Γ →+ M} (h : ∀ γ, f (o γ) = g (o γ)) (x : IntGroupRing Γ) : f x = g x :=
  IntGroupRing.ind (q := fun x => f x = g x) x h (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    fun n a ha => by rw [map_zsmul, map_zsmul, ha]
def piS (S : Subgroup Γ) : IntGroupRing Γ →+ IntGroupRing Γ := cf fun γ => if γ ∈ S then o γ else 0
def aug : IntGroupRing Γ →+ ℤ := cf fun _ => 1
theorem subgroupTruncation_of (S : Subgroup Γ) (γ : Γ) : piS S (o γ) = if γ ∈ S then o γ else 0 := groupRingAddLift_of _ γ
theorem aug_o (γ : Γ) : aug (o γ) = 1 := groupRingAddLift_of _ γ
theorem aug_one : aug (1 : IntGroupRing Γ) = 1 := by rw [← map_one (o (Γ := Γ)), aug_o]
theorem o_smul_o (g γ : Γ) : o g • o γ = o (g * γ) := by rw [smul_eq_mul, map_mul]
theorem subgroupTruncation_smul_of_mem {S : Subgroup Γ} {s : Γ} (hs : s ∈ S) (x : IntGroupRing Γ) : piS S (o s • x) = o s • piS S x := by
  refine groupRing_addMonoidHom_ext (f := (piS S).comp (GroupRingStabilizerAction.oH s)) (g := (GroupRingStabilizerAction.oH s).comp (piS S)) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, GroupRingStabilizerAction.groupElementAddHom_apply, o_smul_o, subgroupTruncation_of, S.mul_mem_cancel_left hs]
  split_ifs
  · rw [o_smul_o]
  · simp
theorem aug_smul (s : Γ) (x : IntGroupRing Γ) : aug (o s • x) = aug x := by
  refine groupRing_addMonoidHom_ext (f := aug.comp (GroupRingStabilizerAction.oH s)) (g := aug) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, GroupRingStabilizerAction.groupElementAddHom_apply, o_smul_o, aug_o]
theorem subgroupTruncation_normElement_smul {S S' : Subgroup Γ} (h : S' ≤ S) (x : IntGroupRing Γ) : piS S (SubgroupNormElement S' • x) = SubgroupNormElement S' • piS S x := by
  rw [TateCohomologyVanishing.nm_smul, TateCohomologyVanishing.nm_smul, map_sum]
  exact Finset.sum_congr rfl fun g _ => subgroupTruncation_smul_of_mem (h g.2) x
theorem augmentation_normElement_smul (S : Subgroup Γ) (x : IntGroupRing Γ) : aug (SubgroupNormElement S • x) = Nat.card S * aug x := by
  rw [TateCohomologyVanishing.nm_smul, map_sum]
  simp only [aug_smul, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
end
section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {J I : Type} [AddCommGroup J] [Module (IntGroupRing Γ) J]
  {p : H →* Γ} {D : I → Subgroup H} {ρ : I → H → J}
theorem normElement_smul_localCocycle_eq_transfer (i : I) {S : Subgroup H} (hS : S ≤ D i) (g : D i) (hg : (g : H) ∈ S) {x : J}
    (hv : IsTransferImage p (ρ i) S g x) : SubgroupNormElement (S.map p) • dd p D ρ i g = inJ p D ρ x := by
  obtain ⟨t, ht, rfl⟩ := hv
  let e : Γ → Sp p D ρ := fun γ => if h : t γ ∈ D i then dd p D ρ i ⟨t γ, h⟩ else 0
  have hpg : p g ∈ S.map p := Subgroup.mem_map_of_mem p hg
  have key : ∀ γ ∈ S.map p, o γ • dd p D ρ i g =
      inJ p D ρ (ρ i (t γ * g * (t (γ * p g))⁻¹)) + e (γ * p g) - e γ := fun γ hγ => by
    obtain ⟨h1, h2⟩ := ht γ hγ
    obtain ⟨h3, h4⟩ := ht _ (mul_mem hγ hpg)
    have m1 := hS h1
    have m3 := hS h3
    have hn : t γ * g * (t (γ * p g))⁻¹ ∈ D i := mul_mem (mul_mem m1 g.2) (inv_mem m3)
    have pn : p (t γ * g * (t (γ * p g))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, h2, h4]; group
    have a1 := localSplittingCocycle_mul (p := p) (ρ := ρ) i ⟨t γ, m1⟩ g
    have a2 := localSplittingCocycle_mul (p := p) (ρ := ρ) i ⟨_, hn⟩ ⟨t (γ * p g), m3⟩
    have a3 := localSplittingCocycle_of_mem_ker (p := p) (ρ := ρ) i ⟨_, hn⟩ pn
    have a4 : (⟨_, hn⟩ * ⟨t (γ * p g), m3⟩ : D i) = ⟨t γ, m1⟩ * g := Subtype.ext (by simp)
    rw [a4, a3, a1] at a2
    simp only [pn, map_one, one_smul, h2] at a2
    simp only [e, dif_pos m1, dif_pos m3]
    rw [eq_sub_iff_add_eq, add_comm]
    exact a2
  have perm : ∑ γ ∈ Finset.univ.filter (· ∈ S.map p), e (γ * p g) =
      ∑ γ ∈ Finset.univ.filter (· ∈ S.map p), e γ := by
    refine Finset.sum_nbij' (fun γ => γ * p g) (fun γ => γ * (p g)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro γ h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem (Finset.mem_filter.1 h).2 hpg⟩
    · intro γ h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem (Finset.mem_filter.1 h).2 (inv_mem hpg)⟩
    · intro γ _; simp
    · intro γ _; simp
    · intro γ _; rfl
  rw [SubgroupNormElement, Finset.sum_smul, Finset.sum_congr rfl fun γ h => key γ (Finset.mem_filter.1 h).2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, perm, add_sub_cancel_right, map_sum]
theorem exists_isTransferImage₂ (r : H → J) (S : Subgroup H) (g : H) : ∃ x, IsTransferImage p r S g x := by
  have h : ∀ γ ∈ S.map p, ∃ t ∈ S, p t = γ := fun γ hγ => Subgroup.mem_map.1 hγ
  exact ⟨_, fun γ => if hγ : γ ∈ S.map p then (h γ hγ).choose else 1,
    fun γ hγ => by simpa only [dif_pos hγ] using (h γ hγ).choose_spec, rfl⟩
end
end GroupRingStabilizerAction
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingStabilizerAction
open SplittingModuleAugmentation₂
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
def sc (p : H →* Γ) (D : T → Subgroup H) (i : T) (δ : Γ) : D i :=
  if h : δ ∈ (D i).map p then ⟨(Subgroup.mem_map.1 h).choose, (Subgroup.mem_map.1 h).choose_spec.1⟩ else 1
theorem p_sc (i : T) {δ : Γ} (h : δ ∈ (D i).map p) : p (sc p D i δ) = δ := by
  simp only [sc, dif_pos h]; exact (Subgroup.mem_map.1 h).choose_spec.2
theorem sc_off (i : T) {δ : Γ} (h : δ ∉ (D i).map p) : sc p D i δ = 1 := dif_neg h
def muS (p : H →* Γ) (D : T → Subgroup H) (ρ : T → H → J) (i : T) : IntGroupRing Γ →+ Sp p D ρ :=
  cf fun δ => dd p D ρ i (sc p D i δ)
theorem localAugmentationSection_of (i : T) (δ : Γ) : muS p D ρ i (o δ) = dd p D ρ i (sc p D i δ) := groupRingAddLift_of _ δ
theorem eps_mu (i : T) (x : IntGroupRing Γ) : eps p D ρ i (muS p D ρ i x) =
    piS ((D i).map p) x - aug (piS ((D i).map p) x) • (1 : IntGroupRing Γ) := by
  refine IntGroupRing.ind (q := fun x => eps p D ρ i (muS p D ρ i x) =
    piS ((D i).map p) x - aug (piS ((D i).map p) x) • (1 : IntGroupRing Γ)) x (fun γ => ?_) (fun a b ha hb => ?_)
    (fun n a ha => ?_)
  · rw [localAugmentationSection_of, localAugmentation_localCocycle, if_pos rfl, subgroupTruncation_of]
    by_cases h : γ ∈ (D i).map p
    · rw [if_pos h, p_sc i h, aug_o, one_smul]
    · rw [if_neg h, sc_off i h]; simp
  · simp only [map_add, ha, hb, add_smul]; abel
  · simp only [map_zsmul, ha, smul_sub, smul_assoc]
variable (F : Form l p r Φ κ pr U D y ρ c) (i : T)
include F
theorem splittingProjection_localCocycle_self (g : D i) : prS F (y i) (dd p D ρ i g) = dd p D ρ i g := by
  have := splittingProjection_smul_localCocycle F (y i) 1 i g
  simpa only [o_one_smul, one_smul, if_true] using this
theorem splittingProjection_smul_of_fixes_place {w : Y} {s : Γ} (hs : s • w = w) (z : Sp p D ρ) : prS F w (o s • z) = o s • prS F w z := by
  rw [smul_splittingProjection, hs]
theorem splittingProjection_normElement_smul {w : Y} {S : Subgroup Γ} (hS : ∀ s ∈ S, s • w = w) (z : Sp p D ρ) :
    prS F w (SubgroupNormElement S • z) = SubgroupNormElement S • prS F w z := by
  rw [TateCohomologyVanishing.nm_smul, TateCohomologyVanishing.nm_smul, map_sum]
  exact Finset.sum_congr rfl fun g _ => splittingProjection_smul_of_fixes_place F (hS g g.2) z
theorem smul_place_eq_iff_mem_map_decomposition {γ : Γ} : γ • y i = y i ↔ γ ∈ (D i).map p := by
  rw [← F.stab]; exact MulAction.mem_stabilizer_iff.symm
theorem splittingProjection_localAugmentationSection (x : IntGroupRing Γ) : prS F (y i) (muS p D ρ i x) = muS p D ρ i x := by
  refine groupRing_addMonoidHom_ext (f := (prS F (y i)).comp (muS p D ρ i)) (g := muS p D ρ i) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, localAugmentationSection_of, splittingProjection_localCocycle_self F i]
theorem localAugmentation_splittingProjection (z : Sp p D ρ) : eps p D ρ i (prS F (y i) z) = piS ((D i).map p) (eps p D ρ i z) := by
  refine Sp.extA (f := (eps p D ρ i).toAddMonoidHom.comp (prS F (y i)))
    (g := (piS ((D i).map p)).comp (eps p D ρ i).toAddMonoidHom) (fun a => ?_) (fun γ i' g => ?_) z
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProjection_inclusion, localAugmentation_splittingInclusion, map_zero]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProjection_smul_localCocycle, map_smul, localAugmentation_localCocycle]
    by_cases e : i' = i
    · subst e
      have hg : p g ∈ (D i').map p := Subgroup.mem_map_of_mem p g.2
      have h1 : o γ • (o (p g) - 1 : IntGroupRing Γ) = o (γ * p g) - o γ := by
        rw [smul_sub, o_smul_o, smul_eq_mul, mul_one]
      rw [if_pos rfl, h1, map_sub, subgroupTruncation_of, subgroupTruncation_of, Subgroup.mul_mem_cancel_right _ hg]
      by_cases h : γ • y i' = y i'
      · have h' := (smul_place_eq_iff_mem_map_decomposition F i').1 h
        rw [if_pos h, if_pos h', if_pos h', map_smul, localAugmentation_localCocycle, if_pos rfl, h1]
      · have h' := fun q => h ((smul_place_eq_iff_mem_map_decomposition F i').2 q)
        rw [if_neg h, if_neg h', if_neg h']; simp
    · rw [if_neg e, smul_zero, map_zero]
      split_ifs with h
      · exact absurd (F.y_inj _ _ _ h) e
      · rw [map_zero]
theorem eps_other {i' : T} (e : i ≠ i') (z : Sp p D ρ) : eps p D ρ i' (prS F (y i) z) = 0 := by
  refine Sp.extA (f := (eps p D ρ i').toAddMonoidHom.comp (prS F (y i))) (g := 0) (fun a => ?_)
    (fun γ i₂ g => ?_) z
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProjection_inclusion, localAugmentation_splittingInclusion,
      AddMonoidHom.zero_apply]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProjection_smul_localCocycle, AddMonoidHom.zero_apply]
    split_ifs with h
    · have := F.y_inj _ _ _ h
      subst this
      rw [map_smul, localAugmentation_localCocycle, if_neg e, smul_zero]
    · rw [map_zero]
omit F in
theorem aug_eps (z : Sp p D ρ) : aug (eps p D ρ i z) = 0 := by
  refine Sp.extA (f := aug.comp (eps p D ρ i).toAddMonoidHom) (g := 0) (fun a => ?_)
    (fun γ i₂ g => ?_) z
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, localAugmentation_splittingInclusion, map_zero,
      AddMonoidHom.zero_apply]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, aug_smul, localAugmentation_localCocycle,
      AddMonoidHom.zero_apply]
    split_ifs
    · rw [map_sub, aug_o, aug_one, sub_self]
    · rw [map_zero]
theorem exists_eq_inclusion_of_localAugmentation_zero {z : Sp p D ρ} (hz : prS F (y i) z = z) (he : eps p D ρ i z = 0) :
    ∃ u, pr (y i) u = u ∧ z = inJ p D ρ u := by
  obtain ⟨u, rfl⟩ := mem_range_inclusion_of_localAugmentation_zero (p := p) (D := D) (ρ := ρ) (z := z) fun i' => by
    by_cases e : i = i'
    · rw [← e]; exact he
    · rw [← hz]; exact eps_other F i e z
  exact ⟨u, splittingInclusion_injective F (by rw [← splittingProjection_inclusion F, hz]), rfl⟩
omit F in
theorem map_S {Sb : Subgroup Γ} (hS : Sb ≤ (D i).map p) : (Sb.comap p ⊓ D i).map p = Sb := by
  ext γ
  constructor
  · rintro ⟨g, h, rfl⟩
    exact (Subgroup.mem_inf.1 h).1
  · intro h
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 (hS h)
    exact Subgroup.mem_map_of_mem p (Subgroup.mem_inf.2 ⟨h, hg⟩)
omit F in
theorem ker_S (Sb : Subgroup Γ) : D i ⊓ p.ker ≤ Sb.comap p ⊓ D i := fun g h => by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  refine Subgroup.mem_inf.2 ⟨?_, h1⟩
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 h2]; exact Sb.one_mem
theorem local_invariant_eq_normElement_smul {Sb : Subgroup Γ} (hS : Sb ≤ (D i).map p) (a : Sp p D ρ) (ha : prS F (y i) a = a)
    (hinv : ∀ s ∈ Sb, o s • a = a) : ∃ b, prS F (y i) b = b ∧ a = SubgroupNormElement Sb • b := by
  have hst : ∀ s ∈ Sb, s • y i = y i := fun s hs => (smul_place_eq_iff_mem_map_decomposition F i).2 (hS hs)
  have hx : piS ((D i).map p) (eps p D ρ i a) = eps p D ρ i a := by rw [← localAugmentation_splittingProjection F, ha]
  obtain ⟨b0, hb0⟩ := (GroupRingTracePairing.nb_of_higmanCondition Sb GroupRingTracePairing.higmanCondition_regular_intGroupRing).1 (eps p D ρ i a)
    (fun s hs => by rw [← map_smul, hinv s hs])
  have hb : eps p D ρ i a = SubgroupNormElement Sb • piS ((D i).map p) b0 := by rw [← subgroupTruncation_normElement_smul hS, ← hb0, hx]
  have hcard : aug (piS ((D i).map p) b0) = 0 := by
    have := augmentation_normElement_smul Sb (piS ((D i).map p) b0)
    rw [← hb, aug_eps] at this
    have hc : (Nat.card Sb : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    exact (mul_eq_zero.1 this.symm).resolve_left hc
  have he : eps p D ρ i (a - SubgroupNormElement Sb • muS p D ρ i b0) = 0 := by
    rw [map_sub, map_smul, eps_mu, hcard, zero_smul, sub_zero, ← hb, sub_self]
  have hz : prS F (y i) (a - SubgroupNormElement Sb • muS p D ρ i b0) = a - SubgroupNormElement Sb • muS p D ρ i b0 := by
    rw [map_sub, splittingProjection_normElement_smul F hst, ha, splittingProjection_localAugmentationSection]
  obtain ⟨u, hu, e⟩ := exists_eq_inclusion_of_localAugmentation_zero F i hz he
  have hinvu : ∀ s ∈ Sb, o s • u = u := fun s hs => splittingInclusion_injective F (by
    rw [map_smul, ← e, smul_sub, hinv s hs, TateCohomologyVanishing.of_smul_normElement_smul hs])
  obtain ⟨g, hg, hv⟩ := F.locS i (Sb.comap p ⊓ D i) inf_le_right (ker_S i Sb) u hu
    fun s hs => hinvu _ (Subgroup.mem_inf.1 hs).1
  have hgD := (Subgroup.mem_inf.1 hg).2
  have hN := normElement_smul_localCocycle_eq_transfer (p := p) (ρ := ρ) i (S := Sb.comap p ⊓ D i) inf_le_right ⟨g, hgD⟩ hg hv
  rw [map_S i hS] at hN
  refine ⟨muS p D ρ i b0 + dd p D ρ i ⟨g, hgD⟩, by rw [map_add, splittingProjection_localAugmentationSection, splittingProjection_localCocycle_self], ?_⟩
  rw [smul_add, hN, ← e]; abel
end GroupRingStabilizerAction
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingStabilizerAction
open SplittingModuleAugmentation₂
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
def ClW (F : Form l p r Φ κ pr U D y ρ c) (w : Y) (S : Subgroup Γ) : AddSubgroup (Sp p D ρ) :=
  AddSubgroup.closure {x | ∃ g ∈ S, ∃ b, prS F w b = b ∧ x = o g • b - b}
variable (F : Form l p r Φ κ pr U D y ρ c) (i : T) {Sb : Subgroup Γ}
theorem cl_gen {w : Y} {S : Subgroup Γ} {g : Γ} (hg : g ∈ S) {b : Sp p D ρ} (hb : prS F w b = b) :
    o g • b - b ∈ ClW F w S := AddSubgroup.subset_closure ⟨g, hg, b, hb, rfl⟩
theorem cl_fix {w : Y} {S : Subgroup Γ} (hS : ∀ s ∈ S, s • w = w) {z : Sp p D ρ} (hz : z ∈ ClW F w S) :
    prS F w z = z := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hb, rfl⟩ := hx
    rw [map_sub, splittingProjection_smul_of_fixes_place F (hS g hg), hb]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | neg a _ ha => rw [map_neg, ha]
theorem normElement_smul_zero_of_mem_localAugmentation {w : Y} {S : Subgroup Γ} {z : Sp p D ρ} (hz : z ∈ ClW F w S) : SubgroupNormElement S • z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hb, rfl⟩ := hx
    rw [smul_sub, TateCohomologyVanishing.normElement_smul_of_smul hg, sub_self]
  | zero => exact smul_zero _
  | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  | neg a _ ha => rw [smul_neg, ha, neg_zero]
theorem localCocycle_mul_sub_mem_localAugmentation (g h : D i) (hg : p g ∈ Sb) :
    dd p D ρ i (g * h) - dd p D ρ i g - dd p D ρ i h ∈ ClW F (y i) Sb := by
  have := cl_gen F hg (splittingProjection_localCocycle_self F i h)
  convert this using 1
  rw [localSplittingCocycle_mul]; abel
def LocalExtensionSubgroup (F : Form l p r Φ κ pr U D y ρ c) (i : T) (Sb : Subgroup Γ) : AddSubgroup (Sp p D ρ) where
  carrier := {z | prS F (y i) z = z ∧ ∃ g : D i, p g ∈ Sb ∧ z - dd p D ρ i g ∈ ClW F (y i) Sb}
  zero_mem' := ⟨map_zero _, 1, by simp [Sb.one_mem], by rw [localSplittingCocycle_one, sub_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro a b ⟨h1, g1, m1, c1⟩ ⟨h2, g2, m2, c2⟩
    refine ⟨by rw [map_add, h1, h2], g1 * g2, by simpa using mul_mem m1 m2, ?_⟩
    have := sub_mem (add_mem c1 c2) (localCocycle_mul_sub_mem_localAugmentation F i g1 g2 m1)
    convert this using 1
    abel
  neg_mem' := by
    rintro a ⟨h1, g, m, c1⟩
    refine ⟨by rw [map_neg, h1], g⁻¹, by simpa using m, ?_⟩
    have h := localCocycle_mul_sub_mem_localAugmentation F i g g⁻¹ m
    rw [mul_inv_cancel, localSplittingCocycle_one] at h
    have := add_mem (neg_mem c1) h
    convert this using 1
    abel
theorem C_le_E (hS : Sb ≤ (D i).map p) {z : Sp p D ρ} (hz : z ∈ ClW F (y i) Sb) : z ∈ LocalExtensionSubgroup F i Sb :=
  ⟨cl_fix F (fun s hs => (smul_place_eq_iff_mem_map_decomposition F i).2 (hS hs)) hz, 1, by simp [Sb.one_mem], by rwa [localSplittingCocycle_one, sub_zero]⟩
theorem localCocycle_mem_localExtensionSubgroup (g : D i) (hg : p g ∈ Sb) : dd p D ρ i g ∈ LocalExtensionSubgroup F i Sb :=
  ⟨splittingProjection_localCocycle_self F i g, g, hg, by rw [sub_self]; exact zero_mem _⟩
theorem cl_eps (hS : Sb ≤ (D i).map p) {x : IntGroupRing Γ}
    (hx : x ∈ AddSubgroup.closure {x | ∃ g ∈ Sb, ∃ b : IntGroupRing Γ, x = o g • b - b}) :
    ∃ z ∈ LocalExtensionSubgroup F i Sb, eps p D ρ i z = piS ((D i).map p) x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s, hs, b, rfl⟩ := hx
    have hm : p (sc p D i s) = s := p_sc i (hS hs)
    refine ⟨(o s • muS p D ρ i b - muS p D ρ i b) + aug (piS ((D i).map p) b) • dd p D ρ i (sc p D i s),
      add_mem (C_le_E F i hS (cl_gen F hs (splittingProjection_localAugmentationSection F i b)))
        (zsmul_mem (localCocycle_mem_localExtensionSubgroup F i _ (by rw [hm]; exact hs)) _), ?_⟩
    rw [map_add, map_sub, map_smul, eps_mu, map_zsmul, localAugmentation_localCocycle, if_pos rfl, hm, map_sub, subgroupTruncation_smul_of_mem (hS hs)]
    have e1 : o s • (aug (piS ((D i).map p) b) • (1 : IntGroupRing Γ)) = aug (piS ((D i).map p) b) • o s := by
      rw [smul_comm, smul_eq_mul, mul_one]
    rw [smul_sub, e1, smul_sub]; abel
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz, e⟩ := ha
    obtain ⟨z', hz', e'⟩ := hb
    exact ⟨z + z', add_mem hz hz', by rw [map_add, map_add, e, e']⟩
  | neg a _ ha =>
    obtain ⟨z, hz, e⟩ := ha
    exact ⟨-z, neg_mem hz, by rw [map_neg, map_neg, e]⟩
theorem localCocycle_mem_augmentation_of_transfer_zero (g : D i) (hg : p g ∈ Sb) (hv : IsTransferImage p (ρ i) (Sb.comap p ⊓ D i) g 0) :
    dd p D ρ i g ∈ ClW F (y i) Sb := by
  have hc := F.locI i (Sb.comap p ⊓ D i) inf_le_right (ker_S i Sb) g (Subgroup.mem_inf.2 ⟨hg, g.2⟩) hv
  let q := QuotientAddGroup.mk' (ClW F (y i) Sb)
  have hq : ∀ z, q z = 0 ↔ z ∈ ClW F (y i) Sb := fun z => QuotientAddGroup.eq_zero_iff z
  have hi : ∀ g : ↥(Sb.comap p ⊓ D i), (g : H) ∈ D i := fun g => (Subgroup.mem_inf.1 g.2).2
  have hp : ∀ g : ↥(Sb.comap p ⊓ D i), p (g : H) ∈ Sb := fun g => (Subgroup.mem_inf.1 g.2).1
  let φ : ↥(Sb.comap p ⊓ D i) →* Multiplicative (Sp p D ρ ⧸ ClW F (y i) Sb) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (q (dd p D ρ i ⟨g, hi g⟩))) fun a b => by
      rw [← ofAdd_add, ← map_add]
      congr 1
      refine sub_eq_zero.1 ?_
      rw [← map_sub, hq]
      have := localCocycle_mul_sub_mem_localAugmentation F i ⟨a, hi a⟩ ⟨b, hi b⟩ (hp a)
      rw [sub_sub] at this
      exact this
  have hle : Subgroup.closure (CommutatorSet₂ (Sb.comap p ⊓ D i) ∪ {n | n ∈ D i ∧ p n = 1 ∧ ρ i n = 0}) ≤
      φ.ker.map (Sb.comap p ⊓ D i).subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (⟨a, ha, b, hb, rfl⟩ | ⟨hn, h1, h0⟩)
    · refine ⟨⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv]
      rw [mul_comm (φ ⟨a, ha⟩), mul_inv_cancel_right, mul_inv_cancel]
    · refine ⟨⟨x, Subgroup.mem_inf.2 ⟨by rw [Subgroup.mem_comap, h1]; exact Sb.one_mem, hn⟩⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have e := localSplittingCocycle_of_mem_ker (p := p) (ρ := ρ) i ⟨x, hn⟩ h1
      rw [show ρ i (⟨x, hn⟩ : D i) = 0 from h0, map_zero] at e
      change Multiplicative.ofAdd (q (dd p D ρ i ⟨x, hn⟩)) = 1
      rw [e, map_zero]; rfl
  obtain ⟨g', hg', e⟩ := hle hc
  have h2 : q (dd p D ρ i ⟨g', hi g'⟩) = 0 := Multiplicative.ofAdd.injective hg'
  rw [hq] at h2
  have e3 : (⟨g', hi g'⟩ : D i) = g := Subtype.ext e
  rwa [e3] at h2
theorem mem_localAugmentation_of_norm_zero (hS : Sb ≤ (D i).map p) (a : Sp p D ρ) (ha : prS F (y i) a = a) (hN : SubgroupNormElement Sb • a = 0) :
    a ∈ ClW F (y i) Sb := by
  have hx : piS ((D i).map p) (eps p D ρ i a) = eps p D ρ i a := by rw [← localAugmentation_splittingProjection F, ha]
  have hNx : SubgroupNormElement Sb • eps p D ρ i a = 0 := by rw [← map_smul, hN, map_zero]
  obtain ⟨z, hz, ez⟩ := cl_eps F i hS ((GroupRingTracePairing.nb_of_higmanCondition Sb GroupRingTracePairing.higmanCondition_regular_intGroupRing).2 _ hNx)
  rw [hx] at ez
  have he : eps p D ρ i (a - z) = 0 := by rw [map_sub, ez, sub_self]
  have hz' : prS F (y i) (a - z) = a - z := by rw [map_sub, ha, hz.1]
  obtain ⟨u, hu, e⟩ := exists_eq_inclusion_of_localAugmentation_zero F i hz' he
  obtain ⟨n, hnD, hn1, hnu⟩ := (F.ρ_range i u).1 hu
  have e2 : a = z + dd p D ρ i ⟨n, hnD⟩ := by
    rw [localSplittingCocycle_of_mem_ker i ⟨n, hnD⟩ hn1]
    change a = z + inJ p D ρ (ρ i n)
    rw [hnu, ← e]; abel
  have hE : a ∈ LocalExtensionSubgroup F i Sb := by
    rw [e2]; exact add_mem hz (localCocycle_mem_localExtensionSubgroup F i _ (by simp [hn1]))
  obtain ⟨-, g, hg, hc⟩ := hE
  have hNd : SubgroupNormElement Sb • dd p D ρ i g = 0 := by
    have := normElement_smul_zero_of_mem_localAugmentation F hc
    rwa [smul_sub, hN, zero_sub, neg_eq_zero] at this
  obtain ⟨x, hv⟩ := exists_isTransferImage₂ (p := p) (ρ i) (Sb.comap p ⊓ D i) g
  have hN2 := normElement_smul_localCocycle_eq_transfer (p := p) (ρ := ρ) i (S := Sb.comap p ⊓ D i) inf_le_right g
    (Subgroup.mem_inf.2 ⟨hg, g.2⟩) hv
  rw [map_S i hS, hNd] at hN2
  have hx0 : x = 0 := splittingInclusion_injective F (by rw [← hN2, map_zero])
  subst hx0
  have := add_mem hc (localCocycle_mem_augmentation_of_transfer_zero F i g hg hv)
  rwa [sub_add_cancel] at this
end GroupRingStabilizerAction
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace GroupRingStabilizerAction
open SplittingModuleAugmentation₂
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx] [Module (IntGroupRing Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X} {κ : Kx →ₗ[IntGroupRing Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}
def cj (γ : Γ) (Q : Subgroup Γ) : Subgroup Γ := Q.comap (MulAut.conj γ).toMonoidHom
theorem mem_conjSubgroup_iff₅ {γ s : Γ} {Q : Subgroup Γ} : s ∈ cj γ Q ↔ γ * s * γ⁻¹ ∈ Q := Iff.rfl
theorem normElement_conjSubgroup_smul {A : Type} [AddCommGroup A] [Module (IntGroupRing Γ) A] (γ : Γ) (Q : Subgroup Γ) (a : A) :
    SubgroupNormElement (cj γ Q) • o γ⁻¹ • a = o γ⁻¹ • SubgroupNormElement Q • a := by
  unfold SubgroupNormElement
  rw [Finset.sum_smul, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_nbij' (fun s => γ * s * γ⁻¹) (fun q => γ⁻¹ * q * γ) ?_ ?_ ?_ ?_ ?_
  · intro s h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_conjSubgroup_iff₅.1 (Finset.mem_filter.1 h).2⟩
  · intro q h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_conjSubgroup_iff₅.2 ?_⟩
    have := (Finset.mem_filter.1 h).2
    rwa [show γ * (γ⁻¹ * q * γ) * γ⁻¹ = q by group]
  · intro s _; group
  · intro q _; group
  · intro s _
    rw [o_smul_smul, o_smul_smul]
    congr 2
    group
variable (F : Form l p r Φ κ pr U D y ρ c)
def ClU (F : Form l p r Φ κ pr U D y ρ c) (w : Y) (S : Subgroup Γ) : AddSubgroup (Sp p D ρ) :=
  AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ SpU p D ρ U, prS F w b = b ∧ x = o g • b - b}
theorem fix_conj {w : Y} {z : Sp p D ρ} (h : prS F w z = z) (g : Γ) : prS F (g • w) (o g • z) = o g • z := by
  rw [← smul_splittingProjection, h]
include F in
theorem conjSubgroup_le_map_decomposition {γ : Γ} {i : T} {Q : Subgroup Γ} (hQ : Q ≤ MulAction.stabilizer Γ (γ • y i)) :
    cj γ Q ≤ (D i).map p := fun s hs => by
  refine (smul_place_eq_iff_mem_map_decomposition F i).1 ?_
  have h : (γ * s * γ⁻¹) • γ • y i = γ • y i := hQ (mem_conjSubgroup_iff₅.1 hs)
  rw [← mul_smul, show γ * s * γ⁻¹ * γ = γ * s by group, mul_smul] at h
  exact smul_left_cancel γ h
theorem unit_invariant_eq_normElement_smul (w : Y) (Q : Subgroup Γ) (hQ : Q ≤ MulAction.stabilizer Γ w) (a : Sp p D ρ)
    (ha1 : a ∈ SpU p D ρ U) (ha : prS F w a = a) (hinv : ∀ g ∈ Q, o g • a = a) :
    ∃ b ∈ SpU p D ρ U, prS F w b = b ∧ a = SubgroupNormElement Q • b := by
  by_cases hw : w ∈ PlaceOrbits (Γ := Γ) y
  · obtain ⟨γ, i, rfl⟩ := mem_Wf.1 hw
    have h1 : prS F (y i) (o γ⁻¹ • a) = o γ⁻¹ • a := by
      have := fix_conj F ha γ⁻¹
      rwa [inv_smul_smul] at this
    obtain ⟨b, hb, e⟩ := local_invariant_eq_normElement_smul F i (conjSubgroup_le_map_decomposition F hQ) _ h1 fun s hs => by
      rw [o_smul_smul, show s * γ⁻¹ = γ⁻¹ * (γ * s * γ⁻¹) by group, ← o_smul_smul, hinv _ (mem_conjSubgroup_iff₅.1 hs)]
    have hb' := fix_conj F hb γ
    refine ⟨o γ • b, ?_, hb', ?_⟩
    · rw [← hb']; exact splittingProjection_mem_of_mem_placeOrbits F hw _
    · have e2 : o γ⁻¹ • a = o γ⁻¹ • SubgroupNormElement Q • o γ • b := by
        rw [← normElement_conjSubgroup_smul, NBGluingOverComponents.o_inv_smul]; exact e
      have := congrArg (fun z => o γ • z) e2
      simpa only [NBGluingOverComponents.o_smul_inv] using this
  · obtain ⟨u, hU, hu, rfl⟩ := off_W F hw ha1 ha
    have hinvu : ∀ g ∈ Q, o g • u = u := fun g hg => splittingInclusion_injective F (by rw [map_smul, hinv g hg])
    obtain ⟨b, hbU, hb, e⟩ := (F.unr w (fun i γ e => hw (mem_Wf.2 ⟨γ, i, e⟩)) Q hQ).1 u hU hu hinvu
    exact ⟨inJ p D ρ b, (inclusion_mem_unitSplittingSubmodule_iff F b).2 hbU, by rw [splittingProjection_inclusion, hb], by rw [← map_smul, ← e]⟩
theorem comp1 (w : Y) (Q : Subgroup Γ) (hQ : Q ≤ MulAction.stabilizer Γ w) (a : Sp p D ρ)
    (ha1 : a ∈ SpU p D ρ U) (ha : prS F w a = a) (hN : SubgroupNormElement Q • a = 0) : a ∈ ClU F w Q := by
  by_cases hw : w ∈ PlaceOrbits (Γ := Γ) y
  · obtain ⟨γ, i, rfl⟩ := mem_Wf.1 hw
    have h1 : prS F (y i) (o γ⁻¹ • a) = o γ⁻¹ • a := by
      have := fix_conj F ha γ⁻¹
      rwa [inv_smul_smul] at this
    have h2 := mem_localAugmentation_of_norm_zero F i (conjSubgroup_le_map_decomposition F hQ) _ h1 (by rw [normElement_conjSubgroup_smul, hN, smul_zero])
    have key : ∀ z ∈ ClW F (y i) (cj γ Q), o γ • z ∈ ClU F (γ • y i) Q := fun z hz => by
      induction hz using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨s, hs, b, hb, rfl⟩ := hx
        have hb' := fix_conj F hb γ
        refine AddSubgroup.subset_closure ⟨_, mem_conjSubgroup_iff₅.1 hs, o γ • b, ?_, hb', ?_⟩
        · rw [← hb']; exact splittingProjection_mem_of_mem_placeOrbits F hw _
        · rw [smul_sub, o_smul_smul, o_smul_smul, show γ * s * γ⁻¹ * γ = γ * s by group]
      | zero => rw [smul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
      | neg a _ ha => rw [smul_neg]; exact neg_mem ha
    have := key _ h2
    rwa [NBGluingOverComponents.o_smul_inv] at this
  · obtain ⟨u, hU, hu, rfl⟩ := off_W F hw ha1 ha
    have hNu : SubgroupNormElement Q • u = 0 := splittingInclusion_injective F (by rw [map_smul, hN, map_zero])
    have hc := (F.unr w (fun i γ e => hw (mem_Wf.2 ⟨γ, i, e⟩)) Q hQ).2 u hU hu hNu
    have key : ∀ v ∈ AddSubgroup.closure {x | ∃ g ∈ Q, ∃ b ∈ U, pr w b = b ∧ x = o g • b - b},
        inJ p D ρ v ∈ ClU F w Q := fun v hv => by
      induction hv using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨g, hg, b, hbU, hb, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨g, hg, inJ p D ρ b, (inclusion_mem_unitSplittingSubmodule_iff F b).2 hbU, by rw [splittingProjection_inclusion, hb],
          by rw [map_sub, map_smul]⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | neg a _ ha => rw [map_neg]; exact neg_mem ha
    exact key u hc
def prU (F : Form l p r Φ κ pr U D y ρ c) (w : Y) : SpU p D ρ U →+ SpU p D ρ U :=
  AddMonoidHom.mk' (fun a => ⟨prS F w a, splittingProjection_mem_unitSubmodule F w a.2⟩) fun _ _ => Subtype.ext (map_add _ _ _)
theorem cl_lift {w : Y} {S : Subgroup Γ} {z : Sp p D ρ} (hz : z ∈ ClU F w S) : ∃ h : z ∈ SpU p D ρ U,
    (⟨z, h⟩ : SpU p D ρ U) ∈ AddSubgroup.closure
      {x | ∃ g ∈ S, ∃ b : SpU p D ρ U, prU F w b = b ∧ x = o g • b - b} := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hbU, hb, rfl⟩ := hx
    exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hbU) hbU, AddSubgroup.subset_closure
      ⟨g, hg, ⟨b, hbU⟩, Subtype.ext hb, rfl⟩⟩
  | zero => exact ⟨Submodule.zero_mem _, zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨h, m⟩ := ha
    obtain ⟨h', m'⟩ := hb
    exact ⟨Submodule.add_mem _ h h', add_mem m m'⟩
  | neg a _ ha =>
    obtain ⟨h, m⟩ := ha
    exact ⟨Submodule.neg_mem _ h, neg_mem m⟩
end GroupRingStabilizerAction
theorem nbSpU {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
    [AddCommGroup X] [Module (IntGroupRing Γ) X] [AddCommGroup J] [Module (IntGroupRing Γ) J] [AddCommGroup Kx]
    [Module (IntGroupRing Γ) Kx] [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntGroupRing Γ] X}
    {κ : Kx →ₗ[IntGroupRing Γ] J} {pr : Y → J →+ J} {U : Submodule (IntGroupRing Γ) J} {D : T → Subgroup H} {y : T → Y}
    {ρ : T → H → J} {c : R → H} (F : Form l p r Φ κ pr U D y ρ c) (P : Subgroup Γ) :
    TateCohomologyVanishes P (SpU p D ρ U) := by
  refine nBperm Γ P (SpU p D ρ U) Y (GroupRingStabilizerAction.prU F) (fun g w a => Subtype.ext (GroupRingStabilizerAction.smul_splittingProjection F g w a))
    (fun w a => Subtype.ext (GroupRingStabilizerAction.splittingProjection_idempotent F w a))
    (fun a h => Subtype.ext (GroupRingStabilizerAction.eq_zero_of_forall_splittingProjection_zero F a fun w => congrArg Subtype.val (h w)))
    (fun f h => ?_) (fun w => ⟨fun a ha hi => ?_, fun a ha hN => ?_⟩)
  · obtain ⟨z, hz, e⟩ := GroupRingStabilizerAction.exists_glue_splittingProjection F (fun w => (f w : Sp p D ρ)) (fun w => (f w).2)
      fun w => congrArg Subtype.val (h w)
    exact ⟨⟨z, hz⟩, fun w => Subtype.ext (e w)⟩
  · obtain ⟨b, hb, hf, e⟩ := GroupRingStabilizerAction.unit_invariant_eq_normElement_smul F w _ inf_le_right a a.2 (congrArg Subtype.val ha)
      fun g hg => congrArg Subtype.val (hi g hg)
    exact ⟨⟨b, hb⟩, Subtype.ext hf, Subtype.ext e⟩
  · obtain ⟨_, m⟩ := GroupRingStabilizerAction.cl_lift F (GroupRingStabilizerAction.comp1 F w _ inf_le_right a a.2 (congrArg Subtype.val ha)
      (congrArg Subtype.val hN))
    exact m
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
theorem build (h : T.ClassFormationCriterion) : T.Build := by
  intro l Γ H _ _ _ p X J Kx Y T R _ _ _ _ _ _ _ _ _ r Φ κ pr U D y ρ c F d hd1 hd2
  have : Fact l.Prime := ⟨F.prime⟩
  obtain ⟨P⟩ : Nonempty (Sylow l Γ) := inferInstance
  have hker : ∀ z, d z = 0 → ∃ b, Φ b = 0 ∧ z = inJ p D ρ b := SplittingModuleAugmentation₂.ker_d F d hd1 hd2
  have hd0 : ∀ b, Φ b = 0 → d (inJ p D ρ b) = 0 := fun b hb => by rw [hd1, hb, map_zero]
  have heq : (SpU p D ρ U).comap (inJ p D ρ ∘ₗ κ) = U.comap κ := by
    ext x; rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.comp_apply, SplittingModuleAugmentation₂.inclusion_mem_unitSplittingSubmodule_iff F]
  exact {
    prime := F.prime
    nb := ⟨P, h l Γ H p X J Kx Y T R r Φ κ pr U D y ρ c F P, nbSpU F P⟩
    tfB := fun b hb => SplittingModuleAugmentation₂.tfB F hd1 hd2 b hb
    tfC := fun z hz => SplittingModuleAugmentation₂.tfC F z hz
    fg := SplittingModuleAugmentation₂.fgQ F hd1 hd2
    inj := (SplittingModuleAugmentation₂.splittingInclusion_injective F).comp F.inj
    ker := fun a => by
      change d (inJ p D ρ (κ a)) = 0
      rw [hd1, F.ker, map_zero]
    div := fun z hz => by
      obtain ⟨b, hb, rfl⟩ := hker z hz
      obtain ⟨a, b', hb', rfl⟩ := F.div b hb
      exact ⟨a, inJ p D ρ b', hd0 b' hb', by rw [map_add, map_nsmul]; rfl⟩
    tf := fun z a hz hl => by
      obtain ⟨b, hb, rfl⟩ := hker z hz
      have e : l • b = κ a := SplittingModuleAugmentation₂.splittingInclusion_injective F (by rw [map_nsmul]; exact hl)
      obtain ⟨a', rfl⟩ := F.tf b a hb e
      exact ⟨a', rfl⟩
    divE := fun z hzU hz => by
      obtain ⟨b, hb, rfl⟩ := hker z hz
      obtain ⟨a, b', hb'U, hb', rfl⟩ := F.divE b ((SplittingModuleAugmentation₂.inclusion_mem_unitSplittingSubmodule_iff F b).1 hzU) hb
      exact ⟨a, inJ p D ρ b', (SplittingModuleAugmentation₂.inclusion_mem_unitSplittingSubmodule_iff F b').2 hb'U, hd0 b' hb', by rw [map_add, map_nsmul]; rfl⟩
    fgE := by
      have := F.fgE
      exact Module.Finite.equiv (LinearEquiv.ofEq _ _ heq).symm
    euler := fun h hh => SplittingModuleAugmentation₂.eulerB F hd1 hd2 hh }
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
open TB9 TC9
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace CharacterInjectivity₂
variable {l : ℕ} [Fact l.Prime] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l)
def chi : ZMod l →+ Additive Qbˣ :=
  ZMod.lift l ⟨zmultiplesHom _ (Additive.ofMul ζ), by
    change ((l : ℤ)) • Additive.ofMul ζ = 0
    rw [← ofMul_zpow, zpow_natCast, hζ.pow_eq_one]; rfl⟩
theorem chi_int (x : ℤ) : chi ζ hζ (x : ZMod l) = Additive.ofMul (ζ ^ x) := by
  simp [chi, ZMod.lift_coe, ofMul_zpow]
theorem chi_nat (n : ℕ) : chi ζ hζ (n : ZMod l) = Additive.ofMul (ζ ^ n) := by
  have := chi_int ζ hζ n
  rwa [Int.cast_natCast, zpow_natCast] at this
theorem chi_inj : Function.Injective (chi ζ hζ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [← ZMod.natCast_zmod_val x, chi_nat] at hx
  have h1 : ζ ^ x.val = 1 := by
    have := congrArg Additive.toMul hx; simpa using this
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 h1)
theorem chi_range (y : Additive Qbˣ) (hy : l • y = 0) : y ∈ (chi ζ hζ).range := by
  have h1 : (Additive.toMul y) ^ l = 1 := by
    have := congrArg Additive.toMul hy; simpa using this
  have h2 : ((Additive.toMul y : Qbˣ) : Qb) ^ l = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.coe_units_iff.2 hζ).eq_pow_of_pow_eq_one h2
  refine ⟨i, ?_⟩
  rw [chi_nat]
  exact congrArg Additive.ofMul (Units.ext (by rw [Units.val_pow_eq_pow_val, hi]; rfl))
def rest {M : Type} [AddCommGroup M] (hM : ∀ m : M, l • m = 0) (μ : M →+ Additive Qbˣ) :
    M →+ ZMod l :=
  (AddMonoidHom.ofInjective (chi_inj ζ hζ)).symm.toAddMonoidHom.comp
    (μ.codRestrict _ fun m => chi_range ζ hζ _ (by rw [← map_nsmul, hM, map_zero]))
theorem rest_inj {M : Type} [AddCommGroup M] (hM : ∀ m : M, l • m = 0) :
    Function.Injective (rest ζ hζ hM) := by
  intro μ ν h
  refine AddMonoidHom.ext fun m => ?_
  have h2 := congrArg (fun f : M →+ ZMod l => chi ζ hζ (f m)) h
  simpa [rest] using h2
include hζ in
theorem card_le {M : Type} [AddCommGroup M] [Finite M] (hM : ∀ m : M, l • m = 0) :
    Finite (M →+ Additive Qbˣ) ∧ Nat.card (M →+ Additive Qbˣ) ≤ Nat.card M := by
  have : Finite (M →+ ZMod l) := GroupRingTracePairing.finHom
  refine ⟨Finite.of_injective _ (rest_inj ζ hζ hM), ?_⟩
  rw [← GroupRingTracePairing.card_dual hM]
  exact Nat.card_le_card_of_injective _ (rest_inj ζ hζ hM)
end CharacterInjectivity₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped Classical
open TB9 TC9
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace CharacterInjectivity₂
variable {l : ℕ} [Fact l.Prime] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l)
include hζ in
theorem galPow (g : G) : ∃ n : ℕ, ∀ x : Qb, x ^ l = 1 → g x = x ^ n := by
  have hz := IsPrimitiveRoot.coe_units_iff.2 hζ
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨n, -, hn⟩ := hz.eq_pow_of_pow_eq_one (ξ := g (ζ : Qb))
    (by rw [← map_pow, hz.pow_eq_one, map_one])
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow, ← hn, ← pow_mul, ← pow_mul, mul_comm]
section
variable {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
def psi (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (m' : M') : M →+ Additive Qbˣ :=
  (chi ζ hζ).comp (lam.comp (B.flip m').toAddMonoidHom)
theorem psi_apply (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (m' : M') (m : M) :
    psi ζ hζ lam B m' m = chi ζ hζ (lam (B m m')) := rfl
theorem psi_inj (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (hlam : lam 1 ≠ 0)
    (hr : ∀ m', (∀ m, B m m' = 0) → m' = 0) : Function.Injective (psi ζ hζ lam B) := by
  intro x y h
  have h1 : ∀ m, lam (B m (x - y)) = 0 := by
    intro m
    have h0 := DFunLike.congr_fun h m
    rw [psi_apply, psi_apply] at h0
    rw [map_sub, map_sub, chi_inj ζ hζ h0, sub_self]
  have h2 : ∀ m, B m (x - y) = 0 := by
    intro m
    by_contra hne
    apply hlam
    have := h1 ((B m (x - y))⁻¹ • m)
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at this
  exact sub_eq_zero.1 (hr _ h2)
end
end CharacterInjectivity₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9 WeilGroupLocal IsDedekindDomain
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace CharacterInjectivity₂
theorem inertia_fixes_root_of_dvd_ord₂ {k : Fld} [NumberField k] {P : Ideal AlgebraicIntegers₂} [hP : P.IsMaximal] {r : ℕ}
    (hr : (r : AlgebraicIntegers₂) ∉ P) (u : kˣ) (hd : (r : ℤ) ∣ ord (placeUnderMaximalIdeal₂ k P) u) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hI : g ∈ Ine P) : g y = y := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  set v := placeUnderMaximalIdeal₂ k P
  obtain ⟨j, hj⟩ := hd
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  set c : k := π ^ j with hcd
  have hc0 : c ≠ 0 := zpow_ne_zero _ hπ0
  have hu1 : v.valuation k (u : k) = WithZero.exp (-((r : ℤ) * j)) := by
    have h0 : v.valuation k (u : k) ≠ 0 := by simp
    rw [← hj]; simp [ord, WithZero.exp_log h0]
  have hc1 : v.valuation k (c ^ r) = WithZero.exp (r • j • (-1 : ℤ)) := by
    rw [map_pow, hcd, map_zpow₀, hπ, WithZero.exp_nsmul, WithZero.exp_zsmul]
  have hx : v.valuation k ((u : k) / c ^ r) = 1 := by
    rw [map_div₀, hu1, hc1, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    rw [smul_eq_mul, nsmul_eq_mul]; ring
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ hx.le
  have hdv : (d : 𝓞 k) ∉ v.asIdeal := d.2
  have hnv : n ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := k)]
    have h1 := (v.valuation_eq_one_iff_notMem (K := k)).2 hdv
    have h2 := congrArg (v.valuation k) hnd
    rw [map_mul, hx, one_mul] at h2
    change v.valuation k (algebraMap (𝓞 k) k n) = 1
    rw [← h2]; exact h1
  set D := algebraMap (𝓞 k) AlgebraicIntegers₂ d
  set N := algebraMap (𝓞 k) AlgebraicIntegers₂ n
  have hD : D ∉ P := hdv
  have hN : N ∉ P := hnv
  have hq : ((u : k) : Qb) / (c : Qb) ^ r * (D : Qb) = (N : Qb) := by
    have := congrArg (fun z : k => (z : Qb)) hnd
    push_cast at this
    exact this
  have hc0' : (c : Qb) ≠ 0 := by exact_mod_cast hc0
  have hY : ((D : Qb) * y / c) ^ r = ((D ^ (r - 1) * N : AlgebraicIntegers₂) : Qb) := by
    have e0 : ((D ^ (r - 1) * N : AlgebraicIntegers₂) : Qb) = (D : Qb) ^ (r - 1) * (N : Qb) := rfl
    rw [e0, ← hq]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    rw [div_pow, mul_pow, hy]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    field_simp
    ring
  have hint : IsIntegral ℤ ((D : Qb) * y / c) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (D ^ (r - 1) * N).2)
  let Y : AlgebraicIntegers₂ := ⟨_, hint⟩
  have hY' : Y ^ r = D ^ (r - 1) * N := NumberField.RingOfIntegers.ext hY
  have hgD : g • D = D := smul_alg hg _
  have hgN : g • N = N := smul_alg hg _
  have key : g • Y = Y := by
    refine kummer_eq hr (fun hYP => ?_) ?_ (hI Y)
    · have h1 := P.pow_mem_of_mem hYP r (Nat.pos_of_ne_zero hr0)
      rw [hY'] at h1
      rcases hP.isPrime.mem_or_mem h1 with h | h
      · exact hD (hP.isPrime.mem_of_pow_mem _ h)
      · exact hN h
    · rw [← smul_pow', hY', smul_mul', smul_pow', hgD, hgN]
  have key' : g ((D : Qb) * y / c) = (D : Qb) * y / c := congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) key
  have hD0 : (D : Qb) ≠ 0 := fun h => hD (by
    have : D = 0 := NumberField.RingOfIntegers.ext h
    rw [this]; exact P.zero_mem)
  have e1 : g (D : Qb) = D := congrArg (fun x : AlgebraicIntegers₂ => (x : Qb)) hgD
  rw [map_div₀, map_mul, e1, mem_Gal.1 hg c c.2] at key'
  field_simp at key'
  exact key'
end CharacterInjectivity₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
section
open scoped NumberField Pointwise Classical
open TB9 TC9
noncomputable section
namespace GaloisLiftingCohomology
namespace GaloisCohomology
namespace CharacterInjectivity₂
variable {l : ℕ} [Fact l.Prime] (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l)
variable {k M M' : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
theorem psi_add (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (x y : M') :
    psi ζ hζ lam B (x + y) = psi ζ hζ lam B x + psi ζ hζ lam B y := by
  refine AddMonoidHom.ext fun m => ?_
  simp only [AddMonoidHom.add_apply, psi_apply, map_add]
theorem chi_pow (z : ZMod l) : ((Additive.toMul (chi ζ hζ z) : Qbˣ) : Qb) ^ l = 1 := by
  have h : l • chi ζ hζ z = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
  rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, h]; rfl
theorem B_zero (lam : k →+ ZMod l) (B : M →ₗ[k] M' →ₗ[k] k) (hlam : lam 1 ≠ 0) (x : M') (m : M)
    (h : ∀ t : k, psi ζ hζ lam B x (t • m) = 0) : B m x = 0 := by
  by_contra hne
  apply hlam
  have h0 := h (B m x)⁻¹
  rw [psi_apply, ← map_zero (chi ζ hζ)] at h0
  have h1 := chi_inj ζ hζ h0
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at h1
theorem exists_psi {F : Fld} {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
    {T : Finset (Ideal AlgebraicIntegers₂)} (hS : Setup l F k M M' a a' B T) :
    ∃ (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ l) (lam : k →+ ZMod l), lam 1 ≠ 0 ∧
      Function.Bijective (psi ζ hζ lam B) := by
  have := hS.fin
  have := hS.fd
  have := hS.fd'
  have : Finite M := Module.finite_of_finite k
  have : Finite M' := Module.finite_of_finite k
  have hk : ∀ x : k, l • x = 0 := fun x => by rw [nsmul_eq_mul, hS.char, zero_mul]
  have hM : ∀ m : M, l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  have hM' : ∀ m : M', l • m = 0 := fun m => by
    rw [← Nat.cast_smul_eq_nsmul k, hS.char, zero_smul]
  obtain ⟨lam, hlam⟩ : ∃ lam : k →+ ZMod l, lam 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (GroupRingTracePairing.sep hk 1 h)
  have : NeZero (l : ℚ) := ⟨Nat.cast_ne_zero.2 hS.prime.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  set ζ : Qbˣ := (hz.isUnit hS.prime.ne_zero).unit with hζd
  have hζ : IsPrimitiveRoot ζ l := IsPrimitiveRoot.coe_units_iff.1 (by simpa [ζ] using hz)
  have i1 := psi_inj ζ hζ lam B hlam hS.right
  have i2 := psi_inj ζ hζ lam B.flip hlam (fun m h => hS.left m (by simpa using h))
  obtain ⟨hfin, hc⟩ := card_le ζ hζ hM
  obtain ⟨hfin', hc'⟩ := card_le ζ hζ hM'
  have := hfin
  have := hfin'
  exact ⟨ζ, hζ, lam, hlam,
    i1.bijective_of_nat_card_le (hc.trans ((Nat.card_le_card_of_injective _ i2).trans hc'))⟩
theorem psi_tw {F : Fld} {a : G → M ≃ₗ[k] M} {a' : G → M' ≃ₗ[k] M'} {B : M →ₗ[k] M' →ₗ[k] k}
    {T : Finset (Ideal AlgebraicIntegers₂)} (hS : Setup l F k M M' a a' B T) (lam : k →+ ZMod l) {g : G}
    (hg : g ∈ Gal F) (x : M') (m : M) :
    ((Additive.toMul (psi ζ hζ lam B (a' g x) m) : Qbˣ) : Qb) =
      g ((Additive.toMul (psi ζ hζ lam B x ((a g)⁻¹ m)) : Qbˣ) : Qb) := by
  obtain ⟨n, hn⟩ := galPow ζ hζ g
  set m₀ := (a g)⁻¹ m
  have hm : m = a g m₀ := ((a g).apply_symm_apply m).symm
  rw [hm, psi_apply, hS.tw g hg n hn, ← nsmul_eq_mul, map_nsmul, map_nsmul, ← psi_apply,
    toMul_nsmul, Units.val_pow_eq_pow_val, psi_apply, hn _ (chi_pow ζ hζ _)]
end CharacterInjectivity₂
end GaloisCohomology
end GaloisLiftingCohomology
end
end
end ComplementsTheory
