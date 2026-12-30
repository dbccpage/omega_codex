import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas

theorem CyclicOrbitCocycle.rep {G X : Type} [Group G] [MulAction G X] (y : G) :
    ∃ s : X → Prop, ∀ (q : X) (e : ℕ), 0 < e → y ^ e • q = q →
      (∀ e', 0 < e' → y ^ e' • q = q → e ≤ e') →
      ∃ j < e, s (y ^ j • q) ∧ ∀ k < e, k ≠ j → ¬ s (y ^ k • q) := by
  let R := MulAction.orbitRel (Subgroup.zpowers y) X
  refine ⟨fun q => (Quotient.mk R q).out = q, fun q e he h1 h2 => ?_⟩
  have hR : ∀ k : ℕ, Quotient.mk R (y ^ k • q) = Quotient.mk R q := fun k =>
    Quotient.sound ⟨⟨y ^ k, Subgroup.npow_mem_zpowers y k⟩, rfl⟩
  have inj : ∀ a b, a < b → b < e → y ^ a • q ≠ y ^ b • q := by
    intro a b hab hb h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab.le
    rw [pow_add, mul_smul] at h
    have := h2 d (by omega) (MulAction.injective _ h).symm
    omega
  obtain ⟨⟨_, k, rfl⟩, hk⟩ : R (Quotient.mk R q).out q := Quotient.mk_out q
  have hk' : y ^ k • q = (Quotient.mk R q).out := hk
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have h0 := Int.emod_nonneg k he'.ne'
  have hl := Int.emod_lt_of_pos k he'
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0
  have hjq : (Quotient.mk R q).out = y ^ j • q := by
    have hs : (y ^ e) ^ (k / e) • q = q :=
      (MulAction.stabilizer G q).zpow_mem (show y ^ e ∈ MulAction.stabilizer G q from h1) _
    rw [← hk', ← Int.emod_add_mul_ediv k e, hj, zpow_add, mul_smul, zpow_mul, zpow_natCast,
      zpow_natCast, hs]
  have hje : j < e := by omega
  refine ⟨j, hje, by simp only [hR, hjq], fun m hm hne hs => ?_⟩
  simp only [hR, hjq] at hs
  rcases lt_or_gt_of_ne hne with h | h
  · exact inj _ _ h hje hs.symm
  · exact inj _ _ h hm hs

theorem CyclicOrbitCocycle.one {C A : Type} [Group C] [Group A] (c : C → C → A)
    (hc : ∀ p q v, c (p * q) v = c p (q * v) * c q v) (v : C) : c 1 v = 1 := by
  have := hc 1 1 v
  simpa using this

theorem CyclicOrbitCocycle.pw {C A : Type} [Group C] [Group A] (c : C → C → A)
    (hc : ∀ p q v, c (p * q) v = c p (q * v) * c q v) (y v : C) (j n : ℕ)
    (h : ∀ k < n, k ≠ j → c y (y ^ k * v) = 1) :
    c (y ^ n) v = if j < n then c y (y ^ j * v) else 1 := by
  induction n with
  | zero => simp [CyclicOrbitCocycle.one c hc]
  | succ n ih =>
    rw [pow_succ', hc, ih (fun k hk => h k (by omega))]
    by_cases hn : n = j
    · subst hn; simp
    · rw [h n (by omega) hn, one_mul]
      exact if_congr (by omega) rfl rfl

theorem q1_of (h : P1.All) (hf : FreenessUniversalProperty₂) (hc : CocycleExistence₂) : Q1 := by
  classical
  intro P ι _ _ _ x U hx hU ρ hρ
  choose s hs using fun i => CyclicOrbitCocycle.rep (X := P ⧸ U) (x i)
  obtain ⟨c, c1, c2, c3, c4⟩ := hc P ι x U hx hU (fun i q => if s i q then ρ i q.out else 1)
  refine ⟨⟨MonoidHom.mk' (fun u => c (Subgroup.inclusion hU.1 u) 1) (fun a b => ?_),
    (c1 1).comp (continuous_subtype_val.subtype_mk _)⟩, fun i v hv e hw => ?_⟩
  · rw [map_mul, c2, mul_one, ← c3 (Subgroup.inclusion hU.1 a) 1 (Subgroup.inclusion hU.1 b) b.2, one_mul]
  have hy : x i ∈ cl (Set.range x) :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have key : ∀ k : ℕ, x i ^ k • (v : P ⧸ U) = v ↔ v⁻¹ * x i ^ k * v ∈ U := fun k => by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  obtain ⟨j, hj, hj1, hj2⟩ := hs i v e hw.1 ((key e).2 hw.2.1)
    (fun e' h0 h1 => hw.2.2 e' h0 ((key e').1 h1))
  set y : cl (Set.range x) := ⟨x i, hy⟩ with hyd
  set w : cl (Set.range x) := ⟨v, hv⟩ with hwd
  have e1 : c (y ^ e) w = ρ i v := by
    rw [CyclicOrbitCocycle.pw c c2 y w j e (fun k hk hne => (c4 i hy _).trans (if_neg (hj2 k hk hne))),
      if_pos hj]
    refine ((c4 i hy (y ^ j * w)).trans (if_pos hj1)).trans ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (y ^ j * w).1
    rw [hu]
    refine (hρ i v hv _ (mul_mem (y ^ j * w).2 (hU.1 u.2)) ⟨j, ?_⟩).symm
    have : ((y ^ j * w).1 * u)⁻¹ * x i ^ j * v = (u : P)⁻¹ := by
      change (x i ^ j * v * u)⁻¹ * x i ^ j * v = _
      group
    rw [this]; exact inv_mem u.2
  change c (w⁻¹ * y ^ e * w) 1 = _
  have e2 : c w⁻¹ (y ^ e * w) = c w⁻¹ w := by
    rw [← c3 w⁻¹ w (w⁻¹ * y ^ e * w) hw.2.1]
    congr 1; group
  have e3 : c w⁻¹ w * c w 1 = 1 := by
    have := c2 w⁻¹ w 1
    rw [inv_mul_cancel, CyclicOrbitCocycle.one c c2, mul_one] at this
    exact this.symm
  rw [c2, c2, mul_one, e1, e2, h.zh.1 _ (ρ i v), mul_assoc, e3, mul_one]

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
