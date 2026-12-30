import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.InducedClassFunctions

open MulAction Automorphic Subgroup
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne.SolomonInductionSpan
variable {Γ : Type} [Group Γ] [Finite Γ] {l : ℕ} [Fact l.Prime]

theorem step {H : Subgroup Γ} (h : l ∣ Nat.card (fixedPoints H (Γ ⧸ H))) : ∃ H', H < H' ∧ (∀ x ∈ H', x ^ l ∈ H) ∧
    ∀ J : Subgroup Γ, Nat.card (fixedPoints H (Γ ⧸ J)) ≡ Nat.card (fixedPoints H' (Γ ⧸ J)) [MOD l] := by
  rw [Nat.card_congr (Sylow.fixedPointsMulLeftCosetsEquivQuotient H)] at h
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (H : Set Γ) ⧸ H.subgroupOf _) l h
  obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ n
  let H' := ((zpowers (QuotientGroup.mk' (H.subgroupOf _) n)).comap (QuotientGroup.mk' _)).map (normalizer (H : Set Γ)).subtype
  have le : H ≤ H' := fun x m => ⟨⟨x, le_normalizer m⟩, ⟨0, (zpow_zero _).trans ((QuotientGroup.eq_one_iff (N := H.subgroupOf _) ⟨x, _⟩).2 m).symm⟩, rfl⟩
  have mem : n.1 ∈ H' := ⟨n, mem_zpowers _, rfl⟩
  have pw : ∀ x ∈ H', x ^ l ∈ H := by
    rintro _ ⟨x, m, rfl⟩
    exact (QuotientGroup.eq_one_iff (N := H.subgroupOf _) (x ^ l)).1 (orderOf_dvd_iff_pow_eq_one.1 (hn ▸ orderOf_dvd_of_mem_zpowers m))
  refine ⟨H', ⟨le, fun c => (Fact.out : l.Prime).ne_one (hn.symm.trans (orderOf_eq_one_iff.2 ((QuotientGroup.eq_one_iff _).2 (c mem))))⟩, pw, fun J => ?_⟩
  let f : Function.End (fixedPoints H (Γ ⧸ J)) := fun x => ⟨n.1 • x.1, fun u => by
    have := x.2 ⟨_, (mem_normalizer_iff''.1 n.2 u).1 u.2⟩
    rwa [Subgroup.mk_smul, mul_smul, mul_smul, inv_smul_eq_iff] at this⟩
  have it (k : ℕ) (x) : ((f ^ k) x).1 = n.1 ^ k • x.1 := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl
  have := Fintype.ofFinite (Γ ⧸ J)
  have e := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := l) (n := 1) (funext fun x => Subtype.ext ((it _ x).trans (x.2 ⟨_, by simpa using pw _ mem⟩)))
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at e
  convert e using 1
  refine Nat.card_congr ⟨fun x => ⟨⟨x.1, fun u => x.2 ⟨u, le u.2⟩⟩, Subtype.ext (x.2 ⟨_, mem⟩)⟩, fun x => ⟨x.1.1, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  rintro ⟨_, u, ⟨i, e⟩, rfl⟩
  have := mul_mem (zpow_mem (K := stabilizer Γ x.1.1) (congrArg Subtype.val x.2) i) (x.1.2 ⟨_, (QuotientGroup.eq (a := n ^ i) (b := u)).1 e⟩)
  simpa using this

theorem exists_sub (g : Γ) : ∃ H : Subgroup Γ, (∀ x ∈ H, ∃ k, x ^ l ^ k ∈ zpowers g) ∧ ¬ l ∣ Nat.card (fixedBy (Γ ⧸ H) g) := by
  obtain ⟨H, ⟨a, b⟩, max⟩ := exists_maximal_of_wellFoundedGT (fun H : Subgroup Γ => (∀ x ∈ H, ∃ k, x ^ l ^ k ∈ zpowers g) ∧
    ∀ J : Subgroup Γ, Nat.card (fixedBy (Γ ⧸ J) g) ≡ Nat.card (fixedPoints H (Γ ⧸ J)) [MOD l])
    ⟨zpowers g, fun x m => ⟨0, by simpa⟩, fun J => by
      rw [show fixedPoints (zpowers g) (Γ ⧸ J) = fixedBy _ g from Set.ext fun x => ⟨fun h => h ⟨g, mem_zpowers g⟩, fun h u => (zpowers_le (H := stabilizer Γ x)).2 h u.2⟩]⟩
  refine ⟨H, a, fun d => ?_⟩
  obtain ⟨H', lt, pw, c⟩ := step (((b H).dvd_iff dvd_rfl).1 d)
  refine lt.not_ge (max ⟨fun x m => ?_, fun J => (b J).trans (c J)⟩ lt.le)
  obtain ⟨k, hk⟩ := a _ (pw x m)
  exact ⟨k + 1, by rwa [pow_succ', pow_mul]⟩

theorem of_top {g : Γ} (h : ∀ x : Γ, ∃ k, x ^ l ^ k ∈ zpowers g) (z : ∀ A : Subgroup Γ, A.Normal → IsMulCommutative A → A ≤ center Γ) : IsMulCommutative Γ := by
  have P : IsPGroup l (Γ ⧸ center Γ) := fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    choose k hk using h
    obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
    refine ⟨m, (QuotientGroup.eq_one_iff (x ^ l ^ m)).2 (z (zpowers g).normalCore inferInstance ⟨⟨fun a b => Subtype.ext (setLike_mul_comm (normalCore_le _ a.2) (normalCore_le _ b.2))⟩⟩ fun y => ?_)⟩
    rw [← conj_pow, ← Nat.add_sub_cancel' (hm ⟨y * x * y⁻¹, rfl⟩), pow_add, pow_mul]
    exact pow_mem (hk _) _
  refine center_eq_top_iff.1 (QuotientGroup.subsingleton_iff.1 (not_nontrivial_iff_subsingleton.1 fun _ => ?_))
  obtain ⟨⟨c, hc⟩, ne⟩ := (nontrivial_iff_exists_ne 1).1 P.center_nontrivial
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective _ c
  have : (zpowers (QuotientGroup.mk' (center Γ) c)).Normal := normal_of_le_center (zpowers_le.2 hc)
  refine ne (Subtype.ext ((QuotientGroup.eq_one_iff c).2 (z ((zpowers (QuotientGroup.mk' (center Γ) c)).comap (QuotientGroup.mk' _)) inferInstance
    (((QuotientGroup.mk' _).subgroupComap _).isMulCommutative_of_isCyclic_of_ker_le_center fun x m => ?_) (mem_zpowers _))))
  exact mem_center_iff.2 fun y => Subtype.ext (mem_center_iff.1 ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val m)) _)

theorem ind_one (H : Subgroup Γ) (g : Γ) : ind (1 : H → ℂ) g = Nat.card (fixedBy (Γ ⧸ H) g) := by
  have := Fintype.ofFinite (Γ ⧸ H)
  simp [← InducedClassFunctions.trace_perm, InducedClassFunctions.perm, Matrix.trace, Fintype.card_subtype]

abbrev Span (Γ : Type) [Group Γ] : AddSubgroup (Γ → ℂ) := .closure {F | ∃ H : Subgroup Γ, H ≠ ⊤ ∧ F = ind (1 : H → ℂ)}
theorem mul_mem {φ ψ : Γ → ℂ} (a : φ ∈ Span Γ) (b : ψ ∈ Span Γ) : φ * ψ ∈ Span Γ := by
  refine (AddSubgroup.closure_le ((Span Γ).comap (.mulRight ψ))).2 ?_ a
  rintro _ ⟨H, ne, rfl⟩
  refine (AddSubgroup.closure_le ((Span Γ).comap (.mulLeft (ind (1 : H → ℂ))))).2 ?_ b
  rintro _ ⟨J, -, rfl⟩
  have := Fintype.ofFinite (Γ ⧸ H)
  have := Fintype.ofFinite (Γ ⧸ J)
  show ind _ * ind _ ∈ Span Γ
  convert InducedClassFunctions.fixed_mem (S := Span Γ) (X := (Γ ⧸ H) × (Γ ⧸ J)) (φ := 1) (fun _ _ _ _ => rfl) fun x => AddSubgroup.subset_closure ⟨_, fun e => ne ?_, rfl⟩ using 2 with g
  · simp [ind_one, Fintype.card_subtype, Prod.ext_iff, ← Finset.univ_product_univ, Finset.filter_product (fun x : Γ ⧸ H => g • x = x) fun x : Γ ⧸ J => g • x = x]
  · refine QuotientGroup.subsingleton_iff.1 (subsingleton_of_forall_eq x.1 fun y => ?_)
    obtain ⟨u, rfl⟩ := exists_smul_eq Γ x.1 y
    exact congrArg Prod.fst (e.ge (mem_top u))

end SolomonInductionSpan
open SolomonInductionSpan

theorem solomon_induction : SolomonInduction := fun Γ _ _ => by
  refine or_iff_not_imp_left.2 fun a => or_iff_not_imp_left.2 fun b => ?_
  have one (g : Γ) : ∃ φ ∈ Span Γ, φ g = 1 := by
    obtain ⟨d, hd⟩ := Int.subgroup_cyclic (((Span Γ).map (Pi.evalAddMonoidHom _ g)).comap (Int.castAddHom ℂ))
    rw [← AddSubgroup.zmultiples_eq_closure] at hd
    by_cases u : d.natAbs = 1
    · simpa using hd.ge (Int.mem_zmultiples_iff.2 ((Int.isUnit_iff_natAbs_eq.2 u).dvd (a := 1)))
    obtain ⟨l, p, hl⟩ := Nat.exists_prime_and_dvd u
    have := Fact.mk p
    obtain ⟨H, pw, nd⟩ := exists_sub (l := l) g
    refine (nd (hl.trans ((Int.natAbs_dvd_natAbs (b := (_ : ℕ))).2 (Int.mem_zmultiples_iff.1 (hd.le ⟨_, AddSubgroup.subset_closure ⟨H, fun e => ?_, rfl⟩, ind_one H g⟩))))).elim
    exact a (of_top (fun x => pw x (e.ge trivial)) (by simpa using b))
  have all (s : Finset Γ) : ∃ φ ∈ Span Γ, ∀ g ∈ s, φ g = 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert g s _ ih =>
      obtain ⟨φ, m, e⟩ := one g
      obtain ⟨ψ, m', e'⟩ := ih
      exact ⟨φ + ψ - φ * ψ, sub_mem (add_mem m m') (mul_mem m m'), by simp +contextual [e, e']⟩
  have := Fintype.ofFinite Γ
  obtain ⟨φ, m, e⟩ := all .univ
  exact (funext fun g => e g (Finset.mem_univ g) : φ = 1) ▸ m

end GeneralLinearForms.Deligne
