import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FibreSums.InertiaKilled
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.CofinalSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch in
open scoped Classical in
theorem eq_smul_of_valuation_eq_at_two_places {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] {g : ℕ} (h : IsFunctionFieldOfGenus k F g) (P Q : Place k F) (n : ℕ) : ∃ (f : F) (y : Fin g → Place k F), f ≠ 0 ∧
    (∀ b u, IsUnif b u → b.1.valuation (f * u ^ ((if Q = b then g else 0) + if P = b then n else 0)) = b.1.valuation (u ^ ({i | y i = b}.ncard + if Q = b then n else 0))) ∧
    (∀ b, b ≠ P → b ≠ Q → f ∈ b.1 ∧ (b.1.valuation f < 1 ↔ ∃ i, y i = b)) ∧
    ∀ f', (∀ b, b ≠ P → b ≠ Q → f' ∈ b.1) → P.1.valuation f' = P.1.valuation f → Q.1.valuation f' = Q.1.valuation f → ∃ c : k, f' = c • f := by
  obtain ⟨_, _, _, hg⟩ := h
  let D : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F := Finsupp.single P (n : ℤ) + Finsupp.single Q ((g : ℤ) - n)
  have dD : deg D = g := by simp only [D, deg_add, deg_single]; ring
  have E : ∀ f : F, (∀ b, -D b ≤ ord b f) → 0 ≤ dv k f + D ∧ deg (dv k f + D) = g := fun f h =>
    ⟨fun b => by have := h b; simp only [Finsupp.add_apply (g₁ := dv k f), principal_divisor_apply_eq_ord, Finsupp.coe_zero, Pi.zero_apply]; omega, by rw [deg_add, deg_principal_divisor_eq_zero₂, dD, zero_add]⟩
  obtain ⟨m, ⟨f, f0, hf, rfl⟩, mx⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ f : F, f ≠ 0 ∧ (∀ b, -D b ≤ ord b f) ∧ ord Q f = m) ⟨g - D Q, by
    rintro _ ⟨f, -, h, rfl⟩
    have := deg_mono (D := Finsupp.single Q ((dv k f + D) Q)) (E := dv k f + D) fun b => by
      by_cases e : b = Q
      · rw [e, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne e]; exact (E f h).1 b
    rw [deg_single, (E f h).2, Finsupp.add_apply, principal_divisor_apply_eq_ord] at this
    omega⟩ (by
    have r := riemann_roch₂ D
    rw [dD, hg, dim_eq_finrank_riemannRochSpace] at r
    obtain ⟨f, m, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := RiemannRochSubspace₄ D) fun e => by rw [e, finrank_bot] at r; omega
    exact ⟨_, f, f0, ((mem_riemannRochSpace_iff₆ D f).1 m).resolve_left f0, rfl⟩)
  obtain ⟨e0, e1⟩ := E f hf
  have key : ∀ (m : ℕ) (A : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F), 0 ≤ A → deg A = m → ∃ y : Fin m → Place k F, ∀ b, A b = ∑ i, if y i = b then 1 else 0 := fun m => by
    induction m with
    | zero => exact fun A a d => ⟨Fin.elim0, fun b => by rw [← eq_of_le_of_deg a (by rw [d, deg_zero]; rfl)]; rfl⟩
    | succ m i =>
      intro A a d
      obtain ⟨c, hc⟩ : ∃ c, A c ≠ 0 := by
        by_contra no
        push Not at no
        rw [show A = 0 from Finsupp.ext no, deg_zero] at d
        omega
      obtain ⟨y, hy⟩ := i (A - Finsupp.single c 1) (fun b => by
        have : 0 ≤ A b := a b
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.single_apply]
        split_ifs with e
        · subst e; omega
        · omega) (by rw [deg_sub, d, deg_single]; simp)
      refine ⟨Fin.cons c y, fun b => ?_⟩
      have := hy b
      rw [Finsupp.sub_apply, Finsupp.single_apply] at this
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega
  obtain ⟨y, hy⟩ := key g _ e0 e1
  have cnt : ∀ b, ord b f + ((if P = b then (n : ℤ) else 0) + if Q = b then (g : ℤ) - n else 0) = {i | y i = b}.ncard := fun b => by
    have := hy b
    simp only [D, Finsupp.add_apply, principal_divisor_apply_eq_ord, Finsupp.single_apply, Finset.sum_boole] at this
    rw [this, ← Set.ncard_coe_finset]; simp
  refine ⟨f, y, f0, fun b u hu => ?_, fun b h1 h2 => ?_, fun f' h h1 h2 => ?_⟩
  · rw [ord_spec b hu (mul_ne_zero f0 (pow_ne_zero _ hu.1)), ord_spec b hu (pow_ne_zero _ hu.1), ord_mul b f0 (pow_ne_zero _ hu.1), ord_pow, ord_pow, ord_unif b hu]
    congr 1
    have := cnt b
    push_cast
    split_ifs at this ⊢ <;> omega
  · have := cnt b
    rw [if_neg h1.symm, if_neg h2.symm] at this
    rw [mem_iff_ord, val_lt_one_iff, or_iff_right f0, show (∃ i, y i = b) ↔ {i | y i = b}.Nonempty from Iff.rfl, ← Set.ncard_pos]
    omega
  · have f1 : f' ≠ 0 := fun e => f0 (by simpa [e] using h1.symm)
    have o : ∀ b : Place k F, b.1.valuation f' = b.1.valuation f → ord b f' = ord b f := fun b e => le_antisymm ((val_le_iff b f0 f1).1 e.ge) ((val_le_iff b f1 f0).1 e.le)
    have m : f' ∈ RiemannRochSubspace₄ D := (mem_riemannRochSpace_iff₆ D _).2 (.inr fun b => by
      by_cases a : b = P
      · rw [o b (a ▸ h1)]; exact hf b
      by_cases c : b = Q
      · rw [o b (c ▸ h2)]; exact hf b
      simpa [D, Finsupp.single_eq_of_ne a, Finsupp.single_eq_of_ne c] using (mem_iff_ord b f').1 (h b a c))
    obtain ⟨c, hc⟩ := ord_value Q f0 rfl (.inr (o Q h2).ge)
    refine ⟨c, sub_eq_zero.1 (by_contra fun ne => ?_)⟩
    have := mx _ ⟨_, ne, ((mem_riemannRochSpace_iff₆ D _).1 (sub_mem m (Submodule.smul_mem _ c ((mem_riemannRochSpace_iff₆ D f).2 (.inr hf))))).resolve_left ne, rfl⟩
    have := hc.resolve_left ne
    omega
theorem natDegree_minpoly_le_of_orbit_card_le {p : ℕ} [Fact p.Prime] (U : OpenSubgroup (padicAbsGaloisGroup p)) (n : ℕ) : ∃ d, ∀ (z : Qb p) (Z : Finset (Qb p)), Z.card ≤ n → (∀ σ ∈ U, σ z ∈ Z) → (minpoly ℚ_[p] z).natDegree ≤ d := by
  classical
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := Fintype.ofFinite (padicAbsGaloisGroup p ⧸ U.toSubgroup)
  refine ⟨Fintype.card (padicAbsGaloisGroup p ⧸ U.toSubgroup) * n, fun z Z hZ h => ?_⟩
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Qb p) (Algebra.IsSeparable.isSeparable ℚ_[p] z) (IsAlgClosed.splits _), ← Set.toFinset_card]
  refine (Finset.card_le_card (t := Finset.image₂ (fun (q : padicAbsGaloisGroup p ⧸ U.toSubgroup) a => q.out a) Finset.univ Z) fun y hy => ?_).trans ((Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ hZ))
  obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) z) (x := y) (Polynomial.aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.1 hy))
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup σ
  refine Finset.mem_image₂.2 ⟨QuotientGroup.mk σ, Finset.mem_univ _, _, h _ (inv_mem u.2), ?_⟩
  rw [hu, ← AlgEquiv.mul_apply, mul_inv_cancel_right, e]
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {S : Set X.Ω}
theorem apply_mem_adjoin_of_mem_fixing {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup S) {x : X.Ω} (h : x ∈ adjoin (Qb p) S) : s x ∈ adjoin (Qb p) S := by
  induction h using adjoin_induction with
  | mem x hx => rw [mem_Fx_iff_forall_apply_eq.1 hs x hx]; exact subset_adjoin _ _ hx
  | algebraMap c => exact (c_res_eq_apply_c s c) ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  | inv x _ a => rw [map_inv₀]; exact inv_mem a
abbrev cm (S : Set X.Ω) (U : X.ValuationRings) : ValuationSubring (adjoin (Qb p) S) := U.comap (algebraMap _ _)
theorem comap_smul_eq_of_comap_eq {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup S) {U U' : X.ValuationRings} (h : cm S U = cm S U') : cm S (s • U) = cm S (s • U') := SetLike.ext fun x => by
  have := SetLike.ext_iff.1 h ⟨_, apply_mem_adjoin_of_mem_fixing (inv_mem hs) x.2⟩
  exact mem_smul_valuationSubring_iff_inv_apply_mem.trans (this.trans mem_smul_valuationSubring_iff_inv_apply_mem.symm)
theorem sm_iff_cm_eq (ne : adjoin (Qb p) S ≠ ⊥) {U U' : X.ValuationRings} : AreConjugatePlaces S U U' ↔ cm S U = cm S U' := by
  obtain ⟨t, m, ht⟩ := exists_transcendental_of_adjoin_ne_bot ne
  have := SurfaceActionWeightCriterion.isAlgebraic_of_mem_of_transcendental (subset_adjoin _ _ m) ht
  rw [eq_comm, SurfaceActionWeightCriterion.comap_eq_comap_iff_exists_smul_eq, Fx_adjoin_Qb_eq_Fx_union_Cs]; rfl
theorem eval_eq_of_comap_eq (ne : adjoin (Qb p) S ≠ ⊥) {U U' : X.ValuationRings} (u : IsPlaceTrivialOnConstants ℚ_[p] U) (h : cm S U = cm S U') {a : X.Ω} (m : a ∈ adjoin (Qb p) S) (k : a ∈ U) : X.ev U a = X.ev U' a := by
  obtain ⟨s, hs, rfl⟩ := (sm_iff_cm_eq ne).2 h
  have := ev_smul_apply_of_fixes_c u (mem_Fx_Cs_iff.1 (res_eq_one_iff_fixes_Cs.1 (mem_fixing_union_constants_iff.1 hs).2)) k
  rw [← Fx_adjoin_Qb_eq_Fx_union_Cs] at hs
  rw [← this, mem_Fx_iff_forall_apply_eq.1 hs a m]
theorem ncard_sumElim_eq_add {I J : Type} [Finite I] [Finite J] (R : X.ValuationRings → Prop) (y : I → X.ValuationRings) (z : J → X.ValuationRings) : {i | R (Sum.elim y z i)}.ncard = {i | R (y i)}.ncard + {j | R (z j)}.ncard := by
  simp only [← Nat.card_coe_set_eq, ← Nat.card_sum]
  exact Nat.card_congr Equiv.subtypeSum
open scoped Classical in
theorem ncard_fin_const_eq_ite (n : ℕ) (P : Prop) : {_i : Fin n | P}.ncard = if P then n else 0 := by
  split_ifs with h <;> simp [h]
theorem lo_O3 : O3 := by
  classical
  intro p _ X hp S l fi ne ad co V W v w
  obtain ⟨t, m, ht⟩ := exists_transcendental_of_adjoin_ne_bot ne
  have := SurfaceActionWeightCriterion.isAlgebraic_of_mem_of_transcendental (subset_adjoin _ _ m) ht
  obtain ⟨g, hg⟩ := exists_genus_adjoin_insert_finset t ht (isAlgebraic_adjoin_transcendental ht) fi.toFinset (adjoin (Qb p) S) (by simp [Set.insert_eq_of_mem m])
  obtain ⟨P, hP⟩ := (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := adjoin (Qb p) S) V).1 v
  obtain ⟨Q, hQ⟩ := (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := adjoin (Qb p) S) W).1 w
  choose f y f0 h1 h2 h3 using eq_smul_of_valuation_eq_at_two_places hg P Q
  choose i hi using fun b : Place (Qb p) (adjoin (Qb p) S) => exists_valuationSubring_extension (algebraMap _ X.Ω) b.1
  have pl : ∀ b, IsPlaceTrivialOnConstants ℚ_[p] (i b) := fun b => (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ _).2 ⟨b, hi b⟩
  have eq : ∀ {U : X.ValuationRings} {b : Place (Qb p) (adjoin (Qb p) S)}, cm S U = b.1 → ∀ x z : adjoin (Qb p) S, b.1.valuation x = b.1.valuation z ↔ U.valuation (x : X.Ω) = U.valuation (z : X.Ω) :=
    fun h x z => by rw [le_antisymm_iff, le_antisymm_iff, SurfaceActionWeightCriterion.place_valuation_le_iff_of_comap_eq h, SurfaceActionWeightCriterion.place_valuation_le_iff_of_comap_eq h]
  refine ⟨g, {U | ∃ k j, i (y k j) = U}, fun a ha => ?_, fun k => ⟨f k, fun j => i (y k j), fun j => ⟨k, j, rfl⟩, (f k).2, fun e => f0 k (Subtype.ext e), Sum.rec (fun _ => pl _) fun _ => w,
    Sum.rec (fun _ => w) fun _ => v, fun U u hU hu => ?_⟩⟩
  · obtain ⟨A, hA⟩ := exists_openSubgroup_res_lift_stabilizer v (fi.insert a)
    obtain ⟨B, hB⟩ := exists_openSubgroup_res_lift_stabilizer w fi
    obtain ⟨d, hd⟩ := natDegree_minpoly_le_of_orbit_card_le (A ⊓ B) (g + 1 + 1)
    refine ⟨d, ?_⟩
    rintro _ ⟨k, j, rfl⟩ am
    refine hd _ (insert (X.ev V a) (insert (X.ev W a) (Finset.univ.image fun j => X.ev (i (y k j)) a))) ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (by simp)))))) fun σ hσ => ?_
    obtain ⟨s, s1, s2, rfl⟩ := hA σ hσ.1
    obtain ⟨r, r1, r2, r3⟩ := hB _ hσ.2
    rw [mem_Fx_insert_iff] at s1
    have geo : s * r⁻¹ ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := mem_fixing_union_constants_iff.2 ⟨mul_mem s1.2 (inv_mem r1), by simp [r3]⟩
    have cV : cm S (s • V) = cm S V := by rw [s2]
    have cW : cm S (s • W) = cm S W := ((sm_iff_cm_eq ne).1 ⟨_, geo, by rw [mul_smul, inv_smul_eq_iff.2 r2.symm]⟩).symm
    have mv : ∀ U U' : X.ValuationRings, cm S (s • U') = cm S U' → (cm S (s • U) = cm S U' ↔ cm S U = cm S U') := fun U U' e =>
      ⟨fun h => by simpa using comap_smul_eq_of_comap_eq (inv_mem s1.2) (h.trans e.symm), fun h => (comap_smul_eq_of_comap_eq s1.2 h).trans e⟩
    obtain ⟨c, hc⟩ := h3 k ⟨_, apply_mem_adjoin_of_mem_fixing s1.2 (f k).2⟩ (fun b b1 b2 => by
      obtain ⟨b', e⟩ := (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := adjoin (Qb p) S) _).1 (Pl_smul_valuationSubring (pl b) s⁻¹)
      have := (h2 k b' (fun h => b1 (Subtype.ext ((hi b).symm.trans ((by simpa using (mv _ V cV).2 (e.trans (h ▸ hP.symm))) : cm S (i b) = cm S V) |>.trans hP)))
        (fun h => b2 (Subtype.ext ((hi b).symm.trans ((by simpa using (mv _ W cW).2 (e.trans (h ▸ hQ.symm))) : cm S (i b) = cm S W) |>.trans hQ)))).1
      rw [← e] at this
      rw [← hi b]
      simpa using mem_smul_valuationSubring_iff_inv_apply_mem.1 this) ((eq hP _ _).2 (valuation_apply_eq_of_smul_eq ht (mem_Fx_iff_forall_apply_eq.1 s1.2 t m) s2 _)) ((eq hQ _ _).2 (by
        rw [← Fx_adjoin_Qb_eq_Fx_union_Cs] at geo
        have := mem_Fx_iff_forall_apply_eq.1 geo _ (apply_mem_adjoin_of_mem_fixing r1 (f k).2)
        rw [← AlgEquiv.mul_apply, inv_mul_cancel_right] at this
        exact (congrArg W.valuation this).trans (valuation_apply_eq_of_smul_eq ht (mem_Fx_iff_forall_apply_eq.1 r1 t m) r2 _)))
    have u' := Pl_smul_valuationSubring (pl (y k j)) s
    have am' : a ∈ s • i (y k j) := s1.1 ▸ apply_mem_smul_valuationSubring_iff.2 am
    rw [← ev_smul_apply_eq_res_ev (pl _) s am, s1.1]
    obtain ⟨b, e⟩ := (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := adjoin (Qb p) S) _).1 u'
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases b1 : b = P
    · exact .inl (eval_eq_of_comap_eq ne u' (e.trans (b1 ▸ hP.symm)) ha am')
    by_cases b2 : b = Q
    · exact .inr (.inl (eval_eq_of_comap_eq ne u' (e.trans (b2 ▸ hQ.symm)) ha am'))
    have lt := (SurfaceActionWeightCriterion.place_valuation_lt_one_iff_of_comap_eq (hi _) _).1 ((h2 k (y k j) (fun h => b1 (Subtype.ext (e.symm.trans (((mv _ V cV).2 ((hi _).trans (h ▸ hP.symm))).trans hP))))
      (fun h => b2 (Subtype.ext (e.symm.trans (((mv _ W cW).2 ((hi _).trans (h ▸ hQ.symm))).trans hQ))))).2.2 ⟨j, rfl⟩)
    have hc' : s (f k) = X.c c * f k := (congrArg Subtype.val hc).trans (Algebra.smul_def _ _)
    have c0 : c ≠ 0 := by
      rintro rfl
      exact f0 k (Subtype.ext (by simpa using hc'))
    rw [← valuation_smul_apply_lt_one_iff (s := s), hc', map_mul, valuation_c_eq_one u' c0, one_mul] at lt
    obtain ⟨j', e'⟩ := (h2 k b b1 b2).2.1 ((SurfaceActionWeightCriterion.place_valuation_lt_one_iff_of_comap_eq e _).2 lt)
    exact .inr (.inr ⟨j', (eval_eq_of_comap_eq ne u' (e.trans (e' ▸ (hi _).symm)) ha am').symm⟩)
  · obtain ⟨b, e⟩ := (SurfaceActionWeightCriterion.pl_iff_exists_place_comap_eq₂ (L := adjoin (Qb p) S) U).1 hU
    have := (eq e _ _).1 (h1 k b ⟨u, hu.1⟩ ((SurfaceActionWeightCriterion.un_iff_isUnif hg e ⟨u, hu.1⟩).1 hu))
    rw [ncard_sumElim_eq_add (AreConjugatePlaces S · U), ncard_sumElim_eq_add (AreConjugatePlaces S · U), ncard_fin_const_eq_ite, ncard_fin_const_eq_ite, ncard_fin_const_eq_ite]
    have x : ∀ a c : Place (Qb p) (adjoin (Qb p) S), a.1 = c.1 ↔ a = c := fun _ _ => Subtype.ext_iff.symm
    simp only [sm_iff_cm_eq ne, cm, e, hP, hQ, hi, x]
    exact this
end ProPGrothendieck.FibreSums
