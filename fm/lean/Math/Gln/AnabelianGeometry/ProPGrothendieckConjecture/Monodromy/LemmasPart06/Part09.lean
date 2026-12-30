import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Module Submodule Function ProPGrothendieck.CharacterVariety
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
section
variable {R M N : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {k : ℕ}
theorem finrank_range_add_finrank_ker_of_finite [Module.Finite R M] (f : M →ₗ[R] N) : finrank R f.range + finrank R f.ker = finrank R M := f.quotKerEquivRange.finrank_eq ▸ f.ker.finrank_quotient_add_finrank
theorem exists_forall_dual_ne_zero_of_infinite [Infinite R] {I : Type} (s : Finset I) (f : I → Dual R M) (h : ∀ i ∈ s, ∃ x, f i x ≠ 0) : ∃ x, ∀ i ∈ s, f i x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s _ ih =>
    obtain ⟨x, u⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨y, v⟩ := h j (Finset.mem_insert_self ..)
    obtain ⟨t, e⟩ := ((insert j s).finite_toSet.biUnion (t := fun i => {t : R | f i x + t * f i y = 0}) fun i m => Set.Subsingleton.finite fun a (s : _ = _) b (t : _ = _) => mul_right_cancel₀ (b := f i y)
      (fun o => (Finset.mem_insert.1 m).elim (fun e => v (e ▸ o)) fun m => u i m (by simpa [o] using s)) (add_left_cancel (s.trans t.symm))).exists_notMem
    exact ⟨x + t • y, fun i m o => e (Set.mem_biUnion m (by simpa using o))⟩
def linearMapSubmoduleCondition (L : M →ₗ[R] N) (B : Submodule R M) : Prop := ∃ a ≠ (0 : R), ∀ v, a • v ∈ B.map L
theorem linearMapSubmoduleCondition_vecCons {L : M →ₗ[R] Fin k → R} {B} (h : linearMapSubmoduleCondition L B) {φ : Dual R M} {w} (m : w ∈ B) (o : L w = 0) (n : φ w ≠ 0) : linearMapSubmoduleCondition (φ.vecCons L) B := let ⟨a, a0, h⟩ := h; ⟨_, mul_ne_zero a0 n, fun v => let ⟨b, u, e⟩ := h (Fin.tail v)
  ⟨φ w • b + (a * v 0 - φ b) • w, add_mem (B.smul_mem _ u) (B.smul_mem _ m), funext (Fin.cases (by simp; ring) fun i => by simp [e, o, Fin.tail]; ring)⟩⟩
variable [IsPrincipalIdealRing R] [Module.Finite R M]
theorem exists_dual_vanishing_pair_of_two_lt_finrank (K : Submodule R M) (y y' : M) (h : 2 < finrank R K) : ∃ w ∈ K, ∃ φ : Dual R M, φ y = 0 ∧ φ y' = 0 ∧ φ w ≠ 0 := by
  by_contra! o
  have a := finrank_range_add_finrank_ker_of_finite ((span R {y, y'}).mkQ ∘ₗ K.subtype)
  have k : ∀ z ∈ ({y, y'} : Set M), (span R {y, y'}).mkQ z = 0 := fun z m => (Quotient.mk_eq_zero _).2 (subset_span m)
  rw [finrank_eq_zero_iff.2 (by
    rintro ⟨_, w, rfl⟩
    obtain ⟨a, e⟩ := (Quotient.mk_eq_zero _).1 ((forall_dual_apply_eq_zero_iff R ((torsion R _).mkQ ((span R {y, y'}).mkQ w))).1 fun φ => o w w.2 (φ ∘ₗ mkQ _ ∘ₗ mkQ _) (by simp [k, -mkQ_apply]) (by simp [k, -mkQ_apply]))
    exact ⟨a, nonZeroDivisors.coe_ne_zero a, Subtype.ext e⟩), LinearMap.ker_comp, ker_mkQ, ← finrank_map_subtype_eq] at a
  have := ((finrank_mono (map_comap_le K.subtype (span R {y, y'}))).trans (finrank_span_le_card _)).trans (show _ ≤ 2 by simpa using Finset.card_le_two)
  omega
end
variable {p : ℕ} [hp : Fact p.Prime] {h k : ℕ}
theorem eventually_dvd_p_pow {a : ℤ_[p]} (o : a ≠ 0) : ∀ᶠ c : ℕ in atTop, a ∣ p ^ c := (IsDiscreteValuationRing.associated_pow_irreducible o PadicInt.irreducible_p).elim fun n e => (eventually_ge_atTop n).mono fun _ l => e.dvd.trans (pow_dvd_pow _ l)
theorem exists_fi_injective_factorisation {L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p k} {T : Finset _} (H : ∀ B ∈ insert ⊤ T, linearMapSubmoduleCondition L B) : ∃ (L' : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p k) (e : PadicIntLattice₂ p k →ₗ[ℤ_[p]] PadicIntLattice₂ p k), IsSurjectiveFiniteIndexOn L' T ∧ Injective e ∧ ∀ v, e (L' v) = L v := by
  obtain ⟨⟨a, a0, u⟩, H⟩ := (Finset.forall_mem_insert ..).1 H
  let b := (finBasisOfFinrankEq ℤ_[p] L.range ((L.range.finrank_le.antisymm (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.lsmul _ _ a).codRestrict _ fun v => (Submodule.map_top L).le (u v))
    fun v w e => smul_right_injective _ a0 congr($(e).1))).trans (finrank_fin_fun _))).equivFun
  have i : Injective (L.range.subtype ∘ₗ b.symm.toLinearMap) := Subtype.val_injective.comp b.symm.injective
  choose! c c0 hc using H
  refine ⟨b.toLinearMap ∘ₗ L.rangeRestrict, _, ⟨b.surjective.comp L.surjective_rangeRestrict, (T.eventually_all.2 fun B m => eventually_dvd_p_pow (c0 B m)).exists.imp fun n q B m v => ?_⟩, i, by simp⟩
  obtain ⟨d, e⟩ := q B m
  obtain ⟨w, s, t⟩ := hc B m (b.symm (d • v))
  exact ⟨w, s, i (by simp [e, t, mul_smul])⟩
theorem saturatedLatticeQuotients_holds : SaturatedLatticeQuotients := fun p _ h B s => by
  have : IsTorsionFree ℤ_[p] (PadicIntLattice₂ p h ⧸ B) := .of_smul_eq_zero fun a v => v.inductionOn fun v e => or_iff_not_imp_left.2 fun o => (Quotient.mk_eq_zero _).2 (by
    obtain ⟨n, d, q⟩ := (eventually_dvd_p_pow o).exists
    exact (n.rec (by simp) fun n i v m => s _ (i _ (by rwa [smul_smul, ← pow_succ])) : ∀ v, (p : ℤ_[p]) ^ n • v ∈ B → v ∈ B) v (by rw [q, mul_comm, mul_smul]; exact B.smul_mem _ ((Quotient.mk_eq_zero _).1 e)))
  let b := (finBasisOfFinrankEq ℤ_[p] _ (Nat.eq_sub_of_add_eq (B.finrank_quotient_add_finrank.trans (finrank_fin_fun _)))).equivFun
  exact ⟨b.toLinearMap ∘ₗ B.mkQ, b.surjective.comp B.mkQ_surjective, by simp⟩
theorem ge_holds : GeneralLatticeQuotient := fun p _ h k T y y' l H => by
  suffices ∃ L : PadicIntLattice₂ p h →ₗ[ℤ_[p]] PadicIntLattice₂ p k, (∀ B ∈ insert ⊤ T, linearMapSubmoduleCondition L B) ∧ L y = 0 ∧ L y' = 0 from let ⟨_, a, b, c⟩ := this; let ⟨L, _, u, i, e⟩ := exists_fi_injective_factorisation a; ⟨L, u, i (by simp [e, b]), i (by simp [e, c])⟩
  replace H : ∀ B ∈ insert ⊤ T, k + 2 ≤ finrank ℤ_[p] B := (Finset.forall_mem_insert ..).2 ⟨by simpa, H⟩
  clear l
  induction k with
  | zero => exact ⟨0, fun B _ => ⟨1, one_ne_zero, fun v => ⟨0, zero_mem _, Subsingleton.elim ..⟩⟩, rfl, rfl⟩
  | succ k i =>
    obtain ⟨L, a, b, c⟩ := i fun B m => (Nat.le_succ _).trans (H B m)
    choose! w m φ u using fun B (o : B ∈ insert ⊤ T) => exists_dual_vanishing_pair_of_two_lt_finrank ((L ∘ₗ B.subtype).ker.map B.subtype) y y' (by
      have := finrank_range_add_finrank_ker_of_finite (L ∘ₗ B.subtype); have := (L ∘ₗ B.subtype).range.finrank_le.trans_eq (finrank_fin_fun _); have := H B o; rw [finrank_map_subtype_eq]; omega)
    obtain ⟨⟨θ, s, t⟩, q⟩ := exists_forall_dual_ne_zero_of_infinite (insert ⊤ T) (fun B => Dual.eval _ _ (w B) ∘ₗ ((Dual.eval ℤ_[p] _ y).ker ⊓ (Dual.eval ℤ_[p] _ y').ker).subtype) fun B o => ⟨⟨φ B, (u B o).1, (u B o).2.1⟩, (u B o).2.2⟩
    exact ⟨θ.vecCons L, fun B o => let ⟨z, e, f⟩ := m B o; linearMapSubmoduleCondition_vecCons (a B o) (f ▸ z.2) (f ▸ e) (q B o), by simp [b, show θ y = 0 from s], by simp [c, show θ y' = 0 from t]⟩
theorem monodromyLine_holds : IsotropicPlaneStatement := fun p _ h g b T g2 e sp H => by
  let Y : Dual ℤ_[p] (PadicIntLattice₂ p h) → PadicIntLattice₂ p h := fun θ => ∑ i, (θ (b (.inr i)) • b (.inl i) - θ (b (.inl i)) • b (.inr i))
  have hY : ∀ φ θ : Dual ℤ_[p] _, φ (Y θ) = mu (φ ∘ b) (θ ∘ b) ∧ θ (Y φ) = -φ (Y θ) := fun φ θ => by simp [Y, mu, mul_comm]
  replace H : ∀ B ∈ insert ⊤ T, 2 ≤ finrank ℤ_[p] B := (Finset.forall_mem_insert ..).2 ⟨by simp; omega, H⟩
  choose! u hu using fun B o => exists_linearIndependent_of_le_finrank (H B o)
  choose w _ θ t using fun B => exists_dual_vanishing_pair_of_two_lt_finrank (R := ℤ_[p]) ⊤ (u B 0).1 (u B 1) (by simp; omega)
  have ne : ∀ v : PadicIntLattice₂ p h, v ≠ 0 → ∃ φ : Dual ℤ_[p] _, φ v ≠ 0 := fun v o => not_forall.1 (mt (forall_dual_apply_eq_zero_iff _ v).1 o)
  obtain ⟨φ, q⟩ := exists_forall_dual_ne_zero_of_infinite ((insert ⊤ T).image (fun B => (u B 0).1) ∪ (insert ⊤ T).image fun B => Y (θ B)) (Dual.eval ℤ_[p] _) (Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 fun B o => ne _ (by simpa using (hu B o).ne_zero 0),
    Finset.forall_mem_image.2 fun B _ => ne _ fun o => (t B).2.2 (by
      have := Fintype.linearIndependent_iff.1 (linearIndependent_iff_card_eq_finrank_span.2 (show _ = finrank _ (span ℤ_[p] (Set.range b)) by rw [sp]; simp; omega)) (Sum.elim (θ B ∘ b ∘ .inr) (-θ B ∘ b ∘ .inl)) (by simpa [Y, sub_eq_add_neg, Finset.sum_add_distrib] using o)
      rw [LinearMap.ext_on_range sp (g := 0) (Sum.rec (fun i => neg_eq_zero.1 (this (.inr i))) fun i => this (.inl i))]; rfl)⟩)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, Dual.eval_apply] at q
  clear_value Y
  obtain ⟨⟨χ, s⟩, r⟩ := exists_forall_dual_ne_zero_of_infinite (insert ⊤ T) (fun B => Dual.eval _ _ (φ (u B 0) • u B 1 - φ (u B 1) • u B 0).1 ∘ₗ (Dual.eval ℤ_[p] _ (Y φ)).ker.subtype) fun B o => by
    obtain ⟨χ, c⟩ := ne (φ (u B 0) • u B 1 - φ (u B 1) • u B 0).1 fun z => q.1 o (Fintype.linearIndependent_iff.1 (hu B o) ![-φ (u B 1), φ (u B 0)] (Subtype.ext (by simpa [neg_add_eq_sub] using z)) 1)
    exact ⟨⟨φ (Y (θ B)) • χ + χ (Y φ) • θ B, show φ _ * χ (Y φ) + χ _ * θ B (Y φ) = 0 by rw [(hY φ (θ B)).2]; ring⟩, show φ _ * χ _ + χ _ * θ B (_ • (u B 1).1 - _ • (u B 0).1) ≠ 0 by
      rw [map_sub (θ B), map_smul, map_smul, (t B).1, (t B).2.1, smul_zero, smul_zero, sub_zero, mul_zero, add_zero]; exact mul_ne_zero (q.2 o) c⟩
  obtain ⟨L, A, f, i, a⟩ := exists_fi_injective_factorisation (L := χ.vecCons (φ.vecCons (0 : _ →ₗ[ℤ_[p]] PadicIntLattice₂ p 0))) fun B o => linearMapSubmoduleCondition_vecCons (linearMapSubmoduleCondition_vecCons ⟨1, one_ne_zero, fun v => ⟨0, zero_mem _, Subsingleton.elim ..⟩⟩ (u B 0).2 rfl (q.1 o)) (Subtype.prop _) (by ext; simp [mul_comm]) (r B o)
  obtain ⟨A, rfl⟩ := Matrix.toLin'.surjective A
  refine ⟨L, f, (mul_eq_zero_iff_left (mt (Matrix.exists_mulVec_eq_zero_iff (M := A)).2 fun ⟨v, o, z⟩ => o (i (z.trans (map_zero _).symm)))).1 (.trans ?_ ((hY χ φ).1.symm.trans s))⟩
  simp only [mu, comp_apply, show ∀ v, χ v = A.mulVec (L v) 0 from fun v => (congrFun (a v) 0).symm, show ∀ v, φ v = A.mulVec (L v) 1 from fun v => (congrFun (a v) 1).symm, Finset.mul_sum, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact Finset.sum_congr rfl fun i _ => by ring
end ProPGrothendieck.MonodromyTensorLemmas.P
