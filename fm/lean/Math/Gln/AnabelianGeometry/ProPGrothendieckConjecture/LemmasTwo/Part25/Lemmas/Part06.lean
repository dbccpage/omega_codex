import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open Module Function Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem linearIndependent_pow_apply_eigenvectors {k J : Type} [Field k] [AddCommGroup J] [Module k J] {D T S : End k J} {Φ : k[X]} (ir : Irreducible Φ) (z : aeval D Φ = 0) (si : Injective S) (c1 : Commute D T) (c2 : Commute D S) (N : Finset ℕ)
    (nd : ∀ a ∈ N, ∀ b ∈ N, Φ ∣ X ^ a - X ^ b → a = b) (j : ℕ → J) (h : ∀ n ∈ N, j n ≠ 0 ∧ T (j n) = S ((D ^ n) (j n))) : LinearIndependent k fun x : N × Fin Φ.natDegree => (D ^ x.2.1) (j x.1) := by
  classical
  have K : ∀ (q : k[X]) v, aeval D q v = 0 → ¬ Φ ∣ q → v = 0 := fun q v o u => by
    obtain ⟨a, b, e⟩ := ir.coprime_iff_not_dvd.2 u
    simpa [z, o] using (LinearMap.congr_fun (congrArg (aeval D) e) v).symm
  have st : ∀ n (q : k[X]) v, T v = S ((D ^ n) v) → T (aeval D q v) = S ((D ^ n) (aeval D q v)) := fun n q v o => sub_eq_zero.1 (aeval_apply_smul_mem_of_le_comap (q := (T - S * D ^ n).ker) (sub_eq_zero.2 o) q D fun v o =>
    (LinearMap.congr_fun (c1.sub_right (c2.mul_right (Commute.self_pow D n))).eq v).symm.trans ((congrArg D o).trans (map_zero D)))
  have I : ∀ M ⊆ N, ∀ v : ℕ → J, (∀ n ∈ M, T (v n) = S ((D ^ n) (v n))) → ∑ n ∈ M, v n = 0 → ∀ n ∈ M, v n = 0 := fun M => by
    induction M using Finset.induction_on with
    | empty => simp
    | insert a M na I =>
      intro le v hv s0
      have s1 : ∑ n ∈ insert a M, (D ^ n) (v n) = 0 := si (by rw [map_sum, ← Finset.sum_congr rfl hv, ← map_sum, s0, map_zero, map_zero])
      have s2 := congrArg (D ^ a) s0
      rw [map_sum, map_zero, Finset.sum_insert na] at s2
      rw [Finset.sum_insert na] at s0 s1
      have w : ∀ n ∈ M, v n = 0 := fun n m => K _ _ (I ((Finset.subset_insert _ _).trans le) (fun n => aeval D (X ^ n - X ^ a : k[X]) (v n)) (fun n m => st n _ _ (hv n (Finset.mem_insert_of_mem m))) (by
        simp only [map_sub, map_pow, aeval_X, LinearMap.sub_apply, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 (add_left_cancel (s1.trans s2.symm))) n m) fun o => na (nd n (le (Finset.mem_insert_of_mem m)) a (le (Finset.mem_insert_self _ _)) o ▸ m)
      rw [Finset.sum_eq_zero w, add_zero] at s0
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨s0, w⟩
  refine Fintype.linearIndependent_iff.2 fun c s ⟨n, i⟩ => ?_
  let q : ℕ → k[X] := fun n => if m : n ∈ N then ∑ i : Fin Φ.natDegree, C (c (⟨n, m⟩, i)) * X ^ i.1 else 0
  have v0 := I N le_rfl (fun n => aeval D (q n) (j n)) (fun n m => st n _ _ (h n m).2) (by
    rw [← Finset.sum_coe_sort, ← s, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun n _ => by simp [q, LinearMap.sum_apply]) n n.2
  have q0 : q n = 0 := eq_zero_of_dvd_of_degree_lt (by_contra fun o => (h n n.2).1 (K _ _ v0 o)) (by
    rw [degree_eq_natDegree ir.ne_zero]; simp only [q, dif_pos n.2]; exact degree_sum_fin_lt _)
  simpa [q, Fin.val_inj] using congrArg (coeff · i.1) q0
variable {p : ℕ} [hp : Fact p.Prime] (X : BoundedHomSpace₂ p) (t : End ℚ_[p] X.E) (m : ℕ)
theorem card_mul_totient_le_two_mul_finrank {M : Type} [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M] (g : padicAbsGaloisGroup p → End ℚ_[p] M) {d s : End ℚ_[p] M} (z : aeval d (cyclotomic (p ^ (m + 1)) ℚ_[p]) = 0) (c : Commute s d) (ss : Surjective s)
    (hg : ∀ σ ∈ X.H, Commute (g σ) d ∧ Surjective (g σ)) (N : Finset ℕ) (j : ℕ → M →ₗ[ℚ_[p]] X.E) (h : ∀ n ∈ N, n < p ^ (m + 1) ∧ j n ≠ 0 ∧ t ∘ₗ j n = j n ∘ₗ (d ^ n * s) ∧ ∀ σ ∈ X.H, j n ∘ₗ g σ = X.t σ ∘ₗ j n) :
    N.card * (p ^ m * (p - 1)) ≤ 2 * finrank ℚ_[p] M := by
  let D : End ℚ_[p] (M →ₗ[ℚ_[p]] X.E) := LinearMap.lcomp ℚ_[p] X.E d
  have pw : ∀ (n : ℕ) v, (D ^ n) v = v ∘ₗ d ^ n := fun n v => by
    induction n with
    | zero => rfl
    | succ n i => rw [pow_succ', End.mul_apply, i, pow_succ]; rfl
  have ae : ∀ (q : ℚ_[p][X]) v, aeval D q v = v ∘ₗ aeval d q := fun q v => by
    induction q using Polynomial.induction_on' with
    | add a b u w => simp [u, w, LinearMap.comp_add]
    | monomial n a => simp [aeval_monomial, pw, Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul]
  have : NeZero ((p ^ (m + 1) : ℕ) : AlgebraicClosure ℚ_[p]) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ_[p]) _ (degree_pos_of_irreducible (AbsoluteGenusZero.N.s1_irr p m)).ne'
  have pr : IsPrimitiveRoot ζ (p ^ (m + 1)) := isRoot_cyclotomic_iff.1 (by rwa [← map_cyclotomic _ (algebraMap ℚ_[p] _), IsRoot, eval_map_algebraMap])
  have li := linearIndependent_pow_apply_eigenvectors (D := D) (T := LinearMap.llcomp ℚ_[p] M X.E X.E t) (S := LinearMap.lcomp ℚ_[p] X.E s) (AbsoluteGenusZero.N.s1_irr p m) (LinearMap.ext fun v => by rw [ae, z]; simp) (LinearMap.lcomp_injective_of_surjective _ ss) rfl
    (LinearMap.ext fun v => congrArg (v ∘ₗ ·) c.eq) N (fun a u b v o => pr.pow_inj (h a u).1 (h b v).1 (by simpa [sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero o hζ)) j
    fun n u => ⟨(h n u).2.1, by rw [pw]; exact (h n u).2.2.1⟩
  have := X.rb M g _ _ (fun σ u => ⟨⟨LinearMap.injective_iff_surjective.2 (hg σ u).2, (hg σ u).2⟩, fun i => by
    rw [Function.comp, pw, ← LinearMap.comp_assoc, ← (h _ (Subtype.prop _)).2.2.2 σ u]
    exact congrArg (_ ∘ₗ ·) ((hg σ u).1.pow_right _).eq.symm⟩) (li.comp _ (Fintype.equivFin _).symm.injective)
  simpa [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out] using this
omit X t m hp in
theorem second_aux_extension_statement_holds : FewTwistsHaveMap := by
  classical
  intro p hp X V _ _ _ g d s t m r N z c bs hg dim hN
  replace z : aeval d (cyclotomic (p ^ (m + 1)) ℚ_[p]) = 0 := by rwa [← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap]
  have d1 : d ^ p ^ (m + 1) = 1 := by
    obtain ⟨q, e⟩ := cyclotomic.dvd_X_pow_sub_one (p ^ (m + 1)) ℚ_[p]
    simpa [z, sub_eq_zero] using congrArg (aeval d) e
  let St : Submodule ℚ_[p] V → Prop := fun B => ∀ x ∈ insert d (insert s (g '' X.H)), ∀ w ∈ B, x w ∈ B
  have main : ∀ B, St B → ∀ (N : Finset ℕ) (W : ℕ → Submodule ℚ_[p] V) (j : ℕ → V →ₗ[ℚ_[p]] X.E), (∀ n ∈ N, n < p ^ (m + 1) ∧ W n ≤ B ∧ St (W n) ∧ (∃ w ∈ W n, j n w ≠ 0) ∧
      ∀ w ∈ W n, j n ((d ^ n * s) w) = t (j n w) ∧ ∀ σ ∈ X.H, j n (g σ w) = X.t σ (j n w)) → N.card * (p ^ m * (p - 1)) ≤ 2 * finrank ℚ_[p] B := fun B => by
    induction B using WellFoundedLT.induction with | ind B I => ?_
    intro sB N W j h
    rcases N.eq_empty_or_nonempty with rfl | ⟨n₀, m₀⟩
    · simp
    obtain ⟨A, ⟨sA, lt⟩, mx⟩ := set_has_maximal_iff_noetherian.2 inferInstance {A | St A ∧ A < B} ⟨⊥, fun x _ w o => by simp [show w = 0 from o], bot_lt_iff_ne_bot.2 fun e =>
      let ⟨w, a, b⟩ := (h n₀ m₀).2.2.2.1; b (by rw [show w = 0 from e.le ((h n₀ m₀).2.1 a), map_zero])⟩
    have i1 := I A lt sA (N.filter fun n => ∃ w ∈ W n ⊓ A, j n w ≠ 0) (fun n => W n ⊓ A) j fun n o => let ⟨u, v⟩ := Finset.mem_filter.1 o
      ⟨(h n u).1, inf_le_right, fun x a w b => ⟨(h n u).2.2.1 x a w b.1, sA x a w b.2⟩, v, fun w b => (h n u).2.2.2.2 w b.1⟩
    let R : Subalgebra ℚ_[p] (End ℚ_[p] V) :=
      { carrier := {x | (∀ w ∈ A, x w ∈ A) ∧ ∀ w ∈ B, x w ∈ B}
        mul_mem' := fun a b => ⟨fun w o => a.1 _ (b.1 w o), fun w o => a.2 _ (b.2 w o)⟩
        add_mem' := fun a b => ⟨fun w o => add_mem (a.1 w o) (b.1 w o), fun w o => add_mem (a.2 w o) (b.2 w o)⟩
        algebraMap_mem' := fun a => ⟨fun _ => A.smul_mem a, fun _ => B.smul_mem a⟩ }
    have sj := (A.comap B.subtype).mkQ_surjective
    let ρ : R →ₐ[ℚ_[p]] End ℚ_[p] (B ⧸ A.comap B.subtype) := ⟨⟨⟨⟨fun x => Submodule.mapQ _ _ (x.1.restrict x.2.2) fun w o => x.2.1 _ o, LinearMap.ext (sj.forall.2 fun _ => rfl)⟩, fun _ _ => LinearMap.ext (sj.forall.2 fun _ => rfl)⟩,
      LinearMap.ext (sj.forall.2 fun _ => rfl), fun _ _ => LinearMap.ext (sj.forall.2 fun _ => rfl)⟩, fun _ => LinearMap.ext (sj.forall.2 fun _ => rfl)⟩
    have su : ∀ x : R, Injective x.1 → Surjective (ρ x) := fun x o => sj.forall.2 fun w =>
      let ⟨v, e⟩ := (LinearMap.injective_iff_surjective (f := x.1.restrict x.2.2)).1 (fun _ _ e => Subtype.ext (o (congrArg Subtype.val e))) w; ⟨(A.comap B.subtype).mkQ v, congrArg (A.comap B.subtype).mkQ e⟩
    let d' : R := ⟨d, sA d (by simp), sB d (by simp)⟩
    let s' : R := ⟨s, sA s (by simp), sB s (by simp)⟩
    choose! g' hg' using fun σ (u : σ ∈ X.H) => show ∃ x : R, x.1 = g σ from ⟨⟨g σ, sA _ (.inr (.inr ⟨σ, u, rfl⟩)), sB _ (.inr (.inr ⟨σ, u, rfl⟩))⟩, rfl⟩
    choose! j' hj using fun n (o : ¬ ∃ w ∈ W n ⊓ A, j n w ≠ 0) => exists_factor_on_submodule_of_ker (A.comap B.subtype).mkQ ((W n).comap B.subtype) (j n ∘ₗ B.subtype) fun w a b =>
      by_contra fun e => o ⟨w, ⟨a, (Submodule.Quotient.mk_eq_zero (A.comap B.subtype)).1 b⟩, e⟩
    have i2 := card_mul_totient_le_two_mul_finrank X t m (fun σ => ρ (g' σ)) (d := ρ d') (s := ρ s') (by rw [aeval_algHom_apply, show aeval d' _ = 0 from Subtype.ext ((aeval_algHom_apply R.val d' _).symm.trans z), map_zero])
      (Commute.map (Subtype.ext c.eq : s' * d' = d' * s') ρ) (su _ bs.1) (fun σ u => ⟨Commute.map (Subtype.ext (show (g' σ).1 * d = d * (g' σ).1 from hg' σ u ▸ (hg σ u).1.eq) : g' σ * d' = d' * g' σ) ρ, su _ (hg' σ u ▸ (hg σ u).2.1)⟩)
      (N.filter fun n => ¬ ∃ w ∈ W n ⊓ A, j n w ≠ 0) j' fun n o => by
        obtain ⟨u, v⟩ := Finset.mem_filter.1 o
        obtain ⟨h1, h2, h3, ⟨w, a, b⟩, h4⟩ := h n u
        have e : W n ⊔ A = B := by_contra fun e => mx _ ⟨fun x y => (sup_le (fun w o => Submodule.mem_sup_left (h3 x y w o)) fun w o => Submodule.mem_sup_right (sA x y w o) : W n ⊔ A ≤ (W n ⊔ A).comap x),
          lt_of_le_of_ne (sup_le h2 lt.le) e⟩ (right_lt_sup.2 fun l => v ⟨w, ⟨a, l a⟩, b⟩)
        have eq : ∀ (x : R) (y : End ℚ_[p] X.E), (∀ w ∈ W n, x.1 w ∈ W n ∧ j n (x.1 w) = y (j n w)) → j' n ∘ₗ ρ x = y ∘ₗ j' n := fun x y k => LinearMap.ext (sj.forall.2 fun f => by
          obtain ⟨w, a, f', b, e⟩ := Submodule.mem_sup.1 (e.ge f.2)
          rw [show (A.comap B.subtype).mkQ f = (A.comap B.subtype).mkQ ⟨w, h2 a⟩ from (Submodule.Quotient.eq _).2 (show f.1 - w ∈ A by rwa [← e, add_sub_cancel_left])]
          exact (hj n v ⟨_, h2 (k w a).1⟩ (k w a).1).trans ((k w a).2.trans (congrArg y (hj n v ⟨w, h2 a⟩ a).symm)))
        refine ⟨h1, fun o => b ((hj n v ⟨w, h2 a⟩ a).symm.trans (LinearMap.congr_fun o _)), ?_, fun σ k => eq _ _ fun w a => hg' σ k ▸ ⟨h3 _ (.inr (.inr ⟨σ, k, rfl⟩)) w a, (h4 w a).2 σ k⟩⟩
        rw [← map_pow, ← map_mul]
        exact (eq _ _ fun w a => ⟨End.pow_apply_mem_of_forall_mem n (h3 d (by simp)) _ (h3 s (by simp) w a), (h4 w a).1⟩).symm
    rw [← Finset.card_filter_add_card_filter_not (s := N) fun n => ∃ w ∈ W n ⊓ A, j n w ≠ 0, ← (A.comap B.subtype).finrank_quotient_add_finrank, (Submodule.comapSubtypeEquivOfLe lt.le).finrank_eq, add_mul]
    omega
  choose! W j h1 h2 using fun n (u : n ∈ N) => show ∃ (W : Submodule ℚ_[p] V) (j : V →ₗ[ℚ_[p]] X.E), (∀ w ∈ W, d w ∈ W ∧ ∀ a ∈ insert (t, d ^ n * s) ((fun σ => (X.t σ, g σ)) '' X.H), a.2 w ∈ W ∧ j (a.2 w) = a.1 (j w)) ∧ ∃ w ∈ W, j w ≠ 0 from
    by_contra fun o => (hN n u).2 (noPairEquivariantMap_of_first_power fun W j a w b => by_contra fun e => o ⟨W, j, a, w, b, e⟩)
  have := main ⊤ (fun _ _ _ _ => trivial) N W j fun n u => ⟨(hN n u).1, le_top, by
    rintro _ (rfl | rfl | ⟨σ, k, rfl⟩) w a
    · exact (h1 n u w a).1
    · have := End.pow_apply_mem_of_forall_mem (p ^ (m + 1) - n) (fun w a => (h1 n u w a).1) _ ((h1 n u w a).2 _ (.inl rfl)).1
      rwa [← End.mul_apply, ← mul_assoc, pow_sub_mul_pow _ (hN n u).1.le, d1, one_mul] at this
    · exact ((h1 n u w a).2 _ (.inr ⟨σ, k, rfl⟩)).1, h2 n u, fun w a => ⟨((h1 n u w a).2 _ (.inl rfl)).2, fun σ k => ((h1 n u w a).2 _ (.inr ⟨σ, k, rfl⟩)).2⟩⟩
  rw [finrank_top] at this
  exact Nat.le_of_mul_le_mul_right (this.trans ((Nat.mul_le_mul_left 2 dim).trans_eq (mul_assoc ..).symm)) (mul_pos (pow_pos hp.out.pos m) (Nat.sub_pos_of_lt hp.out.one_lt))
end ProPGrothendieck.MotivicMarkedExtensions.S
