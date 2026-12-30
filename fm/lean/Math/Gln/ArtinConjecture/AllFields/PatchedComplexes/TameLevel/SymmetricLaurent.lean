import Gln.ArtinConjecture.AllFields.PatchedComplexes.TameLevel.AlmostRegularSequence
noncomputable section
open scoped Classical
namespace ArtinAllFields.Tm
open Polynomial
variable {R A M I Q : Type} [CommRing R] [CommRing A] {N : ℕ}

theorem exists_split {f : A[X]} (mo : f.Monic) (dg : Nontrivial A → f.natDegree = N) :
    ∃ (B : Type) (_ : CommRing B) (g : A →+* B) (y : Fin N → B), g.Flat ∧ (∀ i, IsUnit (y i)) ∧ f.map g = ∏ i, (X - C (y i)) ∧
      ∀ (h : A →+* R) (z : Fin N → R), (∀ i, IsUnit (z i)) → f.map h = ∏ i, (X - C (z i)) → ∃ k : B →+* R, k.comp g = h ∧ ∀ i, k (y i) = z i := by
  induction N generalizing A with
  | zero => exact ⟨A, _, .id A, 0, .id A, nofun, by nontriviality A; simp [mo.natDegree_eq_zero.1 (dg ‹_›)], fun h _ _ _ => ⟨h, rfl, nofun⟩⟩
  | succ n ih =>
    obtain ⟨A', _, g, r, fl, u, root, lift⟩ : ∃ (B : Type) (_ : CommRing B) (g : A →+* B) (r : B), g.Flat ∧ IsUnit r ∧ f.eval₂ g r = 0 ∧
        ∀ (h : A →+* R) z, IsUnit z → f.eval₂ h z = 0 → ∃ k : B →+* R, k.comp g = h ∧ k r = z := by
      have := mo.free_adjoinRoot
      exact ⟨Localization.Away (AdjoinRoot.root f), _, (algebraMap _ _).comp (AdjoinRoot.of f), algebraMap _ _ (AdjoinRoot.root f),
        .comp ((RingHom.flat_algebraMap_iff (R := A) (S := AdjoinRoot f)).2 inferInstance) (RingHom.flat_algebraMap_iff.2 inferInstance),
        IsLocalization.Away.algebraMap_isUnit _, by rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero], fun h z u e =>
        ⟨IsLocalization.Away.lift (AdjoinRoot.root f) (g := AdjoinRoot.lift h z e) (by simpa), RingHom.ext fun a => by simp, by simp⟩⟩
    obtain ⟨q, e⟩ := dvd_iff_isRoot.2 ((eval_map _ _).trans root)
    have mq := (monic_X_sub_C r).of_mul_monic_left (e ▸ mo.map g)
    obtain ⟨B, _, g', y, fl', u', e', l⟩ := ih mq fun _ => by
      have := dg g.domain_nontrivial
      rw [← mo.natDegree_map g, e, (monic_X_sub_C r).natDegree_mul mq, natDegree_X_sub_C] at this; omega
    refine ⟨B, _, g'.comp g, Fin.cons (g' r) y, fl.comp fl', Fin.cases (u.map g') u', by simp [← map_map, e, e', Fin.prod_univ_succ], fun h z uz k => ?_⟩
    rw [Fin.prod_univ_succ] at k
    obtain ⟨h, rfl, r0⟩ := lift h (z 0) (uz 0) (by simp [← eval_map, k])
    obtain ⟨h, rfl, r1⟩ := l h (z ·.succ) (uz ·.succ) ((monic_X_sub_C (z 0)).isRegular.1 (by simpa [← map_map, e, r0] using k))
    exact ⟨h, rfl, Fin.cases r0 r1⟩

theorem prod_eq_iff (c Y : Fin N → A) : X ^ N + ∑ i : Fin N, C (c i.rev) * X ^ i.1 = ∏ i, (X - C (Y i)) ↔ ∀ i, c i = cf Y (i + 1) := by
  have e : ∏ i, (X - C (Y i)) = X ^ N + ∑ i : Fin N, C (cf Y (i.rev + 1)) * X ^ i.1 := by
    have := Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map Y)
    simp only [Finset.esymm_map_val, Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_fin] at this
    refine this.trans ?_
    rw [Finset.sum_range, Fin.sum_univ_succ, ← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.val_succ, ← Fin.val_rev, Fin.revPerm_apply, Fin.rev_rev]
    simp [cf, mul_assoc]
  rw [e, add_right_inj]
  refine ⟨fun h i => ?_, fun h => by simp only [h]⟩
  simpa only [finset_sum_coeff, coeff_C_mul_X_pow, Fin.val_inj, Fintype.sum_ite_eq, Fin.rev_rev] using congrArg (coeff · i.rev) h

variable (R N) in
abbrev LaurentRing₂ : Type := MonoidAlgebra R (Multiplicative (Fin N → ℤ))

def gen (i : Fin N) : Multiplicative (Fin N → ℤ) := .ofAdd (Pi.single i 1)

def pw (y : Fin N → Aˣ) : Multiplicative (Fin N → ℤ) →* A :=
  (Units.coeHom A).comp (.mk' (fun n => ∏ i, y i ^ n.toAdd i) (by simp [zpow_add, Finset.prod_mul_distrib]))

@[simp] theorem pw_gen_eq (y : Fin N → Aˣ) (i) : pw y (gen i) = y i :=
  congrArg Units.val (by simp [gen, Pi.single_apply])

theorem gen_ext {f g : Multiplicative (Fin N → ℤ) →* A} (h : ∀ i, f (gen i) = g (gen i)) : f = g :=
  MonoidHom.toAdditiveRight.injective (AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int (h i))

theorem laurent_ringHom_ext {f g : LaurentRing₂ R N →+* A} (c : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h : ∀ i, f (.of R _ (gen i)) = g (.of R _ (gen i))) : f = g := MonoidAlgebra.ringHom_ext' (RingHom.ext c) (gen_ext h)

variable [Algebra R A] (x : Fin N → R)

def tau (Y : Fin N → A) (i : Fin N) : A := cf Y (i + 1) - algebraMap R A (cf x (i + 1))

theorem flat_retract {P B : Type} [CommRing P] [CommRing B] {h : P →+* A} {s : A →+* B} {k : B →+* A} (e : k.comp s = .id A)
    (fl : (s.comp h).Flat) : h.Flat := by
  algebraize [h, s.comp h]
  exact Module.Flat.of_retract (AlgHom.mk (R := P) s fun _ => rfl).toLinearMap (AlgHom.mk (R := P) k fun _ => RingHom.congr_fun e _).toLinearMap
    (LinearMap.ext (RingHom.congr_fun e))

theorem flat_eval2Hom_tau_laurent : (MvPolynomial.eval₂Hom (algebraMap R (LaurentRing₂ R N)) (tau x fun i => .of R _ (gen i))).Flat := by
  let c (i : Fin N) : MvPolynomial (Fin N) R := .X i + .C (cf x (i + 1))
  have lt := degree_sum_fin_lt fun i => c i.rev
  obtain ⟨B, _, g, y, fl, u, e, l⟩ := exists_split (R := LaurentRing₂ R N) (N := N) (monic_X_pow_add lt) fun _ => by
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C] at e l
  replace e := (prod_eq_iff (fun i => g (c i)) y).1 e
  set h := MvPolynomial.eval₂Hom (algebraMap R (LaurentRing₂ R N)) (tau x fun i => .of R _ (gen i))
  obtain ⟨k, kg, ky⟩ := l h (fun i => .of R _ (gen i)) (fun i => (Group.isUnit _).map _) ((prod_eq_iff (fun i => h (c i)) _).2 fun i => by
    simp only [h, c, map_add, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, tau, sub_add_cancel])
  obtain ⟨s, s0, s1⟩ : ∃ s : LaurentRing₂ R N →+* B, (∀ r, s (algebraMap R _ r) = g (.C r)) ∧ ∀ i, s (.of R _ (gen i)) = y i := by
    let _ := (g.comp MvPolynomial.C).toAlgebra
    exact ⟨(MonoidAlgebra.lift R B _ (pw fun i => (u i).unit)).toRingHom, AlgHom.commutes _, by simp⟩
  refine flat_retract (s := s) (k := k) (laurent_ringHom_ext (fun r => ?_) fun i => (congrArg k (s1 i)).trans (ky i)) ?_
  · rw [RingHom.comp_apply, s0, ← k.comp_apply, kg]; exact MvPolynomial.eval₂Hom_C ..
  · rwa [show s.comp h = g from MvPolynomial.ringHom_ext (fun r => by simp only [h, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, s0]) fun i => by
      simp only [h, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', tau, map_sub, map_signedEsymm s, s0, s1, ← e, c, map_add, add_sub_cancel_right]]

variable [AddCommGroup I] [Module A I] [Module.Flat A I]

theorem regular_of_flat {τ : Fin N → A} (fl : (MvPolynomial.eval₂Hom (algebraMap R A) τ).Flat) {s : Finset (Fin N)} {i} (n : i ∉ s) {m : I}
    (h : ∃ y : _ → I, ∑ j ∈ s, τ j • y j = τ i • m) : ∃ y : _ → I, ∑ j ∈ s, τ j • y j = m := by
  algebraize [MvPolynomial.eval₂Hom (algebraMap R A) τ]
  let _ := Module.compHom I (algebraMap (MvPolynomial (Fin N) R) A)
  have : IsScalarTower (MvPolynomial (Fin N) R) A I := .of_algebraMap_smul fun _ _ => rfl
  have := Module.Flat.trans (MvPolynomial (Fin N) R) A I
  have e (j) (y : I) : τ j • y = (.X j : MvPolynomial (Fin N) R) • y := congrArg (· • y) (MvPolynomial.eval₂Hom_X' (algebraMap R A) τ j).symm
  simp only [e, ← mem_span_smul] at h ⊢
  refine mem_of_isSMulRegular_quotient_of_smul_mem (((TensorProduct.tensorQuotEquivQuotSMul I _).isSMulRegular_congr _).1 (.lTensor I ?_)) h
  simp only [isSMulRegular_quotient_iff_mem_of_smul_mem, smul_eq_mul, MvPolynomial.mem_ideal_span_X_image]
  exact fun f k d hd => (k (.single i 1 + d) (by simpa using hd)).imp fun j a => ⟨a.1, by simpa [show j ≠ i from fun e => n (e ▸ a.1)] using a.2⟩

def sep (Y : Fin N → A) : A := ∏ a ∈ (Finset.univ : Finset (Fin N)).offDiag, (Y a.1 - algebraMap R A (x a.2))

theorem sep_zero {w : Equiv.Perm (Fin N)} (ne : w ≠ 1) : sep x (fun i => x (w i)) = 0 := by
  obtain ⟨i, h⟩ := DFunLike.ne_iff.1 ne.symm
  exact Finset.prod_eq_zero (i := (i, w i)) (by simpa using h) (sub_self _)

theorem sum_sep : ∑ w : Equiv.Perm (Fin N), sep x (fun i => x (w i)) = disc x := Fintype.sum_eq_single 1 fun _ => sep_zero x

theorem exists_word (Y : Fin N → A) : ∃ v, FreeAlgebra.lift R (fun _ => (0 : R)) v = disc x ∧
    FreeAlgebra.lift R (tau x Y) v = ∑ w : Equiv.Perm (Fin N), sep x fun i => Y (w i) := by
  obtain ⟨v, e⟩ : ∃ v, FreeAlgebra.lift R (tau x (MvPolynomial.X (R := R))) v = ∑ w : Equiv.Perm (Fin N), sep x fun i => MvPolynomial.X (w i) := by
    obtain ⟨P, e⟩ := MvPolynomial.esymmAlgHom_surjective R (Fintype.card_fin N).le
      ⟨∑ w : Equiv.Perm (Fin N), sep x fun i => MvPolynomial.X (w i), fun u => by
        rw [map_sum]; exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w => by simp [sep]⟩
    replace e := congrArg Subtype.val e
    simp only [MvPolynomial.esymmAlgHom_apply] at e
    rw [← e, ← AlgHom.mem_range]
    refine ((MvPolynomial.aeval_range _).le.trans (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_))) ⟨P, rfl⟩
    refine (AlgHom.mem_range _).2 ⟨(-1) ^ (i.1 + 1) * (.ι R i + algebraMap R _ (cf x (i + 1))), ?_⟩
    rw [map_mul, map_add, AlgHom.commutes, FreeAlgebra.lift_ι_apply, tau, sub_add_cancel, cf, map_pow, ← mul_assoc, ← mul_pow]
    simp [MvPolynomial.esymm]
  have k {B : Type} [CommRing B] [Algebra R B] (Y : Fin N → B) := congrArg (MvPolynomial.aeval Y) e
  simp only [word_hom, tau, sep, map_sub, map_sum, map_prod, ↓AlgHom.commutes, map_signedEsymm, MvPolynomial.aeval_X] at k
  exact ⟨v, by rw [← sum_sep]; simpa [sep] using k x, by unfold tau sep; simpa only [map_signedEsymm] using k Y⟩

theorem sep_mul_mem (Y : Fin N → A) (i) : sep x Y * (Y i - algebraMap R A (x i)) ∈ Ideal.span (.range (tau x Y)) := by
  refine Ideal.mem_of_dvd _ (a := ∏ j, (Y i - algebraMap R A (x j))) ?_ ?_
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    refine mul_dvd_mul_right (.trans ?_ (Finset.prod_dvd_prod_of_subset ({i} ×ˢ Finset.univ.erase i) _ _ (by intro; aesop))) _
    rw [Finset.prod_product, Finset.prod_singleton]
  have z (j) := Ideal.Quotient.eq.2 (Ideal.subset_span (s := .range (tau x Y)) ⟨j, rfl⟩)
  have key {B : Type} [CommRing B] (Y Z : Fin N → B) (z : ∀ j : Fin N, cf Y (j + 1) = cf Z (j + 1)) : ∏ j, (Y i - Z j) = ∏ j, (Y i - Y j) := by
    have e := prod_eq_iff fun j : Fin N => cf Y (j + 1)
    simpa [eval_prod] using congrArg (eval (Y i)) (((e Z).2 z).symm.trans ((e Y).2 fun _ => rfl))
  simp only [map_signedEsymm] at z
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_prod, map_sub]
  refine (key _ _ z).trans ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem almost_of_weyl [Module R I] [IsScalarTower R A I] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] {Y : Fin N → A}
    (fl : (MvPolynomial.eval₂Hom (algebraMap R A) (tau x Y)).Flat) {t : Fin N → Module.End R M} {up : M →ₗ[R] I} {down : I →ₗ[R] M}
    {W : Equiv.Perm (Fin N) → Module.End R I} (π : I →ₗ[R] Q) (inj : Function.Injective up) (ud : up ∘ₗ down = ∑ w, W w) (wu : ∀ w, W w ∘ₗ up = up)
    (w1 : W 1 = 1) (wy : ∀ w i y, W w (Y i • y) = Y (w i) • W w y) (ut : ∀ i m, up (t i m) = tau x Y i • up m) (πy : ∀ i y, π (Y i • y) = x i • π y)
    (ker : ∀ y, π y = 0 → y ∈ Ideal.span (.range fun i => Y i - algebraMap R A (x i)) • (⊤ : Submodule A I)) :
    Almost t (disc x) (fun m => π (up m) = 0) ∧ ∀ y, ∃ m, π (up m) = disc x • π y := by
  replace ud (y) : up (down y) = ∑ w, W w y := by simpa using LinearMap.congr_fun ud y
  replace wu (w m) : W w (up m) = up m := LinearMap.congr_fun (wu w) m
  have wP (P : MvPolynomial (Fin N) R) (w y) : W w (P.aeval Y • y) = P.aeval (fun i => Y (w i)) • W w y := by
    induction P using MvPolynomial.induction_on generalizing y <;> simp [*, add_smul, mul_smul]
  have πP (P : MvPolynomial (Fin N) R) (y) : π (P.aeval Y • y) = P.aeval x • π y := by
    induction P using MvPolynomial.induction_on generalizing y <;> simp [*, add_smul, mul_smul]
  have ws (w y) : W w (sep x Y • y) = sep x (fun i => Y (w i)) • W w y := by simpa [sep] using wP (sep x MvPolynomial.X) w y
  have dt (i y) : down (tau x Y i • y) = t i (down y) := inj (by
    rw [ut, ud, ud, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := wP ((-1) ^ (i.1 + 1) * .esymm _ R (i + 1) - algebraMap R _ (cf x (i + 1))) w y
    rw [← Function.comp_def Y w, ← MvPolynomial.aeval_rename] at this
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, AlgHom.commutes, MvPolynomial.rename_esymm] at this
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X] at this
    exact this)
  obtain ⟨v, v0, e⟩ := exists_word x Y
  have ds (m) : down (sep x Y • up m) = FreeAlgebra.lift R t v m := inj (.trans (by simp only [ud, ws, wu, e, Finset.sum_smul]) (word_map up t _ ut v m).symm)
  refine ⟨⟨v, v0, fun s i n m ⟨y, k⟩ => ?_, fun m z => ?_⟩, fun y => ⟨down (sep x Y • y), ?_⟩⟩
  · obtain ⟨y, k⟩ := regular_of_flat fl n (m := up m) ⟨fun j => up (y j), by simpa only [map_sum, ut] using congrArg up k⟩
    exact ⟨fun j => down (sep x Y • y j), by simp only [← ds, ← k, Finset.smul_sum, map_sum, smul_comm (sep x Y) (tau x Y _), dt]⟩
  · obtain ⟨y, k⟩ := (mem_span_smul (τ := tau x Y) (s := .univ) (m := sep x Y • up m)).1 (by
      obtain ⟨y, k⟩ := (mem_span_smul (τ := fun i => Y i - algebraMap R A (x i)) (s := .univ) (m := up m)).1 (by simpa using ker _ z)
      simp only [← k, Finset.smul_sum, smul_smul, Finset.coe_univ, Set.image_univ]
      exact sum_mem fun i _ => Submodule.smul_mem_smul (sep_mul_mem x Y i) trivial)
    let V := LinearMap.range (LinearMap.lsum R (fun _ => M) R t)
    have tv (i m) : V.mkQ (t i m) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨_, LinearMap.lsum_piSingle ..⟩
    have := word_map V.mkQ t (fun _ => (0 : R)) (fun i m => (tv i m).trans (zero_smul ..).symm) v m
    simp only [Module.End.smul_def, ← ds, ← k, map_sum, dt, tv, Finset.sum_const_zero, v0] at this
    exact ((Submodule.Quotient.mk_eq_zero V).1 this.symm).imp fun y h => by simpa using h
  · have k (w : Equiv.Perm (Fin N)) (y) : π (sep x (fun i => Y (w i)) • y) = sep x (fun i => x (w i)) • π y := by
      simpa [sep] using πP (sep x fun i => .X (w i)) y
    simp only [ud, ws, map_sum, k]
    rw [Fintype.sum_eq_single 1 fun w ne => by rw [sep_zero x ne, zero_smul], w1]; rfl

end ArtinAllFields.Tm
