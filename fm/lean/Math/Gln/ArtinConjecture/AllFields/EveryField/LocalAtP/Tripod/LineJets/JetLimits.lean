import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.LineJets
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Polynomial
variable {O U Ω κ : Type} [CommRing O] [CommRing U] [Algebra O U] [CommRing Ω] [Field κ] {E : Scal O}

theorem ker_r [Algebra κ Ω] [IsLocalRing Ω] (r : Ω →ₐ[κ] κ) : RingHom.ker r = maximalIdeal Ω := ker_eq_maximalIdeal r.toRingHom fun c => ⟨_, r.commutes c⟩

abbrev quo [Algebra κ Ω] [IsNoetherianRing Ω] (r : Ω →ₐ[κ] κ) (I : Ideal Ω) (l : I ≤ RingHom.ker r) (h : RingHom.ker r ≤ I.radical) : ArtinLocalAlgebra κ :=
  haveI nil : ∀ a, Ideal.Quotient.liftₐ I r l a = 0 → IsNilpotent a := Ideal.Quotient.mk_surjective.forall.2 fun _ z =>
    (h z).imp fun _ m => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m)
  haveI := Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.liftₐ I r l) (fun c => ⟨_, AlgHom.commutes _ c⟩) nil (IsNoetherian.noetherian _)
  Form.artinianLocalOf (Ω ⧸ I) (Ideal.Quotient.liftₐ I r l) fun _ => nil _ (by rw [map_sub, AlgHom.commutes]; exact sub_self _)

section
variable [Algebra κ Ω] [IsCNL Ω] {R : ArtinLocalAlgebra κ} (g : Ω →ₐ[κ] R)
abbrev trunc (k : ℕ) : ArtinLocalAlgebra κ := quo (R.r.comp g) (maximalIdeal Ω ^ (k + 1)) ((Ideal.pow_le_self k.succ_ne_zero).trans (ker_r _).ge)
  fun _ m => ⟨_, Ideal.pow_mem_pow ((ker_r _).le m) _⟩

include g in
theorem sep {a b : Ω} (h : ∀ (R : ArtinLocalAlgebra κ) (g : Ω →ₐ[κ] R), g a = g b) : a = b :=
  congrFun (IsHausdorff.StrictMono.funext' (maximalIdeal Ω) (f := fun _ : Unit => a) (g := fun _ => b) (strictMono_id.add_const 1)
    fun k _ => h (trunc g k) (Ideal.Quotient.mkₐ κ _)) ()

theorem pow_le : ∃ m, ∀ k ≥ m, maximalIdeal Ω ^ k ≤ RingHom.ker g :=
  (Ideal.exists_pow_le_of_le_radical_of_fg (J := RingHom.ker g) (fun a m => (Form.nil_of_r (a := g a) ((ker_r (R.r.comp g)).ge m)).imp fun _ => (map_pow g ..).trans)
    (IsNoetherian.noetherian _)).imp fun _ h _ l => (Ideal.pow_le_pow_right l).trans h
end

open Ideal.Quotient in
theorem limit [Algebra E.κ Ω] [IsCNL Ω] (Q : ∀ R : ArtinLocalAlgebra E.κ, (Ω →ₐ[E.κ] R) → Tay E U R → Prop)
    (map : ∀ (R R' : ArtinLocalAlgebra E.κ) (f : R →ₐ[E.κ] R') (g y), Q R g y → Q R' (f.comp g) (y.map f))
    (lift : ∀ (R R' : ArtinLocalAlgebra E.κ) (f : R →ₐ[E.κ] R') (g y'), Surjective f → Q R' (f.comp g) y' → ∃ y, Q R g y ∧ y.map f = y')
    {R g x} (h : Q R g x) (su : Surjective g) : ∃ F : U →+* Ω, ⇑x.f = g ∘ F ∧ ∀ R g, ∃ y, Q R g y ∧ ⇑y.f = g ∘ F := by
  obtain ⟨m, l⟩ := pow_le g
  obtain ⟨y₀, h₀, rfl⟩ := lift (trunc g m) R (liftₐ _ g (l _ m.le_succ)) (mkₐ _ _) x (.of_comp (g := Ideal.Quotient.mk _) su) h
  choose s hs e using fun k y => lift (trunc g (k + 1)) (trunc g k) (factorₐ _ (Ideal.pow_le_pow_right (Nat.le_succ _))) (mkₐ _ _) y
    (.of_comp (g := Ideal.Quotient.mk _) mk_surjective)
  let y (k) : {y // Q (trunc g (m + k)) (mkₐ _ _) y} := k.rec ⟨y₀, h₀⟩ fun _ y => ⟨_, hs _ _ y.2⟩
  let hom (R) (y : Tay E U R) : U →+* R := y.f
  obtain ⟨F, hF⟩ : ∃ F : U →+* Ω, ∀ k a, Ideal.Quotient.mk _ (F a) = (y k).1.f a :=
    ⟨_, fun k => IsAdicComplete.StrictMono.mk_liftRingHom (maximalIdeal Ω) (a := (m + · + 1)) (fun _ _ => by simp) (fun k => hom (trunc g (m + k)) (y k).1)
      (fun {k} => congrArg (hom (trunc g (m + k))) (e _ _ (y k).2)) (n := k)⟩
  refine ⟨F, funext fun a => congrArg (liftₐ _ g (l _ m.le_succ)) (hF 0 a).symm, fun R' g' => ?_⟩
  obtain ⟨k, l⟩ := pow_le g'
  let f := liftₐ _ g' (l (m + k + 1) (by omega))
  exact ⟨_, map (trunc g (m + k)) R' f _ _ (y k).2, funext fun a => congrArg f (hF k a).symm⟩

theorem exists_ev [Algebra κ Ω] {R : ArtinLocalAlgebra κ} (g : Ω →ₐ[κ] R) {ι : Type} [Finite ι] (x : ι → R) (h : ∀ i, R.r (x i) = 0) :
    ∃ f : MvPowerSeries ι Ω →ₐ[κ] R, (∀ a, f (.C a) = g a) ∧ ∀ i, f (.X i) = x i := by
  have := IsArtinianRing.of_finite κ R
  algebraize [g.toRingHom]
  obtain ⟨f, e⟩ := exists_eval (R := Ω) (maximalIdeal R) x fun i => (ker_r R.r).le (h i)
  exact ⟨f.restrictScalars κ, f.commutes, e⟩

theorem const_of_root [IsDomain Ω] {ι : Type} {u : MvPowerSeries ι Ω} (h : IsIntegral Ω u) : ∃ c, u = .C c := by
  refine ⟨u.constantCoeff, by_contra fun n => ?_⟩
  obtain ⟨r, ne, e⟩ := (h.sub (isIntegral_algebraMap (x := u.constantCoeff))).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 n))
  exact ne (by simpa [MvPowerSeries.algebraMap_apply] using _root_.map_dvd MvPowerSeries.constantCoeff e)

section
variable {R : ArtinLocalAlgebra κ}
variable (R) in
theorem exists_trunc (c : κ) (k : ℕ) : ∃ (R' : ArtinLocalAlgebra κ) (φ : R[X] →ₐ[κ] R'), Surjective φ ∧ (∀ f, R'.r (φ f) = R.r (f.eval (algebraMap κ R c))) ∧
    ∀ f, φ f = 0 → (X - C (algebraMap κ R c)) ^ k ∣ f := by
  have := IsNoetherianRing.of_finite κ R
  refine ⟨quo (R.r.comp ((aeval (R := R) (algebraMap κ R c)).restrictScalars κ)) (.span {(X - C (algebraMap κ R c)) ^ (k + 1)})
    (by simp [Ideal.span_le]) fun f z => ?_, Ideal.Quotient.mkₐ κ _, Ideal.Quotient.mk_surjective, fun _ => rfl,
    fun f z => (pow_dvd_pow _ k.le_succ).trans ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 z)⟩
  obtain ⟨m, z⟩ := (Form.nil_of_r (a := f.eval (algebraMap κ R c)) z).map C
  rw [← sub_add_cancel f (C (f.eval (algebraMap κ R c)))]
  exact add_mem ⟨k + 1, Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd X_sub_C_dvd_sub_C_eval _)⟩ ⟨m, z ▸ zero_mem _⟩

theorem near_root {P : κ[X]} (ne : P ≠ 0) (c u : κ) (M : ℕ) : ∃ k ≥ M, ∀ W : κ[X], W.eval c = u → (X - C c) ^ k ∣ P.comp W → (X - C c) ^ M ∣ W - C u := by
  obtain ⟨q, e, n⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne u
  generalize P.rootMultiplicity u = m at e
  refine ⟨M * (m + 1), Nat.le_mul_of_pos_right _ m.succ_pos, fun W h k => (IsIntegrallyClosed.pow_dvd_pow_iff m.succ_ne_zero).1 ?_⟩
  rw [e, mul_comp, pow_comp, sub_comp, X_comp, C_comp] at k
  rw [← pow_mul]
  exact ((prime_X_sub_C c).pow_dvd_of_dvd_mul_right _ (by simpa [dvd_iff_isRoot, h] using n) k).trans (pow_dvd_pow _ m.le_succ)

def Val (Φ : U →+* R[X]) (P : U[X]) (s t : U) (c u : κ) : Prop := ∀ (R' : ArtinLocalAlgebra κ) (φ : R[X] →ₐ[κ] R'), R'.r (φ X) = c →
  ∃ w, R'.r w = u ∧ φ (Φ s) = w * φ (Φ t) ∧ P.eval₂ (φ.toRingHom.comp Φ) w = 0

variable {Φ : U →+* R[X]} {P : U[X]} {s t : U} {c u c' u' : κ} (z : U →+* κ)

theorem Val.mem (h : Val Φ P s t c u) (mo : P.Monic) (e : ∀ a, (Φ a).map R.r.toRingHom = C (z a)) :
    (Φ s - C (algebraMap κ R u) * Φ t).map (Ideal.Quotient.mk (RingHom.ker R.r * (Φ t).contentIdeal)) = 0 := by
  set π := Ideal.Quotient.mk (RingHom.ker R.r * (Φ t).contentIdeal)
  by_contra n
  obtain ⟨M, n⟩ := finiteMultiplicity_X_sub_C (π (algebraMap κ R c)) n
  generalize M + 1 = M at n
  obtain ⟨k, le, hk⟩ := near_root (mo.map z).ne_zero c u M
  obtain ⟨R', φ, su, r, ker⟩ := exists_trunc R c k
  obtain ⟨W, rW, q, root⟩ := su.exists.1 (h R' φ (by simp [r]))
  have dv := _root_.map_dvd (mapRingHom R.r.toRingHom) (ker _ ((hom_eval₂ P Φ φ.toRingHom W).trans root))
  rw [hom_eval₂, show (mapRingHom R.r.toRingHom).comp Φ = C.comp z from RingHom.ext e, ← eval₂_map] at dv
  obtain ⟨V, hV⟩ := hk (W.map R.r.toRingHom) (by simpa [← rW, r, eval_map] using eval₂_at_apply (p := W) R.r.toRingHom (algebraMap κ R c))
    (by simpa [Polynomial.comp] using dv)
  obtain ⟨V, rfl⟩ := map_surjective R.r.toRingHom (fun c => ⟨_, R.r.commutes c⟩) V
  obtain ⟨Y, hY⟩ := (pow_dvd_pow _ le).trans (ker (Φ s - W * Φ t) (by simp [q]))
  have k {B : Type} [CommRing B] (f : R →+* B) (p : R[X]) : p.map f = 0 ↔ p.contentIdeal ≤ RingHom.ker f := by
    rw [← contentIdeal_eq_bot_iff, contentIdeal_map_eq_map_contentIdeal, Ideal.map_eq_bot_iff_le_ker]
  have := (k π ((W - C (algebraMap κ R u) - (X - C (algebraMap κ R c)) ^ M * V) * Φ t)).2 ((contentIdeal_mul_le_mul_contentIdeal ..).trans
    ((Ideal.mul_mono_left ((k R.r.toRingHom _).1 (by simpa [sub_eq_zero] using hV))).trans Ideal.mk_ker.ge))
  refine n ⟨(Y + V * Φ t).map π, ?_⟩
  replace hY := congrArg (Polynomial.map π) hY
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C] at hY this ⊢
  linear_combination hY + this

theorem Val.eq (h : Val Φ P s t c u) (h' : Val Φ P s t c' u') (mo : P.Monic) (e : ∀ a, (Φ a).map R.r.toRingHom = C (z a)) (ne : Φ t ≠ 0) : u = u' := by
  by_contra n
  refine ne ((contentIdeal_eq_bot_iff _).1 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (contentIdeal_FG _) ?_ ((ker_r R.r).trans_le (maximalIdeal_le_jacobson _))))
  have a := h.mem z mo e
  have b := h'.mem z mo e
  set π := Ideal.Quotient.mk (RingHom.ker R.r * (Φ t).contentIdeal)
  have : (Φ t).map π = 0 := ((((sub_ne_zero.2 n).isUnit.map (algebraMap κ R)).map π).map C).mul_right_eq_zero.1 <| by
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, RingHom.map_sub] at a b ⊢
    linear_combination b - a
  rwa [← contentIdeal_eq_bot_iff, contentIdeal_map_eq_map_contentIdeal, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at this

theorem map_r {B : ArtinLocalAlgebra κ} (i : B →ₐ[κ] R[X]) (b) : (i b).map R.r.toRingHom = C (B.r b) := by
  simpa [sub_eq_zero] using (((Form.nil_of_r (a := b - algebraMap κ B (B.r b)) (by simp)).map i).map (mapRingHom R.r.toRingHom)).eq_zero
end

theorem exists_sub {R : ArtinLocalAlgebra E.κ} {σ : Type} {a : σ → R[X]} (fg : (Submodule.span E.Λ (.range a)).FG) (h : ∀ i, ∃ c, C c = (a i).map R.r.toRingHom) :
    ∃ (B : ArtinLocalAlgebra E.κ) (i : B →ₐ[E.κ] R[X]), Injective i ∧ (∀ r, ∃ b, i b = C r) ∧ ∀ k, ∃ b, i b = a k := by
  let Z : Subalgebra E.κ R[X] := .comap (mapAlgHom R.r) ⊥
  let r := R.r.comp ((aeval (R := R) (0 : R)).restrictScalars E.κ)
  have nil {f} (m : f ∈ Z) : IsNilpotent (f - algebraMap _ _ (r f)) := by
    obtain ⟨c, e⟩ := m
    have e (k) : R.r (f.coeff k) = (C c).coeff k := (coeff_map R.r.toRingHom k).symm.trans (congrArg (coeff · k) e.symm)
    exact Polynomial.isNilpotent_iff.2 fun k => Form.nil_of_r (by cases k <;> simp [r, ← coeff_zero_eq_eval_zero, e])
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra E.κ R).FG)
  have sZ : (s : Set R[X]) ∪ C '' (t : Set R) ⊆ Z := Set.union_subset (sub.trans (Set.range_subset_iff.2 h))
    (Set.image_subset_iff.2 fun x _ => ⟨R.r x, (map_C R.r.toRingHom).symm⟩)
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := E.κ) (s.finite_toSet.union (t.finite_toSet.image C)) fun x m => by
    obtain ⟨n, z⟩ := nil (sZ m)
    simpa only [sub_add_cancel] using (IsIntegral.of_pow (R := E.κ) (x := x - algebraMap _ _ (r x)) n.succ_pos
      (by rw [pow_succ, z, zero_mul]; exact isIntegral_zero)).add (isIntegral_algebraMap (x := r x))
  have le := Algebra.adjoin_le sZ
  have ge := Set.union_subset_iff.1 (Algebra.subset_adjoin (R := E.κ) (s := (s : Set R[X]) ∪ C '' (t : Set R)))
  generalize Algebra.adjoin E.κ ((s : Set R[X]) ∪ C '' (t : Set R)) = B at *
  exact ⟨Form.artinianLocalOf B (r.comp B.val) fun b => (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1 (nil (le b.2)), B.val, Subtype.val_injective,
    fun x => ⟨⟨C x, Algebra.adjoin_le (S := B.comap CAlgHom) (fun y m => ge.2 ⟨y, m, rfl⟩) (ht.ge (x := x) trivial)⟩, rfl⟩,
    fun k => ⟨⟨a k, (Submodule.span_le (p := B.toSubmodule.restrictScalars E.Λ)).2 ge.1 (e.le (Submodule.subset_span ⟨k, rfl⟩))⟩, rfl⟩⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.LineJets
