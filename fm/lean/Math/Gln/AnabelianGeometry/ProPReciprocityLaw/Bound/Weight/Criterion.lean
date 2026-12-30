import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Presentation

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound

variable {σ ι R S : Type} [CommRing R] [CommRing S] {t : σ → R} {H H' : ℕ} {α : R}

namespace Weight

theorem comp_eval₂Hom_int (f : R →+* S) (t : σ → R) :
    f.comp (eval₂Hom (Int.castRingHom R) t) = eval₂Hom (Int.castRingHom S) (f ∘ t) :=
  ringHom_ext' (Subsingleton.elim _ _) (by simp)

theorem eval₂Hom_comp_X (f : MvPolynomial σ ℤ →+* R) : eval₂Hom (Int.castRingHom R) (f ∘ X) = f :=
  ringHom_ext' (Subsingleton.elim _ _) (by simp)

theorem map_eval₂_int (f : R →+* S) (P : Polynomial (MvPolynomial σ ℤ)) :
    f (P.eval₂ (eval₂Hom (Int.castRingHom R) t) α) =
      P.eval₂ (eval₂Hom (Int.castRingHom S) (f ∘ t)) (f α) := by
  rw [Polynomial.hom_eval₂, comp_eval₂Hom_int]

theorem exists_comp_eq {F : Type} [IsDomain S] [Field F] [IsAlgClosed F] {i : R →+* S}
    (hi : Function.Injective i) (hint : i.IsIntegral) (f : R →+* F) :
    ∃ g : S →+* F, g.comp i = f := by
  algebraize [i]
  have := RingHom.ker_isPrime f
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S)
    (RingHom.ker f) (((RingHom.injective_iff_ker_eq_bot _).1 hi).le.trans bot_le)
  have : Q.LiesOver (RingHom.ker f) := ⟨e.symm⟩
  let := f.kerLift.toAlgebra
  have : FaithfulSMul (R ⧸ RingHom.ker f) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 f.kerLift_injective
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let g : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker f] F := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q),
    RingHom.ext fun x => g.commutes (Ideal.Quotient.mk _ x)⟩

theorem exists_absoluteIntegralClosure (R : Type) [CommRing R] [IsDomain R] :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (i : R →+* B),
      Function.Injective i ∧ i.IsIntegral ∧ ∀ P : Polynomial B, P.Monic → P.Splits := by
  let F := AlgebraicClosure (FractionRing R)
  have hF : Function.Injective (algebraMap R F) :=
    (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)
  refine ⟨integralClosure R F, inferInstance, inferInstance, algebraMap _ _,
    fun x y e => hF (congrArg Subtype.val e), integralClosure.isIntegral, fun P hP => ?_⟩
  refine .of_splits_map_of_injective (i := algebraMap _ F) Subtype.val_injective
    (IsAlgClosed.splits _) fun z hz => ?_
  have : IsIntegral (integralClosure R F) z := ⟨P, hP, (Polynomial.mem_aroots'.1 hz).2⟩
  exact ⟨⟨z, isIntegral_trans z this⟩, rfl⟩

theorem exists_root_of_splits [IsDomain R] [IsDomain S] {P : Polynomial R} (hP : P.Monic)
    (hs : P.Splits) (f : R →+* S) {z : S} (hz : P.eval₂ f z = 0) :
    ∃ x, P.eval x = 0 ∧ f x = z := by
  have h0 := (hP.map f).ne_zero
  rw [← Polynomial.eval_map, ← Polynomial.IsRoot, ← Polynomial.mem_roots h0,
    hs.roots_map_of_ne_zero h0, Multiset.mem_map] at hz
  exact hz.imp fun x hx => ⟨Polynomial.isRoot_of_mem_roots hx.1, hx.2⟩

end Weight

open Weight

variable [Fintype σ]

theorem HasWeight.map (hα : HasWeight t H α) (f : R →+* S) : HasWeight (f ∘ t) H (f α) :=
  hα.imp fun P h => ⟨h.1, by rw [← map_eval₂_int, h.2.1, map_zero], h.2.2⟩

theorem HasWeight.of_map {f : R →+* S} (hf : Function.Injective f)
    (hα : HasWeight (f ∘ t) H (f α)) : HasWeight t H α :=
  hα.imp fun P h => ⟨h.1, hf (by rw [map_eval₂_int, h.2.1, map_zero]), h.2.2⟩

theorem HasWeight.mono (hα : HasWeight t H α) (h : H ≤ H') : HasWeight t H' α :=
  hα.imp fun _ hP => ⟨hP.1, hP.2.1, fun u z hz =>
    (hP.2.2 u z hz).trans (pow_le_pow_right₀ (by linarith [norm_nonneg u]) h)⟩

theorem HasWeight.isIntegralElem (hα : HasWeight t H α) :
    (eval₂Hom (Int.castRingHom R) t).IsIntegralElem α :=
  hα.imp fun _ h => ⟨h.1, h.2.1⟩

theorem HasWeight.norm_map_le (hα : HasWeight t H α) (φ : R →+* ℂ) :
    ‖φ α‖ ≤ (2 + ‖φ ∘ t‖) ^ H :=
  (hα.map φ).elim fun _ h => h.2.2 _ _ h.2.1

theorem hasWeight_of_norm_map_le [IsDomain R]
    (ht : Function.Injective (eval₂Hom (Int.castRingHom R) t))
    (hR : (eval₂Hom (Int.castRingHom R) t).IsIntegral)
    (hα : ∀ φ : R →+* ℂ, ‖φ α‖ ≤ (2 + ‖φ ∘ t‖) ^ H) : HasWeight t H α := by
  let := (eval₂Hom (Int.castRingHom R) t).toAlgebra
  have : FaithfulSMul (MvPolynomial σ ℤ) R := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have h0 : (minpoly (MvPolynomial σ ℤ) α).eval₂ (eval₂Hom (Int.castRingHom R) t) α = 0 :=
    minpoly.aeval _ α
  refine ⟨_, minpoly.monic (hR α), h0, fun u z hz => ?_⟩
  have hi : Function.Injective (AdjoinRoot.lift _ α h0) := by
    refine (injective_iff_map_eq_zero _).2 (AdjoinRoot.mk_surjective.forall.2 fun Q hQ => ?_)
    exact AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd (hR α) hQ)
  obtain ⟨φ, e⟩ := exists_comp_eq hi
    (.tower_top (AdjoinRoot.of _) _ (by rwa [AdjoinRoot.lift_comp_of])) (AdjoinRoot.lift _ z hz)
  have h1 : φ α = z := by simpa using RingHom.congr_fun e (AdjoinRoot.root _)
  have h2 : φ ∘ t = u := funext fun i => by simpa using RingHom.congr_fun e (AdjoinRoot.of _ (X i))
  exact h1 ▸ h2 ▸ hα φ

theorem hasWeight_of_forall_field
    (hα : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : R →+* F), HasWeight (f ∘ t) H (f α)) :
    HasWeight t H α := by
  let M : Submonoid R :=
    { carrier := {x | ∃ P : Polynomial (MvPolynomial σ ℤ), P.Monic ∧
        P.eval₂ (eval₂Hom (Int.castRingHom R) t) α = x ∧ ∀ (u : σ → ℂ) (z : ℂ),
        P.eval₂ (eval₂Hom (Int.castRingHom ℂ) u) z = 0 → ‖z‖ ≤ (2 + ‖u‖) ^ H}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨P, hP, rfl, hPb⟩ ⟨Q, hQ, rfl, hQb⟩
        refine ⟨P * Q, hP.mul hQ, Polynomial.eval₂_mul _ _, fun u z hz => ?_⟩
        rw [Polynomial.eval₂_mul, mul_eq_zero] at hz
        exact hz.elim (hPb u z) (hQb u z) }
  by_contra h
  obtain ⟨I, hI, -, hM⟩ := Ideal.exists_le_prime_disjoint ⊥ M (Set.disjoint_singleton_left.2 h)
  obtain ⟨P, hP, e, hb⟩ := hα (AlgebraicClosure I.ResidueField)
    ((algebraMap I.ResidueField _).comp (algebraMap R _))
  rw [← map_eval₂_int, RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero] at e
  exact Set.disjoint_left.1 hM e ⟨P, hP, rfl, hb⟩

theorem hasWeight_of_root {y : ι → R} {w : ι → ℕ} (hy : ∀ i, HasWeight t (w i) (y i))
    {P : Polynomial (MvPolynomial ι ℤ)} (hP : P.Monic)
    (hα : P.eval₂ (eval₂Hom (Int.castRingHom R) y) α = 0)
    (hb : ∀ r : ℝ, 2 ≤ r → ∀ u : ι → ℂ, (∀ i, ‖u i‖ ≤ r ^ w i) →
      ∀ z, P.eval₂ (eval₂Hom (Int.castRingHom ℂ) u) z = 0 → ‖z‖ ≤ r ^ H) : HasWeight t H α := by
  refine hasWeight_of_forall_field fun F _ _ f => ?_
  obtain ⟨B, _, _, j, hj, hint, hs⟩ := exists_absoluteIntegralClosure (MvPolynomial σ ℤ)
  obtain ⟨π, e⟩ := exists_comp_eq hj hint (eval₂Hom (Int.castRingHom F) (f ∘ t))
  have hlift : ∀ i, ∃ x, HasWeight (j ∘ X) (w i) x ∧ π x = f (y i) := fun i => by
    obtain ⟨Q, hQ, h0, hQb⟩ := (hy i).map f
    rw [← e, ← Polynomial.eval₂_map] at h0
    obtain ⟨x, hx, hπ⟩ := exists_root_of_splits (hQ.map j) (hs _ (hQ.map j)) π h0
    exact ⟨x, ⟨Q, hQ, by rwa [eval₂Hom_comp_X, ← Polynomial.eval_map], hQb⟩, hπ⟩
  choose x hx hπ using hlift
  have hP' := hP.map (eval₂Hom (Int.castRingHom B) x)
  obtain ⟨β, hβ, hβα⟩ := exists_root_of_splits hP' (hs _ hP') π (z := f α) (by
    rw [Polynomial.eval₂_map, comp_eval₂Hom_int, show π ∘ x = f ∘ y from funext hπ,
      ← map_eval₂_int, hα, map_zero])
  have ht : π ∘ j ∘ X = f ∘ t := funext fun i => by simpa using RingHom.congr_fun e (X i)
  rw [← hβα, ← ht]
  refine (hasWeight_of_norm_map_le (by rwa [eval₂Hom_comp_X]) (by rwa [eval₂Hom_comp_X])
    fun φ => ?_).map π
  refine hb _ (by simp) (φ ∘ x) (fun i => (hx i).norm_map_le φ) _ ?_
  rw [← map_eval₂_int, ← Polynomial.eval_map, hβ, map_zero]

theorem hasWeight_aeval_of_norm_le {y : ι → R} {w : ι → ℕ} (hy : ∀ i, HasWeight t (w i) (y i))
    (P : MvPolynomial ι ℤ)
    (hb : ∀ r : ℝ, 2 ≤ r → ∀ u : ι → ℂ, (∀ i, ‖u i‖ ≤ r ^ w i) → ‖aeval u P‖ ≤ r ^ H) :
    HasWeight t H (aeval y P) := by
  refine hasWeight_of_root hy (Polynomial.monic_X_sub_C P) (by simp [aeval_def])
    fun r hr u hu z hz => ?_
  obtain rfl : z = aeval u P := by simpa [sub_eq_zero, aeval_def] using hz
  exact hb r hr u hu

end MainClauses.AnabelianReciprocity.ProP.Bound
