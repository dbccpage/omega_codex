import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponentExistence

open scoped nonZeroDivisors

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem t1_pres (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {n : ℕ}
    (v : Fin n → Ω) (t : Ω) (htF : t ∈ IntermediateField.adjoin k (Set.range v))
    (htr : Transcendental k t)
    (halg : ∀ j, ∃ R : Polynomial (Polynomial k), R ≠ 0 ∧
      (R.map (Polynomial.aeval (R := k) t).toRingHom).eval (v j) = 0) :
    ∃ (_ : Algebra (RatFunc k) (IntermediateField.adjoin k (Set.range v)))
      (_ : IsScalarTower k (RatFunc k) (IntermediateField.adjoin k (Set.range v)))
      (_ : FiniteDimensional (RatFunc k) (IntermediateField.adjoin k (Set.range v))),
      ((algebraMap (RatFunc k) (IntermediateField.adjoin k (Set.range v)) RatFunc.X : Ω) = t) := by
  classical
  set F := IntermediateField.adjoin k (Set.range v) with hF
  have hvF : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  set tb : F := ⟨t, htF⟩ with htb
  have htrF : Transcendental k tb := by
    rintro ⟨p, hp, h0⟩
    apply htr
    refine ⟨p, hp, ?_⟩
    have e := congrArg F.val h0
    rwa [map_zero, ← Polynomial.aeval_algHom_apply] at e
  let φ0 : Polynomial k →ₐ[k] F := Polynomial.aeval tb
  have hφ0 : (Polynomial k)⁰ ≤ F⁰.comap φ0 := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact htrF ⟨p, nonZeroDivisors.ne_zero hp, h0⟩
  let φ : RatFunc k →ₐ[k] F := RatFunc.liftAlgHom φ0 hφ0
  letI : Algebra (RatFunc k) F := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have hφp : ∀ p : Polynomial k, algebraMap (RatFunc k) F (algebraMap _ _ p) = φ0 p := by
    intro p
    show φ (algebraMap _ _ p) = φ0 p
    have e := RatFunc.liftAlgHom_apply_div φ0 hφ0 p 1
    rw [map_one, div_one, map_one, div_one] at e
    exact e
  have hφX : algebraMap (RatFunc k) F RatFunc.X = tb := by
    rw [← RatFunc.algebraMap_X, hφp]
    simp [φ0]
  have hint : ∀ j, IsIntegral (RatFunc k) (⟨v j, hvF j⟩ : F) := by
    intro j
    obtain ⟨R, hR0, hR⟩ := halg j
    let ψ : Polynomial k →+* RatFunc k := algebraMap (Polynomial k) (RatFunc k)
    have hψ : Function.Injective ψ := IsFractionRing.injective (Polynomial k) (RatFunc k)
    refine IsAlgebraic.isIntegral ⟨R.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hR0, ?_⟩
    apply F.val.injective
    have key : (F.val : F →+* Ω).comp ((algebraMap (RatFunc k) F).comp ψ) =
        (Polynomial.aeval (R := k) t).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.coe_comp, Function.comp_apply, ψ]
        rw [hφp]
        simp only [φ0, Polynomial.aeval_C]
        rw [show (F.val : F →+* Ω) (algebraMap k F a) = algebraMap k Ω a from F.val.commutes _]
        simp
      · simp only [RingHom.coe_comp, Function.comp_apply, ψ]
        rw [RatFunc.algebraMap_X, hφX]
        simp [tb]
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    erw [key]
    rw [Polynomial.eval_map] at hR
    exact hR
  obtain ⟨S, hS⟩ : ∃ S : IntermediateField (RatFunc k) F,
      S = IntermediateField.adjoin (RatFunc k) (Set.range (fun j => (⟨v j, hvF j⟩ : F))) :=
    ⟨_, rfl⟩
  have hvS : ∀ j, (⟨v j, hvF j⟩ : F) ∈ S := fun j => by
    rw [hS]; exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have hle : F ≤ (S.restrictScalars k).map F.val := by
    show IntermediateField.adjoin k (Set.range v) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact (IntermediateField.mem_map _).mpr ⟨⟨v j, hvF j⟩, hvS j, rfl⟩
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).mp (hle z.2)
    have hwz' : w = z := Subtype.ext hwz
    subst hwz'
    exact hw
  have hfdS : FiniteDimensional (RatFunc k) S := by
    rw [hS]
    exact IntermediateField.finiteDimensional_adjoin (fun _ hz => by
      obtain ⟨j, rfl⟩ := hz
      exact hint j)
  have hfdT : FiniteDimensional (RatFunc k) (⊤ : IntermediateField (RatFunc k) F) := by
    rw [← htop]; exact hfdS
  have hfd : FiniteDimensional (RatFunc k) F :=
    (IntermediateField.topEquiv (F := RatFunc k) (E := F)).toLinearEquiv.finiteDimensional
  exact ⟨inferInstance, inferInstance, hfd, by rw [hφX]⟩

theorem t1_alg_theta {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
    {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0)
    (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l))
    (y : Y) (j : Fin (d + 1)) :
    ∃ R : Polynomial (Polynomial k0), R ≠ 0 ∧
      (R.map (Polynomial.aeval (R := k0) (algebraMap HH Ω (extensionVar K d HH a))).toRingHom).eval
        (algebraMap HH Ω (u y j)) = 0 := by
  classical
  obtain ⟨p, hp0, hp⟩ := gaussCompletionMoments_lemma3 hK D' u M x (isMomentData_of_isHyperplaneMomentData h) y j
  set A := MvPolynomial (Fin (d + 1)) K
  set Q := IsLocalization.integerNormalization (nonZeroDivisors A) p with hQ
  have hQ0 : Q ≠ 0 := fun e => hp0 ((IsFractionRing.integerNormalization_eq_zero_iff).mp e)
  obtain ⟨b, _, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) p
  let ev : A →+* Polynomial k0 := MvPolynomial.eval₂Hom (Polynomial.C.comp c)
    (fun l => if l = a then Polynomial.X else Polynomial.C (th l))
  let ta := algebraMap HH Ω (extensionVar K d HH a)
  have key : (Polynomial.aeval (R := k0) ta).toRingHom.comp ev =
      (algebraMap HH Ω).comp ((ratFuncToExtension K d HH).comp (algebraMap A (MvRationalFunctionField K d))) := by
    apply MvPolynomial.ringHom_ext
    · intro c0
      simp only [ev, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        Polynomial.aeval_C]
      rw [hc]
      congr 1
    · intro l
      simp only [ev, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      by_cases hl : l = a
      · subst hl
        rw [if_pos rfl, Polynomial.aeval_X]
        rfl
      · rw [if_neg hl, Polynomial.aeval_C, hth l hl]
        rfl
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    have e := congrArg (Polynomial.aeval (R := k0) ta).toRingHom hP
    rw [map_zero, ← RingHom.comp_apply, key] at e
    simp only [RingHom.comp_apply, ratFuncToExtension, map_eq_zero_iff _ (algebraMap HH Ω).injective,
      map_eq_zero_iff _ (algebraMap (GaussCompletion K d) HH).injective,
      map_eq_zero_iff _ (toGaussCompletion K d).injective] at e
    exact (IsFractionRing.to_map_eq_zero_iff).mp e
  refine ⟨Q.map ev, (Polynomial.map_ne_zero_iff hev).mpr hQ0, ?_⟩
  rw [Polynomial.map_map]
  erw [key]
  rw [← Polynomial.map_map, ← Polynomial.map_map, hb, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_mul, hp, mul_zero, map_zero]

theorem t1_theta_pres {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) {d : ℕ} {HH : Type} [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH] [IsGalois (GaussCompletion K d) HH]
    {D' : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
    {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
    (h : isHyperplaneMomentData K d HH D' u M x) (Ω : Type) [Field Ω] [Algebra HH Ω]
    (k0 : Type) [Field k0] [Algebra k0 Ω] (a : Fin (d + 1)) (c : K →+* k0)
    (hc : ∀ c0, algebraMap k0 Ω (c c0) = algebraMap HH Ω (extensionConstHom K d HH c0))
    (th : Fin (d + 1) → k0)
    (hth : ∀ l, l ≠ a → algebraMap k0 Ω (th l) = algebraMap HH Ω (extensionVar K d HH l))
    (htr : Transcendental k0 (algebraMap HH Ω (extensionVar K d HH a))) (y : Y) :
    ∃ (_ : Algebra (RatFunc k0)
        (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))))
      (_ : IsScalarTower k0 (RatFunc k0)
        (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))))
      (_ : FiniteDimensional (RatFunc k0)
        (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j))))),
      ((algebraMap (RatFunc k0)
        (IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))) RatFunc.X : Ω) =
        algebraMap HH Ω (extensionVar K d HH a)) := by
  classical
  set F := IntermediateField.adjoin k0 (Set.range (fun j => algebraMap HH Ω (u y j)))
  have hvF : ∀ j, algebraMap HH Ω (u y j) ∈ F :=
    fun j => IntermediateField.subset_adjoin k0 _ ⟨j, rfl⟩
  have hua : algebraMap HH Ω (u y a) ≠ 0 := (map_ne_zero _).mpr (h.2.2.2.1 y a)
  have hθ := congrArg (algebraMap HH Ω) (h.2.2.2.2.2.2.2.2.2.2 y)
  rw [map_sum, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hθ
  have heq : algebraMap HH Ω (extensionVar K d HH a) =
      -(∑ l ∈ Finset.univ.erase a, algebraMap k0 Ω (th l) * algebraMap HH Ω (u y l)) /
        algebraMap HH Ω (u y a) := by
    rw [eq_div_iff hua]
    have e : ∑ l ∈ Finset.univ.erase a, algebraMap k0 Ω (th l) * algebraMap HH Ω (u y l) =
        ∑ l ∈ Finset.univ.erase a, algebraMap HH Ω (extensionVar K d HH l * u y l) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hth l (Finset.ne_of_mem_erase hl), map_mul]
    rw [e, map_mul] at *
    linear_combination hθ
  have htF : algebraMap HH Ω (extensionVar K d HH a) ∈ F := by
    rw [heq]
    refine div_mem (neg_mem (sum_mem fun l _ => mul_mem (F.algebraMap_mem _) (hvF l))) (hvF a)
  exact t1_pres k0 Ω (fun j => algebraMap HH Ω (u y j)) _ htF htr
    (fun j => t1_alg_theta hK h Ω k0 a c hc th hth y j)

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
