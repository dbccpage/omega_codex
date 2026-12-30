import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.LocalResidueStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂


theorem derivation_coord_eq_derivation_zero_mul_coord {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ} {HH : Type}
    [Field HH] [Algebra (GaussCompletion K d) HH] {D' : Fin (d + 1) → Derivation ℤ HH HH}
    {Y : Type} [Fintype Y] {u : Y → Fin (d + 1) → HH} {M : Y → HH}
    {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K} (h : isHyperplaneMomentData K d HH D' u M x)
    (y : Y) (b i : Fin (d + 1)) : D' i (u y b) = D' 0 (u y b) * u y i := by
  have e := h.2.2.2.2.2.2.2.1 y i b 0
  rwa [h.2.2.1 y, mul_one] at e

theorem formCoeffMemFunctionField_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (y : Y) (b i : Fin (d + 1)) (hi : D' i (u y b) ≠ 0) (w : Fin (d + 1) → K) :
    M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i / D' i (u y b) ∈ pointFunctionField K HH (u y) := by
  have hd := derivation_coord_eq_derivation_zero_mul_coord h y b i
  have hk : D' 0 (u y b) ≠ 0 := fun e => hi (by rw [hd, e, zero_mul])
  have hui : u y i ≠ 0 := h.2.2.2.1 y i
  have hmem : M y / D' 0 (u y b) ∈ pointFunctionField K HH (u y) := by
    have e : M y / D' 0 (u y b) ∈ (pointFunctionField K HH (u y)).toSubfield := by
      rw [curveAndResidues_lemma3 hKH]
      exact weight_div_deriv_mem_pointCoordSubfield hK h y b hk
    exact e
  have hP : (∑ j, algebraMap K HH (w j) * u y j) ∈ pointFunctionField K HH (u y) :=
    IntermediateField.sum_mem _ fun j _ =>
      IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)
  have e : M y * (∑ j, algebraMap K HH (w j) * u y j) * u y i / D' i (u y b) =
      M y / D' 0 (u y b) * (∑ j, algebraMap K HH (w j) * u y j) := by
    rw [hd]; field_simp
  rw [e]
  exact IntermediateField.mul_mem _ hmem hP

section Over

variable {k : Type} [Field k] [CharZero k] {G : Type} [Field G] [Algebra k G]
  [Algebra (RatFunc k) G] [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G]

theorem geo_fin_small
    (hfin : ∀ p : Polynomial k, p.Monic → Irreducible p →
      {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOver V p}.Finite)
    (hinf : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOverInfty V}.Finite)
    (s : G) (hs : s ≠ 0) :
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | V.1.valuation s < 1}.Finite := by
  classical
  have hint : IsIntegral (RatFunc k) s := Algebra.IsIntegral.isIntegral s
  set P := minpoly (RatFunc k) s with hP
  have hP0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hs
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial k)) P with hQ
  obtain ⟨D, hDm, hD'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial k)) P
  have hD : ∀ i, algebraMap (Polynomial k) (RatFunc k) (Q.coeff i) =
      algebraMap (Polynomial k) (RatFunc k) D * P.coeff i := by
    intro i
    have e := congrArg (fun p => Polynomial.coeff p i) hD'
    simp only [Polynomial.coeff_map, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.coeff_C_mul] at e
    exact e
  set φ : Polynomial k →+* G :=
    (algebraMap (RatFunc k) G).comp (algebraMap (Polynomial k) (RatFunc k)) with hφ
  have hD0 : algebraMap (Polynomial k) (RatFunc k) D ≠ 0 := by
    intro e
    have := nonZeroDivisors.ne_zero hDm
    exact this (IsFractionRing.injective (Polynomial k) (RatFunc k) (by rw [e, map_zero]))
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro e
    have h1 := hD 0
    rw [e, map_zero] at h1
    exact mul_ne_zero hD0 hP0 h1.symm
  set N := P.natDegree with hN
  have hsum : ∑ i ∈ Finset.range (N + 1), φ (Q.coeff i) * s ^ i = 0 := by
    have e1 : ∀ i, φ (Q.coeff i) = algebraMap (RatFunc k) G
        (algebraMap (Polynomial k) (RatFunc k) D) *
          algebraMap (RatFunc k) G (P.coeff i) := by
      intro i
      simp only [hφ, RingHom.comp_apply, hD i, map_mul]
    simp only [e1, mul_assoc, ← Finset.mul_sum]
    have e2 : Polynomial.aeval s P = 0 := minpoly.aeval _ _
    rw [Polynomial.aeval_eq_sum_range] at e2
    simp only [Algebra.smul_def] at e2
    rw [e2, mul_zero]
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsum
  set T := ∑ i ∈ Finset.range N, φ (Q.coeff (i + 1)) * s ^ i with hT
  have hQs : φ (Q.coeff 0) = -(s * T) := by
    rw [hT, Finset.mul_sum]
    have e : ∑ i ∈ Finset.range N, φ (Q.coeff (i + 1)) * s ^ (i + 1) =
        ∑ i ∈ Finset.range N, s * (φ (Q.coeff (i + 1)) * s ^ i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [← e]
    linear_combination hsum
  set S := (UniqueFactorizationMonoid.normalizedFactors (Q.coeff 0)).toFinset with hS
  have hSm : ∀ p ∈ S, p.Monic ∧ Irreducible p := by
    intro p hp
    rw [hS, Multiset.mem_toFinset] at hp
    refine ⟨?_, UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp⟩
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor p hp]
    exact Polynomial.monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hp)
  have norms_le_uniformBound : ({V | AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOverInfty V} ∪
      ⋃ p ∈ S, {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOver V p}).Finite :=
    hinf.union (S.finite_toSet.biUnion fun p hp => hfin p (hSm p hp).1 (hSm p hp).2)
  refine norms_le_uniformBound.subset fun V hV => ?_
  simp only [Set.mem_ofPred_eq] at hV
  by_cases hVi : AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOverInfty V
  · exact Or.inl hVi
  right
  have hTV : T ∈ V.1 := by
    rw [hT]
    exact V.1.toSubring.sum_mem fun i _ =>
      mul_mem (AbsoluteGrothendieck.ResiduesAndForms.C.Res.mem_of_not_liesOverInfty V hVi _) (pow_mem
        ((V.1.valuation_le_one_iff _).mp hV.le) _)
  have hlt : V.1.valuation (φ (Q.coeff 0)) < 1 := by
    rw [hQs, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).mpr hTV)) hV
  obtain ⟨p, hpm, hpi, hpV⟩ := AbsoluteGrothendieck.ResiduesAndForms.C.Res.places_exists_lt V hVi
  have hdvd : p ∣ Q.coeff 0 := (AbsoluteGrothendieck.ResiduesAndForms.C.Res.places_lt_iff_dvd V hpi hpV hVi _).mp hlt
  obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ0 hpi hdvd
  have hqm : q.Monic := by
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)
  have hpq' : p = q := Polynomial.eq_of_monic_of_associated hpm hqm hpq
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨p, by rw [hS, Multiset.mem_toFinset, hpq']; exact hq, hpV⟩

end Over

theorem geo_over_finite_of (k : Type) [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω]
    {n : ℕ} (v : Fin n → Ω) (hv : ∀ j, v j ≠ 0) (l : Fin n) (hl : v l = 1)
    (b : Fin n) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω)
    (hι : presentsGeometricComponent k v b G ι) (q : Fin n → k) (a : Fin n)
    (hfin : ∀ p : Polynomial k, p.Monic → Irreducible p →
      {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOver V p}.Finite)
    (hinf : {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | AbsoluteGrothendieck.ResiduesAndForms.C.Res.LiesOverInfty V}.Finite) :
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | placeLiesOver v G ι q a V}.Finite := by
  classical
  have hrange : ∀ j, ∃ t : G, ι t = v j / v a := by
    intro j
    have hm : v j / v a ∈ (IntermediateField.adjoin k (Set.range v) : Set Ω) :=
      IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
        (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)
    rw [← hι.1] at hm
    exact hm
  obtain ⟨tb, htb⟩ := hrange b
  obtain ⟨tl, htl⟩ := hrange l
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have key : tb - algebraMap k G (q b / q a) ≠ 0 ∨ tl - algebraMap k G (q l / q a) ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not, sub_eq_zero, sub_eq_zero] at hc
    obtain ⟨h1, h2⟩ := hc
    have hx : ι (algebraMap (RatFunc k) G RatFunc.X) =
        ι (algebraMap k G (q b / q a / (q l / q a))) := by
      rw [hι.2, map_div₀ (algebraMap k G), map_div₀ ι, ← h1, ← h2, htb, htl, hl]
      field_simp [hv a]
    have hx2 := hinj hx
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) G] at hx2
    have hx3 := (algebraMap (RatFunc k) G).injective hx2
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X] at hx3
    exact Polynomial.X_ne_C _ (IsFractionRing.injective _ _ hx3)
  have hsub : ∀ (j : Fin n) (t : G), ι t = v j / v a →
      {V | placeLiesOver v G ι q a V} ⊆
        {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | V.1.valuation (t - algebraMap k G (q j / q a)) < 1} :=
    fun j t ht V hV => (hV j t ht).2
  rcases key with h | h
  · exact (geo_fin_small hfin hinf _ h).subset (hsub b tb htb)
  · exact (geo_fin_small hfin hinf _ h).subset (hsub l tl htl)

theorem geo_eval_mem {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (v : Fin n → Ω)
    (P : MvPolynomial (Fin n) k) :
    eval₂ (algebraMap k Ω) v P ∈ IntermediateField.adjoin k (Set.range v) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [eval₂_add]; exact IntermediateField.add_mem _ hp hq
  | mul_X p j hp =>
    rw [eval₂_mul, eval₂_X]
    exact IntermediateField.mul_mem _ hp (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem geo_map_mem {K HH Ω k : Type} [Field K] [Field HH] [Field Ω] [Field k] [Algebra K HH]
    [Algebra K Ω] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (f : HH →+* Ω)
    (hKΩ : ∀ c : K, algebraMap K Ω c = f (algebraMap K HH c)) {n : ℕ} (u : Fin n → HH)
    (z : HH) (hz : z ∈ pointFunctionField K HH u) :
    f z ∈ IntermediateField.adjoin k (Set.range (fun j => f (u j))) := by
  have hz' : z ∈ (pointFunctionField K HH u).toSubfield := hz
  rw [IntermediateField.adjoin_toSubfield] at hz'
  have hle : Subfield.closure (Set.range (algebraMap K HH) ∪ Set.range u) ≤
      Subfield.comap f (IntermediateField.adjoin k (Set.range (fun j => f (u j)))).toSubfield := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · show f (algebraMap K HH c) ∈ IntermediateField.adjoin k _
      rw [← hKΩ, IsScalarTower.algebraMap_apply K k Ω]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  exact hle hz'

theorem formDxCoeffsExist_thm (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (d : ℕ) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
    [IsGalois (GaussCompletion K d) HH] (D' : Fin (d + 1) → Derivation ℤ HH HH)
    (Y : Type) [Fintype Y] (u : Y → Fin (d + 1) → HH) (M : Y → HH)
    (Γ : Type) [Fintype Γ] (x : Γ → Fin (d + 1) → K) (h : isHyperplaneMomentData K d HH D' u M x)
    [Algebra K HH] (hKH : ∀ c : K, algebraMap K HH c = extensionConstHom K d HH c)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra HH Ω] [Algebra K Ω]
    (hKΩ : ∀ c : K, algebraMap K Ω c = algebraMap HH Ω (algebraMap K HH c))
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hk : Algebra.IsAlgebraic K k)
    (N : ℕ) (yr : Fin N → Y) (b i : Fin N → Fin (d + 1)) (hi : ∀ r, D' (i r) (u (yr r) (b r)) ≠ 0)
    (G : Fin N → Type) [∀ r, Field (G r)] [∀ r, Algebra k (G r)] [∀ r, Algebra (RatFunc k) (G r)]
    [∀ r, FiniteDimensional (RatFunc k) (G r)] [∀ r, IsScalarTower k (RatFunc k) (G r)]
    (ι : ∀ r, G r →ₐ[k] Ω)
    (hι : ∀ r, presentsGeometricComponent k (fun j => algebraMap HH Ω (u (yr r) j)) (b r) (G r) (ι r))
    (w : Fin (d + 1) → K) (A B : MvPolynomial (Fin (d + 1)) k) :
    ∃ φ : ∀ r, G r, ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ι r (φ r) = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r))) := by
  classical
  have key : ∀ r, eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0 →
      ∃ g : G r, ι r g = eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) A /
          eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B *
        algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) * u (yr r) (i r) /
          D' (i r) (u (yr r) (b r))) := by
    intro r _
    have hc := formCoeffMemFunctionField_thm K hK d HH D' Y u M Γ x h hKH (yr r) (b r) (i r) (hi r) w
    have hm := IntermediateField.mul_mem _
      (IntermediateField.div_mem _ (geo_eval_mem (fun j => algebraMap HH Ω (u (yr r) j)) A)
        (geo_eval_mem (fun j => algebraMap HH Ω (u (yr r) j)) B))
      (geo_map_mem (k := k) (algebraMap HH Ω) hKΩ (u (yr r)) _ hc)
    rw [← SetLike.mem_coe, ← (hι r).1] at hm
    exact hm
  refine ⟨fun r => if hb : eval₂ (algebraMap k Ω) (fun j => algebraMap HH Ω (u (yr r) j)) B ≠ 0
    then (key r hb).choose else 0, fun r hb => ?_⟩
  simp only [dif_pos hb]
  exact (key r hb).choose_spec

theorem placesOverPointFinite_thm (k : Type) [Field k] [CharZero k] {Ω : Type} [Field Ω] [Algebra k Ω]
    {n : ℕ} (v : Fin n → Ω) (hv : ∀ j, v j ≠ 0) (l : Fin n) (hl : v l = 1)
    (b : Fin n) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω)
    (hι : presentsGeometricComponent k v b G ι) (q : Fin n → k) (a : Fin n) (hqa : q a ≠ 0) :
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G | placeLiesOver v G ι q a V}.Finite :=
  geo_over_finite_of k v hv l hl b G ι hι q a
    (fun _ hp hirr => AbsoluteGrothendieck.ResiduesAndForms.C.Res.finite_liesOver_thm (F := G) hp hirr)
    (AbsoluteGrothendieck.ResiduesAndForms.C.Res.finite_liesOverInfty_thm (F := G))

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
