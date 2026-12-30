import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.GradedRing.RescaledEntries
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.CompletedGradedRing
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 400000 in
theorem grade : ST.l8grade (p := p) := by
  intro C 𝒦 _ h𝒦 Vinf I _ V₀ z₀ E _ ϖ hϖ D ψ k ρ _hψc hψ hF
  classical
  have h : IsUniformiserCubeDvd ϖ := by obtain ⟨_, h⟩ := hϖ; exact (by first | exact h | exact h.2 | exact h.2.2)
  have hne : ϖ ≠ 0 := varpi_ne h
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le k
  let K := K₀ + 1
  obtain ⟨A, ι, φ, sv, vv, φi, _, hlin, φι, φs, φv, sm, vm, hpts⟩ := exists_ring ϖ h K (2 * C.b)
  have hιϖ : ι (cX ϖ) = algebraMap (IntegerSubring₂ E) A ϖ := hlin ϖ
  choose a ha using fun g i j => Ideal.mem_span_singleton.1 (D.mi g i j)
  choose b hb using fun u g i j => Ideal.mem_span_singleton.1 (D.m0 u g i j)
  have ha' : ∀ g i j, i < j → ϖ ^ 3 * a g i j = D.vi g i j := fun g i j hij => by
    rw [← ha, Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero]
  have hb' : ∀ u g i j, i < j → ϖ ^ 3 * b u g i j = D.v0 u g i j := fun u g i j hij => by
    rw [← hb, Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero]
  let lin := fun u g i j => linearPowerSeries ϖ (a g i j) (b u g i j - a g i j)
  have split : ∀ u g (i j : Fin (2 * C.b + 1)), ∃ t : IntegralPowerSeries₄ E, i < j →
      zX ϖ * t = ρ u g i j - cX (ϖ ^ (k u * (j.val - i.val) + 2)) * lin u g i j := fun u g i j => by
    by_cases hij : i < j
    · obtain ⟨t, ht⟩ := exists_split hne (ha' g i j hij) (by rw [add_sub_cancel]; exact hb' u g i j hij)
        ((hF u).at0 g i j hij.le) ((hF u).atϖ g i j hij.le)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun e => absurd e hij⟩
  choose hh hhe using split
  let dd : ∀ i j : Fin (2 * C.b + 1), i < j → Fin (2 * C.b) := fun i j hij =>
    ⟨j.val - i.val - 1, by have := j.isLt; have : i.val < j.val := hij; omega⟩
  let ρA : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A := fun u g => Matrix.of fun i j =>
    if hij : i < j then ι (cX ϖ * lin u g i j) * sv (dd i j hij) +
      ι (cX ϖ ^ ((K - k u) * (j.val - i.val)) * hh u g i j) * vv (dd i j hij)
    else ι (ρ u g i j)
  have hlt : ∀ u g i j (hij : i < j), ρA u g i j = ι (cX ϖ * lin u g i j) * sv (dd i j hij) +
      ι (cX ϖ ^ ((K - k u) * (j.val - i.val)) * hh u g i j) * vv (dd i j hij) := fun u g i j hij => by
    simp [ρA, hij]
  have hge : ∀ u g i j, ¬ i < j → ρA u g i j = ι (ρ u g i j) := fun u g i j hij => by simp [ρA, hij]
  have hbelow : ∀ u g i j, j < i → ρA u g i j = 0 := fun u g i j hji => by
    rw [hge u g i j (lt_asymm hji), (hF u).tri g i j hji, map_zero]
  have hKk : ∀ u, k u + (K - k u) = K := fun u => by have := hK₀ u; simp only [K]; omega
  let w : I → PowerSeries (IntegralPowerSeries₄ E) := fun u => PowerSeries.C (cX ϖ ^ (K - k u)) * PowerSeries.X
  have hφ : ∀ u g i j, φ (ρA u g i j) = w u ^ (j.val - i.val) * PowerSeries.C (ρ u g i j) := fun u g i j => by
    by_cases hij : i < j
    · have hd : (dd i j hij).val + 1 = j.val - i.val := by
        have : i.val < j.val := hij
        simp only [dd]; omega
      rw [hlt u g i j hij]
      simp only [map_add, map_mul φ, φι, φs, φv, hd]
      have key : cX ϖ * lin u g i j * cX (ϖ ^ (K * (j.val - i.val) + 1)) +
          cX ϖ ^ ((K - k u) * (j.val - i.val)) * hh u g i j * zX ϖ =
          cX ϖ ^ ((K - k u) * (j.val - i.val)) * ρ u g i j := by
        rw [mul_assoc (cX ϖ ^ _), mul_comm (hh u g i j), hhe u g i j hij]
        rw [show K * (j.val - i.val) = k u * (j.val - i.val) + (K - k u) * (j.val - i.val) by rw [← Nat.add_mul, hKk u]]
        simp only [cX, map_pow, map_mul, pow_add]
        ring
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add, key, mul_pow, ← map_pow, ← pow_mul,
        map_mul]
      ring
    · rw [hge u g i j hij, φι]
      rcases lt_or_eq_of_le (not_lt.1 hij) with h' | h'
      · rw [(hF u).tri g i j h', map_zero, mul_zero]
      · rw [h', Nat.sub_self, pow_zero, one_mul]
  have hpiM : ∀ u g i j, (ρA u g - 1) i j ∈ piM ϖ A := fun u g i j => by
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero, hlt u g i j hij]
      obtain ⟨e, he⟩ : ∃ e, (K - k u) * (j.val - i.val) = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
        (Nat.mul_pos (by have := hK₀ u; simp only [K]; omega) (Nat.sub_pos_of_lt hij))).symm⟩
      rw [he, pow_succ', mul_assoc, map_mul, map_mul, hιϖ, mul_assoc, mul_assoc]
      exact add_mem (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_left _ _ (sm _)))
        (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_left _ _ (vm _)))
    · subst hij
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hge u g i i (lt_irrefl _), (hF u).diag, ← map_one ι, ← map_sub]
      exact map_mem_uniformizer_mul_maximalIdeal h hιϖ (hψ u i g)
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', sub_zero, hbelow u g i j hij]
      exact zero_mem _
  have hlift : ∀ u, IsLift (ρA u) := fun u => by
    refine ⟨fun g g' => ?_, DomainFamilyAlgebra.isCont_mat.2 fun i j => ?_, fun g i j => ?_⟩
    · ext i j
      apply φi
      rw [hφ, (hF u).mul, rescale_mul PowerSeries.C (w u) ((hF u).tri g) ((hF u).tri g') i j, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hφ, hφ]
    · have cρ := DomainFamilyAlgebra.isCont_mat.1 (hF u).cont i j
      by_cases hij : i < j
      · simp only [hlt _ _ i j hij]
        have ne3 : ϖ ^ 3 ≠ 0 := pow_ne_zero _ hne
        have ca : IsCont (IntegerSubring₂ E) fun g => a g i j := cont_cancel ne3 (by
          simpa only [ha' _ i j hij] using DomainFamilyAlgebra.isCont_mat.1 D.conti i j)
        have cb : IsCont (IntegerSubring₂ E) fun g => b u g i j := cont_cancel ne3 (by
          simpa only [hb' u _ i j hij] using DomainFamilyAlgebra.isCont_mat.1 (D.cont0 u) i j)
        have cl : IsCont (IntegralPowerSeries₄ E) fun g => lin u g i j := cont_lin ϖ ca (cont_sub cb ca)
        have ch : IsCont (IntegralPowerSeries₄ E) fun g => hh u g i j := cont_cancel (zX_ne_zero ϖ) (by
          simp only [hhe u _ i j hij]
          exact cont_sub cρ (cont_smul _ cl))
        exact cont_entry ι (cX ϖ) _ _ _ cl ch
      · simp only [hge _ _ i j hij]
        exact cont_hom cρ ι
    · exact not_isUnit_of_mem_uniformizer_mul_maximalIdeal (hpiM u g i j)
  have hpoint : ∀ θ : IntegerSubring₂ E, θ = 0 ∨ θ = ϖ → ∀ (V : I → 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegerSubring₂ E)),
      (∀ u g i j, j < i → V u g i j = 0) →
      (∀ u g i j, i ≤ j → AtX θ (ρ u g i j) (ϖ ^ (k u * (j.val - i.val)) * V u g i j)) →
      (∀ u g i j, i < j → ϖ ^ 2 * (ϖ * a g i j + (b u g i j - a g i j) * θ) = V u g i j) →
      ∃ pθ : A.Pt, pθ.f (ι xX) = (θ : PadicAlgCl p) ∧ ∀ u g i j, pθ.f (ρA u g i j) = (V u g i j : PadicAlgCl p) := by
    intro θ hθ V htri hat hval
    obtain ⟨e, ec, ex, eat⟩ := exists_powerSeries_evalRingHom (E := E) (θ := θ) (by
      rcases hθ with rfl | rfl; exacts [zero_mem _, varpi_mem h])
    obtain ⟨q, qι, qs, qv⟩ := hpts θ hθ e ec ex
    refine ⟨q, by rw [qι, ex], fun u g i j => ?_⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [hlt u g i j hij, ← hval u g i j hij]
      simp only [map_add, map_mul q.f, qι, qs, qv, mul_zero, add_zero]
      simp only [lin, linearPowerSeries, map_mul, map_add, ec, ex, MulMemClass.coe_mul, AddMemClass.coe_add, SubmonoidClass.coe_pow]
      push_cast
      ring
    · subst hij
      rw [hge u g i i (lt_irrefl _), qι, eat _ _ (hat u g i i le_rfl)]
      simp
    · rw [hbelow u g i j hij, map_zero, htri u g i j hij]
      simp
  refine ⟨A, ι, ρA, hlin, hlift, fun u s i => ?_, hbelow, hpiM, fun u i => ?_, ?_, ?_⟩
  · rw [hge u s i i (lt_irrefl _), (hF u).diag]
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (D.mzi i)
    obtain ⟨t', ht'⟩ := Ideal.mem_span_singleton.1 (D.mz0 u i)
    have hd : D.d u i = ϖ ^ 2 * (t' - t) := mul_left_cancel₀ hne (by
      rw [D.hd]; linear_combination ht' - ht)
    have e : interpolatedMarks D u i - 1 = cX ϖ * (cX ϖ * (cX ϖ * cX t + cX (t' - t) * xX)) := by
      have : cX (D.zi i) = cX (ϖ ^ 3 * t) + 1 := by rw [← ht]; simp [cX]
      simp only [interpolatedMarks, hd, this]
      simp only [cX, map_mul, map_pow]
      ring
    rw [← map_one ι, ← map_sub, e, map_mul, hιϖ]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((mem_maximalIdeal _).2
      (map_nonunit ι _ ((mem_maximalIdeal _).1 (Ideal.mul_mem_right _ _ (powerSeriesConst_mem_maximalIdeal (varpi_mem h))))))
  · obtain ⟨q, qx, qv⟩ := hpoint 0 (Or.inl rfl) (fun _ => D.vi) (fun _ => D.rep_upperTriangular) (fun u => (hF u).at0)
      (fun u g i j hij => by rw [← ha' g i j hij]; ring)
    refine ⟨q, by simpa using qx, fun u s => Matrix.ext fun i j => ?_⟩
    exact (qv u s i j).trans (D.hvi s i j)
  · obtain ⟨q, qx, qv⟩ := hpoint ϖ (Or.inr rfl) D.v0 D.tri0 (fun u => (hF u).atϖ)
      (fun u g i j hij => by rw [← hb' u g i j hij]; ring)
    refine ⟨q, qx, fun u s => Matrix.ext fun i j => ?_⟩
    exact (qv u s i j).trans (D.hv0 u s i j)

end ArtinAllFieldsProofs.CompletedGradedRing
