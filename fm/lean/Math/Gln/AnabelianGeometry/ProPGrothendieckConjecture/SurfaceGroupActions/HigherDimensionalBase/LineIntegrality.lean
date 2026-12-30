import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter Classical

theorem isIntegral_aeval_coordinates {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω) :
    (MvPolynomial.aeval (R := k) (tA k t)).toRingHom.IsIntegral := by
  have hle : Algebra.adjoin k (Set.range t) ≤ CoordinateIntegralClosure k t := fun z hz => isIntegral_algebraMap (x := (⟨z, hz⟩ : Algebra.adjoin k (Set.range t)))
  let e : MvPolynomial (Fin d) k →ₐ[k] Algebra.adjoin k (Set.range t) := MvPolynomial.aeval fun i => ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have he : Function.Surjective e := by
    rintro ⟨z, hz⟩
    have hz' := hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz'
    obtain ⟨p, hp⟩ := hz'
    refine ⟨p, Subtype.ext ?_⟩
    have : (Subalgebra.val _).comp e = MvPolynomial.aeval t := by ext i; simp [e]
    exact (congrArg (· p) this).trans hp
  have h : MvPolynomial.aeval (R := k) (tA k t) = (Subalgebra.inclusion hle).comp e := by
    ext i; simp [e, tA]
  rw [h]
  refine RingHom.IsIntegral.trans e.toRingHom (Subalgebra.inclusion hle).toRingHom (RingHom.isIntegral_of_surjective _ he) fun b => ?_
  obtain ⟨p, hm, hp⟩ : IsIntegral (Algebra.adjoin k (Set.range t)) b.1 := b.2
  refine ⟨p, hm, Subtype.ext ?_⟩
  exact (Polynomial.hom_eval₂ p _ (CoordinateIntegralClosure k t).val.toRingHom b).trans hp

theorem sumsOverLinePoints_of_rationalPointProperties : RationalPointProperties → SumsOverLinePoints := by
  intro _ k _ _ _ _ d Ω _ _ _ t _ P i n _ m w ⟨hP, hL⟩
  let π := Ideal.Quotient.mkₐ k P
  let g : Polynomial k →ₐ[k] CoordinateIntegralClosure k t ⧸ P := Polynomial.aeval (π (tA k t i))
  have hg : Function.Injective g := by
    rw [← transcendental_iff_injective]
    intro h
    obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
    refine (hL i).1 ⟨a, Ideal.Quotient.eq.1 ha.symm⟩ rfl
  have hr : ∀ j, ∃ q, g q = π (tA k t j) := fun j => by
    by_cases hj : j = i
    · exact ⟨Polynomial.X, by simp [g, hj]⟩
    · obtain ⟨a, ha⟩ := (hL j).2 hj
      exact ⟨Polynomial.C a, by rw [Polynomial.aeval_C]; exact (Ideal.Quotient.eq.2 ha).symm⟩
  choose q hq using hr
  have hI : g.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (MvPolynomial.aeval (R := k) q).toRingHom
    have : g.comp (MvPolynomial.aeval q) = π.comp (MvPolynomial.aeval (tA k t)) := by
      ext j; simp [hq]
    change (g.comp (MvPolynomial.aeval q)).toRingHom.IsIntegral
    rw [this]
    exact RingHom.IsIntegral.trans _ π.toRingHom (isIntegral_aeval_coordinates t) (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  let _ : Algebra (Polynomial k) (CoordinateIntegralClosure k t ⧸ P) := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Polynomial k) (CoordinateIntegralClosure k t ⧸ P) := ⟨hI⟩
  have : FaithfulSMul (Polynomial k) (CoordinateIntegralClosure k t ⧸ P) := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
  obtain ⟨D, r, v, hD, hv⟩ := span_points_above_general_point (R := Polynomial k) fun b j => π (w b j)
  refine ⟨m * r, fun b => v (finProdFinEquiv.symm b), ?_⟩
  have hf : ∀ᶠ a in cofinite, D.eval a ≠ 0 := by
    simpa [eventually_cofinite] using D.finite_setOf_isRoot hD
  filter_upwards [hf] with a ha
  have h1 := hv (Polynomial.evalRingHom a) ha
  have h2 : (Set.range fun b j => (v (finProdFinEquiv.symm b) j).eval a) = Set.range fun b j => Polynomial.evalRingHom a (v b j) :=
    finProdFinEquiv.symm.surjective.range_comp fun b j => (v b j).eval a
  rw [h2, ← h1]
  apply le_antisymm
  · refine iSup₂_le fun x ⟨hx, hxa⟩ => ?_
    let ψ := Ideal.Quotient.liftₐ P x hx
    refine le_iSup₂_of_le ψ.toRingHom (fun p => ?_) le_rfl
    change ψ (g p) = p.eval a
    rw [← Polynomial.aeval_algHom_apply, ← hxa, ← Polynomial.coe_aeval_eq_eval]; rfl
  · refine iSup₂_le fun ψ hψ => ?_
    let x : RationalPoints₂ k t := { ψ.comp π.toRingHom with
      commutes' := fun c => by
        have := hψ (Polynomial.C c)
        change ψ (g _) = _ at this
        rw [Polynomial.aeval_C] at this
        exact this.trans (by simp) }
    refine le_iSup₂_of_le x ⟨fun b hb => ?_, ?_⟩ le_rfl
    · change ψ (Ideal.Quotient.mk P b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
    · have := hψ Polynomial.X
      change ψ (g _) = _ at this
      rw [Polynomial.aeval_X] at this
      exact this.trans (by simp)
end ProPGrothendieck.SurfaceActionLimitTower.M
