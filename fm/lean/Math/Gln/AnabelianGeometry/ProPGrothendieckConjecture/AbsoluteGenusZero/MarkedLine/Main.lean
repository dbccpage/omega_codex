import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
section
variable {F : Type} [Field F] {C : FunctionFieldGaloisData} [Algebra F C.Ω] {A : IntermediateField F C.Ω}
theorem exists_continuous_surjective_galois_hom (hA : ∀ z, z ∈ A ↔ ∃ y, algebraMap C.L C.Ω y = z) [Algebra.IsAlgebraic A C.Ω] :
    ∃ φ : (C.Ω ≃ₐ[A] C.Ω) →* C.G, Continuous φ ∧ Function.Surjective φ ∧ ∀ s z, φ s z = s z := by
  let φ : (C.Ω ≃ₐ[A] C.Ω) →* C.G := ⟨⟨fun s => { s.toRingEquiv with commutes' := fun y => s.commutes ⟨_, (hA _).2 ⟨y, rfl⟩⟩ }, rfl⟩, fun _ _ => rfl⟩
  refine ⟨φ, continuous_galois_monoidHom_of_apply_eq φ fun _ _ => rfl, fun γ => ⟨{ γ.toRingEquiv with commutes' := fun z => ?_ }, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨y, e⟩ := (hA _).1 z.2
  exact (congrArg γ e.symm).trans ((γ.commutes y).trans e)
theorem exists_continuous_mulEquiv_geometric (hA : ∀ z, z ∈ A ↔ ∃ y, algebraMap C.L C.Ω y = z) [Algebra.IsAlgebraic A C.Ω] (al : ∀ z, IsAlgebraic F z ↔ ∃ c, algebraMap C.M C.Ω (algebraMap C.k C.M c) = z)
    (hs : ∀ s : Ge A, ∃ δ : C.H, ∀ z, δ z = s.1 z) : ∃ ψ : Ge A ≃* C.H, Continuous ψ ∧ Continuous ψ.symm ∧ ∀ s z, ψ s z = s.1 z := by
  have : Algebra.IsAlgebraic C.M C.Ω := IsAlgClosure.isAlgebraic
  have : T2Space (C.Ω ≃ₐ[A] C.Ω) := krullTopology_t2
  let f : C.H →* Ge A := ⟨⟨fun δ => ⟨AlgEquiv.ofRingEquiv (f := δ.toRingEquiv) fun z => by
      obtain ⟨y, e⟩ := (hA _).1 z.2
      exact (congrArg δ e.symm).trans (((geometricGaloisInclusion₃ C δ).commutes y).trans e), (mem_Ge_iff_fixes_algebraic _ _).2 fun z hz => by
      obtain ⟨c, rfl⟩ := (al z).1 hz
      exact δ.commutes _⟩, rfl⟩, fun _ _ => rfl⟩
  let g := MulEquiv.ofBijective f ⟨fun a b e => AlgEquiv.ext fun z => congrArg (·.1 z) e, fun s => (hs s).imp fun δ h => Subtype.ext (AlgEquiv.ext h)⟩
  have hc : Continuous g := continuous_induced_rng.2 (continuous_galois_monoidHom_of_apply_eq ((Ge A).subtype.comp f) fun _ _ => rfl)
  exact ⟨g.symm, (hc.homeoOfEquivCompactToT2 (f := g.toEquiv)).symm.continuous, hc, g.surjective.forall.2 fun δ z => by rw [g.symm_apply_apply]; rfl⟩
theorem pl_iff_exists_place_comap_eq (al : ∀ z, IsAlgebraic F z ↔ ∃ c, algebraMap C.M C.Ω (algebraMap C.k C.M c) = z) (O : ValuationSubring C.Ω) :
    IsPlaceTrivialOnConstants F O ↔ ∃ V : Place C.k C.M, O.comap (algebraMap C.M C.Ω) = V.1 := by
  have : Algebra.IsAlgebraic C.M C.Ω := IsAlgClosure.isAlgebraic
  refine ⟨fun h => ⟨⟨_, fun c => h.2 _ ((al _).2 ⟨c, rfl⟩), fun e => h.1 (valuationSubring_eq_top_of_isAlgebraic (A := C.M) O fun a => e.ge (ValuationSubring.mem_top a))⟩, rfl⟩,
    fun ⟨V, e⟩ => ⟨fun e' => V.2.2 (by rw [← e, e']; rfl), fun z hz => ?_⟩⟩
  obtain ⟨c, rfl⟩ := (al z).1 hz
  exact e.ge (V.2.1 c)
end
theorem puncturedLineExample_holds : PuncturedLineExample := by
  classical
  intro p _ n K Ω _ _ _ _ _ _
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := K)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨C, _, A, θ, r, b0, rc, rs, rk, hχ, hg, b0i, bu, rθ, hA, cv, al, hin⟩ := exists_marked_line_integer_points p K Ω
  have : Pf (Ω ≃ₐ[K] Ω) := {}
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  have := cv.2.2.2.1
  have tw := IsScalarTower.algebraMap_apply C.L C.M C.Ω
  let b : Fin (n + 3) → Place C.k C.M := fun a => b0 a
  have bi : Function.Injective b := b0i.comp Fin.val_injective
  let S := Finset.univ.image b
  have mS : ∀ V, V ∈ S ↔ ∃ a, b a = V := fun V => by simp [S]
  obtain ⟨⟨ε, hε⟩, ⟨P, _, _, _, _, _, _, π, hπ⟩, gx⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p C.k C.M C.Ω S
  have : Pf P := {}
  replace gx := (gx P π hπ).2 ε hε
  have ov := fun V => (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).1
  have : ∀ a, ∃ ν, AbsoluteGrothendieck.CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε (b a) ν := fun a => by
    obtain ⟨O, h⟩ := ov (b a)
    obtain ⟨ν, hν⟩ := gx _ O h
    exact ⟨ν, O, hν⟩
  choose ν n1 using this
  obtain ⟨g, T, t1, t2, -⟩ := exists_system_cusps_isConj_and_eq (x := fun a => π (ν a)) hε hπ ⟨bi, mS, fun a => ⟨_, n1 a, .refl _⟩⟩ 0
  obtain rfl : g = 0 := by omega
  obtain ⟨E, _, _, _, N, i, rfl, is, m1, m2, di⟩ := exists_markedExtension_puncturedCurve (.inl rfl) _ r rc rs rk hχ hg S b ε π T hε hπ ⟨bi, mS, fun a => ⟨_, n1 a, t2 a⟩⟩
    fun γ V V' h hV => by
      obtain ⟨a, rfl⟩ := (mS _).1 hV
      exact (mS _).2 ⟨a, (bu a V' fun y => h _ _ (by rw [← tw, γ.commutes])).symm⟩
  obtain ⟨φ, φc, φs, φ1⟩ := exists_continuous_surjective_galois_hom hA
  obtain ⟨ψ, ψc, ψd, ψ1⟩ := exists_continuous_mulEquiv_geometric hA al fun s => by
    obtain ⟨δ, e⟩ := (rk (φ s.1)).1 (AlgEquiv.ext fun c => θ.injective ((rθ _ c).trans ((φ1 _ _).trans
      ((mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ ((IsAlgClosure.isAlgebraic.isAlgebraic c).algHom θ)))))
    exact ⟨δ, fun z => (DFunLike.congr_fun e z).trans (φ1 _ z)⟩
  let D : Set (ValuationSubring A) := ⋃ a, (fun O : ValuationSubring C.Ω => O.comap (algebraMap A C.Ω)) '' {O | O.comap (algebraMap C.M C.Ω) = (b a).1}
  have hD : ∀ (O : ValuationSubring C.Ω) (V : Place C.k C.M), O.comap (algebraMap C.M C.Ω) = V.1 → (O.comap (algebraMap A C.Ω) ∈ D ↔ V ∈ S) := fun O V e => by
    rw [mS, Set.mem_iUnion]
    refine exists_congr fun a => ⟨fun ⟨O', e1, e2⟩ => (bu a V fun y => ?_).symm, fun h => ⟨O, e.trans (congrArg _ h.symm), rfl⟩⟩
    have := SetLike.ext_iff.1 e2 ⟨_, (hA _).2 ⟨y, tw y⟩⟩
    exact (SetLike.ext_iff.1 e1 _).symm.trans (this.trans (SetLike.ext_iff.1 e _))
  have Df : D.Finite := Set.finite_iUnion fun a => Set.Subsingleton.finite (by
    rintro _ ⟨O, e, rfl⟩ _ ⟨O', e', rfl⟩
    ext z
    obtain ⟨y, hy⟩ := (hA _).1 z.2
    show z.1 ∈ O ↔ z.1 ∈ O'
    rw [← hy, tw]
    exact SetLike.ext_iff.1 (e.trans e'.symm) _)
  have iv : ∀ (O : ValuationSubring C.Ω) (V : Place C.k C.M), O.comap (algebraMap C.M C.Ω) = V.1 → ∀ s : Ge A,
      (∀ x ∈ O, O.valuation (s.1 x - x) < 1) ↔ Ine V O (ψ s) := fun O V e s => by
    simp only [← ψ1]
    exact (hin O ((pl_iff_exists_place_comap_eq al O).2 ⟨V, e⟩) _).symm.trans (and_iff_right e).symm
  let h : Ge A →* P := π.comp ψ.toMonoidHom
  have hs : Function.Surjective h := hπ.2.1.comp ψ.surjective
  have im : ∀ (O : ValuationSubring C.Ω) (V : Place C.k C.M), O.comap (algebraMap C.M C.Ω) = V.1 →
      h '' {s | ∀ x ∈ O, O.valuation (s.1 x - x) < 1} = π '' {δ | Ine V O δ} := fun O V e => by
    rw [← Set.image_preimage_eq {δ | Ine V O δ} ψ.surjective, Set.image_image]
    exact congrArg _ (Set.ext (iv O V e))
  have i1 : ∀ (O : ValuationSubring C.Ω) (V : Place C.k C.M), O.comap (algebraMap C.M C.Ω) = V.1 → V ∉ S → π '' {δ | Ine V O δ} = {1} := fun O V e hV =>
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, ⟨e, fun _ => Iff.rfl⟩, map_one _⟩, by
      rintro _ ⟨δ, hδ, rfl⟩
      exact (hπ.2.2 _).2 fun U _ _ _ hU => hU V O δ hV hδ⟩
  have i2 : ∀ {V O μ} a q, NuO p ε V O μ → q * N.S.c a (ofAdd 1) * q⁻¹ = π μ → π '' {δ | Ine V O δ} = Set.range fun t => q * N.S.c a t * q⁻¹ := fun a q hμ e =>
    image_inertia_eq_range_oneParameter N.S.pro hπ.1 hε hμ ((MulAut.conj q).toMonoidHom.comp (N.S.c a).toMonoidHom) (show Continuous fun t => q * N.S.c a t * q⁻¹ by fun_prop) e
  have hk : h.ker = NuS A D {p} := by
    rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ Fact.out]
    ext s
    refine (hπ.2.2 (ψ s)).trans ⟨fun k => Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_, fun k U h1 h2 h3 h4 => ?_⟩
    · rw [← ψ.symm_apply_apply s]
      refine k (U.comap ψ.symm.toMonoidHom) (h1.comap _) (h2.preimage ψd) (by rwa [Subgroup.index_comap_of_surjective _ ψ.symm.surjective]) fun V O δ hV hδ => ?_
      exact h4 O ((pl_iff_exists_place_comap_eq al O).2 ⟨V, hδ.1⟩) (mt (hD O V hδ.1).1 hV) _ ((iv O V hδ.1 (ψ.symm δ)).2 (by rwa [ψ.apply_symm_apply]))
    · refine Subgroup.mem_sInf.1 k (U.comap ψ.toMonoidHom) ⟨h1.comap _, h2.preimage ψc, by rwa [Subgroup.index_comap_of_surjective _ ψ.surjective], fun O hO hV t ht => ?_⟩
      obtain ⟨V, e⟩ := (pl_iff_exists_place_comap_eq al O).1 hO
      exact h4 V O _ (mt (hD O V e).2 hV) ((iv O V e t).1 ht)
  refine ⟨P, E, _, _, ‹_›, _, _, ‹_›, N, C.Ω, _, _, ‹_›, A, D, θ, h, i.comp φ, ⟨⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, Df⟩, hπ.1.comp ψc, hs, hk, ?_, Set.ext fun H => ⟨?_, ?_⟩⟩,
    di.1.comp φc, is.comp φs, fun s => (m2 _).symm.trans (congrArg i (AlgEquiv.ext fun z => (ψ1 s z).trans (φ1 _ z).symm)),
    fun s y => (congrArg (fun σ : Ω ≃ₐ[K] Ω => θ (σ y)) (m1 (φ s))).trans ((rθ _ y).trans (φ1 _ _))⟩
  · obtain ⟨c1, -, c2⟩ := unitriangular_CU_holds p 0 (n + 3) P N.S (by omega)
    by_contra hn
    push Not at hn
    rw [← hk] at hn
    have : N.S.c 0 (ofAdd 1) ∈ Subgroup.center P := Subgroup.mem_center_iff.2 fun x => by
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, hy⟩ := hs (N.S.c 0 (ofAdd 1))
      have : h _ = 1 := hn x y
      rwa [map_mul, map_mul, map_mul, map_inv, map_inv, hy, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact one_ne_zero (α := ℤ_[p]) ((c2 0).1 (a₁ := ofAdd 1) (a₂ := 1) ((c1.le this).trans (map_one _).symm))
  · rintro (rfl | ⟨a, q, rfl⟩)
    · obtain ⟨O, e⟩ := ov (b0 (n + 3))
      refine ⟨O, (pl_iff_exists_place_comap_eq al O).2 ⟨_, e⟩, ((im O _ e).trans (i1 O _ e fun m => ?_)).symm⟩
      obtain ⟨a, ha⟩ := (mS _).1 m
      exact a.2.ne (b0i ha)
    · obtain ⟨O, hO⟩ := n1 a
      obtain ⟨w, hw⟩ := isConj_iff.1 (t2 a)
      obtain ⟨g, hg⟩ := hπ.2.1 (q * w)
      obtain ⟨O', hO'⟩ := exists_nuO_conj hO g
      refine ⟨O', (pl_iff_exists_place_comap_eq al O').2 ⟨_, hO'.1.1⟩, ((im O' _ hO'.1.1).trans (i2 a q hO' ?_)).symm⟩
      rw [map_mul, map_mul, map_inv, hg, ← hw]
      group
  · rintro ⟨O, hO, rfl⟩
    obtain ⟨V, e⟩ := (pl_iff_exists_place_comap_eq al O).1 hO
    rw [im O V e]
    by_cases hV : V ∈ S
    · obtain ⟨a, rfl⟩ := (mS _).1 hV
      obtain ⟨μ, hμ⟩ := gx _ O e
      have := isConj_cyclotomic_map_conj_inertia_generator (γ := 1) (δ := μ) N.S.pro hπ.1 hε ⟨O, hμ⟩ (n1 a) (fun z z' e => by rw [(algebraMap C.M C.Ω).injective e]) (by simp) _ (t2 a)
      rw [map_one] at this
      obtain ⟨q, hq⟩ := isConj_iff.1 this
      exact .inr ⟨a, q, i2 a q hμ hq⟩
    · exact .inl (i1 O V e hV)
end ProPGrothendieck.AbsoluteGenusZero
