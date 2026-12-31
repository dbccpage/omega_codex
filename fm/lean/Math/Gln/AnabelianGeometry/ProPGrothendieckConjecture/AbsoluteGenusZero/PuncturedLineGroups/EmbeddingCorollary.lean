import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Uniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverNumberField

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower
variable {K Ω F : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field F] [Algebra K F]
theorem exists_algEquiv_algebraicClosure_coe_eq₂ (θ : Ω →ₐ[K] F) : ∃ ε : Ω ≃ₐ[K] algebraicClosure K F, ∀ y, (ε y : F) = θ y := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  let f : Ω →ₐ[K] algebraicClosure K F := θ.codRestrict (algebraicClosure K F).toSubalgebra fun y =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)
  exact ⟨.ofBijective f (Algebra.IsAlgebraic.algHom_bijective₂ f IsAlgClosed.lift).1, fun _ => rfl⟩
theorem mem_geometric_iff_fixes_algHom {M : IntermediateField K F} (θ : Ω →ₐ[K] F) (s : F ≃ₐ[M] F) : s ∈ Ge M ↔ ∀ y, s (θ y) = θ y := by
  obtain ⟨ε, e⟩ := exists_algEquiv_algebraicClosure_coe_eq₂ θ
  refine (mem_fixingSubgroup_iff _).trans ⟨fun h y => h _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ), fun h x hx => ?_⟩
  obtain ⟨y, hy⟩ := ε.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
  rw [show x = θ y from (congrArg Subtype.val hy).symm.trans (e y)]
  exact h y
theorem surjective_and_ker_eq_map_subtype {p : ℕ} [Fact p.Prime] {r : ℕ} {P E : Type} [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {χ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (X : Mx χ 0 r P E) [CharZero K] [IsAlgClosed F]
    {M : IntermediateField K F} {θ : Ω →ₐ[K] F} {h : Ge M →* P} {i : (F ≃ₐ[M] F) →* E} {C 𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (a : ∀ s, X.j (h s) = i s.1) (b : ∀ s y, θ (X.π (i s) y) = s (θ y)) :
    Function.Surjective i ∧ i.ker = (NuS M C {p}).map (Ge M).subtype := by
  have := mc.1.2.2.2.1
  refine ⟨fun x => ?_, SetLike.ext fun s => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨ε, e⟩ := exists_algEquiv_algebraicClosure_coe_eq₂ θ
    obtain ⟨s, hs⟩ := restrictToConstants_surjective₂ M mc.1.2.2.1 ((ε.symm.trans (X.π x)).trans ε)
    have q : X.π (i s) = X.π x := AlgEquiv.ext fun y => θ.injective (by
      refine (b s y).trans ?_
      rw [← e, ← restrictToConstants_apply, hs]
      simp [e])
    obtain ⟨u, hu⟩ := (X.ex (x * (i s)⁻¹)).1 (by rw [map_mul, map_inv, q, mul_inv_cancel])
    obtain ⟨u, rfl⟩ := mc.2.2.1 u
    exact ⟨u.1 * s, by rw [map_mul, ← a, hu, inv_mul_cancel_right]⟩
  · have z : i s = 1 := z
    refine ⟨⟨s, (mem_geometric_iff_fixes_algHom θ s).2 fun y => by rw [← b, z, map_one]; rfl⟩, mc.2.2.2.1.le (X.inj ?_), rfl⟩
    rw [a, z, map_one]
  · rintro ⟨u, hu, rfl⟩
    exact (a u).symm.trans ((congrArg X.j (mc.2.2.2.1.ge hu)).trans (map_one _))
theorem curveUniqueness_holds₃ : CurveUniqueness₂ := by
  rintro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 d F _ _ _ M θ h i ⟨⟨C, mc⟩, ic, a, b⟩ ⟨F', _, _, _, M', θ', h', i', ⟨⟨C', mc'⟩, ic', a', b'⟩, V, pl, iv, dv, sv⟩
  have := mc.1.2.2.2.1
  have := mc'.1.2.2.2.1
  obtain ⟨ε, e⟩ := exists_algEquiv_algebraicClosure_coe_eq₂ θ
  obtain ⟨ε', e'⟩ := exists_algEquiv_algebraicClosure_coe_eq₂ θ'
  obtain ⟨f, ⟨Θ, t1, t2, t3⟩, -⟩ := OpenImageReduction.proPIsomorphismUniquelyGeometric_holds p {p} K F' F E M' M C' C (ε.symm.trans ε') i' i p2 rfl (sp_of_numberField p K) mc'.1.1 mc'.1.2.1 mc'.1.2.2.2.2 ic' (surjective_and_ker_eq_map_subtype X mc' a' b').1 (surjective_and_ker_eq_map_subtype X mc' a' b').2
    mc'.2.2.2.2.1 mc.1.1 mc.1.2.1 mc.1.2.2.2.2 ic (surjective_and_ker_eq_map_subtype X mc a b).1 (surjective_and_ker_eq_map_subtype X mc a b).2 mc.2.2.2.2.1 fun s t q x y w => by
      obtain ⟨x, rfl⟩ := ε.surjective x
      obtain rfl : y = ε (X.π (i t) x) := Subtype.ext (by rw [w, e, e]; exact (b t x).symm)
      simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, e', ← q]
      exact b' s x
  have T : ∀ y, Θ (θ y) = θ' y := fun y => by rw [← e, t1]; simp [e']
  have up : ∀ t : F ≃ₐ[M] F, ∃ s : F' ≃ₐ[M'] F', ∀ x, Θ (t x) = s (Θ x) := fun t =>
    ⟨.ofRingEquiv (f := (Θ.symm.toRingEquiv.trans t.toRingEquiv).trans Θ.toRingEquiv) fun z => by
      obtain ⟨z, rfl⟩ := f.surjective z
      show Θ (t (Θ.symm (f z))) = f z
      rw [← t2, Θ.symm_apply_apply]
      exact congrArg Θ (t.commutes z), fun x => congrArg (fun y => Θ (t y)) (Θ.symm_apply_apply x).symm⟩
  have m : ∀ z, z ∈ V.comap Θ.toRingEquiv.toRingHom ↔ Θ z ∈ V := fun _ => .rfl
  refine ⟨V.comap Θ.toRingEquiv.toRingHom, ⟨fun z => pl.1 (top_unique fun y _ => Θ.apply_symm_apply y ▸ (m _).1 (z ▸ trivial)), fun x hx => pl.2 _ (hx.algHom Θ.toAlgHom)⟩,
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, fun x _ => ((congrArg _ (sub_self x)).trans (map_zero _)).trans_lt zero_lt_one, map_one _⟩, ?_⟩, fun t ht => ?_, fun σ => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := up t.1
    have g : s ∈ Ge M' := (mem_geometric_iff_fixes_algHom θ' s).2 fun y => by rw [← T, ← hs, (mem_geometric_iff_fixes_algHom θ _).1 t.2]
    refine (X.inj ((a t).trans ((t3 s _ hs).trans (a' ⟨s, g⟩).symm))).trans (iv.le ⟨_, fun x hx => ?_, rfl⟩)
    obtain ⟨x, rfl⟩ := Θ.surjective x
    have := ht x hx
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [← hs, ← map_sub, ← map_inv₀, map_eq_zero]
  · obtain ⟨s, hs⟩ := up t
    rw [t3 s t hs]
    refine dv s fun z => ?_
    obtain ⟨z, rfl⟩ := Θ.surjective z
    exact hs z ▸ ht z
  · obtain ⟨s, s1, s2⟩ := sv σ
    refine ⟨.ofRingEquiv (f := (Θ.toRingEquiv.trans s.toRingEquiv).trans Θ.symm.toRingEquiv) fun z =>
      Θ.symm_apply_eq.2 ((congrArg s (t2 z)).trans ((s.commutes (f z)).trans (t2 z).symm)), fun z => ?_, fun y => Θ.eq_symm_apply.2 ?_⟩
    · show Θ (Θ.symm (s (Θ z))) ∈ V ↔ Θ z ∈ V
      rw [Θ.apply_symm_apply, s1]
    · exact (T _).trans ((s2 y).trans (congrArg s (T y).symm))
theorem curveUniqueness_of_curveGroupIffAction (_cg : ProPGrothendieck.AbsoluteGenusZero.CurveGroupIffAction) : ProPGrothendieck.AbsoluteGenusZero.CurveUniqueness₂ := curveUniqueness_holds₃
end ProPGrothendieck.AbsoluteGenusZero
