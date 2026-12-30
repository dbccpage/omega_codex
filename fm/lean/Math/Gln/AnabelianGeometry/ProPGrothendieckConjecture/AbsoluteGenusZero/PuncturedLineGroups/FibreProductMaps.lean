import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackAlongSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CurveOverClosedSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem exists_monoidHom_lift_fibreProduct {G D E B : Type} [Group G] [Group D] [Group E] [Group B] (m : D →* E) (π : D →* B) (i : Function.Injective fun x => (m x, π x)) (a : G →* E) (b : G →* B)
    (h : ∀ g, ∃ x, m x = a g ∧ π x = b g) : ∃ c : G →* D, ∀ g, m (c g) = a g ∧ π (c g) = b g := by
  choose c h using h
  exact ⟨.mk' c fun x y => i (by simp [h]), h⟩
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P'] [Pf P'] (γ : P ≃ₜ* P')
theorem cuspidalInertiaGroups_eq_image_of_isConj (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (S' : CuspidalExtension.ProPSurfaceGroup p 0 r P') (h : ∀ k, IsConj (S'.c k (ofAdd 1)) (γ (S.c k (ofAdd 1)))) : CuspidalInertiaGroups S' = (γ '' ·) '' CuspidalInertiaGroups S := by
  have e : ∀ k, ∃ u, ∀ t, γ (S.c k t) = u * S'.c k t * u⁻¹ := fun k => (isConj_iff.1 (h k)).imp fun u e t =>
    PadicInt.denseRange_intCast.induction_on (p := fun t => γ (S.c k (ofAdd t)) = u * S'.c k (ofAdd t) * u⁻¹) (toAdd t)
      (isClosed_eq (γ.continuous.comp ((S.c k).continuous.comp continuous_ofAdd)) ((continuous_const.mul ((S'.c k).continuous.comp continuous_ofAdd)).mul continuous_const))
      fun n => by rw [← zsmul_one, ofAdd_zsmul, map_zpow, map_zpow, map_zpow, ← e, conj_zpow]
  choose u e using e
  have f : ∀ k q, γ '' (Set.range fun t => q * S.c k t * q⁻¹) = Set.range fun t => γ q * u k * S'.c k t * (γ q * u k)⁻¹ := fun k q => by
    rw [← Set.range_comp]
    exact congrArg _ (funext fun t => by simp [e, mul_assoc])
  rw [CuspidalInertiaGroups, CuspidalInertiaGroups, Set.image_insert_eq, Set.image_singleton, map_one]
  refine congrArg _ (Set.ext fun H => ⟨?_, ?_⟩)
  · rintro ⟨k, q, rfl⟩
    exact ⟨_, ⟨k, γ.symm (q * (u k)⁻¹), rfl⟩, (f _ _).trans (by simp)⟩
  · rintro ⟨_, ⟨k, q, rfl⟩, rfl⟩
    exact ⟨k, _, f k q⟩
omit [Pf P'] [Fact p.Prime] in
theorem fibreProductMap_mc {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} {C 𝓘} {h : Ge M →* P} (a : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) : IsHyperbolicCurveProGroup p {p} ((γ '' ·) '' 𝓘) M C (γ.toMulEquiv.toMonoidHom.comp h) := by
  obtain ⟨a, b, c, d, e, rfl⟩ := a
  refine ⟨a, γ.continuous.comp b, γ.surjective.comp c, (Subgroup.ext fun x => map_eq_one_iff γ γ.injective).trans d, e, Set.ext fun H => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨V, v, rfl⟩, rfl⟩
    exact ⟨V, v, Set.image_image _ _ _⟩
  · rintro ⟨V, v, rfl⟩
    exact ⟨_, ⟨V, v, rfl⟩, Set.image_image _ _ _⟩
end
theorem pointSectionComparison_of_extensionBaseChange (pg : ProPGrothendieck.AbsoluteGenusZero.CurveLessPointStatement) (pb : ProPGrothendieck.AbsoluteGenusZero.ExtensionBaseChange) : ProPGrothendieck.AbsoluteGenusZero.PointSectionComparison := by
  rintro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 P' E' P'' E'' _ _ _ _ _ _ _ _ _ _ _ _ d A U α N - hd ⟨-, a2, -, a4⟩ eS ej eπ k κ _ _ _ ι ⟨_, b2, ⟨f⟩, b4⟩
    ⟨F, _, _, _, M, θ, h, i, ⟨⟨C, mc⟩, ci, g1, g2⟩, V, v1, v2, v3, v4⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := K)
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed (R := k)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero k := (f.comp (algebraMap k κ)).charZero
  have : Pf (Ω ≃ₐ[K] Ω) := {}
  have : Pf (κ ≃ₐ[k] κ) := {}
  have := mc.1.2.2.2.1
  obtain ⟨ρ, cρ, hρ⟩ := exists_continuous_galois_restriction₂ (L := K) (L' := k) ι b2
  obtain ⟨τ, cτ, hτ⟩ := exists_continuous_galois_restriction₂ (L := k) (L' := M) θ.toRingHom fun c => ⟨algebraMap k M c, (θ.commutes c).symm⟩
  replace hτ : ∀ s y, θ (τ s y) = s (θ y) := hτ
  obtain ⟨D, D', _, _, _, _, _, _, Y, W, m, m', y1, y2, -, em, y3, y4, y5, y6⟩ := pb p _ _ _ P E P'' E'' _ (cy p k κ) ρ X U cρ (MonoidHom.ext fun σ => (mc_chi ι σ (ρ σ) (hρ σ)).symm)
  have iτ : ∀ s, X.π (i s) = ρ (τ s) := fun s => AlgEquiv.ext fun y => ι.injective (θ.injective ((g2 s y).trans ((hτ s _).symm.trans (congrArg θ (hρ _ _).symm))))
  obtain ⟨d', d1⟩ := exists_monoidHom_lift_fibreProduct m Y.π.toMonoidHom em.injective (d.comp ρ) (.id _) fun σ => (y3 _ _).1 (hd _)
  obtain ⟨i', i1⟩ := exists_monoidHom_lift_fibreProduct m Y.π.toMonoidHom em.injective i τ fun s => (y3 _ _).1 (iτ s)
  replace d1 : ∀ σ, m (d' σ) = d (ρ σ) ∧ Y.π (d' σ) = σ := d1
  replace i1 : ∀ s, m (i' s) = i s ∧ Y.π (i' s) = τ s := i1
  obtain ⟨P₀, E₀, _, _, _, _, _, _, A₀, ⟨F₀, _, _, _, M₀, θ₀, h₀, i₀, ⟨C₀, mc₀⟩, -, k1, k2⟩, dm⟩ := pg p n k κ P D Y d' p2 ⟨‹_›, fun a => ⟨a, rfl⟩, ⟨f⟩, b4⟩ (fun σ => (d1 σ).2)
    ⟨F, _, _, ‹_›, M, θ, h, i', ⟨⟨C, y1 ▸ mc⟩, em.continuous_iff.2 ((ci.prodMk cτ).congr fun s => (Prod.ext (i1 s).1 (i1 s).2).symm), fun s => em.injective (Prod.ext
      ((y4 _).trans ((g1 s).trans (i1 _).1.symm)) (((Y.ex _).2 ⟨_, rfl⟩).trans (Eq.symm ((i1 _).2.trans (AlgEquiv.ext fun y => θ.injective ((hτ _ y).trans
        (s.2 ⟨θ y, (Algebra.IsAlgebraic.isAlgebraic y).algHom θ⟩))))))), fun s y => (congrArg (fun σ => θ (σ y)) (i1 s).2).trans (hτ s y)⟩,
      V, v1, v2, fun s o => em.injective (Prod.ext (by simp only [d1, i1, ← iτ, v3 s o]) (d1 _).2), v4⟩
  obtain ⟨β, -, c2, -, c4⟩ := cuspidalInertia_SG_holds p 0 _ _ P D _ Y P₀ E₀ d' A₀ P'' D' W ⊤ (by omega) (cyclotomicCharacter.continuous p k κ) (fun σ => (d1 σ).2) (b4.imp fun _ o => ⟨trivial, o⟩) dm
  refine ⟨F₀, _, _, ‹_›, M₀, C₀, θ₀, _, (cuspidalInertiaGroups_eq_image_of_isConj (β.trans α.symm) A₀.N.S N.S fun c => ?_) ▸ fibreProductMap_mc (β.trans α.symm) mc₀, ?_⟩
  swap
  · have := α.symm.toMulEquiv.toMonoidHom.map_isConj ((a2 c).symm.trans (y2 ▸ c2 c))
    rw [eS]
    exact (congrArg (IsConj · _) (α.symm_apply_apply _)).mp this
  rintro s σ c o ⟨e, e1, e2⟩
  rw [eπ] at e1
  rw [ej] at e2
  obtain ⟨x, x1, -, x2⟩ := a4 e trivial
  obtain ⟨z, z1, -, z2⟩ := c4 (i₀ s) trivial
  obtain ⟨q, hq⟩ := (U.N.ex (m' z * x⁻¹)).1 (by
    rw [map_mul, map_inv, y6, z1, x1, (d1 _).1, show A₀.N.π (i₀ s) = σ from AlgEquiv.ext fun y => θ₀.injective ((k2 s y).trans (o y).symm),
      show A.N.π e = ρ σ from AlgEquiv.ext fun y => ι.injective ((e1 y).trans (hρ σ y).symm), mul_inv_cancel])
  refine ⟨α.symm q, fun u v w => α.injective (U.N.inj ?_)⟩
  have t := congrArg m' (z2 (h₀ u) (h₀ v) (by rw [k1, k1, w, map_mul, map_mul, map_inv]))
  rw [map_mul, map_mul, map_inv, y5, y5] at t
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, α.apply_symm_apply, ← x2 _ _ (e2 _).symm, hq]
  change U.N.j (α (α.symm (β (h₀ v)))) = _ * (x * U.N.j (α (α.symm (β (h₀ u)))) * _) * _
  rw [α.apply_symm_apply, α.apply_symm_apply, ← t]
  group
end ProPGrothendieck.AbsoluteGenusZero
