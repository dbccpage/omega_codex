import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.LocalAction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K κ W Ω Q : Type} [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field W] [Algebra K W] [IsAlgClosed W] [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω]
  [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] {X : IntermediateField K W} {hX : Ge X →* Q} {t : Finset W}
theorem mc_base_change_of_constants (p2 : p ≠ 2) (mcX : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} X ∅ hX) (ht : adjoin K (t : Set W) = X) (θ : κ →ₐ[K] W) (ι : κ →+* Qb p)
    (J : W →+* Ω) (hJ : ∀ y, J (θ y) = algebraMap _ Ω (ι y)) (cv : Cv (adjoin (Qb p) (J '' t)) ∅) :
    ∃ R : Ge (adjoin (Qb p) (J '' t)) →* Ge X, (∀ u z, J ((R u).1 z) = u.1 (J z)) ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} (adjoin (Qb p) (J '' t)) ∅ (hX.comp R) := by
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have : IsAlgClosed (algebraicClosure K W) := IsAlgClosure.isAlgClosed K
  obtain ⟨e, he⟩ := mobius_exists_ringHom_algebraicClosure_section θ
  have hJ' : ∀ c, J (algebraMap (algebraicClosure K W) W c) = algebraMap _ Ω ((ι.comp e) c) := fun c => by
    rw [RingHom.comp_apply, ← hJ, he]; rfl
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := algebraicClosure K W) mcX ht
  obtain ⟨n, C', hn, mc'⟩ := Mc_comp_of_constant_extension p (ι.comp e) J p2 hJ' mc₁ cv (AbsoluteGenusZero.adjoin_image_adjoin (ι.comp e) J hJ' (t : Set W)).symm
  exact ⟨ρ.comp n, fun u z => by rw [MonoidHom.comp_apply, hρ, hn], Mc_empty_of_Mc_trivial mc'⟩
omit [IsAlgClosed W] in
theorem map_eq_one_iff_mem_ge {E' : Type} [Group E'] (θ : κ →ₐ[K] W) (π' : E' →* (κ ≃ₐ[K] κ)) (i₀ : (W ≃ₐ[X] W) →* E') (iθ : ∀ s y, θ (π' (i₀ s) y) = s (θ y)) (s : W ≃ₐ[X] W) : π' (i₀ s) = 1 ↔ s ∈ Ge X := by
  obtain ⟨e, he⟩ := mobius_exists_ringHom_algebraicClosure_section θ
  have := IsAlgClosure.isAlgebraic (R := K) (K := κ)
  rw [mem_Ge_iff_fixes_algebraic]
  exact ⟨fun o x hx => by
      have a : θ (e ⟨x, mem_algebraicClosure_iff.2 hx⟩) = x := he _
      rw [← a, ← iθ, o]; rfl,
    fun o => AlgEquiv.ext fun y => θ.toRingHom.injective ((iθ s y).trans (o _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)))⟩
theorem exists_model_of_curve_group {P E' : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] [T2Space P] [Group E'] [TopologicalSpace E'] [T2Space Q]
    (p2 : p ≠ 2) (mcX : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} X ∅ hX) (ht : adjoin K (t : Set W) = X) (θ : κ →ₐ[K] W) (ι : κ →+* Qb p)
    (J : W →+* Ω) (hJ : ∀ y, J (θ y) = algebraMap _ Ω (ι y)) {h : Ge (adjoin (Qb p) (J '' t)) →* P} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} _ ∅ h)
    (π' : E' →* (κ ≃ₐ[K] κ)) (i₀ : (W ≃ₐ[X] W) →* E') (pc : Continuous π') (ps : Function.Surjective π') (ic : Continuous i₀) (is : Function.Surjective i₀) (ik : i₀.ker = (MaxProPUnramifiedKernel X ∅ p).map (Ge X).subtype)
    (iθ : ∀ s y, θ (π' (i₀ s) y) = s (θ y)) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : MeasureValuedCocycles.Pf F) (i : P →* F) (ψ : F →* E'), IsGaloisExtensionByGroup i (π'.comp ψ) ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p .univ {{1}} i (π'.comp ψ) ∧ ActionsAgreeNearOne₂ i (π'.comp ψ) ι h ⊥ ∧
      ∀ u (s : Ge X), (∀ z, J (s.1 z) = u.1 (J z)) → ψ (i (h u)) = i₀ s.1 := by
  classical
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have := mcX.1.2.2.2.1
  have := compactSpace_Ge X
  have := isGalois_of_isAlgClosed_of_charZero X
  have := mc.1.2.2.2.1
  have := compactSpace_Ge (adjoin (Qb p) (J '' t))
  obtain ⟨R, hR, mc2⟩ := mc_base_change_of_constants p2 mcX ht θ ι J hJ mc.1
  obtain ⟨β, βc, βe⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (hX.comp R) h mc2.2.1 mc2.2.2.1 mc.2.1 fun u o => mc.2.2.2.1.ge (mc2.2.2.2.1.le o)
  have βi : Function.Injective β := (injective_iff_map_eq_one _).2 (mc2.2.2.1.forall.2 fun u o => mc2.2.2.2.1.ge (mc.2.2.2.1.le ((βe u).symm.trans o)))
  have βs : Function.Surjective β := fun y => (mc.2.2.1 y).elim fun u o => ⟨_, (βe u).trans o⟩
  let hP := β.comp hX
  have hk : hP.ker = NuS X ∅ .univ := by
    rw [← mcX.2.2.2.1]
    exact Subgroup.ext fun s => map_eq_one_iff β βi
  obtain ⟨V₀, v0, -⟩ := mcX.2.2.2.2.2.le rfl
  have im : ∀ V, IsPlaceTrivialOnConstants K V → hP '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V v => by
    have : hX '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := mcX.2.2.2.2.2.ge ⟨V, v, rfl⟩
    rw [show (hP : Ge X → P) = β ∘ hX from rfl, Set.image_comp, this, Set.image_singleton, map_one]
  have mcP : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} X ∅ hP := ⟨mcX.1, βc.comp mcX.2.1, βs.comp mcX.2.2.1, hk, mcX.2.2.2.2.1,
    Set.ext fun _ => ⟨fun o => ⟨V₀, v0, o.trans (im _ v0).symm⟩, fun ⟨V, v, o⟩ => o.trans (im V v)⟩⟩
  obtain ⟨F, _, _, _, _, i, iF, j1, j2, i1, i2, i3, i4⟩ := FreeGroupTowers.exists_quotient_by_ker_map_subtype (Ge X) (isClosed_Ge X) hP mcP.2.1 mcP.2.2.1 (hk ▸ ProSigmaFreeGroups.normal_map_unramifiedKernel _ _ _)
  have : CompactSpace F := i2.compactSpace i1
  obtain ⟨ψ, ψc, ψe⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift iF i₀ i1 i2 ic fun s o => by
    obtain ⟨s', m, rfl⟩ := i3.le o
    exact ik.ge ⟨s', (sInf_le_sInf fun U o => ⟨o.1, o.2.1, fun _ _ _ => trivial, o.2.2.2⟩ : NuS X ∅ .univ ≤ MaxProPUnramifiedKernel X ∅ p) (hk.le m), rfl⟩
  have ge := map_eq_one_iff_mem_ge θ π' i₀ iθ
  have ke : (π'.comp ψ).ker = i.range := Subgroup.ext (i2.forall.2 fun s => ⟨fun o => ⟨hP ⟨s, (ge s).1 ((congrArg π' (ψe s)).symm.trans o)⟩, i4 _⟩, fun ⟨y, o⟩ => by
    obtain ⟨s', rfl⟩ := mcP.2.2.1 y
    rw [← o, i4]
    exact (congrArg π' (ψe _)).trans ((ge _).2 s'.2)⟩)
  have : TotallySeparatedSpace (κ ≃ₐ[K] κ) := ⟨krullTopology_isTotallySeparated⟩
  have := totallyDisconnectedSpace_of_extension₂ j1 j2 (pc.comp ψc) ke
  have pf : MeasureValuedCocycles.Pf F := {}
  refine ⟨F, _, _, pf, i, ψ, ⟨j1, j2, pc.comp ψc, ps.comp fun y => (is y).elim fun s o => ⟨iF s, (ψe s).trans o⟩, ke⟩,
    ⟨W, _, _, ‹_›, X, ∅, θ, hP, iF, mcP, i1, i2, i4, fun s y => (congrArg (fun a => θ (π' a y)) (ψe s)).trans (iθ s y)⟩, ⟨t.image J, fun γ f e ⟨g, c, d⟩ => ?_⟩, fun u s a => ?_⟩
  · have f' : ∀ z ∈ (t : Set W), γ (J z) = J z := fun z m => f _ (Finset.mem_image_of_mem _ m)
    obtain ⟨s, hs, sθ⟩ := mobius_exists_algEquiv_of_fixing_curve_key ht ι θ J hJ γ g c f' fun a => by rw [← d, AlgEquiv.commutes]
    have e1 : π' (ψ e) = π' (i₀ s) := AlgEquiv.ext fun y => ι.injective ((d y).trans (sθ y _ (iθ s y)).symm)
    obtain ⟨q, hq⟩ : e * (iF s)⁻¹ ∈ i.range := ke ▸ (show π' (ψ (e * (iF s)⁻¹)) = 1 by rw [map_mul, map_mul, map_inv, map_inv, ψe, e1, mul_inv_cancel])
    refine ⟨q, fun u => ?_⟩
    obtain ⟨v, w⟩ := exists_galois_conj_adjoin γ g c (Set.forall_mem_image.2 f') u
    refine ⟨v, w, fun x a => Subgroup.mem_bot.2 (inv_mul_eq_one.2 (j2 ?_))⟩
    have k : i (h v) = iF s * i (h u) * (iF s)⁻¹ := by
      rw [← βe, ← βe]
      show i (hP _) = _ * i (hP _) * _
      rw [i4, i4, ← map_inv, ← map_mul, ← map_mul]
      refine congrArg iF (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_))
      simp only [AlgEquiv.mul_apply, hR, hs]
      exact w _
    rw [a, map_mul, map_mul, map_inv, k, hq]
    group
  · obtain rfl : R u = s := Subtype.ext (AlgEquiv.ext fun z => J.injective ((hR u z).trans (a z).symm))
    rw [← βe]
    exact (congrArg ψ (i4 _)).trans (ψe _)
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
