import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.OpenSubgroupCurve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (InAll Up Lin Fix)
noncomputable section

theorem bijective_to_algebraicClosure_of_isAlgClosed {M1 Ω : Type} [Field M1] [Field Ω] [IsAlgClosed Ω] (j : M1 →+* Ω) (ι : Ω →+* AlgebraicClosure M1)
    (h : ∀ m : M1, ι (j m) = algebraMap M1 (AlgebraicClosure M1) m) : Function.Bijective ι := by
  letI : Algebra M1 Ω := j.toAlgebra
  letI : Algebra Ω (AlgebraicClosure M1) := ι.toAlgebra
  have : IsScalarTower M1 Ω (AlgebraicClosure M1) := IsScalarTower.of_algebraMap_eq fun m => (h m).symm
  have : Algebra.IsAlgebraic Ω (AlgebraicClosure M1) := Algebra.IsAlgebraic.tower_top (K := M1) Ω
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem inertia_conj_comap {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {V : Place k M}
    {O : ValuationSubring (AlgebraicClosure M)} {δ : GaM M} (h : CurveSurfaceGroup.Ine V O δ) (g : GaM M) :
    CurveSurfaceGroup.Ine V (O.comap (g⁻¹ : GaM M)) (g * δ * g⁻¹) := by
  refine ⟨ValuationSubring.ext _ _ fun m => ?_, fun z => ?_⟩
  · rw [← h.1]
    change (g⁻¹ : GaM M) (algebraMap M _ m) ∈ O ↔ algebraMap M _ m ∈ O
    rw [AlgEquiv.commutes]
  · change (g⁻¹ : GaM M) z ∈ O ↔ (g⁻¹ * (g * δ * g⁻¹) : GaM M) z ∈ O
    rw [← mul_assoc, inv_mul_cancel_left]
    exact h.2 _

theorem exists_functionField_of_openSubgroup (hO : ProfiniteSurfaceGroupLocal.Orb_Cut) (hG : ProfiniteSurfaceGroupLocal.Gal_Cut) (hH : ProfiniteSurfaceGroupLocal.RiemannHurwitzOpenSubgroup)
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (S : Finset (Place k M))
    (W N : Subgroup (GaM M)) (hW : IsOpen (W : Set (GaM M))) (hN : N.Normal) (hle : N ≤ W)
    (hI : ∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N) :
    ∃ (M1 : Type) (_ : Field M1) (_ : Algebra (RatFunc k) M1) (_ : FiniteDimensional (RatFunc k) M1)
    (_ : Algebra k M1) (_ : IsScalarTower k (RatFunc k) M1) (S1 : Finset (Place k M1)) (r : GaM M1 ≃* W)
      (i0 : M →ₐ[k] M1) (i : AlgebraicClosure M1 ≃+* AlgebraicClosure M), Continuous r ∧
      (∀ z : M, i (algebraMap M1 (AlgebraicClosure M1) (i0 z)) = algebraMap M (AlgebraicClosure M) z) ∧
      (∀ z : AlgebraicClosure M, (∃ m : M1, i (algebraMap M1 (AlgebraicClosure M1) m) = z) ↔
        ∀ γ : GaM M, γ ∈ W → γ z = z) ∧
      (∀ (δ : GaM M1) (z : AlgebraicClosure M1), (r δ : GaM M) (i z) = i (δ z)) ∧
      (∀ V1 : Place k M1, V1 ∈ S1 ↔ ∃ V ∈ S, V1.1.comap (i0 : M →+* M1) = V.1) ∧
      (∀ V : Place k M, ∃ V1 : Place k M1, V1.1.comap (i0 : M →+* M1) = V.1) ∧
      (∀ V1 : Place k M1, ∃ V : Place k M, V1.1.comap (i0 : M →+* M1) = V.1) ∧
      (∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)),
        O.comap (algebraMap M (AlgebraicClosure M)) = V.1 → ∃ V1 : Place k M1,
        (O.comap (i : AlgebraicClosure M1 →+* AlgebraicClosure M)).comap (algebraMap M1 (AlgebraicClosure M1)) = V1.1) ∧
      2 * (FunctionFieldAdelesRiemannRoch.gen k M1 : ℤ) - 2 + S1.card = W.index * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + S.card) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let af : GaM M →* RingAut (AlgebraicClosure M) := MulSemiringAction.toRingAut _ _
  let j : M →ₐ[k] AlgebraicClosure M := IsScalarTower.toAlgHom k M _
  have hL : Lin k af := ⟨fun f c => f.commutes (algebraMap k M c), fun z => stabilizer_isOpen_of_isIntegral z⟩
  have hF : Fix af j := fun z => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm
  obtain ⟨M', _, _, _, _, _, j', i, S', r1, r2, r3, r4⟩ := hH k M (GaM M) _ af j W N S hL hF hW hN hle
    (fun f hf => by rw [show f = 1 from AlgEquiv.ext fun z => DFunLike.congr_fun hf z]; exact one_mem _)
    fun O V0 a b f hf => hI V0 O.1 f b ⟨a, hf⟩
  have : CompactSpace W := isCompact_iff_compactSpace.1 (W.isClosed_of_isOpen hW).isCompact
  have hL' : Lin k (af.comp W.subtype) := ⟨fun f => hL.1 f, fun z => (hL.2 z).preimage continuous_subtype_val⟩
  obtain ⟨ι, r, g1, g2, g3, g4, -, g6, -⟩ := hG k M' W W _ _ j' (MonoidHom.id W) hL' r1 continuous_id
    Function.surjective_id fun f hf => Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun hf z)
  have hr : ∀ (δ : GaM M') (z : AlgebraicClosure M), ι ((r δ : GaM M) z) = δ (ι z) := fun δ z => by
    obtain ⟨f, hf⟩ := g4 δ
    rw [g6 δ f hf]
    exact hf z
  have hb := bijective_to_algebraicClosure_of_isAlgClosed (j' : M' →+* AlgebraicClosure M) ι g3
  let I := (RingEquiv.ofBijective ι hb).symm
  have h1 : ∀ z : AlgebraicClosure M', ι (I z) = z := (RingEquiv.ofBijective ι hb).apply_symm_apply
  have h2 : ∀ m : M', I (algebraMap M' _ m) = j' m := fun m => hb.1 (by rw [h1, g3])
  have hi : Function.Injective r := (injective_iff_map_eq_one r).2 fun δ h => AlgEquiv.ext fun z => by
    rw [← h1 z, ← hr, h]
    rfl
  have h3 : ∀ O : Place k (AlgebraicClosure M), (O.1.comap (j' : M' →+* _)).comap (i : M →+* M') =
      O.1.comap (j : M →+* _) := fun O => ValuationSubring.ext _ _ fun m => by
    change j' (i m) ∈ O.1 ↔ j m ∈ O.1
    rw [r2]
  refine ⟨M', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S',
    MulEquiv.ofBijective r ⟨hi, g2⟩, i, I, g1, fun z => (h2 _).trans (r2 z), fun z => ?_,
    fun δ z => hb.1 ?_, r3, fun V => ?_, fun V1 => ?_, fun V O h => ?_, r4⟩
  · simp only [h2]
    exact (r1 z).symm.trans ⟨fun h γ a => h ⟨γ, a⟩, fun h γ => h γ.1 γ.2⟩
  · exact (hr δ _).trans (by rw [h1, h1])
  · obtain ⟨O, a⟩ := (hO k M _ _ af j hL hF).1 V
    obtain ⟨V', b⟩ := (hO k M' _ _ _ j' hL' r1).2.1 O
    exact ⟨V', by rw [← b, h3, a]⟩
  · obtain ⟨O, a⟩ := (hO k M' _ _ _ j' hL' r1).1 V1
    obtain ⟨V, b⟩ := (hO k M _ _ af j hL hF).2.1 O
    exact ⟨V, by rw [← a, h3, b]⟩
  · have e1 : ∀ m : M, j m ∈ O ↔ m ∈ V.1 := fun m => by rw [← h]; rfl
    obtain ⟨V', b⟩ := (hO k M' _ _ _ j' hL' r1).2.1 ⟨O, fun s => by
      rw [← j.commutes, e1]
      exact V.2.1 s, fun h => V.2.2 (eq_top_iff.2 fun m _ => (e1 m).1 (h ▸ ValuationSubring.mem_top _))⟩
    refine ⟨V', ValuationSubring.ext _ _ fun m => ?_⟩
    rw [← b]
    change I (algebraMap M' _ m) ∈ O ↔ j' m ∈ O
    rw [h2]

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.OpenSubgroupCurve
