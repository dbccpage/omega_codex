import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂


section CompactIndBaseChange
variable {N : ℕ} {K : Type} [Field K] [NumberField K] {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (T : Set (Pl K)) (J : Subgroup (GA K N))

def inducedBaseChangeMap (W : Rep.{0} R J) : TensorProduct R R' (indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W) →ₗ[R'] (GA K N → TensorProduct R R' W) :=
  LinearMap.pi fun g => (((LinearMap.proj g).comp (indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W).subtype : _ →ₗ[R] W)).baseChange R'

theorem inducedBaseChangeMap_tmul (W : Rep.{0} R J) (r : R') (f) (g : GA K N) : inducedBaseChangeMap (R' := R') T J W (r ⊗ₜ f) g = r ⊗ₜ f.1 g := rfl

theorem inducedBaseChangeMap_mem (W : Rep.{0} R J) (x) : inducedBaseChangeMap (R' := R') T J W x ∈ indSub {b : GA K N × J × R' | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} ((baseChangeRep R').obj W) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul r f =>
    obtain ⟨a, c, C, k, e⟩ := f.2
    refine ⟨fun b hb g => ?_, c.mono fun x h g => ?_, C, k, fun g h => ?_⟩
    · rw [hb.2, one_smul, inducedBaseChangeMap_tmul, inducedBaseChangeMap_tmul]
      have := a ⟨b.1, b.2.1, 1⟩ ⟨hb.1, rfl⟩ g
      rw [one_smul] at this
      show (W.ρ b.2.1).baseChange R' (r ⊗ₜ f.1 (g * b.1)) = _
      rw [LinearMap.baseChange_tmul]
      exact congrArg (r ⊗ₜ ·) this
    · rw [inducedBaseChangeMap_tmul, inducedBaseChangeMap_tmul, h g]
    · rw [inducedBaseChangeMap_tmul, e g fun b hb => h ⟨b.1, b.2.1, 1⟩ ⟨hb.1, rfl⟩, TensorProduct.tmul_zero]
      rfl
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
end CompactIndBaseChange

section Bij
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Free R R'] [Module.Finite R R']

def bE (M : Type) [AddCommGroup M] [Module R M] : TensorProduct R R' M ≃ₗ[R] (Module.Free.ChooseBasisIndex R R' → M) :=
  haveI := Classical.decEq (Module.Free.ChooseBasisIndex R R')
  (TensorProduct.congr (Module.Free.chooseBasis R R').equivFun (LinearEquiv.refl R M)) ≪≫ₗ TensorProduct.piLeft R M (fun _ => R) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => TensorProduct.lid R M)

theorem bE_apply_tmul {M : Type} [AddCommGroup M] [Module R M] (r : R') (m : M) (i) :
    bE (R' := R') M (r ⊗ₜ m) i = (Module.Free.chooseBasis R R').equivFun r i • m := by
  simp [bE]

theorem basisCoord_baseChange_apply {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M') (x : TensorProduct R R' M) (i) :
    bE M' (φ.baseChange R' x) i = φ (bE M x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [LinearMap.baseChange_tmul, bE_apply_tmul, bE_apply_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, map_add]
end Bij

section CompactIndBaseChangeSlope
variable {N : ℕ} {K : Type} [Field K] [NumberField K] {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (T : Set (Pl K)) (J : Subgroup (GA K N))

def cbΦ (W : Rep.{0} R J) : TensorProduct R R' (indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W) →ₗ[R']
    indSub {b : GA K N × J × R' | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} ((baseChangeRep R').obj W) :=
  (inducedBaseChangeMap T J W).codRestrict _ (inducedBaseChangeMap_mem T J W)

theorem cbΦ_bijective [Module.Free R R'] [Module.Finite R R'] (W : Rep.{0} R J) : Function.Bijective (cbΦ (R' := R') T J W) := by
  have key : ∀ x g i, bE (R' := R') W ((cbΦ T J W x).1 g) i = (bE _ x i).1 g := fun x g i =>
    basisCoord_baseChange_apply ((LinearMap.proj g).comp (indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W).subtype) x i
  refine ⟨fun x y h => ?_, fun F => ?_⟩
  · apply (bE (R' := R') (indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W)).injective
    funext i
    apply Subtype.ext
    funext g
    have := congrArg (fun F => bE (R' := R') W (F.1 g) i) h
    simp only [key] at this
    exact this
  · obtain ⟨a, c, C, k, e⟩ := F.2
    have mem : ∀ i, (fun g => bE (R' := R') W (F.1 g) i) ∈ indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W := by
      intro i
      refine ⟨fun b hb g => ?_, c.mono fun x h g => by simp only [h g], C, k, fun g h => ?_⟩
      · have := a ⟨b.1, b.2.1, 1⟩ ⟨hb.1, rfl⟩ g
        rw [one_smul] at this
        have h2 := congrArg (fun v => bE (R' := R') W v i) this
        simp only at h2
        rw [hb.2, one_smul]
        show (W.ρ b.2.1) (bE (R' := R') W (F.1 (g * b.1)) i) = bE (R' := R') W (F.1 g) i
        exact (basisCoord_baseChange_apply (W.ρ b.2.1) (F.1 (g * b.1)) i).symm.trans h2
      · show bE (R' := R') W (F.1 g) i = 0
        rw [e g fun b hb => h ⟨b.1, b.2.1, 1⟩ ⟨hb.1, rfl⟩]
        show bE (R' := R') W (0 : TensorProduct R R' W) i = 0
        rw [map_zero]
        rfl
    refine ⟨(bE (R' := R') (indSub {b : GA K N × J × R | part T b.1 = ↑b.2.1 ∧ b.2.2 = 1} W)).symm fun i => ⟨_, mem i⟩,
      Subtype.ext (funext fun g => (bE (R' := R') W).injective (funext fun i => ?_))⟩
    rw [key, LinearEquiv.apply_symm_apply]

theorem cbΦ_comm (W : Rep.{0} R J) (g : GA K N) :
    cbΦ (R' := R') T J W ∘ₗ ((baseChangeRep R').obj ((compactInductionFunctor R T J).obj W)).ρ g = ((compactInductionFunctor R' T J).obj ((baseChangeRep R').obj W)).ρ g ∘ₗ cbΦ T J W := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul r f => exact Subtype.ext (funext fun h => rfl)
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

theorem exists_natural_iso_compactInd_baseChange [Module.Free R R'] [Module.Finite R R'] :
    ∃ e : ∀ W : Rep.{0} R J, (baseChangeRep R').obj ((compactInductionFunctor R T J).obj W) ≅ (compactInductionFunctor R' T J).obj ((baseChangeRep R').obj W),
      ∀ {W W' : Rep.{0} R J} (κ : W ⟶ W'), (baseChangeRep R').map ((compactInductionFunctor R T J).map κ) ≫ (e W').hom = (e W).hom ≫ (compactInductionFunctor R' T J).map ((baseChangeRep R').map κ) := by
  refine ⟨fun W => Rep.mkIso (Representation.Equiv.mk' ⟨cbΦ T J W, cbΦ_comm T J W⟩ (LinearEquiv.ofBijective _ (cbΦ_bijective T J W)).symm
    (fun x => (LinearEquiv.ofBijective _ (cbΦ_bijective T J W)).symm_apply_apply x)
    (fun y => (LinearEquiv.ofBijective _ (cbΦ_bijective T J W)).apply_symm_apply y)), fun {W W'} κ => ?_⟩
  ext x : 3
  induction x using TensorProduct.induction_on with
  | zero => exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
  | tmul r f => exact Subtype.ext (funext fun h => rfl)
  | add x y hx hy => exact (LinearMap.map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (LinearMap.map_add _ x y).symm)
end CompactIndBaseChangeSlope

theorem compactInduction_baseChange_iso {N : ℕ} {K : Type} [Field K] [NumberField K] {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Free R R']
    [Module.Finite R R'] (T : Set (Pl K)) (J : Subgroup (GA K N)) (_hJ : IsCompactOpenSubgroupAt T J) :
    ∃ e : ∀ W : Rep.{0} R J, (baseChangeRep R').obj ((compactInductionFunctor R T J).obj W) ≅ (compactInductionFunctor R' T J).obj ((baseChangeRep R').obj W),
      ∀ {W W' : Rep.{0} R J} (κ : W ⟶ W'), (baseChangeRep R').map ((compactInductionFunctor R T J).map κ) ≫ (e W').hom = (e W).hom ≫ (compactInductionFunctor R' T J).map ((baseChangeRep R').map κ) :=
  exists_natural_iso_compactInd_baseChange T J

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]

set_option maxHeartbeats 2000000 in
theorem test_slope (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) : ∃ c, IsSlope p P.B.V (p ^ c) (𝔡.test P.π) := by
  obtain ⟨c, sl⟩ := P.slope
  refine ⟨c, fun k => ?_⟩
  obtain ⟨J, co, hb⟩ := sl k
  refine ⟨J, co, fun b => ?_⟩
  obtain ⟨r, hr⟩ := hb b
  refine ⟨r, fun i => ?_⟩
  obtain ⟨W₁, W₂, κ, sm, ⟨s, t, e₀, hκ⟩, f, g, a, a', eq⟩ := hr i
  obtain ⟨e, nat⟩ := compactInduction_baseChange_iso (R := 𝔯.R i.1) (R' := 𝔯.Grp (ClassGroupModTorsion C.S) i.1) P.B.V J co
  let bc := baseChangeRep (G := J) (R := 𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1)
  let ι := TensorProduct.piScalarRight (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1) (Fin r)
  refine ⟨bc.obj W₁, bc.obj W₂, bc.map κ, ?_, ⟨ι.toLinearMap ∘ₗ s.baseChange _, t.baseChange _ ∘ₗ ι.symm.toLinearMap, e₀.baseChange _, ?_⟩,
    (baseChangeRep _).map f ≫ (e W₁).hom, (e W₂).inv ≫ (baseChangeRep _).map g, (baseChangeRep _).map a, (baseChangeRep _).map a', ?_⟩
  · refine sm.mono fun g h => ⟨?_, ?_⟩
    · show (Module.End.baseChangeHom _ _ _) (W₁.ρ g) = 1
      rw [h.1, map_one]
    · show (Module.End.baseChangeHom _ _ _) (W₂.ρ g) = 1
      rw [h.2, map_one]
  · show κ.hom.toLinearMap.baseChange _ = _
    have hs : ∀ m : ℕ, (m • e₀).baseChange (𝔯.Grp (ClassGroupModTorsion C.S) i.1) = m • e₀.baseChange (𝔯.Grp (ClassGroupModTorsion C.S) i.1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [succ_nsmul, LinearMap.baseChange_add, ih, succ_nsmul]
    rw [hκ, LinearMap.baseChange_add, LinearMap.baseChange_comp, hs]
    congr 1
    exact LinearMap.ext fun x => (congrArg (LinearMap.baseChange _ t) (ι.symm_apply_apply _)).symm
  · have h2 := congrArg (baseChangeRep (G := GA C.D.K M) (R := 𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1)).map eq
    have hn : (baseChangeRep (𝔯.Grp (ClassGroupModTorsion C.S) i.1)).map ((compactInductionFunctor _ P.B.V J).map κ) = (e W₁).hom ≫ (compactInductionFunctor _ P.B.V J).map (bc.map κ) ≫ (e W₂).inv := by
      rw [← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id, hn] at h2
    refine h2.trans ?_
    simp only [Category.assoc]
    rfl

end ArtinAllFieldsProofs.DiscComplexOpenFace
