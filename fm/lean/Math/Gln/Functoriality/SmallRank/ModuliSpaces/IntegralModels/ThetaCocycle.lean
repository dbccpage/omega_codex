import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HasseMatrixBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
namespace GenericFibrePointData
section
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {ω : Coc S.X}

theorem isUnit_discriminant_of_injective₂ (hs₀ : Function.Injective s₀) {Ω : Type} [Field Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) :
    IsUnit ((σ.comp s₀) D.dis) :=
  isUnit_iff_ne_zero.mpr fun h => MiddleDegreeVanishing.SG.Hk.discriminant_ne_zero₅ D ((hσ.comp hs₀) (by simpa using h))

theorem pt_data (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (S : Sh i s₀) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) (x : Sp Ω ⟶ S.X) (hx : x ≫ S.f = spm σ) :
    ∃ (u : NaiveModuliObject₃ i Ω) (p : InfiniteLevelPoint₃ D (σ.comp s₀)), S.pt σ u = x ≫ S.c ∧ IsImageAtLevel₃ i p u := by
  obtain ⟨u, hu⟩ := S.pt_surj σ (x ≫ S.c) (by rw [Category.assoc]; exact hx)
  have had : u.Adm (σ.comp s₀) := (S.adm σ u hσ).1 ⟨x, hu.symm⟩
  obtain ⟨p, hp⟩ := ((lc k D Ω (σ.comp s₀) i (isUnit_discriminant_of_injective₂ hs₀ hσ)).1 u).1 had
  exact ⟨u, p, hu, hp⟩

theorem det_left {T V W : Type} [CommRing T] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W] {n : ℕ}
    (F : V →ₗ[T] W) {b b' : Fin n → V} (c : Module.Basis (Fin n) T W) {M N N' : Matrix (Fin n) (Fin n) T}
    (hM : ∀ j, b j = ∑ l, M j l • b' l) (hN : ∀ j, F (b j) = ∑ l, N l j • c l)
    (hN' : ∀ j, F (b' j) = ∑ l, N' l j • c l) : N.det = M.det * N'.det := by
  have e : N.transpose = M * N'.transpose := _root_.UnitaryShimuraModels.Om.mat_eq c.linearIndependent fun j => by
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    rw [← hN, hM j, map_sum]
    simp only [map_smul, hN', Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h := congrArg Matrix.det e
  rwa [Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose] at h

theorem det_right {T V W : Type} [CommRing T] [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W] {n : ℕ}
    (F : V →ₗ[T] W) {b : Fin n → V} {c c' : Fin n → W} (hc' : LinearIndependent T c')
    {M N N' : Matrix (Fin n) (Fin n) T} (hM : ∀ j, c j = ∑ l, M j l • c' l) (hN : ∀ j, F (b j) = ∑ l, N l j • c l)
    (hN' : ∀ j, F (b j) = ∑ l, N' l j • c' l) : N'.det = N.det * M.det := by
  have e : N'.transpose = N.transpose * M := _root_.UnitaryShimuraModels.Om.mat_eq hc' fun j => by
    simp only [Matrix.transpose_apply, Matrix.mul_apply]
    rw [← hN', hN j]
    simp only [hM, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h := congrArg Matrix.det e
  rwa [Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose] at h

end
section
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]

theorem oLinear_inv_of_isIso {g : ℕ} {X Y : AbS T g} {O : Type} [Ring O] {a : O →+* End X} {b : O →+* End Y} {θ : Hom X Y}
    {ι : Hom Y X} [IsIso (Hom.m θ)] (hι : Hom.m ι = inv (Hom.m θ)) (h : IsOrderLinearHom a b θ) : IsOrderLinearHom b a ι := fun c => by
  have e := congrArg Hom.m (h c)
  simp only [Hom.comp_m] at e
  apply Hom.ext'
  simp only [Hom.comp_m, hι]
  rw [← cancel_mono (Hom.m θ), Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, e,
    IsIso.inv_hom_id_assoc]

theorem isLevelImageBy_comp_inv₂ {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {q : InfiniteLevelPoint₃ D s} {u v : NaiveModuliObject₃ i Ω} {θ : Hom u.X v.X}
    {ϑ : Hom q.X v.X} {ι : Hom v.X u.X} (h : (IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι v.ι θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) v.u.pol) u.u.pol ∧
      (∀ j, (u.u.P j).1 ≫ Hom.m θ = (v.u.P j).1) ∧ ∀ s, (u.Q s).1 ≫ Hom.m θ = (v.Q s).1)) [IsIso (Hom.m θ)] (hι : Hom.m ι = inv (Hom.m θ))
    (a : IsLevelImageBy i q v ϑ) : IsLevelImageBy i q u (Hom.comp ι ϑ) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  have c1 := (_root_.UnitaryShimuraModels.Cl.locIso_iff u.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).1 h2
  have c2 := (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible)
    (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).1 a2
  refine ⟨by rw [Hom.comp_m, hι]; infer_instance, _root_.UnitaryShimuraModels.HeckeRelationCalculus.oLinear_comp a1 (oLinear_inv_of_isIso hι h1),
    (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).2 ?_,
    fun j => ?_, fun r => ?_⟩
  · have c3 := _root_.UnitaryShimuraModels.Cl.picPullback_mem_loc_of_mem_loc q.X.f (Hom.m ϑ ≫ Hom.m ι) (𝟙 _)
      (by rw [Category.comp_id, Category.assoc, Hom.over, Hom.over]) c1
    have c4 := sub_mem c2 c3
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ v.u.pol_isInvertible, _root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ v.u.pol_isInvertible, map_sub,
      _root_.UnitaryShimuraModels.Cl.picPullback_comp] at c4
    have hθι : Hom.m ι ≫ Hom.m θ = 𝟙 _ := by rw [hι]; exact IsIso.inv_hom_id _
    erw [Category.assoc, hθι, Category.comp_id] at c4
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ u.u.pol_isInvertible, Hom.comp_m]
    convert c4 using 1
    abel_nf
    rw [add_comm]
    congr 1
  · have hιθ : Hom.m θ ≫ Hom.m ι = 𝟙 _ := by rw [hι]; exact IsIso.hom_inv_id _
    rw [Hom.comp_m, ← Category.assoc, a3, ← h3 j]
    erw [Category.assoc, Category.assoc, hιθ, Category.comp_id]
    try rfl
  · have hιθ : Hom.m θ ≫ Hom.m ι = 𝟙 _ := by rw [hι]; exact IsIso.hom_inv_id _
    rw [Hom.comp_m, ← Category.assoc, a4, ← h4 r]
    erw [Category.assoc, Category.assoc, hιθ, Category.comp_id]
    try rfl

variable {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {ω : Coc S.X}

theorem exists_isLevelImageBy_chart (o : HodgeBundleLieFrames₂ S ω) (a : ω.I) {Ω : Type} [Field Ω] {φ : Γ(S.X, ω.U a) →+* Ω} {v : NaiveModuliObject₃ i Ω}
    {g : v.X.A ⟶ (o.u a).X.A} (hBC : (o.u a).IsNaiveObjectBaseChange₃ φ v g) {s : R →+* Ω} {p : InfiniteLevelPoint₃ D (s.comp s₀)} {u : NaiveModuliObject₃ i Ω}
    (hu : IsImageAtLevel₃ i p u) (hpt : spm φ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt s u) : ∃ t, IsLevelImageBy i p v t := by
  have e1 : S.pt (φ.comp (o.str a)) v = S.pt s u := by
    rw [S.pt_bc (o.str a) φ (o.u a) v g hBC, ← o.hu a, hpt]
  have e2 : φ.comp (o.str a) = s := by
    have h := congrArg (· ≫ S.π) e1
    simp only [S.pt_over] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  rw [e2] at e1
  obtain ⟨θ, hθ⟩ := (S.pt_iff s v u).1 e1
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := hu
  exact ⟨_, isLevelImageBy_comp_inv₂ hθ hι hϑ⟩

end
section
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
open HasseMatrixBaseChange _root_.MiddleDegreeVanishing.SG.Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {S' : Sh i' s₀} {ω : Coc S.X}

theorem pt_chart (a : ω.I) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ S.X) (hx : ⊤ ≤ x ⁻¹ᵁ ω.U a) :
    ∃ φ : Γ(S.X, ω.U a) →+* Ω, x = spm φ ≫ (ω.aff a).fromSpec :=
  ⟨_, UnitarySimilitudeShimura.RingValuedSectionValues.eq_spec' (ω.aff a) x hx⟩

theorem chart_at (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (o : HodgeBundleLieFrames₂ S ω) (a a₁ : ω.I) {Ω : Type} [Field Ω]
    (x : Sp Ω ⟶ S.X) (h : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a₁)) :
    ∃ (φ : Γ(S.X, ω.U a) →+* Ω) (φ' : Γ(S.X, ω.U a₁) →+* Ω) (v : NaiveModuliObject₃ i Ω) (e : v.X.Lie) (g : v.X.A ⟶ (o.u a).X.A)
      (g' : v.X.A ⟶ (o.u a₁).X.A) (B : Module.Basis (Fin D.g) Ω e.V) (B' : Module.Basis (Fin D.g) Ω e.V)
      (M : Matrix (Fin D.g) (Fin D.g) Ω), x = spm φ ≫ (ω.aff a).fromSpec ∧ x = spm φ' ≫ (ω.aff a₁).fromSpec ∧
      (o.u a).IsNaiveObjectBaseChange₃ φ v g ∧ (o.u a₁).IsNaiveObjectBaseChange₃ φ' v g' ∧ IsTangentBaseChange φ (o.d a) e g (o.f a) B ∧ IsTangentBaseChange φ' (o.d a₁) e g' (o.f a₁) B' ∧
      (∀ j, B j = ∑ l, M j l • B' l) ∧ M.det = evalAt x _ h (ω.c a a₁ : Γ(S.X, ω.U a ⊓ ω.U a₁)) := by
  obtain ⟨φ, rfl⟩ := pt_chart a x (h.trans (Scheme.Hom.preimage_mono _ inf_le_left))
  obtain ⟨φ', e2⟩ := pt_chart a₁ _ (h.trans (Scheme.Hom.preimage_mono _ inf_le_right))
  obtain ⟨v, e, g, b, hI, hBC⟩ := fr_ex ob (chartOfHodgeFrames o a).C φ
  obtain ⟨g', b', hI'⟩ := two_charts ob (chartOfHodgeFrames o a) (chartOfHodgeFrames o a₁) e2 hI
  obtain ⟨M, hM, hdet⟩ := o.chg a a₁ Ω φ φ' v e g g' b b' h hBC (baseChange_of_nb hI'.1) e2 hI.2 hI'.2
  have f1 := fr_of hs (chartOfHodgeFrames o a) hI
  have f2 := fr_of hs (chartOfHodgeFrames o a₁) hI'
  refine ⟨φ, φ', v, e, g, g', frameBasis f1, frameBasis f2, M, rfl, e2, hBC, baseChange_of_nb hI'.1,
    by rw [frameBasis_coe]; exact hI.2, by rw [frameBasis_coe]; exact hI'.2,
    by rw [frameBasis_coe, frameBasis_coe]; exact hM, hdet⟩

theorem data_at (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry) (ac : Act) (rc : RelCalc) {δ : D.G}
    {p₁ p₂ : S'.X ⟶ S.X} (hp₁ : HeckePointDescription S S' 1 p₁) (hp₂ : HeckePointDescription S S' δ p₂) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] {σ : R →+* Ω} (hσ : Function.Injective σ) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm σ) :
    ∃ (p p' : InfiniteLevelPoint₃ D (σ.comp s₀)) (u' : NaiveModuliObject₃ i' Ω) (u₁ u₂ : NaiveModuliObject₃ i Ω), IsImageAtLevel₃ i' p u' ∧ y ≫ S'.c = S'.pt σ u' ∧
      Rel δ p p' ∧ IsImageAtLevel₃ i p u₁ ∧ IsImageAtLevel₃ i p' u₂ ∧ y ≫ p₁ ≫ S.c = S.pt σ u₁ ∧ y ≫ p₂ ≫ S.c = S.pt σ u₂ := by
  obtain ⟨u', p, hu', hp⟩ := GenericFibrePointData.pt_data hs₀ lc S' hσ y hy
  obtain ⟨p', hpp'⟩ := ac k D Ω _ p δ (GenericFibrePointData.isUnit_discriminant_of_injective₂ hs₀ hσ)
  obtain ⟨u₁, hu₁⟩ := en k D Ω _ i p
  obtain ⟨u₂, hu₂⟩ := en k D Ω _ i p'
  exact ⟨p, p', u', u₁, u₂, hp, hu'.symm, hpp', hu₁, hu₂,
    hp₁.2 Ω σ p p u' u₁ y hσ ((rc k D Ω _).1 p) hp hu₁ hu'.symm, hp₂.2 Ω σ p p' u' u₂ y hσ hpp' hp hu₂ hu'.symm⟩

end
end GenericFibrePointData
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace CocycleRulesPointwise
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
  {S : Sh i s₀} {S' : Sh i' s₀} {ω : Coc S.X}

theorem theta_cocycle_left_at_point (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry)
    (ac : Act) (rc : RelCalc) (rg : RigidRel) {δ : D.G} {o : HodgeBundleLieFrames₂ S ω} {p₁ p₂ : S'.X ⟶ S.X} (hp₁ : HeckePointDescription S S' 1 p₁)
    (hp₂ : HeckePointDescription S S' δ p₂) {θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ}
    (hR : ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ) (a a₁ a' : ω.I) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {σ : R →+* Ω} (hσ : Function.Injective σ) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm σ)
    (h1 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (h2 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a₁ ⊓ p₂ ⁻¹ᵁ ω.U a'))
    (h3 : ⊤ ≤ (y ≫ p₁) ⁻¹ᵁ (ω.U a ⊓ ω.U a₁)) :
    evalAt y _ h1 (θ a a' : Γ(S'.X, _)) =
      evalAt (y ≫ p₁) _ h3 (ω.c a a₁ : Γ(S.X, _)) * evalAt y _ h2 (θ a₁ a' : Γ(S'.X, _)) := by
  obtain ⟨m, -, hR⟩ := hR
  obtain ⟨p, p', u', u₁, u₂, hp, hu', hpp', hu₁, hu₂, e₁, e₂⟩ := GenericFibrePointData.data_at hs₀ lc en ac rc hp₁ hp₂ hσ y hy
  obtain ⟨φ₁, φ₁', v₁, d₁, g₁, g₁', B₁, B₁', M, x1, x1', bc1, bc1', t1, t1', hM, hdet⟩ :=
    GenericFibrePointData.chart_at ob hs o a a₁ (y ≫ p₁) h3
  have hx2 : ⊤ ≤ (y ≫ p₂) ⁻¹ᵁ (ω.U a' ⊓ ω.U a') := fun z hz => ⟨(h1 hz).2, (h1 hz).2⟩
  obtain ⟨φ₂, -, v₂, d₂, g₂, -, B₂, -, -, x2, -, bc2, -, t2, -, -, -⟩ := GenericFibrePointData.chart_at ob hs o a' a' (y ≫ p₂) hx2
  obtain ⟨s₁, hs₁⟩ := GenericFibrePointData.exists_isLevelImageBy_chart o a bc1 hu₁ (by rw [← Category.assoc, ← x1]; simpa only [Category.assoc] using e₁)
  obtain ⟨s₂, hs₂⟩ := GenericFibrePointData.exists_isLevelImageBy_chart o a' bc2 hu₂ (by rw [← Category.assoc, ← x2]; simpa only [Category.assoc] using e₂)
  have hf : y ≫ p₁ ≫ S.f = spm σ := by rw [hp₁.1, hy]
  have hc : y ≫ (Iso.refl S'.X).hom ≫ S'.c = S'.pt σ u' := by rw [Iso.refl_hom, Category.id_comp]; exact hu'
  obtain ⟨φ, Dφ, N, hφ, hD, hN, hθ₁⟩ := hR Ω y a a' h1 φ₁ φ₂ v₁ v₂ d₁ d₂ g₁ g₂ B₁ B₂ σ p p' u' s₁ s₂ x1 x2
    bc1 bc2 t1 t2 hf hσ hp hc hpp' hs₁ hs₂
  obtain ⟨φ', Dφ', N', hφ', hD', hN', hθ₂⟩ := hR Ω y a₁ a' h2 φ₁' φ₂ v₁ v₂ d₁ d₂ g₁' g₂ B₁' B₂ σ p p' u' s₁ s₂ x1'
    x2 bc1' bc2 t1' t2 hf hσ hp hc hpp' hs₁ hs₂
  obtain rfl : φ = φ' := rg k D i Ω (σ.comp s₀) δ p v₁ v₂ s₁ φ φ' hs₁ fun x => (hφ x).trans (hφ' x).symm
  obtain rfl : Dφ = Dφ' := (lieD_holds Ω D.g D.g v₁.X v₂.X d₁ d₂ φ).unique hD hD'
  rw [hθ₁, hθ₂, ← hdet]
  exact GenericFibrePointData.det_left Dφ B₂ hM hN hN'

theorem theta_cocycle_right_at_point (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (hs₀ : Function.Injective s₀) (lc : LevelStructureCalculus) (en : Entry)
    (ac : Act) (rc : RelCalc) (rg : RigidRel) {δ : D.G} {o : HodgeBundleLieFrames₂ S ω} {p₁ p₂ : S'.X ⟶ S.X} (hp₁ : HeckePointDescription S S' 1 p₁)
    (hp₂ : HeckePointDescription S S' δ p₂) {θ : ∀ a a', Γ(S'.X, p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')ˣ}
    (hR : ThetaRel S' o (Iso.refl _) p₁ p₂ θ δ) (a a' a₂ : ω.I) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {σ : R →+* Ω} (hσ : Function.Injective σ) (y : Sp Ω ⟶ S'.X) (hy : y ≫ S'.f = spm σ)
    (h1 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a')) (h2 : ⊤ ≤ y ⁻¹ᵁ (p₁ ⁻¹ᵁ ω.U a ⊓ p₂ ⁻¹ᵁ ω.U a₂))
    (h3 : ⊤ ≤ (y ≫ p₂) ⁻¹ᵁ (ω.U a' ⊓ ω.U a₂)) :
    evalAt y _ h2 (θ a a₂ : Γ(S'.X, _)) =
      evalAt y _ h1 (θ a a' : Γ(S'.X, _)) * evalAt (y ≫ p₂) _ h3 (ω.c a' a₂ : Γ(S.X, _)) := by
  obtain ⟨m, -, hR⟩ := hR
  obtain ⟨p, p', u', u₁, u₂, hp, hu', hpp', hu₁, hu₂, e₁, e₂⟩ := GenericFibrePointData.data_at hs₀ lc en ac rc hp₁ hp₂ hσ y hy
  obtain ⟨φ₂, φ₂', v₂, d₂, g₂, g₂', B₂, B₂', M, x2, x2', bc2, bc2', t2, t2', hM, hdet⟩ :=
    GenericFibrePointData.chart_at ob hs o a' a₂ (y ≫ p₂) h3
  have hx1 : ⊤ ≤ (y ≫ p₁) ⁻¹ᵁ (ω.U a ⊓ ω.U a) := fun z hz => ⟨(h1 hz).1, (h1 hz).1⟩
  obtain ⟨φ₁, -, v₁, d₁, g₁, -, B₁, -, -, x1, -, bc1, -, t1, -, -, -⟩ := GenericFibrePointData.chart_at ob hs o a a (y ≫ p₁) hx1
  obtain ⟨s₁, hs₁⟩ := GenericFibrePointData.exists_isLevelImageBy_chart o a bc1 hu₁ (by rw [← Category.assoc, ← x1]; simpa only [Category.assoc] using e₁)
  obtain ⟨s₂, hs₂⟩ := GenericFibrePointData.exists_isLevelImageBy_chart o a' bc2 hu₂ (by rw [← Category.assoc, ← x2]; simpa only [Category.assoc] using e₂)
  have hf : y ≫ p₁ ≫ S.f = spm σ := by rw [hp₁.1, hy]
  have hc : y ≫ (Iso.refl S'.X).hom ≫ S'.c = S'.pt σ u' := by rw [Iso.refl_hom, Category.id_comp]; exact hu'
  obtain ⟨φ, Dφ, N, hφ, hD, hN, hθ₁⟩ := hR Ω y a a' h1 φ₁ φ₂ v₁ v₂ d₁ d₂ g₁ g₂ B₁ B₂ σ p p' u' s₁ s₂ x1 x2
    bc1 bc2 t1 t2 hf hσ hp hc hpp' hs₁ hs₂
  obtain ⟨φ', Dφ', N', hφ', hD', hN', hθ₂⟩ := hR Ω y a a₂ h2 φ₁ φ₂' v₁ v₂ d₁ d₂ g₁ g₂' B₁ B₂' σ p p' u' s₁ s₂ x1
    x2' bc1 bc2' t1 t2' hf hσ hp hc hpp' hs₁ hs₂
  obtain rfl : φ = φ' := rg k D i Ω (σ.comp s₀) δ p v₁ v₂ s₁ φ φ' hs₁ fun x => (hφ x).trans (hφ' x).symm
  obtain rfl : Dφ = Dφ' := (lieD_holds Ω D.g D.g v₁.X v₂.X d₁ d₂ φ).unique hD hD'
  rw [hθ₁, hθ₂, ← hdet]
  exact GenericFibrePointData.det_right Dφ B₂'.linearIndependent hM hN hN'


theorem ev_res {X : SmallScheme₄} {T : Type} [CommRing T] (x : Sp T ⟶ X) {U V : X.Opens} (hV : V ≤ U) (h : ⊤ ≤ x ⁻¹ᵁ V)
    (s : Γ(X, U)) : evalAt x V h (UniformisedCompactification.restrictSection₂ hV s) = evalAt x U (h.trans (Scheme.Hom.preimage_mono _ hV)) s :=
  UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res x hV h _ s

theorem ev_app {X Y : SmallScheme₄} {T : Type} [CommRing T] (x : Sp T ⟶ X) (f : X ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ (f ⁻¹ᵁ U))
    (s : Γ(Y, U)) : evalAt x _ h (f.app U s) = evalAt (x ≫ f) U (fun _ hz => h hz) s := by
  rw [UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp x f le_rfl h _ s, Scheme.Hom.app_eq_appLE]

end CocycleRulesPointwise


theorem thetaGlob_of (tl : ThetaLoc) (sp : SecPts) (rg : RigidRel) (ob : ObjectBaseChangeCompatibility) (lc : LevelStructureCalculus) (en : Entry) (ac : Act)
    (rc : RelCalc) : ThetaGlob := by
  intro k _ _ D i i' δ R _ _ _ s₀ S S' ω o p₁ p₂ hs₀ hok hok' hm hm' hsm hsm' hK hδ hp₁ hp₂ hM
  obtain ⟨θ, hD, hR⟩ := tl k D i i' δ R s₀ S S' ω o p₁ p₂ hs₀ hok hok' hm hm' hsm hsm' hK hδ hp₁ hp₂ hM
  refine ⟨θ, fun a a₁ a' => ?_, fun a a' a₂ => ?_, hD, hR⟩
  · apply sp k D i' R s₀ S' hs₀ hok' hm'
    intro Ω _ _ _ σ y h hσ hy
    rw [CocycleRulesPointwise.ev_res, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_app]
    exact CocycleRulesPointwise.theta_cocycle_left_at_point ob hok.2.2 hs₀ lc en ac rc rg hp₁ hp₂ hR a a₁ a' hσ y hy _ _ _
  · apply sp k D i' R s₀ S' hs₀ hok' hm'
    intro Ω _ _ _ σ y h hσ hy
    rw [CocycleRulesPointwise.ev_res, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_res, CocycleRulesPointwise.ev_app]
    exact CocycleRulesPointwise.theta_cocycle_right_at_point ob hok.2.2 hs₀ lc en ac rc rg hp₁ hp₂ hR a a' a₂ hσ y hy _ _ _
end MiddleDegreeVanishing.SG
end
end
