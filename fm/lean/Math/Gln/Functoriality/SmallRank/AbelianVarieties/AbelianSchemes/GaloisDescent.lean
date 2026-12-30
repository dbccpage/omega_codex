import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ValuationRingHomomorphisms
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.TorsionRigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianInertiaFixesTorsionPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.GaloisDescentMorphisms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.UniqueValuationExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfIntegralExtension
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms
open AbS

theorem tor_tr {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} {t t' : T ⟶ Sp R} (e : t = t')
    (n : ℕ) (y : X.Pt t) (h : n • y = 0) : X.L.IsTorsionPoint t' n ⟨y.1, y.2.trans e⟩ := by
  subst e; exact h

section
variable {O K Ω : Type} [CommRing O] [IsLocalRing O] [Field K] [Field Ω] [Algebra O K] [Algebra O Ω]
  [Algebra K Ω] [IsScalarTower O K Ω] {g g' : ℕ}

theorem tor_fix (X : AbS O g) (XΩ : AbS Ω g) (gX : XΩ.A ⟶ X.A) (hX : IsBC (algebraMap O Ω) X XΩ gX)
    (n : ℕ) (hn : IsUnit (n : O)) (A : ValuationSubring Ω) (hA : ∀ r : O, algebraMap O Ω r ∈ A)
    (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ A.inertiaSubgroupIn K) (x : XΩ.P Ω) (hx : n • x = 0) :
    spm (σ : Ω →+* Ω) ≫ x.1 ≫ gX = x.1 ≫ gX := by
  have := X.bundle.proper
  have h0 : n • (UnitaryAlgebraSetting.toB hX _ x) = 0 := by rw [← map_nsmul, hx, map_zero]
  have e : spm (algebraMap Ω Ω) ≫ spm (algebraMap O Ω) = spm (algebraMap O Ω) := by
    rw [AbelianSchemeRigidity.specMap_algebraMap_self_field, Category.id_comp]
  exact RelativeGroupLaw.specMap_comp_eq_self_of_mem_inertiaSubgroupIn_of_isTorsionPoint K X.L
    (fun t x y => X.comm t x y) n hn A hA σ hσ _ (tor_tr X e n _ h0)

theorem twist_eq [IsAlgClosed Ω] (X : AbS O g) (Y : AbS O g') (XΩ : AbS Ω g) (YΩ : AbS Ω g')
    (gX : XΩ.A ⟶ X.A) (gY : YΩ.A ⟶ Y.A) (hX : IsBC (algebraMap O Ω) X XΩ gX)
    (hY : IsBC (algebraMap O Ω) Y YΩ gY) (u : Hom XΩ YΩ) (l : ℕ) (hl : l.Prime) (hlu : IsUnit (l : O))
    (A : ValuationSubring Ω) (hA : ∀ r : O, algebraMap O Ω r ∈ A)
    (σ : Ω ≃ₐ[K] Ω) (hσ : σ ∈ A.inertiaSubgroupIn K) (cX : XΩ.A ⟶ XΩ.A) (cY : YΩ.A ⟶ YΩ.A)
    (hcX : cX ≫ gX = gX) (hcX' : cX ≫ XΩ.f = XΩ.f ≫ spm (σ : Ω →+* Ω))
    (hcY : cY ≫ gY = gY) (hcY' : cY ≫ YΩ.f = YΩ.f ≫ spm (σ : Ω →+* Ω)) :
    cX ≫ Hom.m u = Hom.m u ≫ cY := by
  have hs : (σ : Ω →+* Ω).comp (algebraMap O Ω) = algebraMap O Ω := by
    ext r
    have : algebraMap O Ω r = algebraMap K Ω (algebraMap O K r) := IsScalarTower.algebraMap_apply O K Ω r
    simp only [RingHom.coe_comp, Function.comp_apply, this]
    exact σ.commutes _
  have bX : IsBC (σ : Ω →+* Ω) XΩ XΩ cX :=
    IsBC.cancel hX (by rw [hs, hcX]; exact hX) hcX'
  have bY : IsBC (σ : Ω →+* Ω) YΩ YΩ cY :=
    IsBC.cancel hY (by rw [hs, hcY]; exact hY) hcY'
  obtain ⟨b, hb⟩ := bcHom_holds Ω Ω (σ : Ω →+* Ω) g g' XΩ XΩ cX YΩ YΩ cY bX bY
  have h1 : Hom.m (b u) ≫ cY = cX ≫ Hom.m u := (hb u).1
  have hpow : ∀ n : ℕ, IsUnit (((l ^ n : ℕ)) : O) := fun n => by
    rw [Nat.cast_pow]; exact hlu.pow n
  have hlΩ : (l : Ω) ≠ 0 := by
    have := (hlu.map (algebraMap O Ω))
    rw [map_natCast] at this
    exact this.ne_zero
  have hst : ∀ {m : ℕ} {Z : AbS Ω m} (z : Z.P Ω), z.1 ≫ Z.f = 𝟙 _ := fun z => by
    rw [z.2, AbelianSchemeRigidity.specMap_algebraMap_self_field]
  have fixX : ∀ (n : ℕ) (x : XΩ.P Ω), l ^ n • x = 0 → x.1 ≫ cX = spm (σ : Ω →+* Ω) ≫ x.1 := by
    intro n x hx
    apply hX.pb.hom_ext
    · rw [Category.assoc, hcX, Category.assoc, tor_fix X XΩ gX hX _ (hpow n) A hA σ hσ x hx]
    · rw [Category.assoc, hcX', ← Category.assoc, hst, Category.assoc, hst, Category.id_comp, Category.comp_id]
  have key : b u = u := by
    rw [← sub_eq_zero]
    refine AbelianSchemeRigidity.rigid_tor Ω g g' XΩ YΩ (b u - u) l hl hlΩ fun n x hx => ?_
    have hy : l ^ n • Hom.app u _ x = 0 := by rw [← map_nsmul, hx, map_zero]
    have e : Hom.app (b u) _ x = Hom.app u _ x := by
      apply Subtype.ext
      apply hY.pb.hom_ext
      · have t1 := tor_fix Y YΩ gY hY _ (hpow n) A hA σ hσ (Hom.app u _ x) hy
        rw [Hom.app_val] at t1 ⊢
        rw [Hom.app_val, ← t1, ← hcY, ← Category.assoc, Category.assoc x.1, h1, ← Category.assoc x.1,
          fixX n x hx]
        simp only [Category.assoc, hcY]
      · exact (Hom.app (b u) _ x).2.trans (Hom.app u _ x).2.symm
    have := map_sub (Pt.res YΩ x.1 x.2) (b u).1 u.1
    exact this.trans (sub_eq_zero.2 e)
  rw [← h1, key]
end

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {g g' : ℕ}

theorem gal_desc [IsGalois K Ω] (XK : AbS K g) (YK : AbS K g') (XΩ : AbS Ω g) (YΩ : AbS Ω g')
    (bX : XΩ.A ⟶ XK.A) (bY : YΩ.A ⟶ YK.A) (hbX : IsBC (algebraMap K Ω) XK XΩ bX)
    (hbY : IsBC (algebraMap K Ω) YK YΩ bY) (u : Hom XΩ YΩ)
    (hgal : ∀ (σ : Ω ≃ₐ[K] Ω) (cX : XΩ.A ⟶ XΩ.A) (cY : YΩ.A ⟶ YΩ.A), cX ≫ bX = bX →
      cX ≫ XΩ.f = XΩ.f ≫ spm ((σ : Ω →ₐ[K] Ω) : Ω →+* Ω) → cY ≫ bY = bY →
      cY ≫ YΩ.f = YΩ.f ≫ spm ((σ : Ω →ₐ[K] Ω) : Ω →+* Ω) → cX ≫ Hom.m u = Hom.m u ≫ cY) :
    ∃ uK : Hom XK YK, Hom.m u ≫ bY = bX ≫ Hom.m uK := by
  have := XK.bundle.proper
  have := YK.bundle.proper
  have : CompactSpace XK.A := QuasiCompact.compactSpace_of_compactSpace XK.f
  have : QuasiSeparatedSpace XK.A := quasiSeparatedSpace_of_quasiSeparated XK.f
  let eX := hbX.pb.isoPullback
  let eY := hbY.pb.isoPullback
  have eXf : eX.hom ≫ pullback.fst _ _ = bX := hbX.pb.isoPullback_hom_fst
  have eXs : eX.hom ≫ pullback.snd _ _ = XΩ.f := hbX.pb.isoPullback_hom_snd
  have eYf : eY.hom ≫ pullback.fst _ _ = bY := hbY.pb.isoPullback_hom_fst
  have eYs : eY.hom ≫ pullback.snd _ _ = YΩ.f := hbY.pb.isoPullback_hom_snd
  have eXf' : eX.inv ≫ bX = pullback.fst _ _ := hbX.pb.isoPullback_inv_fst
  have eXs' : eX.inv ≫ XΩ.f = pullback.snd _ _ := hbX.pb.isoPullback_inv_snd
  have eYf' : eY.inv ≫ bY = pullback.fst _ _ := hbY.pb.isoPullback_inv_fst
  have eYs' : eY.inv ≫ YΩ.f = pullback.snd _ _ := hbY.pb.isoPullback_inv_snd
  obtain ⟨m, hm, hfm, -⟩ := exists_unique_eq_pullback_map_of_forall_galois_twist_comp_eq K Ω XK.A YK.A
    XK.f YK.f (eX.inv ≫ Hom.m u ≫ eY.hom)
    (by rw [Category.assoc, Category.assoc, eYs, Hom.over, eXs'])
    (by
      intro σ hσ
      have h := hgal σ (eX.hom ≫ pullback.map XK.f _ XK.f _ (𝟙 _) (spm ((σ : Ω →ₐ[K] Ω) : Ω →+* Ω)) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫ eX.inv)
        (eY.hom ≫ pullback.map YK.f _ YK.f _ (𝟙 _) (spm ((σ : Ω →ₐ[K] Ω) : Ω →+* Ω)) (𝟙 _)
          (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, hσ]) ≫ eY.inv)
        (by simp only [Category.assoc, eXf', pullback.map, pullback.lift_fst, Category.comp_id]
            exact eXf)
        (by simp only [Category.assoc, eXs', pullback.map, pullback.lift_snd]
            rw [← Category.assoc, eXs])
        (by simp only [Category.assoc, eYf', pullback.map, pullback.lift_fst, Category.comp_id]
            exact eYf)
        (by simp only [Category.assoc, eYs', pullback.map, pullback.lift_snd]
            rw [← Category.assoc, eYs])
      have h2 := congrArg (fun t => eX.inv ≫ t ≫ eY.hom) h
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h2
      simpa only [Category.assoc] using h2)
  have hu : Hom.m u ≫ bY = bX ≫ m := by
    have h3 := congrArg (fun t => eX.hom ≫ t ≫ pullback.fst _ _) hfm
    simp only [Category.assoc, Iso.hom_inv_id_assoc, eYf, pullback.map, pullback.lift_fst] at h3
    rw [h3, ← Category.assoc, eXf]
  exact ⟨⟨⟨m, hm⟩, AbelianSchemeRigidity.isHom_descend (algebraMap K Ω) hbX hbY ⟨m, hm⟩ u hu⟩, hu⟩
end

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
open scoped Pointwise
noncomputable section
namespace UnitaryShimuraModels.GaloisDescentOfHomomorphisms
open AbS

theorem mem_inertia {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (𝒪 : ValuationSubring Ω) (Ok : ValuationSubring K) [HenselianLocalRing Ok]
    (hV : ∀ x : K, algebraMap K Ω x ∈ 𝒪 ↔ x ∈ Ok)
    (hres : ∀ a : 𝒪, ∃ (r : K) (h : algebraMap K Ω r ∈ 𝒪), residue 𝒪 a = residue 𝒪 ⟨_, h⟩)
    (σ : Ω ≃ₐ[K] Ω) : σ ∈ 𝒪.inertiaSubgroupIn K := by
  have hd : σ ∈ 𝒪.decompositionSubgroup K := by
    rw [MulAction.mem_stabilizer_iff]
    refine (ValuationSubring.forall_mem_iff_isIntegral_and_eq_of_henselianLocalRing Ok 𝒪 hV).2 (σ • 𝒪) ?_
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    have : σ⁻¹ • algebraMap K Ω x = algebraMap K Ω x := AlgEquiv.commutes _ x
    rw [this]; exact hV x
  refine ⟨⟨σ, hd⟩, ?_, rfl⟩
  refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r => ?_)
  obtain ⟨a, rfl⟩ := residue_surjective r
  obtain ⟨c, hc, e⟩ := hres a
  have hfix : (⟨σ, hd⟩ : 𝒪.decompositionSubgroup K) • (⟨_, hc⟩ : 𝒪) = ⟨_, hc⟩ :=
    Subtype.ext (AlgEquiv.commutes σ c)
  show (⟨σ, hd⟩ : 𝒪.decompositionSubgroup K) • residue 𝒪 a = residue 𝒪 a
  rw [e, ← ResidueField.residue_smul, hfix]

theorem exists_prime_unit (O : Type) [CommRing O] [IsLocalRing O] : ∃ l : ℕ, l.Prime ∧ IsUnit (l : O) := by
  by_cases h2 : IsUnit ((2 : ℕ) : O)
  · exact ⟨2, Nat.prime_two, h2⟩
  by_cases h3 : IsUnit ((3 : ℕ) : O)
  · exact ⟨3, Nat.prime_three, h3⟩
  exfalso
  have m2 : ((2 : ℕ) : O) ∈ maximalIdeal O := (mem_maximalIdeal _).2 h2
  have m3 : ((3 : ℕ) : O) ∈ maximalIdeal O := (mem_maximalIdeal _).2 h3
  have := Ideal.sub_mem _ m3 m2
  have e : ((3 : ℕ) : O) - ((2 : ℕ) : O) = 1 := by norm_num
  rw [e] at this
  exact (mem_maximalIdeal _).1 this isUnit_one

theorem hom_desc {O Ω : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] [FaithfulSMul O Ω] [Algebra.IsAlgebraic O Ω]
    (𝒪 : ValuationSubring Ω) (ι : O →+* 𝒪) [IsLocalHom ι] (hι : 𝒪.subtype.comp ι = algebraMap O Ω)
    (hres : Function.Surjective ((residue 𝒪).comp ι)) {g g' : ℕ} (X : AbS O g) (Y : AbS O g')
    (XΩ : AbS Ω g) (YΩ : AbS Ω g') (gX : XΩ.A ⟶ X.A) (gY : YΩ.A ⟶ Y.A)
    (hX : IsBC (algebraMap O Ω) X XΩ gX) (hY : IsBC (algebraMap O Ω) Y YΩ gY) (u : Hom XΩ YΩ) :
    ∃ u₀ : Hom X Y, Hom.m u ≫ gY = gX ≫ Hom.m u₀ := by
  let K := FractionRing O
  let _ : Algebra K Ω := FractionRing.liftAlgebra O Ω
  have : IsScalarTower O K Ω := inferInstance
  have hιa : ∀ r : O, ((ι r : 𝒪) : Ω) = algebraMap O Ω r := fun r => congrArg (· r) hι
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective O K)
  have : CharZero K := (RingHom.charZero_iff (algebraMap K Ω).injective).2 inferInstance
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois K Ω := { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField, to_normal := IsAlgClosure.normal K Ω }
  let Ok : ValuationSubring K := 𝒪.comap (algebraMap K Ω)
  have hmem : ∀ r : O, algebraMap O K r ∈ Ok := fun r => by
    show algebraMap K Ω (algebraMap O K r) ∈ 𝒪
    rw [← IsScalarTower.algebraMap_apply, ← hιa]; exact (ι r).2
  let ρ : O →+* Ok := (algebraMap O K).codRestrict Ok.toSubring hmem
  let _ : Algebra O Ok := ρ.toAlgebra
  have hsurj : Function.Surjective (algebraMap O Ok) := by
    rintro ⟨x, hx⟩
    have hx' : algebraMap K Ω x ∈ 𝒪 := hx
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r, Subtype.ext hr⟩
    · by_cases h0 : x = 0
      · exact ⟨0, Subtype.ext (by show algebraMap O K 0 = x; rw [h0, map_zero])⟩
      have hu : IsUnit r := by
        apply isUnit_of_map_unit ι
        have e1 : ((ι r : 𝒪) : Ω) * algebraMap K Ω x = 1 := by
          rw [hιa, IsScalarTower.algebraMap_apply O K Ω, ← map_mul]
          show algebraMap K Ω (algebraMap O K r * x) = 1
          rw [hr, inv_mul_cancel₀ h0, map_one]
        exact IsUnit.of_mul_eq_one (⟨_, hx'⟩ : 𝒪) (Subtype.ext e1)
      obtain ⟨s, hs⟩ := hu.exists_right_inv
      refine ⟨s, Subtype.ext ?_⟩
      show algebraMap O K s = x
      have : algebraMap O K r * algebraMap O K s = 1 := by rw [← map_mul, hs, map_one]
      rw [hr] at this
      exact ((inv_mul_eq_one₀ h0).1 this).symm
  have : Algebra.IsIntegral O Ok := ⟨fun x => by obtain ⟨r, rfl⟩ := hsurj x; exact isIntegral_algebraMap⟩
  have : HenselianLocalRing Ok := HenselianLocalRing.of_isIntegral_of_isLocalRing (R := O)
  obtain ⟨l, hl, hlu⟩ := exists_prime_unit O
  have hA : ∀ r : O, algebraMap O Ω r ∈ 𝒪 := fun r => by rw [← hιa]; exact (ι r).2
  have hin : ∀ σ : Ω ≃ₐ[K] Ω, σ ∈ 𝒪.inertiaSubgroupIn K := fun σ =>
    mem_inertia 𝒪 Ok (fun x => Iff.rfl) (fun a => by
      obtain ⟨r, hr⟩ := hres (residue 𝒪 a)
      refine ⟨algebraMap O K r, by rw [← IsScalarTower.algebraMap_apply]; exact hA r, ?_⟩
      rw [← hr]
      show residue 𝒪 (ι r) = _
      congr 1
      apply Subtype.ext
      show ((ι r : 𝒪) : Ω) = algebraMap K Ω (algebraMap O K r)
      rw [hιa, IsScalarTower.algebraMap_apply O K Ω]) σ
  have e0 : (algebraMap K Ω).comp (algebraMap O K) = algebraMap O Ω := (IsScalarTower.algebraMap_eq O K Ω).symm
  obtain ⟨XK, cX, bX, hcX, hbX, ebX⟩ := AbelianSchemeRigidity.exists_intermediate_baseChange (algebraMap O K) (algebraMap K Ω) X XΩ gX
    (by rw [e0]; exact hX) bcEx_holds
  obtain ⟨YK, cY, bY, hcY, hbY, ebY⟩ := AbelianSchemeRigidity.exists_intermediate_baseChange (algebraMap O K) (algebraMap K Ω) Y YΩ gY
    (by rw [e0]; exact hY) bcEx_holds
  obtain ⟨uK, huK⟩ := gal_desc XK YK XΩ YΩ bX bY hbX hbY u (fun σ dX dY h1 h2 h3 h4 =>
    twist_eq (K := K) X Y XΩ YΩ gX gY hX hY u l hl hlu 𝒪 hA σ (hin σ) dX dY
      (by rw [← ebX, ← Category.assoc, h1]) h2 (by rw [← ebY, ← Category.assoc, h3]) h4)
  obtain ⟨u₀, hu₀⟩ := AbelianSchemeRigidity.neron_homExtendsOverDvr_holds O K g g' X Y XK YK cX cY hcX hcY uK
  refine ⟨u₀, ?_⟩
  rw [← ebY, ← ebX, ← Category.assoc, huK, Category.assoc, hu₀, Category.assoc]

end UnitaryShimuraModels.GaloisDescentOfHomomorphisms
end
end
