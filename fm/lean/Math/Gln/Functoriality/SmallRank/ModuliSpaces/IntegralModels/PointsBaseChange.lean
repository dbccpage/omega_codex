import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.KernelInclusion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.NilpotentLiftAffine
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteAlgebraLocalDecomposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteDomainIsLocal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.EtaleSectionLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianHomSchemeRepresentable
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.LevelGroupConjugation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

section
variable {R S : Type} [CommRing R] [CommRing S] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
theorem zero_ideal {T : Type} [CommRing T] [Algebra R T] (x : X.P T) : ∃ J : Ideal T,
    ∀ (T' : Type) [CommRing T'] [Algebra R T'] (h : T →ₐ[R] T'), P.map X h x = 0 ↔ J ≤ RingHom.ker h.toRingHom := by
  have := X.bundle.proper
  obtain ⟨J, hJ⟩ := Md.IsClosedCondition.eq X.f x.1 (0 : X.P T).1 (x.2.trans (0 : X.P T).2.symm)
  refine ⟨J, fun T' _ _ h => ?_⟩
  rw [← hJ, ← map_zero (P.map X h)]
  exact Subtype.ext_iff
theorem map_inj {T T' : Type} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (h : T →ₐ[R] T')
    (hh : Function.Injective h) : Function.Injective (P.map X h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨J, hJ⟩ := zero_ideal x
  rw [← UnitaryShimuraModels.Lie.map_id x, hJ]
  intro a ha
  exact hh (((hJ _ h).1 hx ha).trans (map_zero h).symm)
theorem fac_aff {T : Type} [CommRing T] [IsLocalRing T] {Z : SmallScheme₄} (x : Sp T ⟶ Z) (U : Z.Opens)
    (hU : x (closedPoint T) ∈ U) : ∃ x' : Sp T ⟶ U, x' ≫ U.ι = x := by
  refine ⟨IsOpenImmersion.lift U.ι x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨y, rfl⟩
  have : y ∈ x ⁻¹ᵁ U := by rw [Scheme.preimage_eq_top_of_closedPoint_mem x hU]; trivial
  simpa using this
theorem lift_pt {T : Type} [CommRing T] [IsLocalRing T] [Algebra R T] (J : Ideal T) (hJ : IsNilpotent J)
    (hJ' : J ≠ ⊤) (x : X.P (T ⧸ J)) : ∃ y : X.P T, P.map X (Ideal.Quotient.mkₐ R J) y = x := by
  have := X.bundle.smooth
  have := Ideal.Quotient.nontrivial_iff.2 hJ'
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := X.A.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x.1 (closedPoint _))) isOpen_univ
  change X.A.Opens at U
  obtain ⟨x', hx'⟩ := fac_aff x.1 U hx
  have : IsAffine U := hU
  obtain ⟨y, h1, h2⟩ := Smooth.exists_lift_comp_eq_of_isNilpotent_of_isAffine (U.ι ≫ X.f) J hJ
    (spm (algebraMap R T)) x' (by rw [reassoc_of% hx', x.2, ← AbS.specMap_comp₂₈]; try rfl)
  exact ⟨⟨y ≫ U.ι, by rw [Category.assoc, h1]⟩, Subtype.ext (by
    rw [UnitaryShimuraModels.Lie.map_val, ← hx', ← h2]; exact (Category.assoc _ _ _).symm)⟩
variable {σ : R →+* S} {X' : AbS S g} {Y' : AbS S g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}
theorem point_baseChange_app (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {φ' : Hom X' Y'}
    (h : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) {T : SmallScheme₄} {t' : T ⟶ Sp S} {u : T ⟶ Sp R} (hu : t' ≫ spm σ = u)
    (x : X'.Pt t') : Obj.pu hY t' u hu (Hom.app φ' _ x) = Hom.app φ _ (Obj.pu hX t' u hu x) :=
  Subtype.ext (by simp only [Obj.pushforwardPoint_val, Hom.app_val, Category.assoc, h])
theorem pu_eq_zero_iff (hX : IsBC σ X X' gX) {T : SmallScheme₄} {t' : T ⟶ Sp S} {u : T ⟶ Sp R} (hu : t' ≫ spm σ = u)
    (x : X'.Pt t') : Obj.pu hX t' u hu x = 0 ↔ x = 0 := map_eq_zero_iff _ (Obj.pushforwardPoint_injective hX _ _ hu)
theorem exists_hom_baseChange₂ (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (φ : Hom X Y) :
    ∃ φ' : Hom X' Y', Hom.m φ' ≫ gY = gX ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g' X X' gX Y Y' gY hX hY
  exact ⟨b φ, (hb φ).1⟩
theorem hom_ext_of_baseChange₂ (hY : IsBC σ Y Y' gY) {φ φ' : Hom X' Y'} (h : Hom.m φ ≫ gY = Hom.m φ' ≫ gY) : φ = φ' :=
  Hom.ext' (hY.pb.hom_ext h (by rw [Hom.over, Hom.over]))
theorem desc_eq [IsNoetherianRing R] (hX : IsBC σ X X' gX)
    (hσ : (Function.Surjective σ ∧ IsNilpotent (RingHom.ker σ)) ∨ Function.Injective σ) {φ ψ : Hom X Y}
    (h : gX ≫ Hom.m φ = gX ≫ Hom.m ψ) : φ = ψ := by
  obtain ⟨Y', gY, hY⟩ := bcEx_holds R S σ g' Y
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g' X X' gX Y Y' gY hX hY
  rw [← sub_eq_zero]
  refine rigid_holds₂.1 R S σ g g' X X' gX Y _ hX hσ ?_
  rw [← (hb _).1, ← (hb _).1, map_sub, map_zero, (hb ψ).2 (b φ) ((hb φ).1.trans h), sub_self]
theorem baseChange_nsmul_id_comm (hX : IsBC σ X X' gX) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ gX = gX ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g X X' gX X X' gX hX hX
  rw [← (hb _).1, map_nsmul, ← (hb (Hom.id X)).2 (Hom.id X') (by simp)]
theorem exists_baseChange_factor {S' : Type} [CommRing S'] {τ : S →+* S'} {X'' : AbS S' g} {G : X''.A ⟶ X.A}
    (hX : IsBC σ X X' gX) (h : IsBC (τ.comp σ) X X'' G) : ∃ a : X''.A ⟶ X'.A, a ≫ gX = G ∧ IsBC τ X' X'' a := by
  have w : G ≫ X.f = (X''.f ≫ spm τ) ≫ spm σ := by rw [h.pb.w, AbS.specMap_comp₂₈, Category.assoc]
  have e := hX.pb.lift_fst _ _ w
  exact ⟨_, e, IsBC.cancel hX (e.symm ▸ h) (hX.pb.lift_snd _ _ w)⟩
end
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {t : ℕ}
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S']
theorem lIso_pb_iff_pbc_cl_sub_cl_mem_Loc {g : ℕ} {X : AbS R g} {A : SmallScheme₄} (m : X.A ⟶ A) {M : A.Modules} {N : X.A.Modules} (hM : Inv M)
    (hN : Inv N) : LocallyIsomorphicOnBase X (pb m M) N ↔ pbc m (cl M hM) - cl N hN ∈ Cl.Loc X.f := locIso_iff _ (invertible_pullback _ hM) hN
theorem pObj_baseChange_comp {σ : R →+* S} {τ : S →+* S'} {u : PObj D t R} {u' : PObj D t S} {u'' : PObj D t S'} {a b}
    (h : u.IsPolarisedObjectBaseChange σ u' a) (h' : u'.IsPolarisedObjectBaseChange τ u'' b) : u.IsPolarisedObjectBaseChange (τ.comp σ) u'' (b ≫ a) := by
  refine ⟨h.1.comp h'.1, fun c => by rw [reassoc_of% h'.2.1 c, h.2.1, Category.assoc], ?_⟩
  have h1 := picPullback_mem_loc_of_mem_loc _ _ _ h'.1.pb.w ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u.inv u'.inv).1 h.2.2)
  have h2 := add_mem h1 ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u'.inv u''.inv).1 h'.2.2)
  rw [map_sub, picPullback_comp, sub_add_sub_cancel] at h2
  exact (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u.inv u''.inv).2 h2
theorem pObj_baseChange_factor {σ : R →+* S} {τ : S →+* S'} {u : PObj D t R} {u' : PObj D t S} {u'' : PObj D t S'} {a G}
    (h : u.IsPolarisedObjectBaseChange σ u' a) (h' : u.IsPolarisedObjectBaseChange (τ.comp σ) u'' G) : ∃ b, b ≫ a = G ∧ u'.IsPolarisedObjectBaseChange τ u'' b := by
  obtain ⟨b, rfl, hb⟩ := exists_baseChange_factor h.1 h'.1
  refine ⟨b, rfl, hb, fun c => h.1.pb.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, h'.2.1, Category.assoc, Category.assoc, h.2.1]
  · rw [Category.assoc, Category.assoc, Hom.over, hb.pb.w, reassoc_of% Hom.over]
  have h1 := picPullback_mem_loc_of_mem_loc _ _ _ hb.pb.w ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u.inv u'.inv).1 h.2.2)
  have h2 := sub_mem ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u.inv u''.inv).1 h'.2.2) h1
  rw [map_sub, picPullback_comp, sub_sub_sub_cancel_left] at h2
  exact (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u'.inv u''.inv).2 h2
theorem exists_pobj_baseChange (σ : R →+* S) (u : PObj D t R) : ∃ u' a, u.IsPolarisedObjectBaseChange σ u' a := (moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds k D R S σ).2.1 t u
theorem olin_baseChange {σ : R →+* S} {u v : PObj D t R} {u' v' : PObj D t S} {a b} (hu : u.IsPolarisedObjectBaseChange σ u' a) (hv : v.IsPolarisedObjectBaseChange σ v' b)
    {θ : Hom u.X v.X} {θ' : Hom u'.X v'.X} (h : Hom.m θ' ≫ b = a ≫ Hom.m θ) (l : IsOrderLinearHom u.i v.i θ) :
    IsOrderLinearHom u'.i v'.i θ' := fun c => hom_ext_of_baseChange₂ hv.1 (by
  simp only [Hom.comp_m, Category.assoc]
  rw [h, reassoc_of% hu.2.1, hv.2.1, reassoc_of% h, Lvc.isOrderLinearHom_iff.1 l c])
theorem exists_isIsoBy_baseChange {σ : R →+* S} {u v : PObj D t R} {u' v' : PObj D t S} {a b} (hu : u.IsPolarisedObjectBaseChange σ u' a) (hv : v.IsPolarisedObjectBaseChange σ v' b)
    {θ : Hom u.X v.X} (h : u.IsIsoBy v θ) : ∃ θ', u'.IsIsoBy v' θ' ∧ Hom.m θ' ≫ b = a ≫ Hom.m θ := by
  obtain ⟨θ', e⟩ := exists_hom_baseChange₂ hu.1 hv.1 θ
  have := h.1
  obtain ⟨ψ, hψ⟩ := Lvc.exists_inv θ
  obtain ⟨ψ', e'⟩ := exists_hom_baseChange₂ hv.1 hu.1 ψ
  refine ⟨θ', ⟨⟨Hom.m ψ', ?_, ?_⟩, olin_baseChange hu hv e h.2.1, ?_⟩, e⟩
  · exact congrArg Hom.m (hom_ext_of_baseChange₂ hu.1 (φ := Hom.comp ψ' θ') (φ' := Hom.id _) (by simp [e', reassoc_of% e, hψ]))
  · exact congrArg Hom.m (hom_ext_of_baseChange₂ hv.1 (φ := Hom.comp θ' ψ') (φ' := Hom.id _) (by simp [e, reassoc_of% e', hψ]))
  have h1 := picPullback_mem_loc_of_mem_loc _ _ _ hu.1.pb.w ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ v.inv u.inv).1 h.2.2)
  have h2 := picPullback_mem_loc_of_mem_loc u'.X.f (Hom.m θ') (𝟙 _) (by simp [Hom.over]) ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ v.inv v'.inv).1 hv.2.2)
  have h3 := add_mem (sub_mem h1 h2) ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u.inv u'.inv).1 hu.2.2)
  rw [map_sub, map_sub, picPullback_comp, picPullback_comp, e] at h3
  refine (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ v'.inv u'.inv).2 ?_
  convert h3 using 1; abel
theorem iso_comp {u v z : PObj D t R} {θ θ'} (h : u.IsIsoBy v θ) (h' : v.IsIsoBy z θ') :
    u.IsIsoBy z (Hom.comp θ' θ) := by
  have := h.1; have := h'.1
  refine ⟨by rw [Hom.comp_m]; infer_instance, HeckeRelationCalculus.oLinear_comp h.2.1 h'.2.1, (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ z.inv u.inv).2 ?_⟩
  have h2 := picPullback_mem_loc_of_mem_loc u.X.f (Hom.m θ) (𝟙 _) (by simp [Hom.over]) ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ z.inv v.inv).1 h'.2.2)
  have h3 := add_mem h2 ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ v.inv u.inv).1 h.2.2)
  rwa [map_sub, picPullback_comp, sub_add_sub_cancel] at h3
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

section
variable {O : Type} [CommRing O] {g g' : ℕ} {X : AbS O g} {Y : AbS O g'}
def Inf {T : Type} [CommRing T] [Algebra O T] (x : X.P T) : Prop :=
  ∀ (K : Type) [Field K] [Algebra O K] (u : T →ₐ[O] K), P.map X u x = 0
variable {G : Type} [CommRing G] [Algebra O G]
theorem sep_pts [Module.Free O G] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω]
    [Module.Finite O G] (hi : Function.Injective (algebraMap O Ω)) (x₀ : X.P G) (n : ℕ) (hn : 0 < n) (h0 : n • x₀ = 0)
    (hu : ∀ (T : Type) [CommRing T] [Algebra O T] (h h' : G →ₐ[O] T), P.map X h x₀ = P.map X h' x₀ → h = h')
    (a : G) (ha : ∀ h : G →ₐ[O] Ω, h a = 0) : a = 0 := by
  obtain ⟨d⟩ := (lieEx_holds O g X).1
  have hur : Algebra.FormallyUnramified Ω (Ω ⊗[O] G) := by
    rw [Algebra.FormallyUnramified.iff_comp_injective]
    intro T _ _ I hI f₁ f₂ e
    let _ : Algebra O T := ((algebraMap Ω T).comp (algebraMap O Ω)).toAlgebra
    have : IsScalarTower O Ω T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let h₁ : G →ₐ[O] T := (f₁.restrictScalars O).comp Algebra.TensorProduct.includeRight
    let h₂ : G →ₐ[O] T := (f₂.restrictScalars O).comp Algebra.TensorProduct.includeRight
    have e' : (Ideal.Quotient.mkₐ O I).comp h₁ = (Ideal.Quotient.mkₐ O I).comp h₂ :=
      AlgHom.ext fun y => congrArg (fun f : Ω ⊗[O] G →ₐ[Ω] T ⧸ I => f (1 ⊗ₜ y)) e
    obtain ⟨ξ, hξ⟩ := (d.range T I (by rwa [← pow_two]) (P.map X h₁ x₀ - P.map X h₂ x₀)).2 (by
      rw [map_sub, UnitaryShimuraModels.Lie.map_map, UnitaryShimuraModels.Lie.map_map, e', sub_self])
    have h1 : n • ξ = 0 := d.inj T I (by rwa [← pow_two]) (by
      rw [map_nsmul, hξ, smul_sub, ← map_nsmul, ← map_nsmul, h0, map_zero, map_zero, map_zero, sub_zero])
    have hun : IsUnit (n : T) := by
      rw [← map_natCast (algebraMap Ω T)]; exact (Nat.cast_ne_zero.2 hn.ne').isUnit.map _
    rw [← Nat.cast_smul_eq_nsmul T, hun.smul_eq_zero] at h1
    rw [h1, map_zero, eq_comm, sub_eq_zero] at hξ
    have := hu T _ _ hξ
    exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) this
  have hred := Algebra.FormallyUnramified.isReduced_of_field Ω (Ω ⊗[O] G)
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : G →ₐ[O] Ω ⊗[O] G) :=
    Algebra.TensorProduct.includeRight_injective hi
  apply hinj
  rw [map_zero]
  refine IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 fun J hJ => ?_)
  let f : (Ω ⊗[O] G ⧸ J) →ₐ[Ω] Ω := IsAlgClosed.lift
  have := ha (((f.comp (Ideal.Quotient.mkₐ Ω J)).restrictScalars O).comp Algebra.TensorProduct.includeRight)
  have hf : Function.Injective f := by
    have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ω) (K := Ω ⊗[O] G ⧸ J)
    intro x y hxy
    obtain ⟨x, rfl⟩ := hb.2 x
    obtain ⟨y, rfl⟩ := hb.2 y
    rw [f.commutes, f.commutes] at hxy
    exact congrArg _ hxy
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hf (this.trans (map_zero f).symm))
theorem fac_res [Module.Finite O G] {κ K : Type} [Field κ] [IsAlgClosed κ] [Algebra O κ] [Field K] [Algebra O K]
    (u : κ →ₐ[O] K) (h : G →ₐ[O] K) : ∃ h' : G →ₐ[O] κ, u.comp h' = h := by
  let _ : Algebra κ K := u.toRingHom.toAlgebra
  have : IsScalarTower O κ K := IsScalarTower.of_algebraMap_eq fun r => (u.commutes r).symm
  have hr : ∀ a, h a ∈ u.range := fun a => by
    have h1 : IsIntegral κ (h a) := ((Algebra.IsIntegral.isIntegral (R := O) a).map h).tower_top
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h1))
  refine ⟨(AlgEquiv.ofInjectiveField u).symm.toAlgHom.comp (h.codRestrict u.range hr), AlgHom.ext fun a => ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField u).apply_symm_apply ⟨h a, hr a⟩)
theorem inf_of_ker {S : ∀ (T : Type) [CommRing T] [Algebra O T], X.P T → Prop} {n : ℕ} (hS : Ord X S n)
    (φ : Hom X Y) {κ : Type} [Field κ] [IsAlgClosed κ] [Algebra O κ] (hs : Function.Surjective (algebraMap O κ))
    (H : ∀ x : X.P κ, S κ x → Hom.app φ _ x = 0 → x = 0) {T : Type} [CommRing T] [Algebra O T]
    (hT : ∀ r : O, algebraMap O κ r = 0 → IsNilpotent (algebraMap O T r)) (x : X.P T) (h1 : S T x)
    (h2 : Hom.app φ _ x = 0) : Inf x := by
  intro K _ _ v
  obtain ⟨G, _, _, x₀, _, _, -, hG⟩ := hS
  obtain ⟨h, rfl⟩ := (hG T x).1.1 h1
  have hk : RingHom.ker (Algebra.ofId O κ) ≤ RingHom.ker (Algebra.ofId O K) := fun r hr => by
    have := ((hT r hr).map v).eq_zero
    rwa [v.commutes] at this
  let u : κ →ₐ[O] K := (Ideal.Quotient.liftₐ _ (Algebra.ofId O K) hk).comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId O κ) hs).symm.toAlgHom
  obtain ⟨h', e⟩ := fac_res u (v.comp h)
  rw [UnitaryShimuraModels.Lie.map_map, ← e, ← UnitaryShimuraModels.Lie.map_map, H (P.map X h' x₀) ((hG κ _).1.2 ⟨h', rfl⟩), map_zero]
  apply map_inj u u.toRingHom.injective
  rw [← UnitaryShimuraModels.Lie.app_map, UnitaryShimuraModels.Lie.map_map, e, ← UnitaryShimuraModels.Lie.map_map, UnitaryShimuraModels.Lie.app_map, h2, map_zero, map_zero]
theorem ker_of_inf [HenselianLocalRing O] {S : ∀ (T : Type) [CommRing T] [Algebra O T], X.P T → Prop} {n : ℕ}
    (hS : Ord X S n) (φ : Hom X Y) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω]
    (hi : Function.Injective (algebraMap O Ω)) (𝒪 : ValuationSubring Ω) [Algebra O 𝒪] [IsScalarTower O 𝒪 Ω]
    [IsLocalHom (algebraMap O 𝒪)] (hs : Function.Surjective (algebraMap O (ResidueField 𝒪)))
    (m : ℕ) (hm : 0 < m) (S0 : S O 0) (Sm : ∀ (T : Type) [CommRing T] [Algebra O T] (x : X.P T), S T x → m • x = 0)
    (H : ∀ z : X.P 𝒪, S 𝒪 z → P.map X (IsScalarTower.toAlgHom O 𝒪 (ResidueField 𝒪)) z = 0 → Hom.app φ _ z = 0)
    {T : Type} [CommRing T] [Algebra O T] (x : X.P T) (h1 : S T x) (h2 : Inf x) : Hom.app φ _ x = 0 := by
  obtain ⟨G, _, _, x₀, _, _, -, hG⟩ := hS
  obtain ⟨h, rfl⟩ := (hG T x).1.1 h1
  obtain ⟨e, he⟩ := (hG O 0).1.1 S0
  obtain ⟨J, hJ⟩ := zero_ideal (Hom.app φ _ x₀)
  obtain ⟨_, ε, h3, h4, h5, -⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite (R := O) (S := G)
  have es : Function.Surjective e := fun r => ⟨algebraMap O G r, e.commutes r⟩
  let 𝔫 : MaximalSpectrum G := ⟨(maximalIdeal O).comap e, Ideal.comap_isMaximal_of_surjective e es⟩
  have hu : IsUnit (e (ε 𝔫)) := by by_contra hc; exact h4 𝔫 hc
  have key : ∀ j ∈ J, ε 𝔫 * j = 0 := fun j hj => by
    refine sep_pts hi x₀ m hm (Sm G x₀ ((hG G x₀).1.2 ⟨_, UnitaryShimuraModels.Lie.map_id x₀⟩)) (fun T _ _ => (hG T 0).2) _ fun f => ?_
    have hf : ∀ a, ∃ b : 𝒪, algebraMap 𝒪 Ω b = f a := fun a =>
      IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := O) a).map f).tower_top
    choose f' hf' using hf
    have inj : Function.Injective (algebraMap 𝒪 Ω) := Subtype.val_injective
    let F : G →ₐ[O] 𝒪 :=
      { toFun := f', map_one' := inj (by simp only [hf', map_one]), map_mul' := fun _ _ => inj (by simp only [hf', map_mul])
        map_zero' := inj (by simp only [hf', map_zero]), map_add' := fun _ _ => inj (by simp only [hf', map_add])
        commutes' := fun r => inj (by rw [hf', f.commutes, ← IsScalarTower.algebraMap_apply]) }
    rw [← hf']; change algebraMap 𝒪 Ω (F _) = 0
    rw [map_mul]
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 ((h3.idem 𝔫).map F) with h6 | h6
    · rw [h6, zero_mul, map_zero]
    let r := (IsScalarTower.toAlgHom O 𝒪 (ResidueField 𝒪)).comp F
    have rs : Function.Surjective r := fun y => by
      obtain ⟨a, rfl⟩ := hs y; exact ⟨algebraMap O G a, r.commutes a⟩
    have h7 : 𝔫 = ⟨RingHom.ker r, RingHom.ker_isMaximal_of_surjective r rs⟩ := by
      by_contra hc
      have : r (ε 𝔫) = 0 := h5 _ _ hc
      rw [AlgHom.comp_apply, h6, map_one] at this
      exact one_ne_zero this
    have h8 : r = (Algebra.ofId O _).comp e := AlgHom.ext fun a => by
      have : a - algebraMap O G (e a) ∈ 𝔫.asIdeal := by
        change e _ ∈ maximalIdeal O; simp
      rw [h7] at this
      have h9 : r (a - algebraMap O G (e a)) = 0 := this
      rwa [map_sub, r.commutes, sub_eq_zero] at h9
    have h10 := H (P.map X F x₀) ((hG _ _).1.2 ⟨F, rfl⟩) (by
      rw [UnitaryShimuraModels.Lie.map_map]; change P.map X r x₀ = 0
      rw [h8, ← UnitaryShimuraModels.Lie.map_map, he, map_zero])
    rw [UnitaryShimuraModels.Lie.app_map, hJ] at h10
    have : F j = 0 := h10 hj
    rw [this, mul_zero, map_zero]
  have hun : IsUnit (h (ε 𝔫)) := by
    by_contra hc
    obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hc
    let _ := Ideal.Quotient.field M
    have h6 := h2 (T ⧸ M) (Ideal.Quotient.mkₐ O M)
    rw [UnitaryShimuraModels.Lie.map_map] at h6
    have h7 := (hG _ 0).2 _ ((Algebra.ofId O _).comp e) (by rw [h6, ← UnitaryShimuraModels.Lie.map_map, he, map_zero])
    have h8 := congrArg (fun f => f (ε 𝔫)) h7
    simp only [AlgHom.comp_apply] at h8
    exact (h8 ▸ hu.map (Algebra.ofId O (T ⧸ M))).ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 hm)
  rw [UnitaryShimuraModels.Lie.app_map, hJ]
  intro j hj
  have := congrArg h (key j hj)
  rwa [map_mul, map_zero, hun.mul_right_eq_zero] at this
end
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
theorem b0_mem : D.τ l.b₀ ∈ w.asIdeal := by
  have := (l.τ_pow 1 l.b₀).2 ⟨1, 0, by simp⟩
  rwa [pow_one] at this
theorem isUnit_dis_of_ov {R : Type} [CommRing R] [IsLocalRing R] {s : 𝓞 k →+* R} (hs : l.LiesOverPlace₃ s) : IsUnit (s D.dis) := by
  by_contra hc
  have : w.asIdeal = (maximalIdeal R).comap s := w.isMaximal.eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal R).ne_top) hs
  exact l.dis_notMem (this ▸ hc)
theorem b_kill {R : Type} [CommRing R] [IsLocalRing R] {s : 𝓞 k →+* R} (hs : l.LiesOverPlace₃ s) {X : AbS R D.g}
    {ι : D.O →+* End X} (hK : KottwitzCondition₂ D s X ι) {T : Type} [CommRing T] [Algebra R T] (J : Ideal T) (hJ : J * J = ⊥)
    (hm : ∀ r ∈ maximalIdeal R, ∀ a : J, r • a = 0) (x : X.P T) (hx : P.map X (Ideal.Quotient.mkₐ R J) x = 0) :
    orderActionOnPoints ι (l.b : D.O) x = 0 := by
  obtain ⟨d, Dv, h1, h2, -⟩ := hK
  obtain ⟨ξ, rfl⟩ := (d.range T J hJ x).2 hx
  obtain ⟨u, hu⟩ := isUnit_dis_of_ov l hs
  have q := Obj.quad D Dv s
  set α := s (D.τ D.a)
  set α' := s (D.τ D.a')
  have hd : α - α' = u := by rw [hu, Dat.dis, map_sub]
  have hb : ∀ v, ∃ r ∈ maximalIdeal R, ∃ r' ∈ maximalIdeal R, ∃ v₁ v₂, Dv l.b v = r • v₁ + r' • v₂ := fun v => by
    have e1 : Dv D.a (Dv D.a v - α' • v) = α • (Dv D.a v - α' • v) := by
      have := congrArg (· v) q
      simpa [sub_eq_zero, Module.algebraMap_end_apply] using this
    have e2 : Dv l.π' (Dv D.a v - α • v) = (α - l.r) • (Dv D.a v - α • v) := by
      have ht : (D.t₀ : R) = α + α' := by
        rw [← map_add, ← map_add, Dat.a', add_sub_cancel, map_intCast, map_intCast]
      have : ((l.π' : D.Z) : D.O) = D.t₀ - D.a - l.r := by simp [Loc.π', Dat.a']
      rw [this, map_sub Dv, map_sub Dv, map_intCast, map_intCast]
      simp only [LinearMap.sub_apply, Module.End.intCast_apply, ← Int.cast_smul_eq_zsmul R, ht, map_sub, map_smul] at e1 ⊢
      linear_combination (norm := module) -e1
    refine ⟨s (D.τ l.b), hs _ (by rw [Loc.b, map_mul]; exact w.asIdeal.mul_mem_right _ (b0_mem l)), α - l.r,
      by simpa using hs _ l.r_mem, (u⁻¹ : Rˣ) • (Dv D.a v - α' • v), -(u⁻¹ : Rˣ) • Dv l.b₀ (Dv D.a v - α • v), ?_⟩
    have e3 : v = (u⁻¹ : Rˣ) • ((Dv D.a v - α' • v) - (Dv D.a v - α • v)) := by
      rw [sub_sub_sub_cancel_left, ← sub_smul, hd]; simp [Units.smul_def, smul_smul]
    have e4 : Dv l.b (Dv D.a v - α • v) = (α - l.r) • Dv l.b₀ (Dv D.a v - α • v) := by
      rw [Loc.b, Subring.coe_mul, map_mul, Module.End.mul_apply, e2, map_smul]
    conv_lhs => rw [e3, Units.smul_def, map_smul, map_sub (Dv l.b) (Dv D.a v - α' • v), h2 _ _ e1, e4]
    simp only [Units.smul_def, Units.val_neg]; module
  induction ξ using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [orderActionOnPoints, map_add] at ha hb ⊢; rw [ha ((d.range T J hJ _).1 ⟨_, rfl⟩), hb ((d.range T J hJ _).1 ⟨_, rfl⟩), add_zero]
  | tmul a v =>
    obtain ⟨r, hr, r', hr', v₁, v₂, e⟩ := hb v
    rw [orderActionOnPoints, h1, e, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, hm r hr, hm r' hr']
    simp
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
abbrev LocalMatrixAlgebra (D : Dat k) (w : FinitePlace₂ k) : Type := Matrix (Fin D.N) (Fin D.N) (Kw w)
def be : Kw w := integersToCompletion w (D.τ l.b₀)
theorem center_smul_local_embedding (z : D.Z) (Y : LocalMatrixAlgebra D w) : (z : D.O) • l.ι Y = l.ι (integersToCompletion w (D.τ z) • Y) := by
  rw [← l.ι_lin, l.ρ_cen]; congr 1; ext i j; simp [mul_comm]
theorem ib (n : ℕ) (Y : LocalMatrixAlgebra D w) : (l.b₀ : D.O) ^ n • l.ι Y = l.ι (be l ^ n • Y) := by
  rw [← LocalAnnihilatorLattice.coe_pow', center_smul_local_embedding, map_pow, map_pow]; rfl
theorem ip (n : ℕ) (Y : LocalMatrixAlgebra D w) : n • l.ι Y = l.ι ((n : Kw w) • Y) := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
theorem valued_be_pow (n : ℕ) : Valued.v (be l ^ n) = WithZero.exp (-n : ℤ) := by
  rw [map_pow, be, l.b₀_val, ← WithZero.exp_nsmul]; simp
theorem p_val (n : ℕ) : Valued.v ((l.p ^ n : ℕ) : Kw w) ≤ WithZero.exp (-n : ℤ) := by
  have h := LocalAnnihilatorLattice.val_lt l.p_mem
  rw [map_natCast] at h
  have h2 : Valued.v (l.p : Kw w) ≤ WithZero.exp (-1 : ℤ) := by
    rcases eq_or_ne (Valued.v (l.p : Kw w)) 0 with e | e
    · rw [e]; exact zero_le
    · rw [← WithZero.exp_log e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
      rw [← WithZero.exp_log e, WithZero.exp_le_exp]; omega
  rw [Nat.cast_pow, map_pow]
  refine (pow_le_pow_left' h2 n).trans_eq ?_
  rw [← WithZero.exp_nsmul]; simp
theorem int_mul {A B : LocalMatrixAlgebra D w} (hA : IsIntegralMatrix₅ A) (hB : IsIntegralMatrix₅ B) : IsIntegralMatrix₅ (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun r _ => by rw [map_mul]; exact mul_le_one' (hA _ _) (hB _ _)
theorem int_smul {x y : Kw w} {A : LocalMatrixAlgebra D w} (h : Valued.v x ≤ Valued.v y) (hA : IsIntegralMatrix₅ (y • A)) : IsIntegralMatrix₅ (x • A) :=
  fun i j => by
  have := hA i j
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul] at this ⊢
  exact (mul_le_mul_left h _).trans this
theorem et_sub {y y' : D.V} (h : l.Et y) (h' : l.Et y') : l.Et (y - y') := by
  obtain ⟨c, hc, e⟩ := h; obtain ⟨c', hc', e'⟩ := h'
  refine ⟨c * c', LocalAnnihilatorLattice.etaleCentral_mul l hc hc', ?_⟩
  rw [smul_sub]
  refine D.Λ.sub_mem ?_ ?_
  · rw [mul_comm, Subring.coe_mul, mul_smul]; exact D.Λ.smul_mem _ e
  · rw [Subring.coe_mul, mul_smul]; exact D.Λ.smul_mem _ e'
theorem et_zero : l.Et 0 := ⟨(1 : ℕ), LocalAnnihilatorLattice.etaleCentral_natCast l fun h => l.prime.one_lt.ne' (Nat.dvd_one.1 h), by simp⟩
variable [NeZero D.N]
def HasIntegralLowerRows (Y : LocalMatrixAlgebra D w) : Prop := ∀ i, i ≠ 0 → ∀ j, Valued.v (Y i j) ≤ 1
def Tri (A : LocalMatrixAlgebra D w) : Prop := ∀ i, i ≠ 0 → ∀ j, A i j = if i = j then 1 else 0
theorem mem_span_iff (y : Fin D.N → Kw w) :
    y ∈ Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)} ↔ ∀ i, i ≠ 0 → y i = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩ i hi; simp [hi]
  · intro h; refine ⟨y 0, ?_⟩; ext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, h i hi]
theorem row_iff (Y : LocalMatrixAlgebra D w) : (∀ j, ∃ a ∈ Submodule.span (Kw w) {(Pi.single 0 1 : Fin D.N → Kw w)},
    ∃ z, IntV z ∧ (fun i => Y i j) = a + z) ↔ HasIntegralLowerRows Y := by
  constructor
  · intro h i hi j
    obtain ⟨a, ha, z, hz, e⟩ := h j
    rw [congrFun e i, Pi.add_apply, (mem_span_iff a).1 ha i hi, zero_add]; exact hz i
  · intro h j
    refine ⟨Pi.single 0 (Y 0 j), (mem_span_iff _).2 fun i hi => by simp [hi], fun i => if i = 0 then 0 else Y i j,
      fun i => ?_, funext fun i => ?_⟩
    · by_cases hi : i = 0
      · simp [hi]
      · simpa [hi] using h i hi j
    · by_cases hi : i = 0 <;> simp [hi]
theorem Tri.mul {A : LocalMatrixAlgebra D w} (h : Tri A) (Y : LocalMatrixAlgebra D w) {i : Fin D.N} (hi : i ≠ 0) (j) : (A * Y) i j = Y i j := by
  simp [Matrix.mul_apply, h i hi]
theorem Tri.inv {A B : LocalMatrixAlgebra D w} (h : Tri A) (e : A * B = 1) : Tri B := fun i hi j => by
  rw [← h.mul B hi, e, Matrix.one_apply]
theorem Tri.det {A : LocalMatrixAlgebra D w} (h : Tri A) : A.det = A 0 0 := by
  rw [Matrix.det_of_upperTriangular, Finset.prod_eq_single 0 (fun i _ hi => by simp [h i hi]) (by simp)]
  intro i j hij
  have hij : j < i := hij
  rw [h i (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le _) hij)), if_neg hij.ne']
theorem mul_apply_row_zero (A Y : LocalMatrixAlgebra D w) (j) : (A * Y) 0 j = A 0 0 * Y 0 j + ∑ i ∈ Finset.univ.erase 0, A 0 i * Y i j := by
  rw [Matrix.mul_apply, Finset.add_sum_erase _ (fun i => A 0 i * Y i j) (Finset.mem_univ _)]
structure Can (d : D.G) (a : ℕ) : Prop where
  fr : l.FrT d a
  tri : Tri (l.cw d)
variable {l} {d : D.G} {a : ℕ} (h : Can l d a)
include h
theorem Can.tri' : Tri (l.cw d⁻¹) := h.tri.inv (by rw [← map_mul, mul_inv_cancel, map_one])
theorem Can.int : IsIntegralMatrix₅ (l.cw d⁻¹) := by
  have := h.fr.1 _ ((l.ι_mem 1).2 fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp)
  rwa [l.smul_embedding_eq_localMatrix_mul, mul_one, l.ι_mem] at this
theorem Can.col (j) : l.cw d⁻¹ 0 0 * l.cw d 0 j + (if j = 0 then 0 else l.cw d⁻¹ 0 j) = if j = 0 then 1 else 0 := by
  have := mul_apply_row_zero (l.cw d⁻¹) (l.cw d) j
  rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_apply,
    Finset.sum_congr rfl fun i hi => by rw [h.tri i (Finset.ne_of_mem_erase hi)]] at this
  by_cases hj : j = 0
  · simpa [hj] using this.symm
  · simpa [hj, Ne.symm hj] using this.symm
theorem Can.val : Valued.v (l.cw d⁻¹ 0 0) = WithZero.exp (-a : ℤ) := by
  have h1 := congrArg Valued.v (h.col 0)
  have h2 := h.fr.2.2.2
  rw [h.tri.det] at h2
  simp only [if_true, add_zero, map_mul, map_one, h2] at h1
  rw [eq_inv_of_mul_eq_one_left h1, WithZero.exp_neg]
theorem Can.ker {Y : LocalMatrixAlgebra D w} (h1 : IsIntegralMatrix₅ (be l ^ a • Y)) (h2 : HasIntegralLowerRows Y) : IsIntegralMatrix₅ (l.cw d⁻¹ * Y) := fun i j => by
  by_cases hi : i = 0
  · rw [hi, mul_apply_row_zero]
    refine Valuation.map_add_le _ ?_ (Valuation.map_sum_le _ fun r hr => ?_)
    · have := h1 0 j
      rwa [Matrix.smul_apply, smul_eq_mul, map_mul, valued_be_pow, ← h.val, ← map_mul] at this
    · rw [map_mul]; exact mul_le_one' (h.int _ _) (h2 r (Finset.ne_of_mem_erase hr) j)
  · rw [h.tri'.mul Y hi]; exact h2 i hi j
theorem Can.int' : IsIntegralMatrix₅ (be l ^ a • l.cw d) := by
  refine int_smul (y := l.cw d⁻¹ 0 0) (by rw [h.val, valued_be_pow]) fun i j => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hi : i = 0
  · rw [hi, eq_sub_of_add_eq (h.col j)]
    split_ifs
    · simp
    · simpa using h.int 0 j
  · rw [h.tri i hi]; split_ifs
    · simpa using h.int 0 0
    · simp
theorem Can.unif : ∃ n : ℕ, ∀ y ∈ D.Λ, (l.b : D.O) ^ n • d • y ∈ D.Λ ∧ l.p ^ n • d • y ∈ D.Λ := by
  choose n hn using h.fr.2.1
  obtain ⟨m, hm, hd⟩ := D.G_commensurable d
  refine ⟨∑ j, n (D.e j), fun y hy => ?_⟩
  obtain ⟨c, z, hz, rfl⟩ := D.e_span m y hm hy
  have key : ∀ r : D.O, (∀ j, r ^ n (D.e j) • (d • D.e j - D.e j) ∈ D.Λ) →
      r ^ (∑ j, n (D.e j)) • d • (∑ j, c j • D.e j + m • z) ∈ D.Λ := fun r hr => by
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
    refine D.Λ.add_mem (D.Λ.sum_mem fun j _ => ?_) (D.Λ.smul_mem _ (by rw [smul_comm]; exact hd z hz))
    rw [smul_comm d, smul_comm]
    refine zsmul_mem ?_ _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), pow_add, mul_smul]
    refine D.Λ.smul_mem _ ?_
    have := D.Λ.add_mem (hr j) (D.Λ.smul_mem (r ^ n (D.e j)) (D.e_mem j))
    rwa [← smul_add, sub_add_cancel] at this
  refine ⟨key _ fun j => (hn _).1, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul D.O, Nat.cast_pow]
  exact key _ fun j => by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact (hn _).2
theorem Can.kill : ∃ n : ℕ, ∀ y ∈ D.Λ, ((l.π' ^ n * l.b₀ ^ a : D.Z) : D.O) • d • y ∈ D.Λ ∧
    ((l.π' ^ n * l.p ^ a : D.Z) : D.O) • d • y ∈ D.Λ ∧ ((l.p ^ n : D.Z) : D.O) • d • y ∈ D.Λ := by
  obtain ⟨n, hn⟩ := h.unif
  refine ⟨n, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hn y hy
  obtain ⟨Y, hY⟩ := l.ι_range ((l.π' : D.O) ^ n • d • y) ⟨n, by
    rw [← mul_smul, ← LocalAnnihilatorLattice.coe_pow', ← LocalAnnihilatorLattice.coe_pow', ← Subring.coe_mul, ← mul_pow, LocalAnnihilatorLattice.coe_pow']; exact h1,
    by rw [smul_comm]; exact D.Λ.smul_mem _ h2⟩
  have h3 := h.fr.1 _ hY
  rw [smul_sub, D.G_lin, inv_smul_smul, D.Λ.sub_mem_iff_right (D.Λ.smul_mem _ hy), l.smul_embedding_eq_localMatrix_mul, l.ι_mem] at h3
  have h4 := int_mul h.int' h3
  rw [smul_mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h4
  have key : ∀ z : D.Z, (z : D.O) • l.ι Y ∈ D.Λ → ((l.π' ^ n * z : D.Z) : D.O) • d • y ∈ D.Λ := fun z hz => by
    have := D.Λ.add_mem (D.Λ.smul_mem (z : D.O) hY) hz
    rwa [← smul_add, sub_add_cancel, ← mul_smul, ← LocalAnnihilatorLattice.coe_pow', ← Subring.coe_mul, mul_comm] at this
  refine ⟨key _ (by rw [LocalAnnihilatorLattice.coe_pow', ib, l.ι_mem]; exact h4), key _ ?_, (LocalAnnihilatorLattice.prime_pow_mem_annihilator_iff l).2 h2⟩
  refine (LocalAnnihilatorLattice.prime_pow_mem_annihilator_iff l).2 ?_
  rw [ip, l.ι_mem]; exact int_smul (by rw [valued_be_pow]; exact p_val l a) h4
omit h [NeZero D.N]
variable {R : Type} [CommRing R] {X : AbS R D.g} {ι : D.O →+* End X} {S : SmallScheme₄} {t : S ⟶ Sp R}
theorem eq_zero_of_hasTrivialConjComponent {x : X.Pt t} (h : Loc.HasTrivialConjComponent l ι x) {n : ℕ} (h1 : orderActionOnPoints ι ((l.π' ^ n : D.Z) : D.O) x = 0)
    (h2 : l.p ^ n • x = 0) : x = 0 := by
  let _ : Module D.Z (X.Pt t) := Module.compHom _ (IsogenyPointLifting.actHom (IsogenyPointLifting.zi ι) t)
  obtain ⟨m, r, hm, h3⟩ := h
  rw [← LocalAnnihilatorLattice.coe_pow'] at h3
  change l.π ^ r • m • x = 0 at h3
  change l.π' ^ n • x = 0 at h1
  rw [← Nat.cast_smul_eq_nsmul D.Z, smul_smul] at h3
  rw [← Nat.cast_smul_eq_nsmul D.Z, Nat.cast_pow] at h2
  let I := (Submodule.span D.Z {x}).annihilator
  have hI : ∀ z, z ∈ I ↔ z • x = 0 := fun z => Submodule.mem_annihilator_span_singleton x z
  obtain ⟨u, v, e⟩ := LocalAnnihilatorLattice.pi_cop l
  obtain ⟨u', v', e'⟩ := LocalAnnihilatorLattice.nat_cop l 1 hm
  have r1 : l.π' ∈ I.radical := ⟨n, (hI _).2 h1⟩
  have r2 : (l.p : D.Z) ∈ I.radical := ⟨n, (hI _).2 h2⟩
  have r3 : l.π * m ∈ I.radical := ⟨r + 1, by
    have := I.mul_mem_left (l.π * m ^ r) ((hI _).2 h3)
    convert this using 1; ring⟩
  have r4 : (1 : D.Z) ∈ I.radical := by
    have := add_mem (I.radical.mul_mem_left (u * u') r3) (add_mem (I.radical.mul_mem_left (u * u' * m) r1)
      (I.radical.mul_mem_left (v * u' * m + v') r2))
    convert this using 1
    linear_combination (-m * u') * e - e'
  rw [← one_smul D.Z x, ← hI, ← Ideal.eq_top_iff_one, ← Ideal.radical_eq_top, Ideal.eq_top_iff_one]
  exact r4
theorem hasTrivialConjComponent_of_tor {x : X.Pt t} {n : ℕ} (h : Loc.Tor l ι n x) : Loc.HasTrivialConjComponent l ι x := by
  obtain ⟨z₁, z₂, e⟩ := (l.τ_pow n (l.π ^ n)).1 (by rw [map_pow]; exact Ideal.pow_mem_pow (LocalAnnihilatorLattice.tau_pi l) n)
  refine ⟨1, n, fun h => l.prime.one_lt.ne' (Nat.dvd_one.1 h), ?_⟩
  rw [one_smul, ← LocalAnnihilatorLattice.coe_pow', e, mul_comm, mul_comm _ z₂, Subring.coe_add, Subring.coe_mul, Subring.coe_mul,
    IsogenyPointLifting.orderActionOnPoints_add, IsogenyPointLifting.orderActionOnPoints_mul, IsogenyPointLifting.orderActionOnPoints_mul, LocalAnnihilatorLattice.coe_pow', h.1, ← Nat.cast_pow, SubringClass.coe_natCast,
    IsogenyPointLifting.orderActionOnPoints_natCast, h.2, IsogenyPointLifting.orderActionOnPoints_zero_right, IsogenyPointLifting.orderActionOnPoints_zero_right, add_zero]
theorem tor_mono {x : X.Pt t} {n m : ℕ} (h : Loc.Tor l ι n x) (e : n ≤ m) : Loc.Tor l ι m x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' e
  exact ⟨by rw [pow_add, IsogenyPointLifting.orderActionOnPoints_mul, h.1, IsogenyPointLifting.orderActionOnPoints_zero_right], by rw [pow_add, mul_smul, h.2, smul_zero]⟩
theorem tor_app {Y : AbS R D.g} {ι' : D.O →+* End Y} {φ : Hom X Y} (hφ : IsOrderLinearHom ι ι' φ) {x : X.Pt t} {n : ℕ}
    (h : Loc.Tor l ι n x) : Loc.Tor l ι' n (Hom.app φ t x) :=
  ⟨by rw [← IsogenyPointLifting.isOrderLinearHom_app hφ, h.1, map_zero], by rw [← map_nsmul, h.2, map_zero]⟩
theorem hasTrivialConjComponent_app {Y : AbS R D.g} {ι' : D.O →+* End Y} {φ : Hom X Y} (hφ : IsOrderLinearHom ι ι' φ) {x : X.Pt t}
    (h : Loc.HasTrivialConjComponent l ι x) : Loc.HasTrivialConjComponent l ι' (Hom.app φ t x) := by
  obtain ⟨m, n, hm, h⟩ := h
  exact ⟨m, n, hm, by rw [← map_nsmul, ← IsogenyPointLifting.isOrderLinearHom_app hφ, h, map_zero]⟩
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

section
variable {R S : Type} [CommRing R] [CommRing S] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
variable {σ : R →+* S} {X' : AbS S g} {Y' : AbS S g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}
variable {T : Type} [CommRing T] [Algebra R T] [Algebra S T]
theorem spm_algebraMap_comp (h : (algebraMap S T).comp σ = algebraMap R T) :
    spm (algebraMap S T) ≫ spm σ = spm (algebraMap R T) := by rw [← AbS.specMap_comp₂₈, h]
def pa (hX : IsBC σ X X' gX) (h : (algebraMap S T).comp σ = algebraMap R T) : X'.P T →+ X.P T :=
  Obj.pu hX _ _ (spm_algebraMap_comp h)
variable (hX : IsBC σ X X' gX) (h : (algebraMap S T).comp σ = algebraMap R T)
theorem point_along_baseChange_val (x : X'.P T) : (pa hX h x).1 = x.1 ≫ gX := rfl
theorem pa_injective : Function.Injective (pa hX h) := Obj.pushforwardPoint_injective hX _ _ _
theorem pa_surjective : Function.Surjective (pa hX h) := Obj.exists_pu_eq hX _ _ _
theorem pa_eq_zero_iff (x : X'.P T) : pa hX h x = 0 ↔ x = 0 := pu_eq_zero_iff hX _ x
theorem pa_hom_app (hY : IsBC σ Y Y' gY) {φ : Hom X Y} {φ' : Hom X' Y'} (e : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) (x : X'.P T) :
    pa hY h (Hom.app φ' _ x) = Hom.app φ _ (pa hX h x) := point_baseChange_app hX hY e _ x
theorem mum_eq_of_sub_mem_Loc {c d : Pic X.A} (e : c - d ∈ Cl.Loc X.f) : mum c = mum d := by
  rw [← sub_eq_zero, ← mumford_sub]; exact bil_of_mem_loc e _ _
theorem mum_pbc_nsmul_pbc_hom (hw : gY ≫ Y.f = Y'.f ≫ spm σ) {φ : Hom X Y} {φ' : Hom X' Y'} (e : Hom.m φ' ≫ gY = gX ≫ Hom.m φ)
    {c : Pic Y.A} {c' : Pic Y'.A} (hc : pbc gY c - c' ∈ Cl.Loc Y'.f) (n : ℕ) :
    mum (pbc gX (n • pbc (Hom.m φ) c)) = mum (n • pbc (Hom.m φ') c') := by
  refine mum_eq_of_sub_mem_Loc ?_
  rw [map_nsmul, picPullback_comp, ← e, ← picPullback_comp, ← smul_sub, ← map_sub]
  exact nsmul_mem (picPullback_mem_loc_of_mem_loc X'.f (Hom.m φ') (𝟙 _) (by simp [Hom.over]) hc) _
theorem mum_pbc_nsmul {c : Pic X.A} {c' : Pic X'.A} (hc : pbc gX c - c' ∈ Cl.Loc X'.f) (n : ℕ) :
    mum (pbc gX (n • c)) = mum (n • c') := mum_eq_of_sub_mem_Loc (by rw [map_nsmul, ← smul_sub]; exact nsmul_mem hc _)
theorem sc_iff (φ : Hom X Y) {M : Y.A.Modules} (hM : Inv M) {N : X.A.Modules} (hN : Inv N) (c c' : ℕ) :
    SameCl X (tp (pb (Hom.m φ) M) c') (tp N c) ↔ mum (c' • pbc (Hom.m φ) (cl M hM)) = mum (c • cl N hN) := by
  rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ hM) c') (invertible_tensorPower hN c), HeckeRelationCalculus.cl_tensorPower_pullback φ hM, cl_tensorPower hN]
include hX in
theorem mum_pbc_eq_of_mum_eq {c d : Pic X.A} (e : mum c = mum d) : mum (pbc gX c) = mum (pbc gX d) := by
  rw [mumford_pullbackClass hX, mumford_pullbackClass hX, e]
include hX in
theorem mum_eq_of_mum_pbc_eq_of_injective {c d : Pic X.A} (hσ : Function.Injective σ) (e : mum (pbc gX c) = mum (pbc gX d)) :
    mum c = mum d := by
  rw [← sub_eq_zero, ← mumford_sub]
  refine eq_zero_of_injective (isBirigidified_mumford _) hσ ?_
  rw [trivOn_iff hX, ← mumford_pullbackClass hX, map_sub, mumford_sub, e, sub_self]
include hX in
theorem mum_eq_of_mum_pbc_eq_of_ker_le_maximalIdeal [IsNoetherianRing R] [IsLocalRing R] {c d : Pic X.A} (hσ : RingHom.ker σ ≤ maximalIdeal R)
    (e : mum (pbc gX c) = mum (pbc gX d)) : mum c = mum d := by
  rw [← sub_eq_zero, ← mumford_sub]
  refine eq_zero_of_points bcEx_holds (isBirigidified_mumford _) fun m hm => ⟨S, inferInstance, σ, eq_maximalIdeal hm ▸ hσ, ?_⟩
  rw [trivOn_iff hX, ← mumford_pullbackClass hX, map_sub, mumford_sub, e, sub_self]
end
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
variable {R S : Type} [CommRing R] [CommRing S] {X : AbS R D.g} {σ : R →+* S} {X' : AbS S D.g} {gX : X'.A ⟶ X.A}
variable {T : Type} [CommRing T] [Algebra R T] [Algebra S T] {ι : D.O →+* End X} {ι' : D.O →+* End X'}
variable (hX : IsBC σ X X' gX) (h : (algebraMap S T).comp σ = algebraMap R T)
  (e : ∀ b, Hom.m (End.h (ι' b)) ≫ gX = gX ≫ Hom.m (End.h (ι b)))
include e
theorem pa_actP (b : D.O) (x : X'.P T) : pa hX h (orderActionOnPoints ι' b x) = orderActionOnPoints ι b (pa hX h x) := pa_hom_app hX h hX (e b) x
theorem tor_pa_iff {n : ℕ} (x : X'.P T) : Loc.Tor l ι n (pa hX h x) ↔ Loc.Tor l ι' n x := by
  rw [Loc.Tor, Loc.Tor, ← pa_actP hX h e, ← map_nsmul, pa_eq_zero_iff, pa_eq_zero_iff]
theorem hasTrivialConjComponent_pa (x : X'.P T) (hx : Loc.HasTrivialConjComponent l ι' x) : Loc.HasTrivialConjComponent l ι (pa hX h x) := by
  obtain ⟨m, n, hm, hx⟩ := hx
  exact ⟨m, n, hm, by rw [← map_nsmul, ← pa_actP hX h e, hx, map_zero]⟩
omit e in
theorem tor_map {T' : Type} [CommRing T'] [Algebra R T'] (u : T →ₐ[R] T') {n : ℕ} {x : X.P T} (hx : Loc.Tor l ι n x) :
    Loc.Tor l ι n (P.map X u x) :=
  ⟨(UnitaryShimuraModels.Lie.app_map _ u x).trans (by rw [show Hom.app _ _ x = 0 from hx.1, map_zero]),
    by rw [← map_nsmul, hx.2, map_zero]⟩
end
variable {c : Ctx} {B : c.B} {p q : c.P}
instance algO : Algebra B.O c.𝒪 := B.inc.toAlgebra
instance : IsScalarTower B.O c.𝒪 c.Ω := IsScalarTower.of_algebraMap_eq fun x => (B.inc_val x).symm
instance : IsLocalHom (algebraMap B.O c.𝒪) := B.loc
instance : IsAlgClosed c.κ := ValuationSubring.isAlgClosed_residueField c.𝒪
def eO (M : c.M B p) : p.X.P c.Ω →+ M.u.X.P c.Ω := pa M.bc (RingHom.ext fun _ => rfl)
def eK (M : c.M B p) : M.v.X.P c.κ →+ M.u.X.P c.κ := pa M.bcv.1 (RingHom.ext fun _ => rfl)
abbrev gen (B : c.B) : c.𝒪 →ₐ[B.O] c.Ω := IsScalarTower.toAlgHom B.O c.𝒪 c.Ω
abbrev red (B : c.B) : c.𝒪 →ₐ[B.O] c.κ := IsScalarTower.toAlgHom B.O c.𝒪 c.κ
theorem gen_inj {g : ℕ} (X : AbS B.O g) : Function.Injective (P.map X (gen B)) := map_inj _ Subtype.val_injective
variable (M : c.M B p) (N : c.M B q)
theorem spec (y : c.D.V) : ∃ z, P.map M.u.X (gen B) z = eO M (p.μ.η y) ∧ P.map M.u.X (red B) z = eK M (M.sp y) := by
  obtain ⟨z, h1, h2, h3⟩ := M.specialisation_spec y
  exact ⟨⟨z, h1⟩, Subtype.ext h2, Subtype.ext h3⟩
theorem map_red_eq_of_map_gen_eq {y : c.D.V} {z} (h : P.map M.u.X (gen B) z = eO M (p.μ.η y)) : P.map M.u.X (red B) z = eK M (M.sp y) := by
  obtain ⟨z', h1, h2⟩ := spec M y
  rwa [gen_inj _ (h.trans h1.symm)]
theorem app_eK_sp {φ : Hom M.u.X N.u.X} {y y'} (h : Hom.app φ _ (eO M (p.μ.η y)) = eO N (q.μ.η y')) :
    Hom.app φ _ (eK M (M.sp y)) = eK N (N.sp y') := by
  obtain ⟨z, h1, h2⟩ := spec M y
  rw [← h2, UnitaryShimuraModels.Lie.app_map]
  exact map_red_eq_of_map_gen_eq N (by rw [← UnitaryShimuraModels.Lie.app_map, h1, h])
theorem eta_zero (y) : eO M (p.μ.η y) = 0 ↔ y ∈ c.D.Λ := (pa_eq_zero_iff _ _ _).trans (p.μ.ker y)
theorem tor_eta {n : ℕ} (y) : Loc.Tor c.l M.u.i n (eO M (p.μ.η y)) ↔
    (c.l.b₀ : c.D.O) ^ n • y ∈ c.D.Λ ∧ c.l.p ^ n • y ∈ c.D.Λ := by
  rw [eO, tor_pa_iff _ _ M.lin, Loc.Tor, ← p.μ.lin, ← map_nsmul, p.μ.ker, p.μ.ker]
theorem eta_surj (x : M.u.X.P c.Ω) {n : ℕ} (hn : 0 < n) (hx : n • x = 0) : ∃ y, eO M (p.μ.η y) = x := by
  obtain ⟨x, rfl⟩ := pa_surjective M.bc (RingHom.ext fun _ => rfl) x
  rw [← map_nsmul, pa_eq_zero_iff] at hx
  obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
  exact ⟨y, rfl⟩
theorem sp_add_iota_eq_zero_iff (ws : SpecialisationMapProperties) (h : M.Std c.l) {y} (hy : c.l.Et y) (Y) :
    M.sp (y + c.l.ι Y) = 0 ↔ y ∈ c.D.Λ ∧ HasIntegralLowerRows Y := by
  rw [(ws c B p M).2.2.2.1 y Y hy, h, row_iff]
theorem specialisation_congr (ws : SpecialisationMapProperties) {y y'} (h : y - y' ∈ c.D.Λ) : M.sp y = M.sp y' := by
  rw [← sub_eq_zero, ← map_sub]; exact (ws c B p M).2.1 _ h
theorem exists_sp_eq_of_tor (ws : SpecialisationMapProperties) {n : ℕ} (x : M.v.X.P c.κ) (h : Loc.Tor c.l M.v.i n x) :
    ∃ y Y, c.l.Et y ∧ M.sp (y + c.l.ι Y) = x := by
  obtain ⟨y, hy, rfl⟩ := (ws c B p M).2.2.1 x ⟨_, pow_pos c.l.prime.pos n, h.2⟩ (hasTrivialConjComponent_of_tor h)
  obtain ⟨y', Y, h1, h2⟩ := ((locAlg_holds _ _ _ c.l).1 y).1 hy
  exact ⟨y', Y, h1, (specialisation_congr M ws (by rwa [← sub_sub])).symm⟩
theorem desc (db : ModelUniquenessDescent) (hB : B.IsStrictlyHenselianSubring) (φ : Hom p.X q.X) :
    ∃ φ₀ : Hom M.u.X N.u.X, Hom.m φ ≫ N.gA = M.gA ≫ Hom.m φ₀ :=
  (db c).2.2.2 B _ _ _ _ _ _ _ _ φ hB M.bc N.bc
theorem oLin_of_oLin_of_comp_eq {φ : Hom p.X q.X} {φ₀ : Hom M.u.X N.u.X} (e : Hom.m φ ≫ N.gA = M.gA ≫ Hom.m φ₀)
    (h : IsOrderLinearHom p.i q.i φ) : IsOrderLinearHom M.u.i N.u.i φ₀ := fun b => desc_eq M.bc (Or.inr Subtype.val_injective) (by
  simp only [Hom.comp_m]
  rw [← reassoc_of% M.lin, ← e, ← reassoc_of% e, ← N.lin, reassoc_of% Lvc.isOrderLinearHom_iff.1 h b])
theorem pol_loc : pbc M.gA (cl M.u.L M.u.inv) - c.t • cl p.L p.inv ∈ Cl.Loc p.X.f := by
  rw [← cl_tensorPower p.inv _ (invertible_tensorPower p.inv _)]; exact (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv _).1 M.pol
structure IsIntegralHeckeIsogeny (d : c.D.G) (a : ℕ) (φ : Hom M.u.X N.u.X) : Prop where
  lin : IsOrderLinearHom M.u.i N.u.i φ
  cl : mum (1 • pbc (Hom.m φ) (cl N.u.L N.u.inv)) = mum (qw c.w ^ a • cl M.u.L M.u.inv)
  eta : ∀ y, Hom.app φ _ (eO M (p.μ.η (d • y))) = eO N (q.μ.η y)
  fac : ∀ b : c.D.O, (∀ y ∈ c.D.Λ, b • d • y ∈ c.D.Λ) → ∃ χ, Hom.comp χ φ = End.h (M.u.i b)
theorem finitePlace_residue_card_pos {k : Type} [Field k] [NumberField k] (w : FinitePlace₂ k) : 0 < qw w := by
  have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  exact Nat.card_pos
theorem exists_isg_of_rel (db : ModelUniquenessDescent) (rc : RelCalc) (hB : B.IsStrictlyHenselianSubring) {d : c.D.G} {a : ℕ} (h : Rel d p q) (hd : c.l.FrT d a) :
    ∃ φ, IsIntegralHeckeIsogeny M N d a φ := by
  obtain ⟨-, -, r3, -, r5, -⟩ := rc c.k c.D c.Ω (c.𝒪.subtype.comp c.s)
  obtain ⟨φ, h1, -, h2, h3⟩ := r5 d p q 1 h one_pos (by simpa using hd.1)
  simp only [one_smul] at h2
  obtain ⟨m, hm, hm'⟩ := c.D.G_commensurable d
  obtain ⟨ψ, -, -, h4, -⟩ := r5 d⁻¹ q p m (r3 _ _ _ h) hm (by simpa using hm')
  obtain ⟨φ₀, e⟩ := desc M N db hB φ
  have hq : (0 : ℚ) < (qw c.w : ℚ) ^ a := pow_pos (Nat.cast_pos.2 (finitePlace_residue_card_pos c.w)) a
  refine ⟨φ₀, oLin_of_oLin_of_comp_eq M N e h1, mum_eq_of_mum_pbc_eq_of_injective M.bc Subtype.val_injective ?_, fun y => ?_, fun b hb => ?_⟩
  · have := (sc_iff φ q.inv p.inv _ _).1 (h3 _ (qw c.w ^ a) 1 hd.2.2.1 (inv_pos.2 hq) one_pos
      (by push_cast; rw [mul_inv_cancel₀ hq.ne']; simp))
    rw [mum_pbc_nsmul_pbc_hom N.bc.pb.w e (pol_loc N), mum_pbc_nsmul (pol_loc M), map_nsmul, smul_comm, smul_comm _ c.t, mumford_nsmul, this,
      ← mumford_nsmul]
  · rw [← h2]; exact (pa_hom_app _ _ _ e _).symm
  have h5 : ∀ z, Hom.app (Hom.comp (End.h (p.i b)) ψ) _ (q.μ.η z) = p.μ.η (b • d • m • z) := fun z => by
    rw [Hom.comp_app, p.μ.lin, smul_comm d, ← h4, inv_smul_smul]
  obtain ⟨χ, hχ, -⟩ := HeckeRelationCalculus.hfac isogOf_holds factor_holds (Hom.comp (End.h (p.i b)) ψ) m hm fun x hx => by
    obtain ⟨z, rfl⟩ := q.μ.surj x m hm hx
    rw [← map_nsmul, q.μ.ker] at hx
    rw [h5, p.μ.ker]; exact hb _ hx
  have h6 : Hom.comp χ φ = End.h (p.i b) := HeckeRelationCalculus.ptDet rigid_holds₂ _ _ fun x n hn hx => by
    obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    obtain ⟨z, rfl⟩ : ∃ z, y = d • m • z := ⟨(m : ℚ)⁻¹ • d⁻¹ • y, by rw [Lvc.nsmul_inv m hm, smul_inv_smul]⟩
    rw [Hom.comp_app, h2, map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hχ, h5, p.μ.lin]
  obtain ⟨χ₀, e'⟩ := desc N M db hB χ
  refine ⟨χ₀, desc_eq M.bc (Or.inr Subtype.val_injective) ?_⟩
  rw [Hom.comp_m, ← reassoc_of% e, ← e', ← M.lin, ← h6, Hom.comp_m, Category.assoc]
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

section
variable {R S : Type} [CommRing R] [CommRing S] {g g' : ℕ} {X : AbS R g} {Y : AbS R g'}
variable {σ : R →+* S} {X' : AbS S g} {gX : X'.A ⟶ X.A}
variable {T : Type} [CommRing T] [Algebra R T] [Algebra S T]
theorem inf_pa_iff (hX : IsBC σ X X' gX) (h : (algebraMap S T).comp σ = algebraMap R T) (x : X'.P T) :
    Inf (pa hX h x) ↔ Inf x := by
  constructor
  · intro H K _ _ u
    let _ : Algebra R K := ((algebraMap S K).comp σ).toAlgebra
    let u' : T →ₐ[R] K := { u.toRingHom with commutes' := fun r => by rw [← h]; exact u.commutes _ }
    rw [← pa_eq_zero_iff hX (T := K) rfl, ← H K u']
    exact Subtype.ext (Category.assoc _ _ _)
  · intro H K _ _ u
    let _ : Algebra S K := (u.toRingHom.comp (algebraMap S T)).toAlgebra
    let u' : T →ₐ[S] K := { u.toRingHom with commutes' := fun r => rfl }
    have h' : (algebraMap S K).comp σ = algebraMap R K := RingHom.ext fun r => by
      rw [← u.commutes, ← h]; rfl
    rw [← map_zero (pa hX h'), ← H K u']
    exact Subtype.ext (Category.assoc _ _ _).symm
theorem inf_iso (θ : Hom X Y) [IsIso (Hom.m θ)] (x : X.P T) : Inf (Hom.app θ _ x) ↔ Inf x := by
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun u => ?_
  rw [← UnitaryShimuraModels.Lie.app_map, map_eq_zero_iff _ (Lvc.app_inj θ _)]
theorem mum_eq_iff_bil_eq {c d : Pic X.A} : mum c = mum d ↔ ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x y : X.Pt t), bil c x y = bil d x y := by
  rw [← sub_eq_zero, eq_zero_iff_pair]; simp only [map_sub, picPullback_pair_mum_eq_bil, sub_eq_zero]
theorem mum_pbc_hom_eq_of_mum_eq (θ : Hom X Y) {c d : Pic Y.A} (h : mum c = mum d) :
    mum (pbc (Hom.m θ) c) = mum (pbc (Hom.m θ) d) := by
  rw [mum_eq_iff_bil_eq] at h ⊢
  intro T t x y; rw [bil_picPullback_eq_bil_app, bil_picPullback_eq_bil_app, h]
theorem qinv_baseChange {Y : AbS R g} {Y' : AbS S g} {gY : Y'.A ⟶ Y.A} (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY)
    {φ : Hom X Y} {φ' : Hom X' Y'} (e : Hom.m φ' ≫ gY = gX ≫ Hom.m φ) (h : HasQuasiInverse φ) : HasQuasiInverse φ' := by
  obtain ⟨ψ, n, hn, h⟩ := h
  obtain ⟨ψ', e'⟩ := exists_hom_baseChange₂ hY hX ψ
  exact ⟨ψ', n, hn, hom_ext_of_baseChange₂ hX (by rw [baseChange_nsmul_id_comm hX, ← h, Hom.comp_m, Hom.comp_m, Category.assoc, e', reassoc_of% e])⟩
theorem mono_baseChange_of_surjective (hX : IsBC σ X X' gX) (h : Function.Surjective σ) : Mono gX := by
  have : IsClosedImmersion (spm σ) := IsClosedImmersion.spec_of_surjective _ h
  exact (MorphismProperty.monomorphisms SmallScheme₄).of_isPullback hX.pb.flip
    ((MorphismProperty.monomorphisms.iff _).2 inferInstance)
end
variable {c : Ctx} {B : c.B} {p q p' q' : c.P} {M : c.M B p} {N : c.M B q} {M' : c.M B p'} {N' : c.M B q'}
theorem res_zero (r : B.O) : algebraMap B.O c.κ r = 0 ↔ r ∈ maximalIdeal B.O :=
  (residue_eq_zero_iff (B.inc r)).trans (by simp)
variable {d : c.D.G} {a : ℕ} {φ : Hom M.u.X N.u.X} {φ' : Hom M'.u.X N'.u.X}
theorem std_of (ig : IgusaCalculus) (h : Rel d p q) (hd : Can c.l d a) (hM : M.Std c.l) : N.Std c.l := by
  rw [IntegralPointModel.Std, (ig c).1 B B p q M N d h, hM]
  ext y
  rw [Submodule.mem_comap, mem_span_iff, mem_span_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  simp [Matrix.mulVec, dotProduct, hd.tri i hi]
theorem IsIntegralHeckeIsogeny.sp (ws : SpecialisationMapProperties) (hd : Can c.l d a) (h : IsIntegralHeckeIsogeny M N d a φ) {y} (hy : c.l.Et y) (Y) :
    Hom.app φ _ (eK M (M.sp (y + c.l.ι Y))) = eK N (N.sp (y + c.l.ι (c.l.cw d⁻¹ * Y))) := by
  obtain ⟨-, -, -, -, -, l6, -, l8, -⟩ := locAlg_holds _ _ _ c.l
  have := l8 d⁻¹ 1 (l6 d d hd.fr.2.1 hd.fr.2.1).2 (by simpa using hd.fr.1) y hy
  have h1 := h.eta (d⁻¹ • (y + c.l.ι Y))
  rw [smul_inv_smul] at h1
  rw [app_eK_sp M N h1, smul_add, c.l.smul_embedding_eq_localMatrix_mul]
  congr 1
  exact specialisation_congr N ws (by simpa using this)
theorem IsIntegralHeckeIsogeny.quasiInvertible_of_isogeny (hd : Can c.l d a) (h : IsIntegralHeckeIsogeny M N d a φ) : HasQuasiInverse φ := by
  obtain ⟨m, hm, hm'⟩ := c.D.G_commensurable d
  obtain ⟨χ, e⟩ := h.fac m fun y hy => by rw [Nat.cast_smul_eq_nsmul]; exact hm' y hy
  exact ⟨χ, m, hm, e.trans (by rw [map_natCast, ← nsmul_one]; rfl)⟩
theorem IsIntegralHeckeIsogeny.ker (od : OrdCalc) (ws : SpecialisationMapProperties) (hB : B.IsStrictlyHenselianSubring) (hM : M.Std c.l) (hN : N.Std c.l) (hd : Can c.l d a)
    (h : IsIntegralHeckeIsogeny M N d a φ) {T : Type} [CommRing T] [Algebra B.O T]
    (hT : ∀ r ∈ maximalIdeal B.O, IsNilpotent (algebraMap B.O T r)) (x : M.u.X.P T) (hx : Loc.HasTrivialConjComponent c.l M.u.i x) :
    Hom.app φ _ x = 0 ↔ Loc.Tor c.l M.u.i a x ∧ Inf x := by
  have ord := (od _ _ _ c.l).2.1 a B.O M.u.X M.u.i
  constructor
  · intro h0
    obtain ⟨n, hn⟩ := hd.kill
    have k1 : ∀ z : c.D.Z, (∀ y ∈ c.D.Λ, (z : c.D.O) • d • y ∈ c.D.Λ) → orderActionOnPoints M.u.i (z : c.D.O) x = 0 := fun z hz => by
      obtain ⟨χ, e⟩ := h.fac z hz
      rw [orderActionOnPoints, ← e, Hom.comp_app, h0, map_zero]
    have k2 : c.l.p ^ n • x = 0 := by
      have := k1 _ fun y hy => (hn y hy).2.2
      rwa [← Nat.cast_pow, SubringClass.coe_natCast, IsogenyPointLifting.orderActionOnPoints_natCast] at this
    have k3 : ∀ z : c.D.Z, orderActionOnPoints M.u.i ((c.l.π' ^ n * z : c.D.Z) : c.D.O) x = 0 → orderActionOnPoints M.u.i (z : c.D.O) x = 0 :=
      fun z hz => eq_zero_of_hasTrivialConjComponent (n := n) (hasTrivialConjComponent_app (φ := End.h (M.u.i z)) (fun b => by
          change M.u.i z * M.u.i b = M.u.i b * M.u.i z
          rw [← map_mul, ← map_mul, Subring.mem_center_iff.1 z.2 b]) hx)
        (by rwa [← IsogenyPointLifting.orderActionOnPoints_mul]) (by rw [← map_nsmul, k2, map_zero])
    have k4 : Loc.Tor c.l M.u.i a x := ⟨by rw [← LocalAnnihilatorLattice.coe_pow']; exact k3 _ (k1 _ fun y hy => (hn y hy).1), by
      have := k3 _ (k1 _ fun y hy => (hn y hy).2.1)
      rwa [← Nat.cast_pow, SubringClass.coe_natCast, IsogenyPointLifting.orderActionOnPoints_natCast] at this⟩
    refine ⟨k4, inf_of_ker ord φ (κ := c.κ) hB.2 (fun z hz hz' => ?_) (fun r hr => hT r ((res_zero r).1 hr)) x k4 h0⟩
    obtain ⟨z, rfl⟩ := pa_surjective M.bcv.1 (T := c.κ) (RingHom.ext fun _ => rfl) z
    obtain ⟨y, Y, hy, rfl⟩ := exists_sp_eq_of_tor M ws z ((tor_pa_iff _ _ M.bcv.2.1 z).1 hz)
    have := (h.sp ws hd hy Y).symm.trans hz'
    rw [eK, pa_eq_zero_iff, sp_add_iota_eq_zero_iff N ws hN hy] at this
    rw [pa_eq_zero_iff, sp_add_iota_eq_zero_iff M ws hM hy]
    exact ⟨this.1, fun i hi j => by rw [← hd.tri'.mul Y hi]; exact this.2 i hi j⟩
  · rintro ⟨h1, h2⟩
    have := hB.1
    refine ker_of_inf ord φ Subtype.val_injective c.𝒪 hB.2 _ (pow_pos c.l.prime.pos a)
      ⟨map_zero _, smul_zero _⟩ (fun _ _ _ _ h => h.2) (fun z hz hz' => ?_) x h1 h2
    have t1 := tor_map (gen B) hz
    obtain ⟨y, hy⟩ := eta_surj M _ (pow_pos c.l.prime.pos a) t1.2
    rw [← hy, tor_eta] at t1
    obtain ⟨Y, hY⟩ := c.l.ι_range y ⟨a, t1⟩
    have hy' : eO M (p.μ.η y) = eO M (p.μ.η (c.l.ι Y)) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, eta_zero]; exact hY
    have t2 : IsIntegralMatrix₅ (be c.l ^ a • Y) := by
      rw [← c.l.ι_mem, ← ib]
      have := c.D.Λ.sub_mem t1.1 (c.D.Λ.smul_mem ((c.l.b₀ : c.D.O) ^ a) hY)
      rwa [smul_sub, sub_sub_cancel] at this
    rw [map_red_eq_of_map_gen_eq M (hy.symm.trans hy'), eK, pa_eq_zero_iff, ← zero_add (c.l.ι Y), sp_add_iota_eq_zero_iff M ws hM (et_zero _)] at hz'
    apply gen_inj
    have h3 := h.eta (d⁻¹ • c.l.ι Y)
    rw [smul_inv_smul, c.l.smul_embedding_eq_localMatrix_mul] at h3
    rw [← UnitaryShimuraModels.Lie.app_map, ← hy, hy', h3, map_zero, eta_zero, c.l.ι_mem]
    exact hd.ker t2 hz'.2
theorem fact_step (f0 : IsogenyDeterminedByVisibleKernel) (od : OrdCalc) (ws : SpecialisationMapProperties) (hB : B.IsStrictlyHenselianSubring) (hM : M.Std c.l) (hN : N.Std c.l)
    (hM' : M'.Std c.l) (hN' : N'.Std c.l) (hd : Can c.l d a) (h : IsIntegralHeckeIsogeny M N d a φ) (h' : IsIntegralHeckeIsogeny M' N' d a φ')
    {R : Type} [CommRing R] [IsNoetherianRing R] {σ : B.O →+* R} (hσ : ∀ r ∈ maximalIdeal B.O, IsNilpotent (σ r))
    {u u' n n' : PObj c.D c.t R} {g g' f f'} (b1 : M.u.IsPolarisedObjectBaseChange σ u g) (b2 : M'.u.IsPolarisedObjectBaseChange σ u' g') (b3 : N.u.IsPolarisedObjectBaseChange σ n f)
    (b4 : N'.u.IsPolarisedObjectBaseChange σ n' f') {θ} (hθ : u.IsIsoBy u' θ) {ψ : Hom u.X n.X} {ψ' : Hom u'.X n'.X}
    (e : Hom.m ψ ≫ f = g ≫ Hom.m φ) (e' : Hom.m ψ' ≫ f' = g' ≫ Hom.m φ') :
    ∃ θ', n.IsIsoBy n' θ' ∧ Hom.comp θ' ψ = Hom.comp ψ' θ := by
  have := hθ.1
  have s1 := mum_pbc_eq_of_mum_eq b1.1 h.cl
  rw [mum_pbc_nsmul_pbc_hom b3.1.pb.w e ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ N.u.inv n.inv).1 b3.2.2), mum_pbc_nsmul ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv u.inv).1 b1.2.2)] at s1
  have s2 := mum_pbc_eq_of_mum_eq b2.1 h'.cl
  rw [mum_pbc_nsmul_pbc_hom b4.1.pb.w e' ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ N'.u.inv n'.inv).1 b4.2.2),
    mum_pbc_nsmul ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M'.u.inv u'.inv).1 b2.2.2)] at s2
  replace s2 := mum_pbc_hom_eq_of_mum_eq θ s2
  rw [mum_pbc_nsmul ((lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ u'.inv u.inv).1 hθ.2.2), map_nsmul, picPullback_comp] at s2
  obtain ⟨χ, m, hm, hχ⟩ := qinv_baseChange b2.1 b4.1 e' (h'.quasiInvertible_of_isogeny hd)
  obtain ⟨ι, hι⟩ := Lvc.exists_inv θ
  refine f0 _ _ _ c.l c.t R u n n' ψ (Hom.comp ψ' θ) (qw c.w ^ a) 1 c.ht (pow_pos (finitePlace_residue_card_pos _) a) one_pos
    (olin_baseChange b1 b3 e h.lin) (HeckeRelationCalculus.oLinear_comp hθ.2.1 (olin_baseChange b2 b4 e' h'.lin)) (qinv_baseChange b1.1 b3.1 e (h.quasiInvertible_of_isogeny hd))
    ⟨Hom.comp ι χ, m, hm, ?_⟩ ((sc_iff _ n.inv u.inv _ _).2 s1) ((sc_iff _ n'.inv u.inv _ _).2 s2) fun T _ _ x hx => ?_
  · rw [Hom.comp_assoc, ← Hom.comp_assoc χ, hχ, Hom.nsmul_id_comp, ← Hom.comp_nsmul_id, ← Hom.comp_assoc,
      show Hom.comp ι θ = Hom.id _ from Hom.ext' (by simp [hι]), Hom.id_comp]
  let _ : Algebra B.O T := ((algebraMap R T).comp σ).toAlgebra
  have hT : ∀ r ∈ maximalIdeal B.O, IsNilpotent (algebraMap B.O T r) := fun r hr => (hσ r hr).map (algebraMap R T)
  rw [← pa_eq_zero_iff b3.1 (T := T) rfl, pa_hom_app b1.1 rfl b3.1 e, h.ker od ws hB hM hN hd hT _ (hasTrivialConjComponent_pa _ _ b1.2.1 x hx),
    ← pa_eq_zero_iff b4.1 (T := T) rfl, Hom.comp_app, pa_hom_app b2.1 rfl b4.1 e',
    h'.ker od ws hB hM' hN' hd hT _ (hasTrivialConjComponent_pa _ _ b2.2.1 _ (hasTrivialConjComponent_app hθ.2.1 hx)), inf_pa_iff, inf_pa_iff, inf_iso,
    tor_pa_iff _ _ b1.2.1, tor_pa_iff _ _ b2.2.1, Loc.Tor, Loc.Tor, ← IsogenyPointLifting.isOrderLinearHom_app hθ.2.1, ← map_nsmul,
    map_eq_zero_iff _ (Lvc.app_inj θ _), map_eq_zero_iff _ (Lvc.app_inj θ _)]
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

variable {c : Ctx} {B : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B p')
abbrev rho (B : c.B) : B.O →+* c.κ := (residue c.𝒪).comp B.inc
structure ObjectLiftData (θ : Hom M.v.X M'.v.X) {R : Type} [CommRing R] (σ : B.O →+* R) (u u' : PObj c.D c.t R)
    (g : u.X.A ⟶ M.u.X.A) (g' : u'.X.A ⟶ M'.u.X.A) (h : M.v.X.A ⟶ u.X.A) (θ₀ : Hom u.X u'.X) : Prop where
  b : M.u.IsPolarisedObjectBaseChange σ u g
  b' : M'.u.IsPolarisedObjectBaseChange σ u' g'
  e : h ≫ g = M.gv
  iso : u.IsIsoBy u' θ₀
  w : h ≫ Hom.m θ₀ ≫ g' = Hom.m θ ≫ M'.gv
def HasObjectLift (θ : Hom M.v.X M'.v.X) {R : Type} [CommRing R] (σ : B.O →+* R) : Prop :=
  ∃ u u' g g' h θ₀, ObjectLiftData M M' θ σ u u' g g' h θ₀
variable {M M'} {θ : Hom M.v.X M'.v.X}
theorem lift_of_cong {j : ℕ} (h : M.Cong M' j θ) : HasObjectLift M M' θ (Ideal.Quotient.mk (maximalIdeal B.O ^ j)) := by
  obtain ⟨u, u', g, g', h, h', θ₁, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨u, u', g, g', h, θ₁, h1, h2, h3, h5, by rw [reassoc_of% h6, h4]⟩
theorem cong_of_hasObjectLift {j : ℕ} {ρ : B.O ⧸ maximalIdeal B.O ^ j →+* c.κ} (hρ : ρ.comp (Ideal.Quotient.mk _) = rho B)
    (h : HasObjectLift M M' θ (Ideal.Quotient.mk (maximalIdeal B.O ^ j))) : M.Cong M' j θ := by
  obtain ⟨u, u', g, g', h, θ₁, H⟩ := h
  obtain ⟨h', e, -⟩ := pObj_baseChange_factor (τ := ρ) H.b' (by rw [hρ]; exact M'.bcv)
  have := mono_baseChange_of_surjective H.b'.1 Ideal.Quotient.mk_surjective
  exact ⟨u, u', g, g', h, h', θ₁, H.b, H.b', H.e, e, H.iso, by
    rw [← cancel_mono g', Category.assoc, Category.assoc, e, H.w]⟩
theorem HasObjectLift.bc {R S : Type} [CommRing R] [CommRing S] {σ : B.O →+* R} (H : HasObjectLift M M' θ σ) (hσ : Function.Surjective σ)
    (τ : R →+* S) {ρ : S →+* c.κ} (hρ : ρ.comp (τ.comp σ) = rho B) : HasObjectLift M M' θ (τ.comp σ) := by
  obtain ⟨u, u', g, g', h, θ₁, H⟩ := H
  obtain ⟨u₀, a, ha⟩ := exists_pobj_baseChange τ u
  obtain ⟨u₀', a', ha'⟩ := exists_pobj_baseChange τ u'
  obtain ⟨θ₀, h1, h2⟩ := exists_isIsoBy_baseChange ha ha' H.iso
  obtain ⟨h₀, e, -⟩ := pObj_baseChange_factor (τ := ρ) (pObj_baseChange_comp H.b ha) (by rw [hρ]; exact M.bcv)
  have := mono_baseChange_of_surjective H.b.1 hσ
  have e' : h₀ ≫ a = h := by rw [← cancel_mono g, Category.assoc, e, H.e]
  exact ⟨u₀, u₀', _, _, h₀, θ₀, pObj_baseChange_comp H.b ha, pObj_baseChange_comp H.b' ha', e, h1, by rw [reassoc_of% h2, reassoc_of% e', H.w]⟩
theorem ov0 (B : c.B) : c.l.LiesOverPlace₃ B.s₀ := fun x hx => by
  have := c.ov x hx
  rw [← B.s_eq] at this
  exact (map_mem_nonunits_iff B.inc _).1 this
theorem card_std (ws : SpecialisationMapProperties) (h : M.Std c.l) :
    Nat.card {x : M.v.X.P c.κ // Loc.Tor c.l M.v.i 1 x} = qw c.w ^ (c.D.N * (c.D.N - 1)) := by
  rw [(ws c B p M).2.2.2.2.2, h, finrank_span_singleton (by simp)]
theorem lf_algebraMap_of_lift (zo : OrdinaryInvariantVanishing) (zl : IsoLiftsOfInvariantVanishes) (ws : SpecialisationMapProperties) (hM : M.Std c.l) {R : Type} [CommRing R] [IsArtinianRing R]
    [IsLocalRing R] [Algebra B.O R] (hμ : Function.Surjective (algebraMap B.O R)) (I : Ideal R) (hI : I ≠ ⊤)
    (hI' : maximalIdeal R * I = ⊥) {ρ : R →+* c.κ} (hρ : ρ.comp (algebraMap B.O R) = rho B) (hB : B.IsStrictlyHenselianSubring)
    {u₀ u₀' g g' h θ₀} (H : ObjectLiftData M M' θ ((Ideal.Quotient.mk I).comp (algebraMap B.O R)) u₀ u₀' g g' h θ₀)
    (hp : ∀ xb : M.v.X.P c.κ, Loc.Tor c.l M.v.i 1 xb → ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T)
      (_ : Algebra B.O T) (_ : (algebraMap R T).comp (algebraMap B.O R) = algebraMap B.O T) (_ : Module.Flat R T)
      (f : T →+* c.κ) (x : M.u.X.P T) (x' : M'.u.X.P T) (x₀ : Sp (T ⧸ I.map (algebraMap R T)) ⟶ u₀.X.A),
      f.comp (algebraMap R T) = ρ ∧ spm f ≫ x.1 = xb.1 ≫ M.gv ∧ Loc.Tor c.l M.u.i 1 x ∧
      x₀ ≫ g = spm (Ideal.Quotient.mk _) ≫ x.1 ∧ x₀ ≫ Hom.m θ₀ ≫ g' = spm (Ideal.Quotient.mk _) ≫ x'.1 ∧
      orderActionOnPoints M'.u.i (c.l.b : c.D.O) x' = 0) : HasObjectLift M M' θ (algebraMap B.O R) := by
  obtain ⟨u, G, hG⟩ := exists_pobj_baseChange (algebraMap B.O R) M.u
  obtain ⟨u', G', hG'⟩ := exists_pobj_baseChange (algebraMap B.O R) M'.u
  obtain ⟨a, rfl, ha⟩ := pObj_baseChange_factor hG H.b
  obtain ⟨a', rfl, ha'⟩ := pObj_baseChange_factor hG' H.b'
  obtain ⟨v, ev, hv⟩ := pObj_baseChange_factor (τ := ρ) hG (by rw [hρ]; exact M.bcv)
  have := mono_baseChange_of_surjective hG.1 hμ
  have := mono_baseChange_of_surjective hG'.1 hμ
  have := IsLocalHom.of_surjective _ hμ
  have ov : c.l.LiesOverPlace₃ ((algebraMap B.O R).comp B.s₀) := fun x hx => map_nonunit (algebraMap B.O R) _ (ov0 B x hx)
  have k1 := Obj.kottwitzCondition_baseChange₂ c.D _ hG.1 hG.2.1 _ (isUnit_dis_of_ov c.l (ov0 B)) M.kott
  have k2 := Obj.kottwitzCondition_baseChange₂ c.D _ hG'.1 hG'.2.1 _ (isUnit_dis_of_ov c.l (ov0 B)) M'.kott
  have hs : Function.Surjective ρ := Function.Surjective.of_comp (g := algebraMap B.O R) (by
    rw [← RingHom.coe_comp, hρ]; exact hB.2)
  obtain ⟨θ₁, h1, h2⟩ := zl _ _ _ c.l c.t R _ I u u' u₀ u₀' a a' θ₀ c.ht ov hI hI' k1 k2 ha ha' H.iso
    (zo _ _ _ c.l c.t R c.κ ρ _ I u u' u₀ u₀' M.v a a' v θ₀ hs ov hI hI' k1 k2 ha ha' hv H.iso (card_std ws hM)
      fun xb hxb => by
        obtain ⟨T, _, _, _, hT, _, f, x, x', x₀, e1, e2, e3, e4, e5, e6⟩ := hp xb hxb
        obtain ⟨x, rfl⟩ := pa_surjective hG.1 hT x
        obtain ⟨x', rfl⟩ := pa_surjective hG'.1 hT x'
        rw [← pa_actP _ _ hG'.2.1, pa_eq_zero_iff] at e6
        simp only [point_along_baseChange_val] at e2 e4 e5
        refine ⟨T, inferInstance, inferInstance, inferInstance, f, x, x', x₀, e1, ?_, (tor_pa_iff _ _ hG.2.1 _).1 e3,
          ?_, ?_, e6⟩
        · rw [← cancel_mono G, Category.assoc, Category.assoc, e2, ev]
        · rw [← cancel_mono G, Category.assoc, Category.assoc, e4]
        · rw [← cancel_mono G']; simpa only [Category.assoc] using e5)
  exact ⟨u, u', G, G', h ≫ a, θ₁, hG, hG', by rw [Category.assoc, H.e], h1, by
    rw [Category.assoc, reassoc_of% h2, H.w]⟩
abbrev MaximalIdealSuccPowQuotient (B : c.B) (j : ℕ) : Type := B.O ⧸ maximalIdeal B.O ^ (j + 1)
instance (j : ℕ) : Nontrivial (MaximalIdealSuccPowQuotient B j) := Ideal.Quotient.nontrivial_iff.2 fun h =>
  (maximalIdeal.isMaximal B.O).ne_top (top_le_iff.1 (h ▸ Ideal.pow_le_self j.succ_ne_zero))
instance (j : ℕ) : IsLocalRing (MaximalIdealSuccPowQuotient B j) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
theorem maximalIdeal_succPowQuotient_eq_map (j : ℕ) : maximalIdeal (MaximalIdealSuccPowQuotient B j) = (maximalIdeal B.O).map (algebraMap _ _) :=
  (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
theorem maximalIdeal_succPowQuotient_pow_eq_bot (j : ℕ) : maximalIdeal (MaximalIdealSuccPowQuotient B j) ^ (j + 1) = ⊥ := by
  rw [maximalIdeal_succPowQuotient_eq_map, ← Ideal.map_pow]; exact Ideal.map_quotient_self _
instance (j : ℕ) : IsArtinianRing (MaximalIdealSuccPowQuotient B j) :=
  (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨j + 1, maximalIdeal_succPowQuotient_pow_eq_bot j⟩
def rj (B : c.B) (j : ℕ) : MaximalIdealSuccPowQuotient B j →+* c.κ := Ideal.Quotient.lift _ (rho B) fun r hr =>
  (res_zero r).2 (Ideal.pow_le_self j.succ_ne_zero hr)
theorem rj_comp_algebraMap (j : ℕ) : (rj B j).comp (algebraMap B.O _) = rho B := RingHom.ext fun _ => rfl
theorem rj_eq_zero_iff {j : ℕ} {x : MaximalIdealSuccPowQuotient B j} : rj B j x = 0 ↔ x ∈ maximalIdeal _ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    exact ((notMem_maximalIdeal.1 hc).map (rj B j)).ne_zero h
  · have : IsNilpotent x := ⟨j + 1, by rw [← Ideal.mem_bot, ← maximalIdeal_succPowQuotient_pow_eq_bot]; exact Ideal.pow_mem_pow h _⟩
    exact (this.map _).eq_zero
abbrev MaximalIdealPowGradedPiece (B : c.B) (j : ℕ) : Ideal (MaximalIdealSuccPowQuotient B (j + 1)) := maximalIdeal _ ^ (j + 1)
theorem Ij_ne_top (j : ℕ) : MaximalIdealPowGradedPiece B j ≠ ⊤ := fun h =>
  (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h.ge.trans (Ideal.pow_le_self j.succ_ne_zero)))
theorem maximalIdeal_mul_Ij_eq_bot (j : ℕ) : maximalIdeal _ * MaximalIdealPowGradedPiece B j = ⊥ := by rw [← pow_succ', maximalIdeal_succPowQuotient_pow_eq_bot]
def tj (B : c.B) (j : ℕ) : MaximalIdealSuccPowQuotient B j →+* MaximalIdealSuccPowQuotient B (j + 1) ⧸ MaximalIdealPowGradedPiece B j :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap B.O _)) fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (by rw [MaximalIdealPowGradedPiece, maximalIdeal_succPowQuotient_eq_map, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hr)
def sj (B : c.B) (j : ℕ) : MaximalIdealSuccPowQuotient B (j + 1) ⧸ MaximalIdealPowGradedPiece B j →+* c.κ := Ideal.Quotient.lift _ (rj B _) fun _ hr =>
  rj_eq_zero_iff.2 (Ideal.pow_le_self j.succ_ne_zero hr)
theorem sj_comp_mk_comp_algebraMap (j : ℕ) : (sj B j).comp ((Ideal.Quotient.mk (MaximalIdealPowGradedPiece B j)).comp (algebraMap B.O _)) = rho B := by
  ext r; rw [RingHom.comp_apply, RingHom.comp_apply, sj, Ideal.Quotient.lift_mk, ← rj_comp_algebraMap (j + 1)]; rfl
theorem HasObjectLift.next {j : ℕ} (H : HasObjectLift M M' θ (algebraMap B.O (MaximalIdealSuccPowQuotient B j))) :
    HasObjectLift M M' θ (R := MaximalIdealSuccPowQuotient B (j + 1) ⧸ MaximalIdealPowGradedPiece B j) ((Ideal.Quotient.mk (MaximalIdealPowGradedPiece B j)).comp (algebraMap B.O _)) := by
  have e : (tj B j).comp (algebraMap B.O _) = (Ideal.Quotient.mk (MaximalIdealPowGradedPiece B j)).comp (algebraMap B.O _) :=
    RingHom.ext fun _ => rfl
  rw [← e]
  refine HasObjectLift.bc (S := MaximalIdealSuccPowQuotient B (j + 1) ⧸ MaximalIdealPowGradedPiece B j) H Ideal.Quotient.mk_surjective (tj B j) (ρ := sj B j) ?_
  rw [e]; exact sj_comp_mk_comp_algebraMap j
theorem isNilpotent_algebraMap_succPowQuotient {j : ℕ} {r : B.O} (hr : r ∈ maximalIdeal B.O) : IsNilpotent (algebraMap B.O (MaximalIdealSuccPowQuotient B j) r) :=
  ⟨j + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hr _)⟩
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

theorem ex_T {O R κ : Type} [CommRing O] [CommRing R] [Field κ] [Algebra O R] [Algebra O κ] {g : ℕ} {X : AbS O g}
    {S : ∀ (T : Type) [CommRing T] [Algebra O T], X.P T → Prop} {n : ℕ} (hS : Ord X S n) {ρ : R →+* κ}
    (hρ : ρ.comp (algebraMap O R) = algebraMap O κ) (xb : X.P κ) (hx : S κ xb) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsLocalRing T) (_ : Algebra R T) (_ : Algebra O T) (f : T →+* κ) (x : X.P T),
      (algebraMap R T).comp (algebraMap O R) = algebraMap O T ∧ Module.Flat R T ∧ f.comp (algebraMap R T) = ρ ∧
      spm f ≫ x.1 = xb.1 ∧ S T x := by
  obtain ⟨G, _, _, x₀, _, _, -, hG⟩ := hS
  obtain ⟨h, rfl⟩ := (hG κ xb).1.1 hx
  let ρ' : R →ₐ[O] κ := { ρ with commutes' := fun r => congrArg (fun f : O →+* κ => f r) hρ }
  let f₁ : R ⊗[O] G →ₐ[O] κ := Algebra.TensorProduct.lift ρ' h fun _ _ => Commute.all _ _
  let 𝔮 := RingHom.ker f₁.toRingHom
  have : 𝔮.IsPrime := RingHom.ker_isPrime _
  let f : Localization.AtPrime 𝔮 →+* κ := IsLocalization.lift (M := 𝔮.primeCompl) (g := f₁.toRingHom)
    fun y => IsUnit.mk0 _ y.2
  have hf : ∀ y, f (algebraMap _ _ y) = f₁ y := fun y => IsLocalization.lift_eq _ y
  let v : G →ₐ[O] Localization.AtPrime 𝔮 :=
    (IsScalarTower.toAlgHom O (R ⊗[O] G) _).comp Algebra.TensorProduct.includeRight
  refine ⟨Localization.AtPrime 𝔮, inferInstance, inferInstance, inferInstance, inferInstance, f, P.map X v x₀,
    (IsScalarTower.algebraMap_eq _ _ _).symm, inferInstance, RingHom.ext fun r => ?_, ?_, (hG _ _).1.2 ⟨v, rfl⟩⟩
  · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R (R ⊗[O] G), hf]; simp [f₁, ρ']
  · rw [UnitaryShimuraModels.Lie.map_val, UnitaryShimuraModels.Lie.map_val, ← Category.assoc, ← AbS.specMap_comp₂₈]
    congr 2; ext y
    exact (hf _).trans (by simp [f₁])
theorem quot_alg {O R T : Type} [CommRing O] [CommRing R] [CommRing T] [Algebra O R] [Algebra R T] [Algebra O T]
    (hT : (algebraMap R T).comp (algebraMap O R) = algebraMap O T) (I : Ideal R) :
    ∃ _ : Algebra (R ⧸ I) (T ⧸ I.map (algebraMap R T)), (algebraMap (R ⧸ I) (T ⧸ I.map (algebraMap R T))).comp
      ((Ideal.Quotient.mk I).comp (algebraMap O R)) = algebraMap O (T ⧸ I.map (algebraMap R T)) :=
  ⟨inferInstance, RingHom.ext fun r => congrArg (fun f : O →+* T => Ideal.Quotient.mk _ (f r)) hT⟩
variable {c : Ctx} {B : c.B} {p q p' q' : c.P} {M : c.M B p} {N : c.M B q} {M' : c.M B p'} {N' : c.M B q'}
theorem et_smul {y} (h : c.l.Et y) (b : c.D.O) : c.l.Et (b • y) := by
  obtain ⟨z, hz, e⟩ := h
  exact ⟨z, hz, by rw [← mul_smul, ← Subring.mem_center_iff.1 z.2 b, mul_smul]; exact c.D.Λ.smul_mem _ e⟩
theorem tor_sp_iff (ws : SpecialisationMapProperties) (h : M.Std c.l) {y} (hy : c.l.Et y) (Y) (n : ℕ) :
    Loc.Tor c.l M.v.i n (M.sp (y + c.l.ι Y)) ↔ ((c.l.b₀ : c.D.O) ^ n • y ∈ c.D.Λ ∧ HasIntegralLowerRows (be c.l ^ n • Y)) ∧
      (c.l.p ^ n • y ∈ c.D.Λ ∧ HasIntegralLowerRows (((c.l.p ^ n : ℕ) : Kw c.w) • Y)) := by
  rw [Loc.Tor, ← (ws c B p M).1, ← map_nsmul, smul_add, smul_add, ib, ip, sp_add_iota_eq_zero_iff M ws h (et_smul hy _),
    sp_add_iota_eq_zero_iff M ws h (by rw [← Nat.cast_smul_eq_nsmul c.D.O]; exact et_smul hy _)]
theorem hasIntegralLowerRows_smul_mul_iff {A : LocalMatrixAlgebra c.D c.w} (hA : Tri A) (x : Kw c.w) (Y) : HasIntegralLowerRows (x • (A * Y)) ↔ HasIntegralLowerRows (x • Y) :=
  forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, hA.mul Y hi]
variable {d : c.D.G} {a : ℕ} {φ : Hom M'.u.X N'.u.X}
theorem IsIntegralHeckeIsogeny.bk (od : OrdCalc) (ws : SpecialisationMapProperties) (hB : B.IsStrictlyHenselianSubring) (hM : M'.Std c.l) (hN : N'.Std c.l) (hd : Can c.l d a)
    (h : IsIntegralHeckeIsogeny M' N' d a φ) (ha : 0 < a) {T : Type} [CommRing T] [Algebra B.O T]
    (hT : ∀ r ∈ maximalIdeal B.O, IsNilpotent (algebraMap B.O T r)) (J : Ideal T) (hJ : J * J = ⊥)
    (hm : ∀ r ∈ maximalIdeal B.O, ∀ a : J, r • a = 0) (x : M'.u.X.P T)
    (hx : Loc.Tor c.l M'.u.i 1 (P.map _ (Ideal.Quotient.mkₐ B.O J) x)) :
    orderActionOnPoints N'.u.i (c.l.b : c.D.O) (Hom.app φ _ x) = 0 := by
  have k := b_kill c.l (ov0 B) M'.kott J hJ hm
  have t1 := hx.1
  rw [pow_one] at t1
  have t : Loc.Tor c.l M'.u.i 1 (orderActionOnPoints M'.u.i (c.l.b : c.D.O) x) := by
    constructor
    · rw [pow_one, ← IsogenyPointLifting.orderActionOnPoints_mul, Subring.mem_center_iff.1 c.l.b.2, IsogenyPointLifting.orderActionOnPoints_mul]
      exact k _ ((UnitaryShimuraModels.Lie.app_map _ _ x).symm.trans t1)
    · rw [← map_nsmul]; exact k _ (by rw [map_nsmul, hx.2])
  rw [← IsogenyPointLifting.isOrderLinearHom_app h.lin, h.ker od ws hB hM hN hd hT _ (hasTrivialConjComponent_of_tor t)]
  refine ⟨tor_mono t ha, fun K _ _ u => ?_⟩
  have hu : ∀ a ∈ J, u a = 0 := fun a ha => by
    have : a * a = 0 := by rw [← Ideal.mem_bot, ← hJ]; exact Ideal.mul_mem_mul ha ha
    exact mul_self_eq_zero.1 (by rw [← map_mul, this, map_zero])
  have e : u = (Ideal.Quotient.liftₐ J u hu).comp (Ideal.Quotient.mkₐ B.O J) := AlgHom.ext fun _ => rfl
  rw [e, ← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.app_map]
  change P.map _ _ (orderActionOnPoints M'.u.i _ _) = 0
  rw [Loc.b, mul_comm, Subring.coe_mul, IsogenyPointLifting.orderActionOnPoints_mul, t1, IsogenyPointLifting.orderActionOnPoints_zero_right, map_zero]
theorem con_step (ws : SpecialisationMapProperties) (f0 : IsogenyDeterminedByVisibleKernel) (od : OrdCalc) (zo : OrdinaryInvariantVanishing) (zl : IsoLiftsOfInvariantVanishes) (hB : B.IsStrictlyHenselianSubring) (s1 : M.Std c.l)
    (s2 : M'.Std c.l) (s3 : N.Std c.l) (s4 : N'.Std c.l) (hd : Can c.l d a) (ha : 0 < a) {φ φ'} (hφ : IsIntegralHeckeIsogeny M N d a φ)
    (hφ' : IsIntegralHeckeIsogeny M' N' d a φ') {θ : Hom M.v.X M'.v.X} {R : Type} [CommRing R] [IsArtinianRing R]
    [IsLocalRing R] [Algebra B.O R] (hμ : Function.Surjective (algebraMap B.O R)) (I : Ideal R) (hI : I ≠ ⊤)
    (hI' : maximalIdeal R * I = ⊥) {ρ : R →+* c.κ} (hρ : ρ.comp (algebraMap B.O R) = rho B) {ρ₀ : R ⧸ I →+* c.κ}
    (hρ₀ : ρ₀.comp ((Ideal.Quotient.mk I).comp (algebraMap B.O R)) = rho B) (hρ₁ : ∀ r ∈ I, ρ r = 0)
    (nil : ∀ r ∈ maximalIdeal B.O, IsNilpotent (algebraMap B.O R r))
    (H : HasObjectLift M M' θ ((Ideal.Quotient.mk I).comp (algebraMap B.O R))) :
    ∃ θ', PObj.IsIsoBy N.v N'.v θ' ∧ HasObjectLift N N' θ' (algebraMap B.O R) ∧
      ∀ y y', c.l.Et y → c.l.Et y' → Hom.app θ _ (M.sp y) = M'.sp y' → Hom.app θ' _ (N.sp y) = N'.sp y' := by
  obtain ⟨u, u', g, g', h, θ₀, H⟩ := H
  have := IsLocalHom.of_surjective _ hμ
  set σ : B.O →+* R ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap B.O _) with hσ
  obtain ⟨n, f, b3⟩ := exists_pobj_baseChange (S := R ⧸ I) σ N.u
  obtain ⟨n', f', b4⟩ := exists_pobj_baseChange (S := R ⧸ I) σ N'.u
  obtain ⟨ψ, e⟩ := exists_hom_baseChange₂ H.b.1 b3.1 φ
  obtain ⟨ψ', e'⟩ := exists_hom_baseChange₂ H.b'.1 b4.1 φ'
  obtain ⟨θ₀', i0, c0⟩ := fact_step f0 od ws hB s1 s3 s2 s4 hd hφ hφ'
    (fun r hr => (nil r hr).map (Ideal.Quotient.mk I)) H.b H.b' b3 b4 H.iso e e'
  replace c0 : Hom.m ψ ≫ Hom.m θ₀' = Hom.m θ₀ ≫ Hom.m ψ' := congrArg Hom.m c0
  obtain ⟨hN, e3, b5⟩ := pObj_baseChange_factor (S := R ⧸ I) (τ := ρ₀) b3 (by rw [hρ₀]; exact N.bcv)
  obtain ⟨hN', e4, b6⟩ := pObj_baseChange_factor (S := R ⧸ I) (τ := ρ₀) b4 (by rw [hρ₀]; exact N'.bcv)
  obtain ⟨θ', i1, c1⟩ := exists_isIsoBy_baseChange b5 b6 i0
  have := mono_baseChange_of_surjective b3.1 (Ideal.Quotient.mk_surjective.comp hμ)
  refine ⟨θ', i1, (lf_algebraMap_of_lift zo zl ws s3 hμ I hI
    hI' hρ hB ⟨b3, b4, e3, i0, by rw [← reassoc_of% c1, e4]⟩ fun xb hxb => ?_), fun y y' hy hy' hθ => ?_⟩
  · obtain ⟨y, Y, hy, rfl⟩ := exists_sp_eq_of_tor N ws xb hxb
    have k1 := hφ.sp ws hd hy (c.l.cw d * Y)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at k1
    have k2 : Loc.Tor c.l M.v.i 1 (M.sp (y + c.l.ι (c.l.cw d * Y))) := by
      rw [tor_sp_iff ws s1 hy, hasIntegralLowerRows_smul_mul_iff hd.tri, hasIntegralLowerRows_smul_mul_iff hd.tri, ← tor_sp_iff ws s3 hy]; exact hxb
    obtain ⟨T, _, _, _, _, F, x, hT, fl, e5, e6, e7⟩ := ex_T ((od _ _ _ c.l).2.1 1 B.O M.u.X M.u.i) hρ
      (eK M _) ((tor_pa_iff _ _ M.bcv.2.1 _).2 k2)
    obtain ⟨_, hh⟩ := quot_alg hT I
    have m1 : (maximalIdeal R).map (algebraMap R T) * (I.map (algebraMap R T)) = ⊥ := by rw [← Ideal.map_mul, hI', Ideal.map_bot]
    have m2 : (I.map (algebraMap R T)) * (I.map (algebraMap R T)) = ⊥ := le_bot_iff.1 (m1 ▸ Ideal.mul_mono_left (Ideal.map_mono (le_maximalIdeal hI)))
    have m3 : (I.map (algebraMap R T)) ≠ ⊤ := fun hc => RingHom.ker_ne_top F (top_le_iff.1 (hc.ge.trans (Ideal.map_le_iff_le_comap.2
      fun r hr => (congrArg (fun f : _ →+* c.κ => f r) e5).trans (hρ₁ r hr))))
    obtain ⟨x₀, k3⟩ := pa_surjective H.b.1 hh (P.map _ (Ideal.Quotient.mkₐ B.O (I.map (algebraMap R T))) x)
    obtain ⟨x', k4⟩ := lift_pt (I.map (algebraMap R T)) ⟨2, by rw [pow_two, m2]; rfl⟩ m3 (pa H.b'.1 hh (Hom.app θ₀ _ x₀))
    have k5 : x₀.1 ≫ g = spm (Ideal.Quotient.mk (I.map (algebraMap R T))) ≫ x.1 := congrArg Subtype.val k3
    have k6 : spm (Ideal.Quotient.mk (I.map (algebraMap R T))) ≫ x'.1 = (x₀.1 ≫ Hom.m θ₀) ≫ g' := congrArg Subtype.val k4
    refine ⟨T, inferInstance, inferInstance, inferInstance, hT, fl, F, Hom.app φ _ x, Hom.app φ' _ x', x₀.1 ≫ Hom.m ψ,
      e5, ?_, tor_app hφ.lin e7, ?_, ?_, hφ'.bk od ws hB s2 s4 hd ha (fun r hr => ?_) (I.map (algebraMap R T)) m2 (fun r hr a => ?_) x' ?_⟩
    · rw [Hom.app_val, reassoc_of% e6]; exact congrArg Subtype.val k1
    · rw [Category.assoc, e, reassoc_of% k5, Hom.app_val]
    · rw [Category.assoc, reassoc_of% c0, e', Hom.app_val, reassoc_of% k6]
    · rw [← hT]; exact (nil r hr).map (algebraMap _ T)
    · apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, ZeroMemClass.coe_zero, ← Ideal.mem_bot, ← m1, ← hT]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (map_nonunit (algebraMap B.O R) _ hr)) a.2
    · rw [k4, tor_pa_iff _ _ H.b'.2.1]
      refine tor_app H.iso.2.1 ?_
      rw [← tor_pa_iff H.b.1 hh H.b.2.1, k3]; exact tor_map _ e7
  · have k1 := congrArg Subtype.val (hφ.sp ws hd hy 0)
    have k2 := congrArg Subtype.val (hφ'.sp ws hd hy' 0)
    have k3 := congrArg Subtype.val hθ
    simp only [mul_zero, map_zero, add_zero, eK, Hom.app_val, point_along_baseChange_val, Category.assoc] at k1 k2 k3
    have k4 : (M.sp y).1 ≫ h ≫ Hom.m ψ = (N.sp y).1 ≫ hN := by
      rw [← cancel_mono f]; simp only [Category.assoc]; rw [e, e3, reassoc_of% H.e, k1]
    refine UnitaryAlgebraSetting.pt_ext N'.bcv.1 ?_
    rw [Hom.app_val, ← k2, ← k3, Category.assoc, Category.assoc, ← reassoc_of% H.w, ← e', ← reassoc_of% c0,
      reassoc_of% k4, ← reassoc_of% c1, e4]
end UnitaryShimuraModels.IntegralPointsContraction
open UnitaryShimuraModels.IntegralPointsContraction UnitaryShimuraModels.AbS in
theorem UnitaryShimuraModels.contract_of_igusaCalculus_of_zLift (db : UnitaryShimuraModels.ModelUniquenessDescent) (ws : UnitaryShimuraModels.SpecialisationMapProperties) (ig : UnitaryShimuraModels.IgusaCalculus) (rc : UnitaryShimuraModels.RelCalc) (f0 : UnitaryShimuraModels.IsogenyDeterminedByVisibleKernel)
    (od : UnitaryShimuraModels.OrdCalc) (zo : UnitaryShimuraModels.OrdinaryInvariantVanishing) (zl : UnitaryShimuraModels.IsoLiftsOfInvariantVanishes) : UnitaryShimuraModels.Contract := by
  intro c B p p' q q' M M' N N' d a j θ hB r1 r2 s1 s2 fr inp tri ha hj cong _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hd : Can c.l d a := ⟨fr, fun i hi j => by
    by_cases h : j = 0
    · rw [h, inp i hi, if_neg hi]
    · exact tri i j hi h⟩
  obtain ⟨φ, hφ⟩ := exists_isg_of_rel M N db rc hB r1 fr
  obtain ⟨φ', hφ'⟩ := exists_isg_of_rel M' N' db rc hB r2 fr
  obtain ⟨θ', h1, h2, h3⟩ := con_step ws f0 od zo zl hB s1 s2 (std_of ig r1 hd s1) (std_of ig r2 hd s2) hd ha hφ hφ'
    (R := MaximalIdealSuccPowQuotient B (j + 1)) Ideal.Quotient.mk_surjective (MaximalIdealPowGradedPiece B j) (Ij_ne_top j) (maximalIdeal_mul_Ij_eq_bot j) (rj_comp_algebraMap _) (sj_comp_mk_comp_algebraMap j)
    (fun r hr => rj_eq_zero_iff.2 (Ideal.pow_le_self j.succ_ne_zero hr)) (fun r hr => isNilpotent_algebraMap_succPowQuotient hr)
    (HasObjectLift.next (j := j) (lift_of_cong cong))
  exact ⟨θ', h1, cong_of_hasObjectLift (rj_comp_algebraMap (j + 1)) h2, h3⟩
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

theorem rat_pt {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [HenselianLocalRing O] {g : ℕ} {X : AbS O g}
    {S : ∀ (T : Type) [CommRing T] [Algebra O T], X.P T → Prop} {n : ℕ} (hS : Ord X S n) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] [Algebra O Ω] (hi : Function.Injective (algebraMap O Ω))
    (alg : Algebra.IsAlgebraic O Ω) (𝒪 : ValuationSubring Ω) [Algebra O 𝒪] [IsScalarTower O 𝒪 Ω]
    (hs : Function.Surjective (algebraMap O (ResidueField 𝒪))) (x : X.P Ω) (hx : S Ω x)
    (H : ∀ (σ : Ω →ₐ[O] Ω) (z z' : X.P 𝒪), P.map X (IsScalarTower.toAlgHom O 𝒪 Ω) z = x →
      P.map X (IsScalarTower.toAlgHom O 𝒪 Ω) z' = P.map X σ x →
      P.map X (IsScalarTower.toAlgHom O 𝒪 (ResidueField 𝒪)) z =
        P.map X (IsScalarTower.toAlgHom O 𝒪 (ResidueField 𝒪)) z' → P.map X σ x = x) :
    ∃ z : X.P O, P.map X (Algebra.ofId O Ω) z = x := by
  obtain ⟨G, _, _, x₀, _, _, -, hG⟩ := hS
  obtain ⟨h, rfl⟩ := (hG Ω x).1.1 hx
  have inj : Function.Injective (algebraMap 𝒪 Ω) := Subtype.val_injective
  have lf : ∀ f : G →ₐ[O] Ω, ∃ F : G →ₐ[O] 𝒪, (IsScalarTower.toAlgHom O 𝒪 Ω).comp F = f := fun f => by
    have hf : ∀ a, ∃ b : 𝒪, algebraMap 𝒪 Ω b = f a := fun a =>
      IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := O) a).map f).tower_top
    choose f' hf' using hf
    exact ⟨{ toFun := f', map_one' := inj (by simp only [hf', map_one])
             map_mul' := fun _ _ => inj (by simp only [hf', map_mul])
             map_zero' := inj (by simp only [hf', map_zero]), map_add' := fun _ _ => inj (by simp only [hf', map_add])
             commutes' := fun r => inj (by rw [hf', f.commutes, ← IsScalarTower.algebraMap_apply]) }, AlgHom.ext hf'⟩
  have : (RingHom.ker h.toRingHom).IsPrime := RingHom.ker_isPrime _
  have := HenselianLocalRing.isLocalRing_of_isDomain_of_moduleFinite (R := O) (S := G ⧸ RingHom.ker h.toRingHom)
  have uq : ∀ r : G →ₐ[O] ResidueField 𝒪, (∀ a, h a = 0 → r a = 0) → ∀ a,
      r a = 0 ↔ Ideal.Quotient.mk (RingHom.ker h.toRingHom) a ∈ maximalIdeal _ := fun r hr a => by
    let r' := Ideal.Quotient.liftₐ (RingHom.ker h.toRingHom) r hr
    have := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r' fun y => by
      obtain ⟨b, rfl⟩ := hs y; exact ⟨algebraMap O _ b, r'.commutes b⟩)
    rw [← this]; rfl
  have fix : ∀ σ : Ω →ₐ[O] Ω, σ.comp h = h := fun σ => by
    obtain ⟨F, hF⟩ := lf h
    obtain ⟨F', hF'⟩ := lf (σ.comp h)
    refine (hG Ω 0).2 _ _ ?_
    rw [← UnitaryShimuraModels.Lie.map_map]
    refine H σ (P.map X F x₀) (P.map X F' x₀) (by rw [UnitaryShimuraModels.Lie.map_map, hF]) (by simp only [UnitaryShimuraModels.Lie.map_map, hF']) ?_
    rw [UnitaryShimuraModels.Lie.map_map, UnitaryShimuraModels.Lie.map_map]
    congr 2
    have k : ∀ F : G →ₐ[O] 𝒪, (∀ a, h a = 0 → algebraMap 𝒪 Ω (F a) = 0) → ∀ a, h a = 0 →
        (IsScalarTower.toAlgHom O 𝒪 (ResidueField 𝒪)).comp F a = 0 := fun F hF a ha => by
      rw [AlgHom.comp_apply, inj ((hF a ha).trans (map_zero _).symm), map_zero]
    have k1 := uq _ (k F fun a ha => (congrArg (fun t => t a) hF).trans ha)
    have k2 := uq _ (k F' fun a ha => (congrArg (fun t => t a) hF').trans (by rw [AlgHom.comp_apply, ha, map_zero]))
    ext a
    obtain ⟨b, hb⟩ := hs ((IsScalarTower.toAlgHom O 𝒪 (ResidueField 𝒪)).comp F a)
    have := (k2 _).2 ((k1 (a - algebraMap O G b)).1 (by rw [map_sub, AlgHom.commutes, hb, sub_self]))
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    rw [this, hb]
  have : FaithfulSMul O Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  let _ := FractionRing.liftAlgebra O Ω
  have := FractionRing.isScalarTower_liftAlgebra O Ω
  have : Algebra.IsAlgebraic (FractionRing O) Ω := (IsFractionRing.comap_isAlgebraic_iff).1 alg
  have : IsAlgClosure (FractionRing O) Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero (FractionRing O) := (algebraMap _ Ω).charZero
  have hr : ∀ a, h a ∈ (Algebra.ofId O Ω).range := fun a => by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := FractionRing O) (h a)).2 fun f =>
      congrArg (fun t => t a) (fix (f.toAlgHom.restrictScalars O))
    have h1 : IsIntegral O (algebraMap _ Ω y) := hy ▸ (Algebra.IsIntegral.isIntegral (R := O) a).map h
    obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap (FractionRing O) Ω).injective).1 h1)
    exact ⟨b, by rw [← hy, ← IsScalarTower.algebraMap_apply]; rfl⟩
  refine ⟨P.map X ((AlgEquiv.ofInjective _ hi).symm.toAlgHom.comp (h.codRestrict _ hr)) x₀, ?_⟩
  rw [UnitaryShimuraModels.Lie.map_map]; congr 2
  exact AlgHom.ext fun a => congrArg Subtype.val ((AlgEquiv.ofInjective _ hi).apply_symm_apply ⟨h a, hr a⟩)
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N]
def HasZeroFirstRow (Y : LocalMatrixAlgebra D w) : Prop := ∀ j, Y 0 j = 0
structure Dom (Γ : LocalMatrixAlgebra D w) (e : ℕ) : Prop where
  row : ∀ j, j ≠ 0 → Γ 0 j = 0
  val : Valued.v (Γ 0 0) = WithZero.exp (-e : ℤ)
  lt : ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (Γ i j) < Valued.v (Γ 0 0)
variable {Γ : LocalMatrixAlgebra D w} {e : ℕ}
theorem be_ne_zero : be l ≠ 0 := fun h => by
  have := valued_be_pow l 1
  rw [h, pow_one, map_zero] at this; exact WithZero.exp_ne_zero this.symm
theorem Dom.top (h : Dom Γ e) (n : ℕ) (Y : LocalMatrixAlgebra D w) (j) : (Γ ^ n * Y) 0 j = Γ 0 0 ^ n * Y 0 j := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, mul_apply_row_zero, ih, Finset.sum_eq_zero fun i hi => by
      rw [h.row i (Finset.ne_of_mem_erase hi), zero_mul], add_zero, pow_succ', mul_assoc]
theorem Dom.step (h : Dom Γ e) {s : ℕ} {Y : LocalMatrixAlgebra D w} (h0 : HasZeroFirstRow Y) (h1 : IsIntegralMatrix₅ (be l ^ (s + (e + 1)) • Y)) :
    IsIntegralMatrix₅ (be l ^ s • (Γ * Y)) := fun i j => by
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun r _ => ?_
  by_cases hr : r = 0
  · simp [hr, h0 j]
  by_cases hi : i = 0
  · simp [hi, h.row r hr]
  have h2 := h1 r j
  have h3 : Valued.v (Γ i r) ≤ Valued.v (be l ^ (e + 1)) := by
    have h := h.val ▸ h.lt i r hi hr
    rcases eq_or_ne (Valued.v (Γ i r)) 0 with e | e
    · rw [e]; exact zero_le
    · rw [← WithZero.exp_log e, WithZero.exp_lt_exp] at h
      rw [valued_be_pow, ← WithZero.exp_log e, WithZero.exp_le_exp]; push_cast; omega
  rw [Matrix.smul_apply, smul_eq_mul, pow_add, mul_assoc, map_mul, map_mul] at h2
  rw [map_mul, map_mul]
  exact (mul_le_mul_right (mul_le_mul_left h3 _) _).trans h2
theorem Dom.pow (h : Dom Γ e) (n : ℕ) {Y : LocalMatrixAlgebra D w} (h0 : HasZeroFirstRow Y) (h1 : IsIntegralMatrix₅ (be l ^ (n * (e + 1)) • Y)) :
    IsIntegralMatrix₅ (Γ ^ n * Y) := by
  induction n generalizing Y with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact ih (fun j => by simpa [h0 j] using h.top 1 Y j) (h.step l h0 (by rwa [Nat.succ_mul] at h1))
theorem ex_dom {γ : D.G} (h1 : l.Diag γ) (h2 : l.Slope γ) {m : ℕ} (hm : 0 < m) (hi : ∀ y ∈ D.Λ, m • γ • y ∈ D.Λ) :
    ∃ e, Dom ((m : Kw w) • l.cw γ) e := by
  have hm' : (m : Kw w) ≠ 0 := by
    rw [← map_natCast (algebraMap k (Kw w))]; exact (map_ne_zero _).2 (by exact_mod_cast hm.ne')
  have h3 : l.cw γ 0 0 ≠ 0 := fun h => by
    have := mul_apply_row_zero (l.cw γ⁻¹) (l.cw γ) 0
    rw [← map_mul, inv_mul_cancel, map_one, h, Finset.sum_eq_zero fun i hi => by
      rw [h1.1 i (Finset.ne_of_mem_erase hi), mul_zero]] at this
    simp at this
  have h4 := hi _ ((l.ι_mem 1).2 fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp)
  rw [l.smul_embedding_eq_localMatrix_mul, mul_one, ip, l.ι_mem] at h4
  have h5 := h4 0 0
  have h6 : Valued.v (((m : Kw w) • l.cw γ) 0 0) ≠ 0 := by simp [hm', h3]
  refine ⟨(-WithZero.log (Valued.v (((m : Kw w) • l.cw γ) 0 0))).toNat, fun j hj => by simp [h1.2 j hj], ?_,
    fun i j hi hj => ?_⟩
  · rw [← WithZero.exp_log h6, ← WithZero.exp_zero, WithZero.exp_le_exp] at h5
    rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h6]
  · simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    exact mul_lt_mul_of_pos_left (h2.2 i j hi hj) (zero_lt_iff.2 (by simpa using hm'))
theorem ex_pow (Y : LocalMatrixAlgebra D w) : ∃ n : ℕ, (l.b₀ : D.O) ^ n • l.ι Y ∈ D.Λ ∧ l.p ^ n • l.ι Y ∈ D.Λ :=
  LocalAnnihilatorLattice.wt_of_rad l (LocalAnnihilatorLattice.rad_iota l (LocalAnnihilatorLattice.tau_b0 l) Y) (LocalAnnihilatorLattice.rad_iota l (by rw [map_natCast]; exact l.p_mem) Y)
end
variable {c : Ctx} {B : c.B} {p : c.P} (M : c.M B p)
theorem rat_eta (db : ModelUniquenessDescent) (rc : RelCalc) (od : OrdCalc) (ws : SpecialisationMapProperties) (hB : B.IsStrictlyHenselianSubring) (hM : M.Std c.l) (hp : c.Split p)
    {Y : LocalMatrixAlgebra c.D c.w} (h0 : HasZeroFirstRow Y) :
    ∃ z : M.u.X.P B.O, P.map _ (Algebra.ofId B.O c.Ω) z = eO M (p.μ.η (c.l.ι Y)) := by
  obtain ⟨γ, r, dg, sl⟩ := hp
  obtain ⟨-, -, r3, -, r5, -⟩ := rc c.k c.D c.Ω (c.𝒪.subtype.comp c.s)
  obtain ⟨m, hm, hm'⟩ := c.D.G_commensurable γ
  obtain ⟨φ, -, -, h2, -⟩ := r5 γ⁻¹ p p m (r3 _ _ _ r) hm (by simpa using hm')
  obtain ⟨φ₀, e⟩ := desc M M db hB φ
  obtain ⟨s, hs⟩ := ex_dom c.l dg sl hm hm'
  set Γ := (m : Kw c.w) • c.l.cw γ with hΓ
  let E : ℕ → End M.u.X := fun n => (show End M.u.X from φ₀) ^ n
  have hE : ∀ n Z, Hom.app (End.h (E n)) _ (eO M (p.μ.η (c.l.ι Z))) = eO M (p.μ.η (c.l.ι (Γ ^ n * Z))) := fun n Z => by
    induction n with
    | zero => rw [pow_zero, one_mul]; exact HeckeRelationCalculus.hom_app_id _ _
    | succ n ih =>
      have : End.h (E (n + 1)) = Hom.comp φ₀ (End.h (E n)) := pow_succ' (show End M.u.X from φ₀) n
      rw [this, Hom.comp_app, ih, pow_succ', mul_assoc, hΓ, smul_mul_assoc, ← ip, ← c.l.smul_embedding_eq_localMatrix_mul, ← h2, inv_smul_smul]
      exact (pa_hom_app _ _ _ e _).symm
  have hb : ∀ (n : ℕ) y, orderActionOnPoints M.u.i ((c.l.b₀ : c.D.O) ^ n) (eO M (p.μ.η y)) = eO M (p.μ.η ((c.l.b₀ : c.D.O) ^ n • y)) :=
    fun n y => by rw [p.μ.lin]; exact (pa_actP _ _ M.lin _ _).symm
  obtain ⟨n, hn⟩ := ex_pow c.l Y
  have := hB.1
  refine rat_pt ((od _ _ _ c.l).2.1 n B.O M.u.X M.u.i) Subtype.val_injective ⟨B.alg⟩ c.𝒪 hB.2 _
    ((tor_eta M _).2 hn) fun σ z z' e1 e2 e3 => ?_
  let Y' := (be c.l ^ (n * s))⁻¹ • Y
  have hY : be c.l ^ (n * s) • Y' = Y := smul_inv_smul₀ (pow_ne_zero _ (be_ne_zero c.l)) Y
  have k1 : IsIntegralMatrix₅ (Γ ^ n * Y') := hs.pow c.l n (fun j => by simp [Y', h0 j]) (by
    rw [mul_add, mul_one, add_comm, pow_add, mul_smul, hY, ← c.l.ι_mem, ← ib]; exact hn.1)
  obtain ⟨r, hr⟩ := ex_pow c.l Y'
  have t1 := tor_map σ ((tor_eta M _).2 hr)
  obtain ⟨y, hy⟩ := eta_surj M _ (pow_pos c.l.prime.pos r) t1.2
  rw [← hy, tor_eta] at t1
  obtain ⟨Z, hZ⟩ := c.l.ι_range y ⟨r, t1⟩
  replace hy : eO M (p.μ.η (c.l.ι Z)) = _ := Eq.trans (by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, eta_zero]; exact hZ) hy
  have k2 : IsIntegralMatrix₅ (Γ ^ n * Z) := by
    rw [← c.l.ι_mem, ← eta_zero M, ← hE, hy, UnitaryShimuraModels.Lie.app_map, hE, (eta_zero M _).2 ((c.l.ι_mem _).2 k1), map_zero]
  have k3 : P.map _ σ (eO M (p.μ.η (c.l.ι Y))) = eO M (p.μ.η (c.l.ι (be c.l ^ (n * s) • Z))) := by
    rw [← hY, ← ib, ← ib, ← hb, ← hb, hy]; exact (UnitaryShimuraModels.Lie.app_map _ _ _).symm
  rw [map_red_eq_of_map_gen_eq M e1, map_red_eq_of_map_gen_eq M (e2.trans k3), eK, (pa_injective _ _).eq_iff, ← sub_eq_zero, ← map_sub, ← map_sub,
    ← zero_add (c.l.ι _), sp_add_iota_eq_zero_iff M ws hM (et_zero _)] at e3
  rw [k3, eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, eta_zero, ← map_sub, c.l.ι_mem]
  intro i j
  by_cases hi : i = 0
  · have := k2 0 j
    rw [hs.top, map_mul, map_pow, hs.val, ← WithZero.exp_nsmul] at this
    rw [hi, Matrix.sub_apply, h0, zero_sub, Valuation.map_neg, Matrix.smul_apply, smul_eq_mul, map_mul, valued_be_pow]
    simpa using this
  · exact e3.2 i hi j
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels.IntegralPointsContraction
open AbS Cl

variable {O κ : Type} [CommRing O] [Field κ]
theorem ring_glue [HenselianLocalRing O] [IsNoetherianRing O] [Algebra O κ]
    (hk : ∀ r, algebraMap O κ r = 0 ↔ r ∈ maximalIdeal O) (hs : Function.Surjective (algebraMap O κ))
    {S : Type} [CommRing S] [Algebra O S] [Algebra.FiniteType O S] [Algebra.FormallyUnramified O S] (φ : S →ₐ[O] κ)
    (H : ∀ j : ℕ, ∃ (f : S →ₐ[O] O ⧸ maximalIdeal O ^ (j + 1)) (r : O ⧸ maximalIdeal O ^ (j + 1) →ₐ[O] κ),
      r.comp f = φ) : ∃ F : S →ₐ[O] O, (Algebra.ofId O κ).comp F = φ := by
  have : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hg, P, q, hq⟩ :=
    Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := O) (RingHom.ker φ.toRingHom)
  have lf : ∀ {T : Type} [CommRing T] [Algebra O T] (f : S →ₐ[O] T), IsUnit (f g) →
      ∃ f' : Localization.Away g →ₐ[O] T, ∀ x, f' (algebraMap S _ x) = f x := fun f hf =>
    ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := f) (by
      rintro ⟨_, n, rfl⟩; simpa using hf.pow n), fun x => IsLocalization.lift_eq _ x⟩
  obtain ⟨φ', hφ'⟩ := lf φ (IsUnit.mk0 _ hg)
  let e₀ : ResidueField O →ₐ[O] κ := Ideal.Quotient.liftₐ _ (Algebra.ofId O κ) fun r hr => (hk r).2 hr
  let e := AlgEquiv.ofBijective e₀ ⟨e₀.toRingHom.injective, fun x => by
    obtain ⟨r, rfl⟩ := hs x; exact ⟨algebraMap O _ r, e₀.commutes r⟩⟩
  obtain ⟨ψ, hψ⟩ := HenselianLocalRing.exists_algHom_lift_of_etale P.Ring (e.symm.toAlgHom.comp (φ'.comp q))
  have hψ' : ∀ x, algebraMap O κ (ψ x) = φ' (q x) := fun x => by
    rw [← e.commutes, hψ]; exact e.apply_symm_apply _
  have hker : RingHom.ker q ≤ RingHom.ker ψ := fun x hx => by
    rw [RingHom.mem_ker, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top,
      Ideal.mem_iInf]
    intro j
    obtain ⟨f, r, hr⟩ := H j
    have hn : RingHom.ker r.toRingHom ^ (j + 1) = ⊥ := by
      have : RingHom.ker r.toRingHom ≤ (maximalIdeal O).map (Ideal.Quotient.mk _) := fun y hy => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.mem_map_of_mem _ ((hk y).1 ((r.commutes y).symm.trans hy))
      refine le_bot_iff.1 ((Ideal.pow_right_mono this _).trans ?_)
      rw [← Ideal.map_pow, Ideal.map_quotient_self]
    have hu : IsUnit (f g) := by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f g)
      rw [← hy]
      refine IsUnit.map _ (notMem_maximalIdeal.1 fun hc => hg ?_)
      change φ g = 0
      rw [← hr, AlgHom.comp_apply, ← hy]; exact (r.commutes y).trans ((hk y).2 hc)
    obtain ⟨f', hf'⟩ := lf f hu
    have e1 : r.comp f' = φ' := IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun y =>
      (congrArg r (hf' y)).trans ((congrArg (fun t : S →ₐ[O] κ => t y) hr).trans (hφ' y).symm))
    have e2 := Algebra.FormallyUnramified.lift_unique_of_ringHom r.toRingHom ⟨j + 1, hn⟩
      ((Ideal.Quotient.mkₐ O _).comp ψ) (f'.comp q) (RingHom.ext fun y =>
        (r.commutes (ψ y)).trans ((hψ' y).trans (congrArg (fun t : _ →ₐ[O] κ => t (q y)) e1).symm))
    have e3 := congrArg (fun t => t x) e2
    simp only [AlgHom.comp_apply, show q x = 0 from hx, map_zero] at e3
    exact Ideal.pow_le_pow_right (Nat.le_succ j) (Ideal.Quotient.eq_zero_iff_mem.1 e3)
  let F' : Localization.Away g →ₐ[O] O := (Ideal.Quotient.liftₐ _ ψ hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hq).symm.toAlgHom
  have hF : ∀ x, F' (q x) = ψ x := fun x => by
    have : (Ideal.quotientKerAlgEquivOfSurjective hq).symm (q x) = Ideal.Quotient.mk _ x :=
      (AlgEquiv.symm_apply_eq _).2 rfl
    exact congrArg (Ideal.Quotient.liftₐ _ ψ hker) this
  refine ⟨F'.comp (IsScalarTower.toAlgHom O S _), AlgHom.ext fun y => ?_⟩
  obtain ⟨x, hx⟩ := hq (algebraMap S _ y)
  rw [← hφ', ← hx, ← hψ', ← hF, hx]; rfl
theorem exists_section_of_sections_mod_powers [HenselianLocalRing O] [IsNoetherianRing O] [Algebra O κ]
    (hk : ∀ r, algebraMap O κ r = 0 ↔ r ∈ maximalIdeal O) (hs : Function.Surjective (algebraMap O κ))
    {Z : SmallScheme₄} (π : Z ⟶ Sp O) [LocallyOfFiniteType π] (hπ : FormallyUnramified π) (x : Sp κ ⟶ Z)
    (hx : x ≫ π = spm (algebraMap O κ))
    (H : ∀ j : ℕ, ∃ (y : Sp (O ⧸ maximalIdeal O ^ (j + 1)) ⟶ Z) (r : O ⧸ maximalIdeal O ^ (j + 1) →+* κ),
      r.comp (Ideal.Quotient.mk _) = algebraMap O κ ∧ y ≫ π = spm (Ideal.Quotient.mk _) ∧ spm r ≫ y = x) :
    ∃ y : Sp O ⟶ Z, y ≫ π = spm (RingHom.id O) ∧ spm (algebraMap O κ) ≫ y = x := by
  obtain ⟨⟨S⟩, i, _, hi, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x (closedPoint κ) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨a, ha⟩ := Md.exists_specMap_eq (i ≫ π)
  let _ := a.toAlgebra
  have h1 : LocallyOfFiniteType (spm a) := by rw [ha]; infer_instance
  have h2 : FormallyUnramified (spm a) := by
    rw [ha]; exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance hπ
  have : Algebra.FiniteType O S := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  have : Algebra.FormallyUnramified O S := (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).1 h2
  have fac : ∀ {T : Type} [CommRing T] [IsLocalRing T] [Algebra O T] (y : Sp T ⟶ Z), y ≫ π = spm (algebraMap O T) →
      y (closedPoint T) ∈ Set.range i → ∃ f : S →ₐ[O] T, spm f.toRingHom ≫ i = y := fun {T} _ _ _ y hy h => by
    have hr : Set.range y ⊆ Set.range i := by
      rintro _ ⟨z, rfl⟩
      have : z ∈ y ⁻¹ᵁ i.opensRange := by rw [Scheme.preimage_eq_top_of_closedPoint_mem y h]; trivial
      exact this
    obtain ⟨f, hf⟩ := Md.exists_specMap_eq (IsOpenImmersion.lift i y hr)
    have e : spm f ≫ i = y := by rw [hf, IsOpenImmersion.lift_fac]
    have e' : f.comp a = algebraMap O T := Md.eq_of_specMap_eq₄ (by rw [AbS.specMap_comp₂₈, ha, reassoc_of% e, hy])
    exact ⟨{ f with commutes' := fun r => congrArg (fun t : O →+* T => t r) e' }, e⟩
  obtain ⟨φ, hφ⟩ := fac x hx hi
  obtain ⟨F, hF⟩ := ring_glue hk hs φ fun j => by
    obtain ⟨y, r, e1, e2, e3⟩ := H j
    have : Nontrivial (O ⧸ maximalIdeal O ^ (j + 1)) := r.domain_nontrivial
    have : IsLocalRing (O ⧸ maximalIdeal O ^ (j + 1)) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalHom r := IsLocalHom.of_surjective r (Function.Surjective.of_comp (g := Ideal.Quotient.mk _) (by
      rw [← RingHom.coe_comp, e1]; exact hs))
    obtain ⟨f, hf⟩ := fac y e2 (by
      rw [← e3, Scheme.Hom.comp_apply] at hi
      rwa [← IsLocalRing.comap_closedPoint r])
    refine ⟨f, { r with commutes' := fun z => congrArg (fun t : O →+* κ => t z) e1 }, AlgHom.coe_ringHom_injective
      (Md.eq_of_specMap_eq₄ (φ := r.comp f.toRingHom) (ψ := φ.toRingHom) ?_)⟩
    rw [← cancel_mono i, hφ, AbS.specMap_comp₂₈, Category.assoc, hf, e3]
  refine ⟨spm F.toRingHom ≫ i, ?_, ?_⟩
  · rw [Category.assoc, ← ha, ← AbS.specMap_comp₂₈]; congr 2; exact RingHom.ext F.commutes
  · rw [← hφ, ← hF, ← Category.assoc, ← AbS.specMap_comp₂₈]; rfl
section
variable {g g' : ℕ} {X : AbS O g} {Y : AbS O g'} {S : Type} [CommRing S] {σ : O →+* S}
  {X' : AbS S g} {Y' : AbS S g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}
def IsAdditiveOnPullback (X : AbS O g) (Y : AbS O g') (s : Sp S ⟶ Sp O) (φ : pullback X.f s ⟶ Y.A)
    (hφ : φ ≫ Y.f = pullback.snd X.f s ≫ s) : Prop :=
  ∀ (T : Scheme.{0}) (t' : T ⟶ Sp S) (P Q : SchemeHomOver (t' ≫ s) X.f),
    pullback.lift (X.L.mul (t' ≫ s) P Q).1 t' (X.L.mul (t' ≫ s) P Q).2 ≫ φ =
      (Y.L.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ φ, by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd]⟩).1
def ph (hX : IsBC σ X X' gX) (m : X'.A ⟶ Y.A) : pullback X.f (spm σ) ⟶ Y.A := hX.pb.isoPullback.inv ≫ m
theorem lift_comp_ph (hX : IsBC σ X X' gX) (m : X'.A ⟶ Y.A) {T : SmallScheme₄} {t' : T ⟶ Sp S} (x : X'.Pt t') (a : T ⟶ X.A) (h)
    (e : a = x.1 ≫ gX) : pullback.lift a t' h ≫ ph hX m = x.1 ≫ m := by
  rw [ph, ← Category.assoc]; congr 1
  rw [Iso.comp_inv_eq]; apply pullback.hom_ext <;> simp [e, x.2, pullback.lift_fst, pullback.lift_snd]
theorem ph_comp_structureMap (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (θ : Hom X' Y') :
    ph hX (Hom.m θ ≫ gY) ≫ Y.f = pullback.snd X.f (spm σ) ≫ spm σ := by
  rw [ph, Category.assoc, Category.assoc, hY.pb.w, reassoc_of% Hom.over θ, IsPullback.isoPullback_inv_snd_assoc]
theorem isAdditiveOnPullback_ph (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (θ : Hom X' Y') : IsAdditiveOnPullback X Y _ _ (ph_comp_structureMap hX hY θ) := by
  intro T t' P Q
  obtain ⟨P, rfl⟩ := Obj.exists_pu_eq hX t' _ rfl P
  obtain ⟨Q, rfl⟩ := Obj.exists_pu_eq hX t' _ rfl Q
  refine (lift_comp_ph hX _ (P + Q) _ _ (hX.add t' P Q).symm).trans ?_
  rw [← Category.assoc, ← Hom.app_val, map_add, hY.add]
  exact mul_congr_val Y rfl _ _ _ _ ((Category.assoc _ _ _).trans (lift_comp_ph hX _ P _ _ rfl).symm)
    ((Category.assoc _ _ _).trans (lift_comp_ph hX _ Q _ _ rfl).symm)
theorem exists_ph_eq_of_isAdditiveOnPullback (hX : IsBC σ X X' gX) (hY : IsBC σ Y Y' gY) (φ hφ) (h : IsAdditiveOnPullback X Y (spm σ) φ hφ) :
    ∃ θ : Hom X' Y', ph hX (Hom.m θ ≫ gY) = φ := by
  obtain ⟨m, rfl⟩ : ∃ m, ph hX m = φ := ⟨hX.pb.isoPullback.hom ≫ φ, by simp [ph]⟩
  have w : m ≫ Y.f = X'.f ≫ spm σ := by
    rw [← cancel_epi hX.pb.isoPullback.inv, IsPullback.isoPullback_inv_snd_assoc, ← hφ, ph, Category.assoc]
  have e := hY.pb.lift_fst _ _ w
  refine ⟨⟨⟨hY.pb.lift m X'.f w, hY.pb.lift_snd _ _ _⟩, fun t x y => UnitaryAlgebraSetting.pt_ext hY ?_⟩, congrArg (ph hX) e⟩
  have := (lift_comp_ph hX _ (x + y) _ _ (hX.add t x y).symm).symm.trans
    (h _ t (Obj.pu hX t _ rfl x) (Obj.pu hX t _ rfl y))
  rw [hY.add, Pt.res_val, Category.assoc, e, this]
  exact mul_congr_val Y rfl _ _ _ _ ((lift_comp_ph hX _ x _ _ rfl).trans (by simp [e]))
    ((lift_comp_ph hX _ y _ _ rfl).trans (by simp [e]))
theorem pullback_lift_comp_ph {S' : Type} [CommRing S'] {σ' : O →+* S'} (τ : S →+* S') {X'' : AbS S' g} {G : X''.A ⟶ X.A}
    (hX : IsBC σ X X' gX) (hX' : IsBC σ' X X'' G) (h : X''.A ⟶ X'.A) (e : h ≫ gX = G)
    (w : h ≫ X'.f = X''.f ≫ spm τ) (m : X'.A ⟶ Y.A) (c) :
    pullback.lift (pullback.fst X.f (spm σ')) (pullback.snd X.f (spm σ') ≫ spm τ) c ≫ ph hX m = ph hX' (h ≫ m) := by
  rw [ph, ph, ← Category.assoc, ← Category.assoc]; congr 1
  rw [Iso.comp_inv_eq]; apply pullback.hom_ext <;> simp [e, w, pullback.lift_fst, pullback.lift_snd]
end
theorem hom_glue [HenselianLocalRing O] [IsNoetherianRing O] [Algebra O κ]
    (hk : ∀ r, algebraMap O κ r = 0 ↔ r ∈ maximalIdeal O) (hs : Function.Surjective (algebraMap O κ))
    {g g' : ℕ} {X : AbS O g} {Y : AbS O g'} {L : X.A.Modules} {L' : Y.A.Modules} (hL : Inv L) (hL' : Inv L')
    (va : Scheme.Modules.ClosedImmersionBySections L X.f) (va' : Scheme.Modules.ClosedImmersionBySections L' Y.f)
    {X₀ : AbS κ g} {Y₀ : AbS κ g'} {gX gY} (hX : IsBC (algebraMap O κ) X X₀ gX) (hY : IsBC (algebraMap O κ) Y Y₀ gY)
    (θ : Hom X₀ Y₀) (H : ∀ j : ℕ, ∃ (r : O ⧸ maximalIdeal O ^ (j + 1) →+* κ) (X₁ : AbS _ g) (Y₁ : AbS _ g')
      (a : X₁.A ⟶ X.A) (b : Y₁.A ⟶ Y.A) (h : X₀.A ⟶ X₁.A) (θ₁ : Hom X₁ Y₁),
      r.comp (Ideal.Quotient.mk _) = algebraMap O κ ∧ IsBC (Ideal.Quotient.mk (maximalIdeal O ^ (j + 1))) X X₁ a ∧
      IsBC (Ideal.Quotient.mk _) Y Y₁ b ∧ h ≫ a = gX ∧ h ≫ Hom.m θ₁ ≫ b = Hom.m θ ≫ gY) :
    ∃ Θ : Hom X Y, gX ≫ Hom.m Θ = Hom.m θ ≫ gY := by
  obtain ⟨Z, π, pt, nat, sur, inj, -, ft, -, ur⟩ :=
    RelativeGroupLaw.exists_homScheme_represents_of_closedImmersionBySections_lfp O X.f Y.f X.L Y.L X.comm Y.comm
      X.bundle Y.bundle L hL va L' hL' va'
  obtain ⟨y, h1, h2⟩ := exists_section_of_sections_mod_powers hk hs π ur (pt κ _ _ (ph_comp_structureMap hX hY θ)).1 (pt κ _ _ (ph_comp_structureMap hX hY θ)).2 fun j => by
    obtain ⟨r, X₁, Y₁, a, b, h, θ₁, e1, b1, b2, e2, e3⟩ := H j
    have e4 : spm r ≫ spm (Ideal.Quotient.mk _) = spm (algebraMap O κ) := by rw [← AbS.specMap_comp₂₈, e1]
    refine ⟨(pt _ _ _ (ph_comp_structureMap b1 b2 θ₁)).1, r, e1, (pt _ _ _ (ph_comp_structureMap b1 b2 θ₁)).2, ?_⟩
    rw [← nat _ _ r _ _ e4]
    have : IsClosedImmersion (spm (Ideal.Quotient.mk (maximalIdeal O ^ (j + 1)))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    congr 2
    rw [pullback_lift_comp_ph r b1 hX h e2 (by
      rw [← cancel_mono (spm (Ideal.Quotient.mk _)), Category.assoc, Category.assoc, ← b1.pb.w, e4, reassoc_of% e2,
        hX.pb.w]), e3]
  obtain ⟨φ, hφ, ad, e⟩ := sur O _ ⟨y, h1⟩
  obtain ⟨Θ, rfl⟩ := exists_ph_eq_of_isAdditiveOnPullback (IsBC.id X) (IsBC.id Y) φ hφ ad
  obtain ⟨θ', e'⟩ := exists_hom_baseChange₂ hX hY Θ
  have := inj κ _ _ _ (ph_comp_structureMap hX hY θ') (ph_comp_structureMap hX hY θ) (isAdditiveOnPullback_ph hX hY θ') (isAdditiveOnPullback_ph hX hY θ) (Subtype.ext (by
    rw [← h2, ← show _ = y from congrArg Subtype.val e, ← nat _ _ (algebraMap O κ) _ (spm (algebraMap O κ))
      (by rw [AbS.specMap_id₁₀, Category.comp_id])]
    congr 2
    rw [pullback_lift_comp_ph _ (IsBC.id X) hX gX (by simp) hX.pb.w, e', Category.comp_id]))
  exact ⟨Θ, e'.symm.trans ((cancel_epi _).1 this)⟩
end UnitaryShimuraModels.IntegralPointsContraction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS Cl IntegralPointsContraction Lvc
variable {c : Ctx} {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p')
theorem nonempty_iso_of_locIso {K : Type} [Field K] {g : ℕ} {X : AbS K g} {L L' : X.A.Modules} (h : LocallyIsomorphicOnBase X L L') : Nonempty (L ≅ L') :=
  (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 h
theorem nat_ne {m : ℕ} (h : ¬ c.l.p ∣ m) : (m : c.κ) ≠ 0 := fun e => by
  have h1 : residue c.𝒪 (c.s (c.l.p : 𝓞 c.k)) = 0 := (residue_eq_zero_iff _).2 (c.ov _ c.l.p_mem)
  have h2 : ((c.l.p : ℕ) : c.κ) = 0 := by simpa using h1
  have := (CharP.charP_iff_prime_eq_zero (R := c.κ) c.l.prime).2 h2
  exact h ((CharP.cast_eq_zero_iff c.κ c.l.p m).1 e)
theorem exists_weilPairing_specialisation {m : ℕ} {y y' : c.D.V} (hy : m • y ∈ c.D.Λ) (hy' : m • y' ∈ c.D.Λ) :
    ∃ x : c.𝒪, W p.X (tp p.L c.t) m (p.μ.η y) (p.μ.η y') x ∧ W M.v.X M.v.L m (M.sp y) (M.sp y') (residue _ x) := by
  obtain ⟨X, h, hb⟩ := bcEx_holds B.O c.𝒪 B.inc _ M.u.X
  obtain ⟨a, ha, hΩ⟩ := exists_baseChange_factor (τ := c.𝒪.subtype) hb
    ((RingHom.ext B.inc_val : c.𝒪.subtype.comp B.inc = B.O.subtype) ▸ M.bc)
  obtain ⟨b, hbb, hκ⟩ := exists_baseChange_factor (τ := residue c.𝒪) hb M.bcv.1
  have sec : ∀ y, m • y ∈ c.D.Λ → ∃ x : X.Pt (𝟙 _), m • x = 0 ∧ (p.μ.η y).1 ≫ a = spm c.𝒪.subtype ≫ x.1 ∧
      (M.sp y).1 ≫ b = spm (residue _) ≫ x.1 := fun y hy => by
    obtain ⟨z, h1, h2⟩ := spec M y
    have hu : 𝟙 _ ≫ spm B.inc = spm (algebraMap B.O c.𝒪) := Category.id_comp _
    obtain ⟨x, rfl⟩ := Obj.exists_pu_eq hb _ _ hu z
    refine ⟨x, ?_, hb.pb.hom_ext ?_ ?_, hb.pb.hom_ext ?_ ?_⟩
    · rw [← pu_eq_zero_iff hb hu, map_nsmul]
      apply IntegralPointsContraction.gen_inj
      rw [map_nsmul, h1, ← map_nsmul, ← map_nsmul, map_zero, eta_zero]; exact hy
    · rw [Category.assoc, ha, Category.assoc]; exact (congrArg Subtype.val h1).symm
    · rw [Category.assoc, hΩ.pb.w, ← Category.assoc, (p.μ.η y).2, Category.assoc, x.2, Adm.alg_self]; simp
    · rw [Category.assoc, hbb, Category.assoc]; exact (congrArg Subtype.val h2).symm
    · rw [Category.assoc, hκ.pb.w, ← Category.assoc, (M.sp y).2, Category.assoc, x.2, Adm.alg_self]; simp
  obtain ⟨x, x0, x1, x2⟩ := sec y hy
  obtain ⟨x', x0', x1', x2'⟩ := sec y' hy'
  obtain ⟨r, hr⟩ := Adm.weil_unit X (invertible_pullback h M.u.inv) x0 x0'
  obtain ⟨e⟩ := nonempty_iso_of_locIso M.pol
  obtain ⟨e'⟩ := nonempty_iso_of_locIso M.bcv.2.2
  exact ⟨r, hr _ _ p.X a hΩ _ ⟨(Scheme.Modules.pullbackComp a h).app _ ≪≫
      (Scheme.Modules.pullbackCongr ha).app _ ≪≫ e⟩ _ _ x1 x1',
    hr _ _ M.v.X b hκ _ ⟨(Scheme.Modules.pullbackComp b h).app _ ≪≫
      (Scheme.Modules.pullbackCongr hbb).app _ ≪≫ e'⟩ _ _ x2 x2'⟩
theorem root_eq {x x' : c.𝒪} {m : ℕ} (hm : ¬ c.l.p ∣ m) (h : x ^ m = x' ^ m) (h1 : x ^ m = 1)
    (e : residue _ x = residue _ x') : x = x' := by
  have h2 := (Commute.all x x').geom_sum₂_mul m
  rw [h, sub_self] at h2
  refine sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left fun h3 => ?_)
  have h4 := congrArg (residue c.𝒪) h3
  simp only [map_sum, map_mul, map_pow, ← e, map_zero] at h4
  rw [geom_sum₂_self] at h4
  have h5 : residue _ x ≠ 0 := fun h0 => by
    have := congrArg (residue c.𝒪) h1
    rw [map_pow, h0, zero_pow (by rintro rfl; exact hm (dvd_zero _)), map_one] at this
    exact zero_ne_one this
  exact mul_ne_zero (nat_ne hm) (pow_ne_zero _ h5) h4
theorem sim (ws : SpecialisationMapProperties) (θ : Hom M.v.X M'.v.X) (hθ : M.v.IsIsoBy M'.v θ) : ∃ u : RatModInt ≃+ RatModInt,
    ∀ (m : ℕ) (a b a' b' : c.D.V), ¬ c.l.p ∣ m → m • a ∈ c.D.Λ → m • b ∈ c.D.Λ → m • a' ∈ c.D.Λ → m • b' ∈ c.D.Λ →
    Hom.app θ _ (M.sp a') = M'.sp a → Hom.app θ _ (M.sp b') = M'.sp b →
    c.t • c.D.ψ (m • a') b' = c.t • u (c.D.ψ (m • a) b) := by
  obtain ⟨ζ, z1, z2⟩ := p.μ.weil
  obtain ⟨ζ', z1', z2'⟩ := p'.μ.weil
  obtain ⟨u, hu⟩ := exists_u ζ ζ' z1 z1'
  refine ⟨u, fun m a b a' b' hm ha hb ha' hb' e1 e2 => ?_⟩
  have h0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (n := c.t) fun e => c.ht (e ▸ dvd_zero _)
  have val : ∀ {q : c.P} (ξ : Multiplicative RatModInt →* c.Ωˣ) {y y' : c.D.V} (x : c.𝒪), m • y ∈ c.D.Λ → m • y' ∈ c.D.Λ →
      W q.X q.L m (q.μ.η y) (q.μ.η y') (ξ (.ofAdd (c.D.ψ ((1 * m) • y) y')) : c.Ωˣ) →
      W q.X (tp q.L c.t) m (q.μ.η y) (q.μ.η y') x →
      (x : c.Ω) = (ξ (.ofAdd (c.t • c.D.ψ (m • y) y')) : c.Ωˣ) ∧ x ^ m = 1 := fun {q} ξ y y' x hy hy' h1 h2 => by
    have t1 : m • q.μ.η y = 0 := by rw [← map_nsmul, q.μ.ker]; exact hy
    have t2 : m • q.μ.η y' = 0 := by rw [← map_nsmul, q.μ.ker]; exact hy'
    have := (W.existsUnique_weilPairing_value (invertible_tensorPower q.inv _) h0 t1 t2).unique h2 (by rw [ht]; exact W.tp q.inv h0 t1 t2 h1 t)
    have e : (x : c.Ω) = (ξ (.ofAdd (c.t • c.D.ψ (m • y) y')) : c.Ωˣ) := by
      rw [this, ofAdd_nsmul, map_pow, ht, one_mul]; simp
    refine ⟨e, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, e, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, smul_comm, ← map_nsmul,
      psi_eq_zero_of_mem hy hy']; simp
  obtain ⟨x, x1, x2⟩ := exists_weilPairing_specialisation M ha' hb'
  obtain ⟨x', x1', x2'⟩ := exists_weilPairing_specialisation M' ha hb
  obtain ⟨v1, v2⟩ := val ζ x ha' hb' (z2 m _ _ h0 ha' hb') x1
  obtain ⟨v1', v2'⟩ := val ζ' x' ha hb (z2' m _ _ h0 ha hb) x1'
  have t1 : m • M.sp a' = 0 := by rw [← map_nsmul]; exact (ws c B p M).2.1 _ ha'
  have t2 : m • M.sp b' = 0 := by rw [← map_nsmul]; exact (ws c B p M).2.1 _ hb'
  rw [← e1, ← e2] at x2'
  obtain ⟨e⟩ := nonempty_iso_of_locIso hθ.2.2
  have := (RiemannForm.existsUnique_isLevelPairingValue c.κ M.v.X.f M.v.X.L M.v.X.comm M.v.X.bundle _ M.v.inv m
    (nat_ne hm) _ _ (tors t1) (tors t2)).unique x2 ((W.pb θ t1 x2').iso e.symm)
  have h5 := root_eq hm (v2.trans v2'.symm) v2 this
  rw [h5, v1', ← hu] at v1
  rw [← map_nsmul u]
  exact (Multiplicative.ofAdd.injective (z1 (Units.ext v1))).symm
theorem spD (ws : SpecialisationMapProperties) (h : M.Std c.l) : SpecialisationActionData c.l (fun b x => orderActionOnPoints M.v.i b x) M.sp :=
  ⟨(ws c B p M).1, fun y Y hy => (sp_add_iota_eq_zero_iff M ws h hy Y).trans
    (and_congr_right' ⟨fun h i j hi => h i hi j, fun h i hi j => h i j hi⟩)⟩
theorem sp_torsion_and_hasTrivialConjComponent_of_vis (ws : SpecialisationMapProperties) {y : c.D.V} (hy : c.l.HasTrivialConjugateComponent y) :
    (∃ n : ℕ, 0 < n ∧ n • M.sp y = 0) ∧ Loc.HasTrivialConjComponent c.l M.v.i (M.sp y) := by
  obtain ⟨n, hn, h⟩ := c.D.tors y
  obtain ⟨m, r, h1, h2⟩ := hy
  exact ⟨⟨n, hn, by rw [← map_nsmul]; exact (ws c B p M).2.1 _ h⟩, m, r, h1, by
    rw [← map_nsmul, ← (ws c B p M).1]; exact (ws c B p M).2.1 _ h2⟩
theorem exists_vis_sp_eq_hom_app (ws : SpecialisationMapProperties) (θ : Hom M.v.X M'.v.X) (hθ : IsOrderLinearHom M.v.i M'.v.i θ) {y : c.D.V} (hy : c.l.HasTrivialConjugateComponent y) :
    ∃ y', c.l.HasTrivialConjugateComponent y' ∧ M'.sp y' = Hom.app θ _ (M.sp y) := by
  obtain ⟨⟨n, hn, h⟩, h'⟩ := sp_torsion_and_hasTrivialConjComponent_of_vis M ws hy
  exact (ws c B' p' M').2.2.1 _ ⟨n, hn, by rw [← map_nsmul, h, map_zero]⟩ (hasTrivialConjComponent_app hθ h')
theorem hom_ext (ws : SpecialisationMapProperties) {g : ℕ} {Y : AbS c.κ g} (φ ψ : Hom M.v.X Y)
    (h : ∀ y, Hom.app φ _ (M.sp y) = Hom.app ψ _ (M.sp y)) : φ = ψ := by
  obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (c.l.p + 1)
  have hd : ¬ c.l.p ∣ l := fun e => by have := (Nat.prime_dvd_prime_iff_eq c.l.prime hp).1 e; omega
  rw [← sub_eq_zero]
  refine rigid_holds₂.2.1 c.κ _ _ M.v.X Y _ l hp (nat_ne hd) fun n x hx => ?_
  obtain ⟨y, -, rfl⟩ := (ws c B p M).2.2.1 x ⟨_, pow_pos hp.pos n, hx⟩
    ⟨l ^ n, 0, fun e => hd (c.l.prime.dvd_of_dvd_pow e), by rw [hx]; exact map_zero _⟩
  rw [HeckeRelationCalculus.app_sub, h, sub_self]
theorem exists_iso_comp_level_action (ws : SpecialisationMapProperties) (hi : IsogenyReduction) (rc : RelCalc) (f0 : IsogenyDeterminedByVisibleKernel) {a : c.D.G} (ha : ∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ)
    (hr : Rel a p p') (v : PObj c.D c.t c.κ) (θ : Hom M.v.X v.X) (hθ : M.v.IsIsoBy v θ) :
    ∃ χ, M'.v.IsIsoBy v χ ∧ ∀ y, Hom.app χ _ (M'.sp y) = Hom.app θ _ (M.sp (a • y)) := by
  obtain ⟨φ, o1, q1, e1, s1, -⟩ := hi c B B' p p' M M' a 1 hr one_pos fun y hy => by
    rw [one_smul, ← ha, smul_inv_smul]; exact hy
  obtain ⟨ψ, -, -, e2, -⟩ := hi c B' B p' p M' M a⁻¹ 1 ((rc _ _ _ _).2.2.1 _ _ _ hr) one_pos fun y hy => by
    rw [one_smul, inv_inv, ha]; exact hy
  simp only [one_smul] at e1 e2
  have e3 : Hom.comp ψ φ = Hom.id _ := hom_ext M ws _ _ fun y => by
    have := e1 (a⁻¹ • y)
    rw [smul_inv_smul] at this
    rw [Hom.comp_app, HeckeRelationCalculus.hom_app_id, this, e2 y]
  have := hθ.1
  obtain ⟨θ', h'⟩ := exists_inv θ
  obtain ⟨u, hu⟩ := sim_one ha
  obtain ⟨χ, h1, h2⟩ := f0 _ c.D c.w c.l c.t c.κ M.v M'.v v φ θ 1 1 c.ht one_pos one_pos o1 hθ.2.1 q1
    ⟨θ', 1, one_pos, Hom.ext' (by simp [h'])⟩ (s1 1 1 1 ⟨u, by simpa using hu⟩ one_pos one_pos (by simp))
    (((clCalc_of_bcEx bcEx_holds c.κ _ _ M.v.X M.v.X).2.2.2.1 _ _ 1 (invertible_pullback _ v.inv) M.v.inv one_pos).2
      ((clCalc_of_bcEx bcEx_holds c.κ _ _ M.v.X M.v.X).2.1 _ _ (invertible_pullback _ v.inv) M.v.inv hθ.2.2))
    fun T _ _ x _ => by
      rw [map_eq_zero_iff _ (app_inj θ _)]
      refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
      rw [← HeckeRelationCalculus.hom_app_id _ x, ← e3, Hom.comp_app, h, map_zero]
  exact ⟨χ, h1, fun y => by rw [← h2, Hom.comp_app, e1]⟩
end UnitaryShimuraModels.IgusaReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS Cl IntegralPointsContraction Lvc LocalAnnihilatorLattice
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
include l in
theorem zero_of_all {a : Kw w} (h : ∀ x, Valued.v (a * x) ≤ 1) : a = 0 := by
  by_contra h0
  have := h (a⁻¹ * (integersToCompletion w (D.τ l.b₀))⁻¹)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul, map_inv₀, l.b₀_val, ← WithZero.exp_neg, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at this
  omega
theorem et_act {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) {y : D.V} (h : l.Et y) : l.Et (a • y) := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1, by rw [← D.G_lin, ha]; exact h2⟩
theorem pts_et {i : Lev D} (hi : l.Good i) {y : D.V} (h : i.Pts y) : l.Et y := by
  rcases h with ⟨j, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨i.n, etaleCentral_natCast l hi.1, ann_nat.2 (by rw [nsmul_inv_smul_cancel (by have := i.hn; omega)]; exact D.e_mem j)⟩
  · exact hi.2.2 r
theorem K_fix {i : Lev D} {a : D.G} (ha : a ∈ i.K) {y : D.V} (h : i.n • y ∈ D.Λ) : a • y - y ∈ D.Λ := by
  have h0 : 0 < i.n := by have := i.hn; omega
  obtain ⟨c, z, hz, e⟩ := D.e_span i.n _ h0 h
  have e2 : y = ∑ j, c j • (i.n : ℚ)⁻¹ • D.e j + z := by
    have := congrArg (fun x => (i.n : ℚ)⁻¹ • x) e
    simp only [smul_add, Finset.smul_sum] at this
    rw [smul_comm, nsmul_inv_smul_cancel h0, smul_comm _ i.n z, nsmul_inv_smul_cancel h0] at this
    rw [this]; simp only [smul_comm (i.n : ℚ)⁻¹ (c _)]
  rw [e2, smul_add, add_sub_add_comm, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine add_mem (Submodule.sum_mem _ fun j _ => ?_) (sub_mem ((ha.1 z).2 hz) hz)
  rw [smul_comm a, ← smul_sub]; exact zsmul_mem (ha.2.1 j) _
end
variable {c : Ctx} {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p')
theorem exG (ws : SpecialisationMapProperties) (θ : Hom M.v.X M'.v.X) (hθ : M.v.IsIsoBy M'.v θ) (h : M.Std c.l) (h' : M'.Std c.l) :
    ∃ a : c.D.G, (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) ∧ ∀ y, c.l.HasTrivialConjugateComponent y → Hom.app θ _ (M.sp (a • y)) = M'.sp y := by
  have := hθ.1
  obtain ⟨θ', e'⟩ := exists_inv θ
  have o' : IsOrderLinearHom M'.v.i M.v.i θ' := isOrderLinearHom_iff.2 fun b => by
    rw [e', IsIso.comp_inv_eq, Category.assoc, isOrderLinearHom_iff.1 hθ.2.1 b, IsIso.inv_hom_id_assoc]
  have s1 : SpecialisationActionData c.l (fun b x => orderActionOnPoints M'.v.i b x) ((Hom.app θ _).comp M.sp) :=
    ⟨fun b y => by simp only [AddMonoidHom.comp_apply]; rw [(spD M ws h).lin, app_orderActionOnPoints hθ.2.1], fun y Y hy => by
      rw [AddMonoidHom.comp_apply, map_eq_zero_iff _ (app_inj θ _)]; exact (spD M ws h).ker y Y hy⟩
  obtain ⟨α, ok, hα⟩ := exAut s1 (spD M' ws h') (fun y hy => (exists_vis_sp_eq_hom_app M' M ws θ' o' hy).imp fun y' e => ⟨e.1, by
      rw [AddMonoidHom.comp_apply, e.2]; exact Subtype.ext (by simp [e'])⟩)
    (fun y hy => exists_vis_sp_eq_hom_app M M' ws θ hθ.2.1 hy)
  obtain ⟨u, hu⟩ := sim M M' ws θ hθ
  have t0 : 0 < c.t := Nat.pos_of_ne_zero fun e => c.ht (e ▸ dvd_zero _)
  obtain ⟨δ, h1, h2⟩ := glue (u := u) ok (similitude_of_similitude_prime_to_p c.l.prime ok fun m a b a' b' hm ta tb ha hb ea eb => by
    have dv : ∀ {x x'}, c.l.HasTrivialConjugateComponent x → m • x ∈ c.D.Λ → α (c.D.Λ.mkQ x) = c.D.Λ.mkQ x' → ∃ y y', x = c.t • y ∧
        c.D.Λ.mkQ x' = c.D.Λ.mkQ (c.t • y') ∧ (m * c.t) • y ∈ c.D.Λ ∧ (m * c.t) • y' ∈ c.D.Λ ∧
        Hom.app θ _ (M.sp y') = M'.sp y := fun {x x'} hx tx ex => by
      obtain ⟨y', hy'⟩ := c.D.Λ.mkQ_surjective (α (c.D.Λ.mkQ ((c.t : ℚ)⁻¹ • x)))
      have t1 : (m * c.t) • (c.t : ℚ)⁻¹ • x ∈ c.D.Λ := by rw [mul_smul, nsmul_inv_smul_cancel t0]; exact tx
      obtain ⟨m₀, n, g1, g2⟩ := hx
      refine ⟨_, y', (nsmul_inv_smul_cancel t0 x).symm, by rw [map_nsmul, hy', ← map_nsmul, ← map_nsmul, nsmul_inv_smul_cancel t0, ex], t1,
        (tors_iff hy'.symm _).1 t1, hα _ _ ⟨m₀ * c.t, n, fun e => (c.l.prime.dvd_mul.1 e).elim g1 c.ht, ?_⟩ hy'.symm⟩
      rw [mul_smul, nsmul_inv_smul_cancel t0]; exact g2
    obtain ⟨x, x', rfl, g1, g2, g3, g4⟩ := dv ha ta ea
    obtain ⟨y, y', rfl, g1', g2', g3', g4'⟩ := dv hb tb eb
    have := hu (m * c.t) x y x' y' (fun e => (c.l.prime.dvd_mul.1 e).elim hm c.ht) g2 g2' g3 g3' g4 g4'
    rw [← map_nsmul u, ← map_nsmul, ← map_nsmul, mul_smul, mul_smul] at this
    rw [← this, psi_congr g1 ((tors_iff eb m).1 tb), psi_nsmul_swap, psi_congr g1' (by rwa [← mul_smul]), ← psi_nsmul_swap])
  exact ⟨δ, h1, fun y hy => hα y _ hy (h2 y hy).symm⟩
end UnitaryShimuraModels.IgusaReduction
namespace UnitaryShimuraModels
open AbS Cl IntegralPointsContraction Lvc LocalAnnihilatorLattice IgusaReduction
theorem igusaOfEqualReduction_of_isogenyReduction (ws : SpecialisationMapProperties) (hi : IsogenyReduction) (rc : RelCalc) (f0 : IsogenyDeterminedByVisibleKernel) : IgusaOfEqualReduction := by
  intro c i gd
  constructor
  · intro B B' p p' M M' θ h h' ⟨hθ, hm⟩
    have := hθ.1
    obtain ⟨a, h1, h2⟩ := exG M M' ws θ hθ h h'
    have fx : ∀ y, i.Pts y → a • y - y ∈ c.D.Λ := fun y hy => by
      have he := pts_et c.l gd hy
      refine (spD M ws h).et (et_sub c.l (et_act c.l h1 he) he) (app_inj θ _ ?_)
      rw [map_sub, map_sub, h2 y (visible_of_etale c.l he), hm y hy, sub_self, map_zero]
    refine ⟨a, ⟨h1, fun j => fx _ (.inl ⟨j, rfl⟩), fun r => fx _ (.inr ⟨r, rfl⟩)⟩,
      fun j hj => zero_of_all c.l fun x => ?_, fun B'' q N hr => ?_⟩
    · have := h2 _ (visible_local_embedding c.l (Matrix.single 0 0 x))
      rw [((spD M' ws h').low _).2 fun i j hi => by simp [Matrix.single_apply, hi.symm], c.l.smul_embedding_eq_localMatrix_mul,
        map_eq_zero_iff _ (app_inj θ _), (spD M ws h).low] at this
      simpa using this j 0 hj
    · obtain ⟨χ, g1, g2⟩ := exists_iso_comp_level_action M N ws hi rc f0 h1 hr M'.v θ hθ
      exact ⟨χ, g1, fun y hy => (g2 y).trans (h2 y hy)⟩
  · intro B B' p q M N a ha hr h h' ⟨θ, hθ, hm⟩
    have := hθ.1
    obtain ⟨χ, g1, g2⟩ := exists_iso_comp_level_action M N ws hi rc f0 ha.1 hr N.v θ hθ
    have := g1.1
    obtain ⟨e⟩ := nonempty_iso_of_locIso N.bcv.2.2
    obtain ⟨e'⟩ := nonempty_iso_of_locIso g1.2.2
    have n0 : 0 < i.n := by have := i.hn; omega
    have hχ := aut_id N.v.X (pb N.gv N.u.L) (invertible_pullback _ N.u.inv)
      (Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback _ _ N.bcv.1.pb N.va) χ
      ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).2
        ⟨(Scheme.Modules.pullback _).mapIso e ≪≫ e' ≪≫ e.symm⟩) i.n i.hn (nat_ne gd.1) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (ws c B' q N).2.2.1 x ⟨_, n0, hx⟩ ⟨i.n, 0, gd.1, by rw [hx]; exact map_zero _⟩
      obtain ⟨z, Y, h3, h4⟩ := ((locAlg_holds _ c.D c.w c.l).1 y).1 hy
      have s := spD N ws h'
      rw [s.congr (y' := z + c.l.ι Y) (by rwa [← sub_sub])] at hx ⊢
      rw [← map_nsmul, smul_add, ip, s.ker _ _ (IgusaPoints.et_nsmul c.l _ h3)] at hx
      have t : Low Y := fun i' j hi => by
        have := hx.2 i' j hi
        rwa [Matrix.smul_apply, smul_eq_mul, map_mul, ← map_natCast (integersToCompletion c.w), val_one fun e =>
          gd.1 (Int.natCast_dvd_natCast.1 (int_mem_w c.l (by simpa using e))), one_mul] at this
      rw [map_add, (s.low Y).2 t, add_zero, g2, (spD M ws h).congr (K_fix ha hx.1), hm z (visible_of_etale c.l h3)]
    have key : ∀ y, c.l.HasTrivialConjugateComponent y → M.sp (a • y - y) = 0 := fun y hy => app_inj θ _ (by
      rw [map_sub, map_sub, ← g2, hχ, HeckeRelationCalculus.hom_app_id, hm y hy, sub_self, map_zero])
    have tri : ∀ i j, i ≠ 0 → c.l.cw a i j = if i = j then 1 else 0 := fun i j hi => by
      rw [← Matrix.one_apply, ← sub_eq_zero, ← Matrix.sub_apply]
      refine zero_of_all c.l fun x => ?_
      have := key _ (visible_local_embedding c.l (Matrix.single j j x))
      rw [c.l.smul_embedding_eq_localMatrix_mul, ← map_sub, (spD M ws h).low, ← sub_one_mul] at this
      simpa using this i j hi
    exact ⟨fun j hj => by rw [tri j 0 hj, if_neg hj], fun y hy =>
      (spD M ws h).et (et_sub c.l (et_act c.l ha.1 hy) hy) (key y (visible_of_etale c.l hy)), fun i j hi _ => tri i j hi⟩
end UnitaryShimuraModels
end
end
