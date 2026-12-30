import Mathlib
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.ExistsPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.LocalThetaStructureBaseChange
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.RosatiCompatibleBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SymmetricBaseChange
section
open TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace Obj
variable {T : Type} [CommRing T]
theorem eq_zero_of_family {V : Type} [AddCommGroup V] [Module T V] [Module.Projective T V] (m : V)
    (H : ∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ x ≠ 0 ∧
      ∀ f : Module.Dual T V, φ (f m) = 0) : m = 0 := by
  by_contra hm
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero T hm
  obtain ⟨Ω, _, φ, h1, h2⟩ := H _ hf
  exact h1 (h2 f)
theorem dual_zero {V : Type} [AddCommGroup V] [Module T V] {Ω : Type} [Field Ω] [Algebra T Ω] (m : V)
    (h : (1 : Ω) ⊗ₜ[T] m = 0) (f : Module.Dual T V) : algebraMap T Ω (f m) = 0 := by
  have := congrArg (fun z => TensorProduct.rid T Ω (f.lTensor Ω z)) h
  simpa [Algebra.smul_def] using this
theorem rank_const {W : Type} [AddCommGroup W] [Module T W] [Module.FinitePresentation T W] [Module.Flat T W]
    (N : ℕ) (H : ∀ x : T, x ≠ 0 → ∃ q : PrimeSpectrum T, x ∉ q.asIdeal ∧ Module.rankAtStalk W q = N)
    (p : PrimeSpectrum T) : Module.rankAtStalk W p = N := by
  by_contra hp
  have hc : IsClopen {q : PrimeSpectrum T | Module.rankAtStalk W q ≠ N} :=
    (Module.isLocallyConstant_rankAtStalk.isClopen_fiber N).compl
  obtain ⟨e, -, he⟩ := PrimeSpectrum.isClopen_iff.1 hc
  have hpe : p ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum T)) := by rw [← he]; exact hp
  have e0 : e ≠ 0 := by rintro rfl; simp [PrimeSpectrum.basicOpen_zero] at hpe
  obtain ⟨q, hq1, hq2⟩ := H e e0
  have : q ∈ {q : PrimeSpectrum T | Module.rankAtStalk W q ≠ N} := by rw [he]; exact hq1
  exact this hq2

end Obj
end UnitaryShimuraModels
end
end
section
open TensorProduct
noncomputable section
namespace UnitaryShimuraModels
namespace Obj
variable {T : Type} [CommRing T] {V : Type} [AddCommGroup V] [Module T V]
theorem ker_eq_range (A : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0) :
    LinearMap.ker (A - algebraMap T _ c) = LinearMap.range (A - algebraMap T _ c') := by
  ext v; constructor
  · intro hv
    obtain ⟨w, hw⟩ := hu
    have hv' : A v = c • v := by
      have := LinearMap.mem_ker.1 hv
      rwa [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
    refine ⟨(↑w⁻¹ : T) • v, ?_⟩
    rw [map_smul, LinearMap.sub_apply, Module.algebraMap_end_apply, hv', ← sub_smul, smul_smul, ← hw,
      Units.inv_mul, one_smul]
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, h, LinearMap.zero_apply]
variable {T' : Type} [CommRing T'] [Algebra T T'] {V' : Type} [AddCommGroup V'] [Module T' V']
def Φ (e : T' ⊗[T] V ≃ₗ[T'] V') : Module.End T V →+* Module.End T' V' where
  toFun f := e.toLinearMap ∘ₗ f.baseChange T' ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp [LinearMap.baseChange_one]
  map_mul' f f' := by ext x; simp [LinearMap.baseChange_mul, Module.End.mul_apply]
  map_zero' := by ext x; simp
  map_add' f f' := by ext x; simp [LinearMap.baseChange_add]
variable (e : T' ⊗[T] V ≃ₗ[T'] V')
theorem Φ_apply (f : Module.End T V) (z : T' ⊗[T] V) : Φ e f (e z) = e (f.baseChange T' z) := by
  simp [Φ]
theorem Φ_tmul (f : Module.End T V) (v : V) : Φ e f (e (1 ⊗ₜ v)) = e (1 ⊗ₜ f v) := by
  rw [Φ_apply, LinearMap.baseChange_tmul]
theorem Φ_alg (c : T) : Φ e (algebraMap T _ c) = algebraMap T' _ (algebraMap T T' c) := by
  ext x
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [Φ_apply, Module.algebraMap_end_apply, ← map_smul]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r v => simp [Module.algebraMap_end_apply, TensorProduct.tmul_smul, Algebra.smul_def, mul_comm,
      TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

theorem eigenspace_vanishing_baseChange (A B : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0)
    (hB : ∀ v ∈ LinearMap.ker (A - algebraMap T _ c), B v = 0) :
    ∀ v' ∈ LinearMap.ker (Φ e A - algebraMap T' _ (algebraMap T T' c)), Φ e B v' = 0 := by
  have h1 : B * (A - algebraMap T (Module.End T V) c') = 0 := by
    ext v; exact hB _ (by rw [ker_eq_range A c c' hu h]; exact ⟨v, rfl⟩)
  have hu' : IsUnit (algebraMap T T' c - algebraMap T T' c') := by rw [← map_sub]; exact hu.map _
  have h' : (Φ e A - algebraMap T' _ (algebraMap T T' c)) * (Φ e A - algebraMap T' _ (algebraMap T T' c')) = 0 := by
    rw [← Φ_alg e, ← Φ_alg e, ← map_sub, ← map_sub, ← map_mul, h, map_zero]
  intro v' hv'
  rw [ker_eq_range _ _ _ hu' h'] at hv'
  obtain ⟨w, rfl⟩ := hv'
  rw [← Module.End.mul_apply, ← Φ_alg e, ← map_sub, ← map_mul, h1, map_zero, LinearMap.zero_apply]
theorem rank_base_change [Module.Finite T V] [Module.Projective T V] (A : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0) (p : PrimeSpectrum T') :
    Module.rankAtStalk (LinearMap.ker (Φ e A - algebraMap T' _ (algebraMap T T' c))) p =
      Module.rankAtStalk (LinearMap.ker (A - algebraMap T _ c)) (p.comap (algebraMap T T')) := by
  set B := A - algebraMap T _ c' with hBdef
  set W := LinearMap.range B
  obtain ⟨w, hw⟩ := hu
  set ui : T := ↑w⁻¹
  have hBB : ∀ v, B (B v) = (c - c') • B v := by
    intro v
    have : (A - algebraMap T _ c) (B v) = 0 := by rw [← Module.End.mul_apply, h, LinearMap.zero_apply]
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
    rw [hBdef, LinearMap.sub_apply, Module.algebraMap_end_apply, this, sub_smul]
  have hfix : ∀ x ∈ W, B (ui • x) = x := by
    rintro _ ⟨v, rfl⟩
    rw [map_smul, hBB, smul_smul, ← hw, Units.inv_mul, one_smul]
  let r : V →ₗ[T] W := LinearMap.codRestrict W (ui • B) fun v => ⟨ui • v, by simp⟩
  have hrs : r ∘ₗ W.subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    show ui • B x = x
    rw [← map_smul, hfix x hx]
  have : Module.Projective T W := Module.Projective.of_split W.subtype r hrs
  have hsub : W.subtype = B ∘ₗ (ui • W.subtype) := by
    ext ⟨x, hx⟩; exact (hfix x hx).symm
  have hB : B = W.subtype ∘ₗ B.rangeRestrict := by ext; rfl
  let F : T' ⊗[T] W →ₗ[T'] V' := e.toLinearMap ∘ₗ W.subtype.baseChange T'
  have hinj : Function.Injective F := by
    refine Function.LeftInverse.injective (g := r.baseChange T' ∘ₗ e.symm.toLinearMap) fun z => ?_
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply (r.baseChange T'), ← LinearMap.baseChange_comp, hrs, LinearMap.baseChange_id,
      LinearMap.id_apply]
  have hrange : LinearMap.range F = LinearMap.ker (Φ e A - algebraMap T' _ (algebraMap T T' c)) := by
    have hu' : IsUnit (algebraMap T T' c - algebraMap T T' c') := by
      rw [← map_sub, ← hw]; exact (Units.isUnit w).map _
    have h' : (Φ e A - algebraMap T' _ (algebraMap T T' c)) *
        (Φ e A - algebraMap T' _ (algebraMap T T' c')) = 0 := by
      rw [← Φ_alg e, ← Φ_alg e, ← map_sub, ← map_sub, ← map_mul, h, map_zero]
    rw [ker_eq_range _ _ _ hu' h', ← Φ_alg e, ← map_sub, ← hBdef]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      refine ⟨e ((ui • W.subtype).baseChange T' z), ?_⟩
      rw [Φ_apply, ← LinearMap.comp_apply (B.baseChange T'), ← LinearMap.baseChange_comp, ← hsub]; rfl
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      refine ⟨B.rangeRestrict.baseChange T' z, ?_⟩
      rw [Φ_apply]
      show e _ = e _
      rw [← LinearMap.comp_apply (W.subtype.baseChange T'), ← LinearMap.baseChange_comp, ← hB]
  rw [← Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofEq _ _ hrange),
    ← Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofInjective F hinj), Module.rankAtStalk_baseChange,
    Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofEq _ _ (ker_eq_range A c c' ⟨w, hw⟩ h).symm)]
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
def SymmetricPullback : Prop := ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of S')} {g : A' ⟶ A}
    (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f')
    (_ : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    (𝓛 : A.Modules), Polarisation.IsSymmetric f L 𝓛 →
    Polarisation.IsSymmetric f' L' ((Scheme.Modules.pullback g).obj 𝓛)
def RosatiCompatiblePullback : Prop := ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
    {A A' : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (f' : A' ⟶ Spec (CommRingCat.of S')) (L' : RelativeGroupLaw S' f')
    (g : A' ⟶ A) (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom φ)))
    (_ : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of S')) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨P.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, hg.w, ← Category.assoc, Q.2]⟩).1)
    {I : Type} (ι : I → (A ⟶ A)) (hι : ∀ b, ι b ≫ f = f) (ι' : I → (A' ⟶ A')) (hι' : ∀ b, ι' b ≫ f' = f')
    (_ : ∀ b, ι' b ≫ g = g ≫ ι b) (star : I → I)
    (𝓛 : A.Modules) (_ : Scheme.Modules.IsInvertible 𝓛),
    Polarisation.RosatiCompatible f L 𝓛 ι hι star →
    Polarisation.RosatiCompatible f' L' ((Scheme.Modules.pullback g).obj 𝓛) ι' hι' star
namespace Obj
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A} {O : Type} [Ring O] [StarRing O] {ι : O →+* End X} {ι' : O →+* End X'}
theorem normalised_baseChange (hS : SymmetricPullback) (hb : IsBC φ X X' gA) (hι : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    (a : O) {L : X.A.Modules} (hL : Inv L) (h : Nrm X ι a L) : Nrm X' ι' a (pb gA L) := by
  refine ⟨hS φ hb.pb X.L X'.L hb.add L h.1, ?_⟩
  have h2 : _ ∈ Loc X.f := (locIso_iff _ (invertible_pullback _ hL) (invertible_pullback _ hL)).1 h.2
  rw [cl_pullback₂ _ hL, cl_pullback₂ _ hL] at h2
  refine (locIso_iff _ (invertible_pullback _ (invertible_pullback _ hL)) (invertible_pullback _ (invertible_pullback _ hL))).2 ?_
  rw [cl_pullback₂ _ (invertible_pullback _ hL), cl_pullback₂ _ (invertible_pullback _ hL), cl_pullback₂ _ hL, picPullback_comp, picPullback_comp, hι, hι, ← picPullback_comp,
    ← picPullback_comp, ← map_sub]
  exact picPullback_mem_loc_of_mem_loc X'.f gA (spm φ) hb.pb.w h2
theorem ros_pb_of_isBC (hR : RosatiCompatiblePullback) (hb : IsBC φ X X' gA) (hι : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    {L : X.A.Modules} (hL : Inv L) (h : Ros X ι L) : Ros X' ι' (pb gA L) :=
  hR R S φ X.f X.L X'.f X'.L gA hb.pb hb.add
    (fun b => Hom.m (End.h (ι b))) (fun _ => Hom.over _) (fun b => Hom.m (End.h (ι' b))) (fun _ => Hom.over _)
    hι star L hL h
end Obj
variable {k : Type} [Field k] [NumberField k]
theorem Obj.exists_polarisedPELObject_baseChange (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) (D : Dat k) {T T' : Type} [CommRing T] [CommRing T']
    (φ : T →+* T') (t : ℕ) (u : PObj D t T) : ∃ (u' : PObj D t T') (gA : u'.X.A ⟶ u.X.A), u.IsPolarisedObjectBaseChange φ u' gA := by
  obtain ⟨X', gA, hb⟩ := bc T T' φ D.g u.X
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have hr : LocallyIsomorphicOnBase X' (pb gA u.L) (pb gA u.L) := (Polarisation.LocIsoOnBase.equivalence _).refl _
  exact ⟨⟨X', e.comp u.i, pb gA u.L, invertible_pullback gA u.inv, Obj.kEq_of_isBC_of_lIso hb u.inv (invertible_pullback gA u.inv) hr u.ker,
    Obj.normalised_baseChange hS hb (fun b => he (u.i b)) _ u.inv u.nrm, Obj.ros_pb_of_isBC hR hb (fun b => he (u.i b)) u.inv u.ros⟩,
    gA, hb, fun b => he (u.i b), hr⟩
theorem Obj.exists_naiveModuliObject_baseChange₂ (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bh : HomBaseChange) (D : Dat k) (i : Lev D) {T T' : Type} [CommRing T] [CommRing T']
    (φ : T →+* T') (u : NaiveModuliObject₂ i T) : ∃ (u' : NaiveModuliObject₂ i T') (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₂ φ u' gA := by
  obtain ⟨v, hv⟩ := PolarisedAbelianScheme.exists_isPullback φ u.u
  obtain ⟨gA, hg, hmul, hP, ⟨epol⟩⟩ := id hv
  have hb : IsBC φ u.X (ofPolarisedAbelianScheme v) gA := ⟨hg, fun t' x y => hmul t' x y⟩
  obtain ⟨e, he⟩ := Obj.exists_endRingHom_baseChange bh hb
  have h0 : Inv u.u.pol := u.u.pol_isInvertible
  have h1 : Inv v.pol := v.pol_isInvertible
  let eQ := AddEquiv.ofBijective (Obj.pu hb (𝟙 (Sp T')) (spm φ) (Category.id_comp _))
    ⟨Obj.pushforwardPoint_injective hb _ _ _, fun y => Obj.exists_pu_eq hb _ _ _ y⟩
  let Q' : Fin i.r → (ofPolarisedAbelianScheme v).Pt (𝟙 _) := fun s => eQ.symm (Pt.res u.X (spm φ) (Category.comp_id _) (u.Q s))
  have hs : SameCl (ofPolarisedAbelianScheme v) (pb gA u.u.pol) v.pol := Obj.sameCl_of_lIso_of_inv (invertible_pullback _ h0) h1 (locIso_of_iso _ ⟨epol⟩)
  refine ⟨⟨v, PolarisedAbelianScheme.thetaTypeLocally_of_isPullback (fun _ => i.t) φ u.u v hv u.theta,
    e.comp u.ι, Obj.nrm_of_iso _ _ (invertible_pullback _ h0) h1 ⟨epol⟩ (Obj.normalised_baseChange hS hb (fun b => he _) _ h0 u.nrm),
    Obj.ros_of_ros_of_sameCl _ (invertible_pullback _ h0) h1 hs (Obj.ros_pb_of_isBC hR hb (fun b => he _) h0 u.ros), Q', fun s => ?_⟩,
    gA, hb, fun b => he _, ⟨epol⟩, hP, fun s => congrArg Subtype.val (eQ.apply_symm_apply _)⟩
  apply eQ.injective
  rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, ← map_nsmul, u.Q_tors s, map_zero]
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Obj
variable {k : Type} [Field k] [NumberField k] {T : Type} [CommRing T] (D : Dat k)
theorem quad {V : Type} [AddCommGroup V] [Module T V] (Dv : D.O →+* Module.End T V)
    (s : NumberField.RingOfIntegers k →+* T) :
    (Dv D.a - algebraMap T _ (s (D.τ D.a))) * (Dv D.a - algebraMap T _ (s (D.τ D.a'))) = 0 := by
  set x := Dv D.a
  have ha' : ((D.a' : D.Z) : D.O) = D.t₀ - D.a := by simp [Dat.a']
  have hst : star (D.a : D.O) = ((D.a' : D.Z) : D.O) := by
    rw [ha', ← D.a_tr]; abel
  have hsum : s (D.τ D.a) + s (D.τ D.a') = D.t₀ := by
    rw [← map_add, ← map_add, Dat.a', add_sub_cancel, map_intCast, map_intCast]
  have hprod : s (D.τ D.a) * s (D.τ D.a') = D.m₀ := by
    have : D.a * D.a' = (D.m₀ : D.Z) := Subtype.ext (by rw [Subring.coe_mul, ← hst, D.a_mul_star]; simp)
    rw [← map_mul, ← map_mul, this, map_intCast, map_intCast]
  have hx : x * x = (D.t₀ : Module.End T V) * x - D.m₀ := by
    have h1 : Dv ((D.a : D.O) * ((D.a' : D.Z) : D.O)) = D.m₀ := by rw [← hst, D.a_mul_star, map_intCast]
    have h2 : Dv ((D.a' : D.Z) : D.O) = D.t₀ - x := by
      rw [ha', map_sub, map_intCast]
    rw [map_mul, h2, mul_sub, ← Int.cast_comm] at h1
    rw [← h1]; abel
  set C := algebraMap T (Module.End T V) (s (D.τ D.a))
  set C' := algebraMap T (Module.End T V) (s (D.τ D.a'))
  have e1 : (x - C) * (x - C') = x * x - (C + C') * x + C * C' := by
    rw [mul_sub, sub_mul, sub_mul, add_mul, ← Algebra.commutes (s (D.τ D.a')) x]; abel
  rw [e1, hx, ← map_add, ← map_mul, hsum, hprod, map_intCast, map_intCast]; abel
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Obj
variable {T T' : Type} [CommRing T] [CommRing T'] {g : ℕ} {X : AbS T g} {X' : AbS T' g} {gA : X'.A ⟶ X.A}
theorem isDifferential_baseChange [Algebra T T'] (hb : IsBC (algebraMap T T') X X' gA) (d : X.Lie) (d' : X'.Lie)
    (e : T' ⊗[T] d.V ≃ₗ[T'] d'.V)
    (he : ∀ (T'' : Type) [CommRing T''] [Algebra T T''] [Algebra T' T''] [IsScalarTower T T' T'']
      (I : Ideal T'') (h : I * I = ⊥) (a : I) (v : d.V),
      (d'.τ T'' I h (a ⊗ₜ e (1 ⊗ₜ v))).1 ≫ gA = (d.τ T'' I h (a ⊗ₜ v)).1)
    {f : Hom X X} {f' : Hom X' X'} (hf : Hom.m f' ≫ gA = gA ≫ Hom.m f) (F : Module.End T d.V)
    (hF : Lie.IsDifferentialOf d d f F) : Lie.IsDifferentialOf d' d' f' (Φ e F) := by
  intro T'' _ _ I h a w
  let _ : Algebra T T'' := ((algebraMap T' T'').comp (algebraMap T T')).toAlgebra
  have : IsScalarTower T T' T'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hu : spm (algebraMap T' T'') ≫ spm (algebraMap T T') = spm (algebraMap T T'') := (Cl.specMap_comp_eq₁₃ _ _).symm
  have base : ∀ (a : I) (v : d.V),
      Hom.app f' _ (d'.τ T'' I h (a ⊗ₜ e (1 ⊗ₜ v))) = d'.τ T'' I h (a ⊗ₜ e (1 ⊗ₜ F v)) := by
    intro a v
    apply pushforwardPoint_injective hb _ _ hu
    have k1 : ∀ (a : I) (v : d.V), pu hb _ _ hu (d'.τ T'' I h (a ⊗ₜ e (1 ⊗ₜ v))) = d.τ T'' I h (a ⊗ₜ v) :=
      fun a v => Subtype.ext (he T'' I h a v)
    have k2 : ∀ x, pu hb _ _ hu (Hom.app f' _ x) = Hom.app f _ (pu hb _ _ hu x) := fun x =>
      Subtype.ext (by simp only [pushforwardPoint_val, Hom.app_val, Category.assoc, hf])
    rw [k2, k1, k1, hF]
  obtain ⟨z, rfl⟩ := e.surjective w
  induction z using TensorProduct.induction_on generalizing a with
  | zero => simp
  | tmul r v =>
    have hs : ∀ v : d.V, e (r ⊗ₜ v) = r • e (1 ⊗ₜ v) := fun v => by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [Φ_apply, LinearMap.baseChange_tmul, hs, hs, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact base (r • a) v
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]
variable {k : Type} [Field k] [NumberField k]
theorem kottwitzCondition_baseChange₂ (D : Dat k) (φ : T →+* T') {X : AbS T D.g} {X' : AbS T' D.g} {gA : X'.A ⟶ X.A}
    {ι : D.O →+* End X} {ι' : D.O →+* End X'} (hb : IsBC φ X X' gA)
    (hι : ∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b)))
    (s : NumberField.RingOfIntegers k →+* T) (hs : IsUnit (s D.dis)) (hK : KottwitzCondition₂ D s X ι) :
    KottwitzCondition₂ D (φ.comp s) X' ι' := by
  obtain ⟨d, Dv, hD, hC, hR⟩ := hK
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T' D.g X'
  let _ := φ.toAlgebra
  obtain ⟨e, he⟩ := lieBC_holds T T' D.g X X' gA hb d d'
  have hu : IsUnit (s (D.τ D.a) - s (D.τ D.a')) := by rw [← map_sub]; exact hs
  have hq := quad D Dv s
  refine ⟨d', (Φ e).comp Dv, fun b => isDifferential_baseChange hb d d' e he (hι b) _ (hD b), fun z v hv => ?_, fun p => ?_⟩
  · have := eigenspace_vanishing_baseChange e (Dv D.a) (Dv z - algebraMap T _ (s (D.τ z))) _ _ hu hq (fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hv
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hC z v hv, sub_self]) v (by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]; exact hv)
    rw [map_sub, Φ_alg, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
    exact this
  · exact (rank_base_change e (Dv D.a) _ _ hu hq p).trans (hR _)
end Obj
end UnitaryShimuraModels
end
end
section
namespace UnitaryShimuraModels
theorem moduliObjectBaseChange_of_pullback (hS : SymmetricPullback) (hR : RosatiCompatiblePullback) (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : ModuliObjectBaseChange := by
  intro k _ _ D T T' _ _ φ
  exact ⟨fun i u => Obj.exists_naiveModuliObject_baseChange₂ hS hR bh D i φ u, fun t u => Obj.exists_polarisedPELObject_baseChange hS hR bc bh D φ t u,
    fun X X' gA ι ι' hb hι => ⟨fun s hs hK => Obj.kottwitzCondition_baseChange₂ D φ hb hι s hs hK,
      fun L L' t hL hL' hi hk => Obj.kEq_of_isBC_of_lIso hb hL hL' hi hk⟩⟩
end UnitaryShimuraModels
end
section
namespace UnitaryShimuraModels
theorem symmetricPullback_holds : SymmetricPullback := by
  intro S S' _ _ φ A A' f f' g hg L L' hm 𝓛 h
  exact AlgebraicGeometry.Polarisation.IsSymmetric.pullback_of_isPullback φ hg L L' hm 𝓛 h
theorem rosatiCompatiblePullback_holds : RosatiCompatiblePullback := by
  intro S S' _ _ φ A A' f L f' L' g hg hm I ι hι ι' hι' hgι star 𝓛 h𝓛 hros
  exact AlgebraicGeometry.Polarisation.RosatiCompatible.pullback_of_isPullback S S' φ f L f' L' g hg hm ι hι ι' hι'
    hgι star 𝓛 h𝓛 hros
theorem moduliObjectBaseChange_of_homBaseChange (bc : AbelianSchemeBaseChangeExists) (bh : HomBaseChange) : ModuliObjectBaseChange := moduliObjectBaseChange_of_pullback symmetricPullback_holds rosatiCompatiblePullback_holds bc bh
end UnitaryShimuraModels
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS Cl
namespace Obj
theorem inj_of_geom {T C B : Type} [CommRing T] [CommRing C] [CommRing B] [Algebra T C] [Algebra T B]
    [Module.Finite T C] [Module.Projective T B] (π : C →ₐ[T] B) (hs : Function.Surjective π)
    (H : ∀ m : Ideal T, m.IsMaximal → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T Ω),
      m ≤ RingHom.ker (algebraMap T Ω) ∧ ∀ a, π a = 0 → (1 : Ω) ⊗ₜ[T] a = 0) :
    Function.Injective π := by
  obtain ⟨s, hsec⟩ := Module.projective_lifting_property π.toLinearMap LinearMap.id hs
  have hsec' : ∀ b, π (s b) = b := fun b => LinearMap.congr_fun hsec b
  let N : Submodule T C := LinearMap.ker π.toLinearMap
  let r : C →ₗ[T] N := LinearMap.codRestrict N (LinearMap.id - s ∘ₗ π.toLinearMap) fun c => by
    simp [N, hsec']
  have hrN : ∀ a : N, r a = a := fun a => by
    have h0 : π (a : C) = 0 := a.2
    apply Subtype.ext
    simp [r, h0]
  have : Module.Finite T N := Module.Finite.of_surjective r fun a => ⟨a, hrN a⟩
  have key : ∀ m : Ideal T, m.IsMaximal → ∀ a : N, a ∈ m • (⊤ : Submodule T N) := by
    intro m hm a
    obtain ⟨Ω, _, _, hmΩ, h1⟩ := H m hm
    by_contra hna
    let := Ideal.Quotient.field m
    let V := N ⧸ (m • (⊤ : Submodule T N))
    have hne : (Submodule.mkQ (m • (⊤ : Submodule T N)) a : V) ≠ 0 := fun h =>
      hna ((Submodule.Quotient.mk_eq_zero _).1 h)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (T ⧸ m) hne
    let ι : (T ⧸ m) →ₐ[T] Ω := Ideal.Quotient.liftₐ m (Algebra.ofId T Ω) fun x hx => hmΩ hx
    let F : C →ₗ[T] Ω := ι.toLinearMap ∘ₗ (f.restrictScalars T) ∘ₗ (Submodule.mkQ _) ∘ₗ r
    have e1 := congrArg (LinearMap.liftBaseChange Ω F) (h1 a a.2)
    rw [LinearMap.liftBaseChange_tmul, map_zero, one_smul] at e1
    have e2 : F a = ι (f (Submodule.mkQ _ a)) := by simp [F, hrN]
    rw [e2] at e1
    exact hf ((map_eq_zero_iff ι.toRingHom ι.toRingHom.injective).1 e1)
  have hbot : (⊤ : Submodule T N) = ⊥ := by
    have hann : Module.annihilator T N = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨c, hc, hc0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
        (⊤ : Submodule T N) Module.Finite.fg_top (fun a _ => key m hm a)
      have h2 : c ∈ Module.annihilator T N := Module.mem_annihilator.2 fun a => hc0 a trivial
      have h3 := m.sub_mem (hle h2) hc
      rw [sub_sub_cancel] at h3
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 h3)
    rw [eq_bot_iff]
    intro a _
    have := Module.mem_annihilator.1 (show (1 : T) ∈ Module.annihilator T N by rw [hann]; trivial) a
    simpa using this
  refine (injective_iff_map_eq_zero π).2 fun a ha => ?_
  have h1 : (⟨a, ha⟩ : N) ∈ (⊥ : Submodule T N) := hbot ▸ Submodule.mem_top
  exact congrArg Subtype.val ((Submodule.mem_bot T).1 h1)

variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A}
theorem memKernel_baseChange_iff (hb : IsBC φ X X' gA) {L : X.A.Modules} {L' : X'.A.Modules} (hL : Inv L) (hL' : Inv L')
    (hi : LocallyIsomorphicOnBase X' (pb gA L) L') {W : Type} [CommRing W] (s' : Sp W ⟶ Sp S) (s : Sp W ⟶ Sp R)
    (hs : s' ≫ spm φ = s) (x : X'.Pt s') :
    Polarisation.MemKernel X'.f X'.L L' s' x ↔ Polarisation.MemKernel X.f X.L L s (pu hb s' s hs x) := by
  rw [memKernel_iff hL', memKernel_iff hL]
  constructor
  · intro H Z ψ y
    obtain ⟨y', rfl⟩ := exists_pu_eq hb (ψ ≫ s') (ψ ≫ s) (by rw [Category.assoc, hs]) y
    have := H Z ψ y'
    rw [pairing_baseChange hb hL hL' hi (u := ψ ≫ s) (by rw [Category.assoc, hs])] at this
    convert this using 2
    exact Subtype.ext (Category.assoc _ _ _).symm
  · intro H Z ψ y
    rw [pairing_baseChange hb hL hL' hi (u := ψ ≫ s) (by rw [Category.assoc, hs])]
    have := H Z ψ (pu hb (ψ ≫ s') (ψ ≫ s) (by rw [Category.assoc, hs]) y)
    convert this using 2
    exact Subtype.ext (Category.assoc _ _ _)
end Obj
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Obj
variable {k : Type} [Field k] [NumberField k]
theorem kottwitz_descent (D : Dat k) (i : Lev D) (T : Type) [CommRing T] (s : NumberField.RingOfIntegers k →+* T)
    (u : NaiveModuliObject₂ i T) (hok : i.Ok s)
    (H : ∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₂ i Ω)
      (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange₂ φ u' gA ∧ KottwitzCondition₂ D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) :
    KottwitzCondition₂ D s u.X u.ι := by
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T D.g u.X
  obtain ⟨Dv, hD⟩ := diffHom lieD_holds d u.ι
  have hu : IsUnit (s (D.τ D.a) - s (D.τ D.a')) := by rw [← map_sub]; exact hok.2.2
  have hq := quad D Dv s
  let M : D.Z → Module.End T d.V := fun z =>
    (Dv z - algebraMap T _ (s (D.τ z))) * (Dv D.a - algebraMap T _ (s (D.τ D.a')))
  have key : ∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (φ : T →+* Ω), φ x ≠ 0 ∧
      (∀ z w (f : Module.Dual T d.V), φ (f (M z w)) = 0) ∧
      Module.rankAtStalk (LinearMap.ker (Dv D.a - algebraMap T _ (s (D.τ D.a))))
        ((⊥ : PrimeSpectrum Ω).comap φ) = D.N := by
    intro x hx
    obtain ⟨Ω, _, _, φ, u', gA, hφ, hBC, hK', -⟩ := H x hx
    let _ := φ.toAlgebra
    obtain ⟨⟨d'⟩, -⟩ := lieEx_holds Ω D.g u'.X
    obtain ⟨e, he⟩ := lieBC_holds T Ω D.g u.X u'.X gA hBC.1 d d'
    have hD' : ∀ b, Lie.IsDifferentialOf d' d' (End.h (u'.ι b)) ((Φ e).comp Dv b) := fun b =>
      isDifferential_baseChange hBC.1 d d' e he (hBC.2.1 b) _ (hD b)
    obtain ⟨hC', hR'⟩ := kottwitz_condition_any_base lieD_holds D (φ.comp s) hK' d' ((Φ e).comp Dv) hD'
    refine ⟨Ω, inferInstance, φ, hφ, fun z w f => ?_, ?_⟩
    · have hu' : IsUnit (algebraMap T Ω (s (D.τ D.a)) - algebraMap T Ω (s (D.τ D.a'))) := by
        rw [← map_sub]; exact hu.map _
      have h' : (Φ e (Dv D.a) - algebraMap Ω _ (algebraMap T Ω (s (D.τ D.a)))) *
          (Φ e (Dv D.a) - algebraMap Ω _ (algebraMap T Ω (s (D.τ D.a')))) = 0 := by
        rw [← Φ_alg e, ← Φ_alg e, ← map_sub, ← map_sub, ← map_mul, hq, map_zero]
      have hzero : Φ e (M z) = 0 := by
        ext y
        rw [map_mul, Module.End.mul_apply, LinearMap.zero_apply]
        have hy : Φ e (Dv D.a - algebraMap T _ (s (D.τ D.a'))) y ∈
            LinearMap.ker (Φ e (Dv D.a) - algebraMap Ω _ (algebraMap T Ω (s (D.τ D.a)))) := by
          rw [ker_eq_range _ _ _ hu' h']; exact ⟨y, by rw [map_sub, Φ_alg]⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hy
        rw [map_sub, Φ_alg, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]
        exact hC' z _ hy
      have h1 : (1 : Ω) ⊗ₜ[T] (M z w) = 0 := by
        apply e.injective; rw [map_zero, ← Φ_tmul, hzero, LinearMap.zero_apply]
      exact dual_zero _ h1 f
    · have := rank_base_change e (Dv D.a) _ _ hu hq ⊥
      rw [Algebra.algebraMap_eq_smul_one (A := Module.End Ω d'.V)] at this
      exact this.symm.trans (hR' ⊥)
  refine ⟨d, Dv, hD, fun z v hv => ?_, fun p => ?_⟩
  · have hMz : ∀ w, M z w = 0 := fun w => eq_zero_of_family (M z w) fun x hx => by
      obtain ⟨Ω, _, φ, h1, h2, -⟩ := key x hx
      exact ⟨Ω, inferInstance, φ, h1, h2 z w⟩
    have hv' : v ∈ LinearMap.ker (Dv D.a - algebraMap T _ (s (D.τ D.a))) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero]; exact hv
    rw [ker_eq_range _ _ _ hu hq] at hv'
    obtain ⟨w, rfl⟩ := hv'
    have := hMz w
    rw [Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
    exact this
  · rw [← Algebra.algebraMap_eq_smul_one]
    set W := LinearMap.ker (Dv D.a - algebraMap T (Module.End T d.V) (s (D.τ D.a)))
    obtain ⟨w0, hw0⟩ := hu
    let r : d.V →ₗ[T] W := LinearMap.codRestrict W
      ((↑w0⁻¹ : T) • (Dv D.a - algebraMap T _ (s (D.τ D.a')))) fun v => by
        rw [LinearMap.mem_ker, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, hq,
          LinearMap.zero_apply, smul_zero]
    have hrs : r ∘ₗ W.subtype = LinearMap.id := by
      ext ⟨x, hx⟩
      show (↑w0⁻¹ : T) • (Dv D.a - algebraMap T _ (s (D.τ D.a'))) x = x
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hx
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hx, ← sub_smul, smul_smul, ← hw0, Units.inv_mul,
        one_smul]
    have : Module.Projective T W := Module.Projective.of_split W.subtype r hrs
    have : Module.Finite T W := Module.Finite.of_surjective r fun w =>
      ⟨w, LinearMap.congr_fun hrs w⟩
    have : Module.FinitePresentation T W := Module.finitePresentation_of_projective T W
    refine rank_const D.N (fun x hx => ?_) p
    obtain ⟨Ω, _, φ, h1, -, h3⟩ := key x hx
    refine ⟨_, ?_, h3⟩
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    exact fun h => h1 (by simpa using h)
end Obj
end UnitaryShimuraModels
end
end
section
namespace UnitaryShimuraModels
def DescInjK : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] (s : NumberField.RingOfIntegers k →+* T) (u : NaiveModuliObject₂ i T), i.Ok s →
  (∀ x : T, x ≠ 0 → ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₂ i Ω)
    (gA : u'.X.A ⟶ u.X.A), φ x ≠ 0 ∧ u.IsNaiveObjectBaseChange₂ φ u' gA ∧ KottwitzCondition₂ D (φ.comp s) u'.X u'.ι ∧ KEq u'.X u'.u.pol i.t) →
  KEq u.X u.u.pol i.t
theorem injectiveDescent_of_kernelDescent (hK : DescInjK) : DescInj := fun k _ _ D i T _ _ s u hok H =>
  ⟨Obj.kottwitz_descent D i T s u hok H, hK k D i T s u hok H⟩
end UnitaryShimuraModels
end
