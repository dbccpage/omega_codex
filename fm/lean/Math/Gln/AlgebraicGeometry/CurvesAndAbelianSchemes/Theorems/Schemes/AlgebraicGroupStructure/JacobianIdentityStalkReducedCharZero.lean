import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one

set_option autoImplicit false

noncomputable section

namespace InvariantDerivationAtUnit

open TrivSqZeroExt

section LocalDual

variable {A : Type} [CommRing A] [IsLocalRing A]

scoped instance isLocalRing_trivSqZeroExt_of_local : IsLocalRing (TrivSqZeroExt A A) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst with h | h
    · exact Or.inl (isUnit_iff_isUnit_fst.mpr h)
    · exact Or.inr (isUnit_iff_isUnit_fst.mpr (by simpa using h))

end LocalDual

section Tangent

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem phi_algebraMap (φ : A →ₗ[k] k) (hφ1 : φ 1 = 0) (c : k) : φ (algebraMap k A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul, hφ1, smul_zero]

theorem phi_mul (ρ : A →ₐ[k] k) (I : Ideal A) (hρ : ∀ a, a - algebraMap k A (ρ a) ∈ I)
    (φ : A →ₗ[k] k) (hφ1 : φ 1 = 0) (hφ2 : ∀ a b, a ∈ I → b ∈ I → φ (a * b) = 0) (a b : A) :
    φ (a * b) = ρ a * φ b + ρ b * φ a := by
  have h := hφ2 _ _ (hρ a) (hρ b)
  have expand : (a - algebraMap k A (ρ a)) * (b - algebraMap k A (ρ b)) =
      a * b - ((ρ a) • b + (ρ b) • a) + algebraMap k A (ρ a * ρ b) := by
    simp only [Algebra.smul_def, map_mul]; ring
  rw [expand, map_add, map_sub, map_add, LinearMap.map_smul, LinearMap.map_smul,
    phi_algebraMap φ hφ1] at h
  simp only [smul_eq_mul, add_zero] at h
  linear_combination h

def tangentHom (ρ : A →ₐ[k] k) (I : Ideal A) (hρ : ∀ a, a - algebraMap k A (ρ a) ∈ I)
    (φ : A →ₗ[k] k) (hφ1 : φ 1 = 0) (hφ2 : ∀ a b, a ∈ I → b ∈ I → φ (a * b) = 0) :
    A →ₐ[k] DualNumber k where
  toFun a := inl (ρ a) + inr (φ a)
  map_one' := by ext <;> simp [hφ1]
  map_mul' a b := by
    ext
    · simp
    · simp [phi_mul ρ I hρ φ hφ1 hφ2 a b, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by
    ext
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, hφ1]

@[scoped simp] theorem fst_tangentHom (ρ : A →ₐ[k] k) (I : Ideal A) (hρ : ∀ a, a - algebraMap k A (ρ a) ∈ I)
    (φ : A →ₗ[k] k) (hφ1 : φ 1 = 0) (hφ2 : ∀ a b, a ∈ I → b ∈ I → φ (a * b) = 0) (a : A) :
    (tangentHom ρ I hρ φ hφ1 hφ2 a).fst = ρ a := by
  simp [tangentHom]

@[scoped simp] theorem snd_tangentHom (ρ : A →ₐ[k] k) (I : Ideal A) (hρ : ∀ a, a - algebraMap k A (ρ a) ∈ I)
    (φ : A →ₗ[k] k) (hφ1 : φ 1 = 0) (hφ2 : ∀ a b, a ∈ I → b ∈ I → φ (a * b) = 0) (a : A) :
    (tangentHom ρ I hρ φ hφ1 hφ2 a).snd = φ a := by
  simp [tangentHom]

end Tangent

section DerivOfHom

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

def derivationOfHom (q : A →ₐ[k] TrivSqZeroExt A A) (hq : ∀ a, (q a).fst = a) : Derivation k A A where
  toFun a := (q a).snd
  map_add' a b := by simp
  map_smul' c a := by
    show (q (c • a)).snd = c • (q a).snd
    rw [map_smul, snd_smul]
  map_one_eq_zero' := by simp
  leibniz' a b := by
    have := congrArg TrivSqZeroExt.snd (map_mul q a b)
    simp only [snd_mul, hq, smul_eq_mul] at this
    show (q (a * b)).snd = a • (q b).snd + b • (q a).snd
    rw [this]; simp [smul_eq_mul, MulOpposite.smul_eq_mul_unop]; ring

end DerivOfHom

section SchemePart

open CategoryTheory AlgebraicGeometry IsLocalRing NeronModelInfra GoodReductionJacobian

variable (k : Type) [Field k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k g)

abbrev eMor : Spec (CommRingCat.of k) ⟶ G := (L.one (𝟙 _)).1

theorem eMor_over : eMor k g L ≫ g = 𝟙 _ := (L.one (𝟙 _)).2

abbrev ePt : ↥G := eMor k g L (closedPoint k)

noncomputable def ι : CommRingCat.of k ⟶ G.presheaf.stalk (ePt k g L) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ g.appTop ≫ G.presheaf.germ ⊤ (ePt k g L) trivial

theorem Spec_ι : Spec.map (ι k g L) = G.fromSpecStalk (ePt k g L) ≫ g := by
  have h1 : g = G.toSpecΓ ≫ Spec.map g.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have h2 : G.fromSpecStalk (ePt k g L) ≫ g =
      (G.fromSpecStalk (ePt k g L) ≫ G.toSpecΓ) ≫ Spec.map g.appTop ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
    rw [Category.assoc, ← h1]
  rw [h2, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  simp only [ι, Category.assoc]

noncomputable def ρ₀ : G.presheaf.stalk (ePt k g L) ⟶ CommRingCat.of k :=
  Scheme.stalkClosedPointTo (eMor k g L)

scoped instance : IsLocalHom (ρ₀ k g L).hom := Scheme.isLocalHom_stalkClosedPointTo' _

theorem Spec_ρ₀ : Spec.map (ρ₀ k g L) ≫ G.fromSpecStalk (ePt k g L) = eMor k g L :=
  Scheme.Spec_stalkClosedPointTo_fromSpecStalk _

theorem ι_ρ₀ : ι k g L ≫ ρ₀ k g L = 𝟙 _ := by
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_id, Spec_ι, ← Category.assoc, Spec_ρ₀, eMor_over]

theorem ρ₀_ι (c : k) : (ρ₀ k g L).hom ((ι k g L).hom c) = c := by
  have := congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c) (ι_ρ₀ k g L)
  simpa [CommRingCat.hom_comp] using this

theorem mem_maximalIdeal_of_map_eq_zero {A : Type} [CommRing A] [IsLocalRing A] {K : Type} [Field K]
    (f : A →+* K) [IsLocalHom f] (a : A) (h : f a = 0) : a ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have := hu.map f
  rw [h] at this
  exact not_isUnit_zero this

theorem sub_ι_ρ₀_mem (a : G.presheaf.stalk (ePt k g L)) :
    a - (ι k g L).hom ((ρ₀ k g L).hom a) ∈ maximalIdeal (G.presheaf.stalk (ePt k g L)) :=
  mem_maximalIdeal_of_map_eq_zero (ρ₀ k g L).hom _ (by rw [map_sub, ρ₀_ι, sub_self])

end SchemePart

section DualMaps

open CategoryTheory AlgebraicGeometry IsLocalRing TrivSqZeroExt

def trivSqZeroExtMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    TrivSqZeroExt R R →+* TrivSqZeroExt S S where
  toFun x := inl (f x.fst) + inr (f x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [smul_eq_mul, MulOpposite.smul_eq_mul_unop]; try ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[scoped simp] theorem fst_trivSqZeroExtMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : TrivSqZeroExt R R) :
    (trivSqZeroExtMap f x).fst = f x.fst := by simp [trivSqZeroExtMap]

@[scoped simp] theorem snd_trivSqZeroExtMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : TrivSqZeroExt R R) :
    (trivSqZeroExtMap f x).snd = f x.snd := by simp [trivSqZeroExtMap]

theorem trivSqZeroExtMap_comp_apply {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (x : TrivSqZeroExt R R) : trivSqZeroExtMap g (trivSqZeroExtMap f x) = trivSqZeroExtMap (g.comp f) x := by
  ext <;> simp

theorem isLocalHom_trivSqZeroExtMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) [IsLocalHom f] :
    IsLocalHom (trivSqZeroExtMap f) := by
  constructor
  intro x hx
  rw [isUnit_iff_isUnit_fst] at hx ⊢
  rw [fst_trivSqZeroExtMap] at hx
  exact IsLocalHom.map_nonunit _ hx

theorem isLocalHom_fstHom {R : Type} [CommRing R] :
    IsLocalHom (TrivSqZeroExt.fstHom R R R).toRingHom := by
  constructor
  intro x hx
  exact isUnit_iff_isUnit_fst.mpr hx

end DualMaps

section Points

open CategoryTheory AlgebraicGeometry IsLocalRing NeronModelInfra GoodReductionJacobian TrivSqZeroExt

variable (k : Type) [Field k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k g)

def Aε : CommRingCat.{0} :=
  CommRingCat.of (TrivSqZeroExt ↑(G.presheaf.stalk (ePt k g L)) ↑(G.presheaf.stalk (ePt k g L)))

scoped instance : IsLocalRing ↑(Aε k g L) := isLocalRing_trivSqZeroExt_of_local

def inclA : G.presheaf.stalk (ePt k g L) ⟶ Aε k g L :=
  CommRingCat.ofHom (TrivSqZeroExt.inlHom ↑(G.presheaf.stalk (ePt k g L)) ↑(G.presheaf.stalk (ePt k g L)))

theorem isLocalHom_comp' {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g' : S →+* T) (f : R →+* S)
    (hg : IsLocalHom g') (hf : IsLocalHom f) : IsLocalHom (g'.comp f) :=
  ⟨fun a ha => hf.map_nonunit a (hg.map_nonunit _ ha)⟩

def fstA : Aε k g L ⟶ G.presheaf.stalk (ePt k g L) :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom ↑(G.presheaf.stalk (ePt k g L)) ↑(G.presheaf.stalk (ePt k g L))
    ↑(G.presheaf.stalk (ePt k g L))).toRingHom

scoped instance : IsLocalHom (fstA k g L).hom := isLocalHom_fstHom

def jK : CommRingCat.of (DualNumber k) ⟶ Aε k g L := CommRingCat.ofHom (trivSqZeroExtMap (ι k g L).hom)

def toDualNumberHom : Aε k g L ⟶ CommRingCat.of (DualNumber k) := CommRingCat.ofHom (trivSqZeroExtMap (ρ₀ k g L).hom)

scoped instance : IsLocalHom (toDualNumberHom k g L).hom := isLocalHom_trivSqZeroExtMap _

def inclK : CommRingCat.of k ⟶ CommRingCat.of (DualNumber k) :=
  CommRingCat.ofHom (algebraMap k (DualNumber k))

@[scoped simp] theorem stalkInl_apply (a : G.presheaf.stalk (ePt k g L)) : (inclA k g L).hom a = inl a := rfl
@[scoped simp] theorem fstA_apply (x : Aε k g L) : (fstA k g L).hom x = x.fst := rfl
@[scoped simp] theorem dualNumberInclusion_apply (x : DualNumber k) : (jK k g L).hom x = trivSqZeroExtMap (ι k g L).hom x := rfl
@[scoped simp] theorem dualNumberRetraction_apply (x : Aε k g L) : (toDualNumberHom k g L).hom x = trivSqZeroExtMap (ρ₀ k g L).hom x := rfl
@[scoped simp] theorem baseFieldInl_apply (c : k) : (inclK k).hom c = inl c := by
  show algebraMap k (DualNumber k) c = inl c
  rw [TrivSqZeroExt.algebraMap_eq_inl']; simp

theorem stalkInl_comp_stalkFst : inclA k g L ≫ fstA k g L = 𝟙 _ :=
  CommRingCat.hom_ext (RingHom.ext fun a => by simp)

theorem dualNumberInclusion_comp_retraction : jK k g L ≫ toDualNumberHom k g L = 𝟙 _ :=
  CommRingCat.hom_ext (RingHom.ext fun x => by
    change trivSqZeroExtMap (ρ₀ k g L).hom (trivSqZeroExtMap (ι k g L).hom x) = x
    rw [trivSqZeroExtMap_comp_apply]
    apply TrivSqZeroExt.ext
    · rw [fst_trivSqZeroExtMap, RingHom.comp_apply, ρ₀_ι]
    · rw [snd_trivSqZeroExtMap, RingHom.comp_apply, ρ₀_ι])

theorem inclA_comp_dualNumberRetraction : inclA k g L ≫ toDualNumberHom k g L = ρ₀ k g L ≫ inclK k :=
  CommRingCat.hom_ext (RingHom.ext fun a => by
    change trivSqZeroExtMap (ρ₀ k g L).hom (inl a) = algebraMap k (DualNumber k) ((ρ₀ k g L).hom a)
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    apply TrivSqZeroExt.ext <;> simp)

theorem comp_inclA_comp_dualNumberRetraction : ι k g L ≫ inclA k g L ≫ toDualNumberHom k g L = inclK k := by
  rw [inclA_comp_dualNumberRetraction, ← Category.assoc, ι_ρ₀, Category.id_comp]

theorem stalk_hom_ext {R : CommRingCat.{0}} [IsLocalRing R] (x : ↥G)
    (f₁ f₂ : G.presheaf.stalk x ⟶ R) (h₁ : IsLocalHom f₁.hom) (h₂ : IsLocalHom f₂.hom)
    (h : Spec.map f₁ ≫ G.fromSpecStalk x = Spec.map f₂ ≫ G.fromSpecStalk x) : f₁ = f₂ := by
  have := (SpecToEquivOfLocalRing G R).symm.injective
    (a₁ := ⟨x, f₁, h₁⟩) (a₂ := ⟨x, f₂, h₂⟩) h
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp this).2)

variable (τ' : G.presheaf.stalk (ePt k g L) ⟶ CommRingCat.of (DualNumber k)) [IsLocalHom τ'.hom]
  (hτfst : ∀ a, (τ'.hom a).fst = (ρ₀ k g L).hom a) (hτι : ∀ c : k, τ'.hom ((ι k g L).hom c) = inl c)

def tA : Spec (G.presheaf.stalk (ePt k g L)) ⟶ Spec (CommRingCat.of k) := G.fromSpecStalk (ePt k g L) ≫ g

def tT : Spec (Aε k g L) ⟶ Spec (CommRingCat.of k) := Spec.map (inclA k g L) ≫ tA k g L

def tK : Spec (CommRingCat.of (DualNumber k)) ⟶ Spec (CommRingCat.of k) := Spec.map (inclK k)

def P₁ : SchemeHomOver (tT k g L) g :=
  ⟨Spec.map (inclA k g L) ≫ G.fromSpecStalk (ePt k g L), Category.assoc _ _ _⟩

def tpt : Spec (CommRingCat.of (DualNumber k)) ⟶ G := Spec.map τ' ≫ G.fromSpecStalk (ePt k g L)

include hτι in
theorem ι_τ' : ι k g L ≫ τ' = inclK k :=
  CommRingCat.hom_ext (RingHom.ext fun c => by
    change τ'.hom ((ι k g L).hom c) = algebraMap k (DualNumber k) c
    rw [hτι, TrivSqZeroExt.algebraMap_eq_inl']; simp)

include hτι in
theorem tangentPoint_comp_structureMap : tpt k g L τ' ≫ g = tK k := by
  rw [tpt, Category.assoc, ← Spec_ι, ← Spec.map_comp, ι_τ' k g L τ' hτι]; rfl

include hτι in

def P₂ : SchemeHomOver (tT k g L) g :=
  ⟨Spec.map (jK k g L) ≫ tpt k g L τ', by
    rw [Category.assoc, tangentPoint_comp_structureMap k g L τ' hτι, tK, tT, tA, ← Spec_ι, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun c => by
      change trivSqZeroExtMap (ι k g L).hom (algebraMap k (DualNumber k) c) = inl ((ι k g L).hom c)
      rw [TrivSqZeroExt.algebraMap_eq_inl']
      apply TrivSqZeroExt.ext <;> simp)⟩

def Q : Spec (Aε k g L) ⟶ G := (L.mul (tT k g L) (P₁ k g L) (P₂ k g L τ' hτι)).1

theorem Q_over : Q k g L τ' hτι ≫ g = tT k g L := (L.mul (tT k g L) (P₁ k g L) (P₂ k g L τ' hτι)).2

theorem mul_coe_congr {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of k)} (h : t₁ = t₂)
    (P Q : SchemeHomOver t₁ g) (P' Q' : SchemeHomOver t₂ g) (hP : P.1 = P'.1) (hQ : Q.1 = Q'.1) :
    (L.mul t₁ P Q).1 = (L.mul t₂ P' Q').1 := by
  subst h
  obtain rfl : P = P' := Subtype.ext hP
  obtain rfl : Q = Q' := Subtype.ext hQ
  rfl

theorem one_coe (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of k)) : (L.one t).1 = t ≫ eMor k g L := by
  have := L.one_natural (𝟙 _) t t (Category.comp_id _)
  rw [← this]; rfl

include hτfst hτι in

theorem specMap_stalkFst_comp_eq_fromSpecStalk : Spec.map (fstA k g L) ≫ Q k g L τ' hτι = G.fromSpecStalk (ePt k g L) := by
  have hψ : Spec.map (fstA k g L) ≫ tT k g L = tA k g L := by
    rw [tT, ← Category.assoc, ← Spec.map_comp, stalkInl_comp_stalkFst, Spec.map_id, Category.id_comp]
  have nat := congrArg Subtype.val (L.mul_natural (tT k g L) (tA k g L) (Spec.map (fstA k g L)) hψ
    (P₁ k g L) (P₂ k g L τ' hτι))
  simp only [schemeHomOverComp_coe] at nat
  show Spec.map (fstA k g L) ≫ (L.mul (tT k g L) (P₁ k g L) (P₂ k g L τ' hτι)).1 = _
  rw [nat]
  have e1 : (schemeHomOverComp (Spec.map (fstA k g L)) hψ (P₁ k g L)).1 = G.fromSpecStalk (ePt k g L) := by
    show Spec.map (fstA k g L) ≫ Spec.map (inclA k g L) ≫ G.fromSpecStalk (ePt k g L) = _
    rw [← Category.assoc, ← Spec.map_comp, stalkInl_comp_stalkFst, Spec.map_id, Category.id_comp]
  have e2 : (schemeHomOverComp (Spec.map (fstA k g L)) hψ (P₂ k g L τ' hτι)).1 = (L.one (tA k g L)).1 := by
    rw [one_coe]
    show Spec.map (fstA k g L) ≫ Spec.map (jK k g L) ≫ Spec.map τ' ≫ G.fromSpecStalk (ePt k g L) = _
    have : τ' ≫ jK k g L ≫ fstA k g L = ρ₀ k g L ≫ ι k g L :=
      CommRingCat.hom_ext (RingHom.ext fun a => by
        change (trivSqZeroExtMap (ι k g L).hom (τ'.hom a)).fst = (ι k g L).hom ((ρ₀ k g L).hom a)
        rw [fst_trivSqZeroExtMap, hτfst])
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, this, Spec.map_comp_assoc, Spec_ρ₀, Spec_ι]; rfl
  rw [mul_coe_congr k g L rfl _ _ (⟨G.fromSpecStalk (ePt k g L), rfl⟩ : SchemeHomOver (tA k g L) g)
    (L.one (tA k g L)) e1 e2, L.mul_one]

include hτfst hτι in

theorem specMap_dualNumberRetraction_comp : Spec.map (toDualNumberHom k g L) ≫ Q k g L τ' hτι = tpt k g L τ' := by
  have hψ : Spec.map (toDualNumberHom k g L) ≫ tT k g L = tK k := by
    rw [tT, tA, ← Spec_ι, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, comp_inclA_comp_dualNumberRetraction]; rfl
  have nat := congrArg Subtype.val (L.mul_natural (tT k g L) (tK k) (Spec.map (toDualNumberHom k g L)) hψ
    (P₁ k g L) (P₂ k g L τ' hτι))
  simp only [schemeHomOverComp_coe] at nat
  show Spec.map (toDualNumberHom k g L) ≫ (L.mul (tT k g L) (P₁ k g L) (P₂ k g L τ' hτι)).1 = _
  rw [nat]
  have e1 : (schemeHomOverComp (Spec.map (toDualNumberHom k g L)) hψ (P₁ k g L)).1 = (L.one (tK k)).1 := by
    rw [one_coe]
    show Spec.map (toDualNumberHom k g L) ≫ Spec.map (inclA k g L) ≫ G.fromSpecStalk (ePt k g L) = _
    rw [← Category.assoc, ← Spec.map_comp, inclA_comp_dualNumberRetraction, Spec.map_comp, Category.assoc, Spec_ρ₀]; rfl
  have e2 : (schemeHomOverComp (Spec.map (toDualNumberHom k g L)) hψ (P₂ k g L τ' hτι)).1 = tpt k g L τ' := by
    show Spec.map (toDualNumberHom k g L) ≫ Spec.map (jK k g L) ≫ tpt k g L τ' = _
    rw [← Category.assoc, ← Spec.map_comp, dualNumberInclusion_comp_retraction, Spec.map_id, Category.id_comp]
  rw [mul_coe_congr k g L rfl _ _ (L.one (tK k)) ⟨tpt k g L τ', tangentPoint_comp_structureMap k g L τ' hτι⟩ e1 e2, L.one_mul]

include hτfst hτι in
theorem Q_closedPoint : Q k g L τ' hτι (closedPoint ↑(Aε k g L)) = ePt k g L := by
  rw [← Spec_closedPoint (f := toDualNumberHom k g L), ← Scheme.Hom.comp_apply, specMap_dualNumberRetraction_comp k g L τ' hτfst hτι, tpt,
    Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

include hτfst hτι in

theorem exists_ψ : ∃ (ψ : G.presheaf.stalk (ePt k g L) ⟶ Aε k g L) (_ : IsLocalHom ψ.hom),
    ψ ≫ fstA k g L = 𝟙 _ ∧ ψ ≫ toDualNumberHom k g L = τ' ∧ ι k g L ≫ ψ = ι k g L ≫ inclA k g L := by
  obtain ⟨⟨x, ψ, hψl⟩, hQ⟩ := (SpecToEquivOfLocalRing G (Aε k g L)).symm.surjective (Q k g L τ' hτι)
  have hQ' : Spec.map ψ ≫ G.fromSpecStalk x = Q k g L τ' hτι := hQ
  have hx : x = ePt k g L := by
    rw [← Q_closedPoint k g L τ' hτfst hτι, ← hQ', Scheme.Hom.comp_apply, Spec_closedPoint,
      Scheme.fromSpecStalk_closedPoint]
  subst hx
  refine ⟨ψ, hψl, ?_, ?_, ?_⟩
  · apply stalk_hom_ext (ePt k g L) (ψ ≫ fstA k g L) (𝟙 _)
      (by rw [CommRingCat.hom_comp]; exact isLocalHom_comp' _ _ inferInstance hψl)
      (by rw [CommRingCat.hom_id]; exact ⟨fun _ h => h⟩)
    rw [Spec.map_comp, Category.assoc, hQ', specMap_stalkFst_comp_eq_fromSpecStalk k g L τ' hτfst hτι, Spec.map_id, Category.id_comp]
  · apply stalk_hom_ext (ePt k g L) (ψ ≫ toDualNumberHom k g L) τ'
      (by rw [CommRingCat.hom_comp]; exact isLocalHom_comp' _ _ inferInstance hψl) inferInstance
    rw [Spec.map_comp, Category.assoc, hQ', specMap_dualNumberRetraction_comp k g L τ' hτfst hτι, tpt]
  · apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec_ι, ← Category.assoc, hQ', Q_over]
    rfl

end Points

section Assembly

open CategoryTheory AlgebraicGeometry IsLocalRing NeronModelInfra GoodReductionJacobian TrivSqZeroExt

variable (k : Type) [Field k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k g)

theorem main [Algebra k ↑(G.presheaf.stalk (ePt k g L))]
    (halg : ∀ c : k, algebraMap k ↑(G.presheaf.stalk (ePt k g L)) c = (ι k g L).hom c)
    (φ : ↑(G.presheaf.stalk (ePt k g L)) →ₗ[k] k)
    (h2 : ∀ a ∈ (maximalIdeal ↑(G.presheaf.stalk (ePt k g L))) ^ 2, φ a = 0)
    (h1 : ∀ c : k, φ (algebraMap k ↑(G.presheaf.stalk (ePt k g L)) c) = 0) :
    ∃ D : Derivation k ↑(G.presheaf.stalk (ePt k g L)) ↑(G.presheaf.stalk (ePt k g L)),
      ∀ a, D a - algebraMap k _ (φ a) ∈ maximalIdeal ↑(G.presheaf.stalk (ePt k g L)) := by

  have hρc : ∀ c : k, (ρ₀ k g L).hom (algebraMap k _ c) = algebraMap k k c := fun c => by
    rw [halg, ρ₀_ι, Algebra.algebraMap_self, RingHom.id_apply]
  let ρ : ↑(G.presheaf.stalk (ePt k g L)) →ₐ[k] k := ⟨(ρ₀ k g L).hom, hρc⟩
  have hρ : ∀ a, a - algebraMap k _ (ρ a) ∈ maximalIdeal ↑(G.presheaf.stalk (ePt k g L)) := fun a => by
    rw [halg]; exact sub_ι_ρ₀_mem k g L a
  have hφ1 : φ 1 = 0 := by simpa using h1 1
  have hφ2 : ∀ a b, a ∈ maximalIdeal ↑(G.presheaf.stalk (ePt k g L)) →
      b ∈ maximalIdeal ↑(G.presheaf.stalk (ePt k g L)) → φ (a * b) = 0 :=
    fun a b ha hb => h2 _ (by rw [pow_two]; exact Ideal.mul_mem_mul ha hb)
  let τ := tangentHom ρ (maximalIdeal _) hρ φ hφ1 hφ2
  let τ' : G.presheaf.stalk (ePt k g L) ⟶ CommRingCat.of (DualNumber k) := CommRingCat.ofHom τ.toRingHom
  haveI hτl : IsLocalHom τ'.hom := by
    constructor
    intro a ha
    have h := isUnit_iff_isUnit_fst.mp ha
    change IsUnit (τ a).fst at h
    rw [fst_tangentHom] at h
    exact IsLocalHom.map_nonunit (f := (ρ₀ k g L).hom) a h
  have hτfst : ∀ a, (τ'.hom a).fst = (ρ₀ k g L).hom a := fun a => by
    show (τ a).fst = _; rw [fst_tangentHom]; rfl
  have hτι : ∀ c : k, τ'.hom ((ι k g L).hom c) = inl c := fun c => by
    show τ ((ι k g L).hom c) = inl c
    rw [← halg, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl']; simp
  obtain ⟨ψ, hψl, hfst, hres, hι⟩ := exists_ψ k g L τ' hτfst hτι

  have hqc : ∀ c : k, ψ.hom (algebraMap k _ c) =
      algebraMap k (TrivSqZeroExt ↑(G.presheaf.stalk (ePt k g L)) ↑(G.presheaf.stalk (ePt k g L))) c := fun c => by
    rw [TrivSqZeroExt.algebraMap_eq_inl', halg]
    have := congrArg (fun f : CommRingCat.of k ⟶ Aε k g L => f.hom c) hι
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    exact this
  let q : ↑(G.presheaf.stalk (ePt k g L)) →ₐ[k]
      TrivSqZeroExt ↑(G.presheaf.stalk (ePt k g L)) ↑(G.presheaf.stalk (ePt k g L)) := ⟨ψ.hom, hqc⟩
  have hq : ∀ a, (q a).fst = a := fun a => by
    have := congrArg (fun f : G.presheaf.stalk (ePt k g L) ⟶ G.presheaf.stalk (ePt k g L) => f.hom a) hfst
    simp [CommRingCat.hom_comp] at this
    exact this
  refine ⟨derivationOfHom q hq, fun a => ?_⟩
  show (ψ.hom a).snd - algebraMap k _ (φ a) ∈ _
  rw [halg]
  apply mem_maximalIdeal_of_map_eq_zero (ρ₀ k g L).hom
  have := congrArg (fun f : G.presheaf.stalk (ePt k g L) ⟶ CommRingCat.of (DualNumber k) => (f.hom a).snd) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  change (trivSqZeroExtMap (ρ₀ k g L).hom (ψ.hom a)).snd = (τ a).snd at this
  rw [snd_trivSqZeroExtMap, snd_tangentHom] at this
  rw [map_sub, this, ρ₀_ι, sub_self]

end Assembly

end InvariantDerivationAtUnit
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one.InvariantDerivationAtUnit"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one.InvariantDerivationAtUnit"

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian in
theorem solution
    (k : Type) [Field k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    let e : ↥G := (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)
    letI : Algebra k (G.presheaf.stalk e) :=
      ((G.presheaf.germ ⊤ e trivial).hom.comp (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
    (∀ a : G.presheaf.stalk e, ∃ c : k, a - algebraMap k (G.presheaf.stalk e) c ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk e)) ∧
    ∀ φ : (G.presheaf.stalk e) →ₗ[k] k,
      (∀ a ∈ (IsLocalRing.maximalIdeal (G.presheaf.stalk e)) ^ 2, φ a = 0) →
      (∀ c : k, φ (algebraMap k (G.presheaf.stalk e) c) = 0) →
      ∃ D : Derivation k (G.presheaf.stalk e) (G.presheaf.stalk e),
        ∀ a : G.presheaf.stalk e, D a - algebraMap k (G.presheaf.stalk e) (φ a) ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk e) := by
  intro e
  letI instAlg : Algebra k (G.presheaf.stalk e) :=
    ((G.presheaf.germ ⊤ e trivial).hom.comp (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
  have halg : ∀ c : k, algebraMap k (G.presheaf.stalk (InvariantDerivationAtUnit.ePt k g L)) c =
      (InvariantDerivationAtUnit.ι k g L).hom c := fun c => rfl
  refine ⟨fun a => ⟨(InvariantDerivationAtUnit.ρ₀ k g L).hom a, ?_⟩, fun φ h2 h1 => InvariantDerivationAtUnit.main k g L halg φ h2 h1⟩
  rw [halg]
  exact InvariantDerivationAtUnit.sub_ι_ρ₀_mem k g L a
end S_GoodReductionJacobian_RelativeGroupLaw_forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one
    (k : Type) [Field k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    let e : ↥G := (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k)
    letI : Algebra k (G.presheaf.stalk e) :=
      ((G.presheaf.germ ⊤ e trivial).hom.comp (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
    (∀ a : G.presheaf.stalk e, ∃ c : k, a - algebraMap k (G.presheaf.stalk e) c ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk e)) ∧
    ∀ φ : (G.presheaf.stalk e) →ₗ[k] k,
      (∀ a ∈ (IsLocalRing.maximalIdeal (G.presheaf.stalk e)) ^ 2, φ a = 0) →
      (∀ c : k, φ (algebraMap k (G.presheaf.stalk e) c) = 0) →
      ∃ D : Derivation k (G.presheaf.stalk e) (G.presheaf.stalk e),
        ∀ a : G.presheaf.stalk e, D a - algebraMap k (G.presheaf.stalk e) (φ a) ∈ IsLocalRing.maximalIdeal (G.presheaf.stalk e) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one.solution
end
section
namespace FermatProofs.S_IsLocalRing_isReduced_of_forall_exists_derivation_of_charZero

set_option autoImplicit false

open MvPolynomial

namespace FormalCartier

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

theorem derivation_apply_mem_pow (D : Derivation k A A) (I : Ideal A) :
    ∀ (d : ℕ) (a : A), a ∈ I ^ (d + 1) → D a ∈ I ^ d := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun b c hb hc => ?_)
    · rw [Derivation.leibniz, pow_succ, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hb) ?_
      exact Submodule.mul_mem_mul_rev (ih b hb) hc
    · rw [map_add]; exact Ideal.add_mem _ hb hc

theorem isHomogeneous_pderiv {σ : Type} [DecidableEq σ] (F : MvPolynomial σ k) (d : ℕ) (hF : F.IsHomogeneous (d + 1))
    (i : σ) : (pderiv i F).IsHomogeneous d := by
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases hsi : s i = 0
  · rw [hsi, Nat.cast_zero, mul_zero, monomial_zero]; exact isHomogeneous_zero _ _ _
  · apply isHomogeneous_monomial
    have hdeg : Finsupp.weight (1 : σ → ℕ) s = d + 1 := hF (mem_support_iff.1 hs)
    have h2 : Finsupp.weight (1 : σ → ℕ) (s - Finsupp.single i 1) + 1 = d + 1 := by
      have := Finsupp.weight_sub_single_add (w := (1 : σ → ℕ)) hsi
      rw [hdeg] at this
      exact this
    rw [Finsupp.degree_eq_weight_one]
    exact Nat.add_right_cancel h2

theorem derivation_aeval {n : ℕ} (D : Derivation k A A) (x : Fin n → A) (F : MvPolynomial (Fin n) k) :
    D (aeval x F) = ∑ j, aeval x (pderiv j F) * D (x j) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp [pderiv_X_self]
      · intro i _ hij
        simp [pderiv_X_of_ne (Ne.symm hij)]
      · simp

theorem aeval_mem_pow {n : ℕ} (x : Fin n → A) (I : Ideal A) (hx : ∀ j, x j ∈ I) (F : MvPolynomial (Fin n) k) (d : ℕ)
    (hF : F.IsHomogeneous d) : aeval x F ∈ I ^ d := by
  rw [F.as_sum, map_sum]
  refine Ideal.sum_mem _ fun s hs => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ ?_
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.1 hs)
  have key : ∀ t : Finset (Fin n), ∏ a ∈ t, x a ^ s a ∈ I ^ (∑ a ∈ t, s a) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) _) ih
  have hd : d = ∑ a ∈ s.support, s a := by rw [← hdeg]; rfl
  rw [Finsupp.prod, hd]
  exact key _

open IsLocalRing in

theorem exists_coords [IsLocalRing A] [IsNoetherianRing A]
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A)
    (hder : ∀ φ : A →ₗ[k] k, (∀ a ∈ (maximalIdeal A) ^ 2, φ a = 0) → (∀ c : k, φ (algebraMap k A c) = 0) →
      ∃ D : Derivation k A A, ∀ a : A, D a - algebraMap k A (φ a) ∈ maximalIdeal A) :
    ∃ (n : ℕ) (x : Fin n → A) (D : Fin n → Derivation k A A),
      (∀ j, x j ∈ maximalIdeal A) ∧ Ideal.span (Set.range x) = maximalIdeal A ∧
      ∀ i j, D i (x j) - (if i = j then 1 else 0) ∈ maximalIdeal A := by
  classical
  set 𝔪 := maximalIdeal A with h𝔪

  have hunit : ∀ c : k, algebraMap k A c ∈ 𝔪 → c = 0 := by
    intro c hc
    by_contra h
    have h1 : algebraMap k A (c⁻¹ * c) ∈ 𝔪 := by rw [map_mul]; exact 𝔪.mul_mem_left _ hc
    rw [inv_mul_cancel₀ h, map_one] at h1
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal A).ne_top h1

  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian 𝔪 : 𝔪.FG)

  let K0 : Submodule k A := LinearMap.range (Algebra.linearMap k A) ⊔ (𝔪 ^ 2).restrictScalars k
  let π : A →ₗ[k] (A ⧸ K0) := K0.mkQ
  have hπ0 : ∀ a, a ∈ 𝔪 ^ 2 → π a = 0 := fun a ha =>
    (Submodule.Quotient.mk_eq_zero K0).2 (Submodule.mem_sup_right ha)
  have hπc : ∀ c : k, π (algebraMap k A c) = 0 := fun c =>
    (Submodule.Quotient.mk_eq_zero K0).2 (Submodule.mem_sup_left ⟨c, rfl⟩)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k (fun s : S => π s.1)
  haveI : Fintype κ := Fintype.ofInjective a ha

  let n := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let x : Fin n → A := fun j => (a (e.symm j)).1
  have hxS : ∀ j, x j ∈ (S : Set A) := fun j => (a (e.symm j)).2
  have hx𝔪 : ∀ j, x j ∈ 𝔪 := fun j => hS ▸ Ideal.subset_span (hxS j)

  let B := Module.Basis.span hli
  have hφ : ∀ i : Fin n, ∃ φ : A →ₗ[k] k, (∀ b ∈ 𝔪 ^ 2, φ b = 0) ∧ (∀ c : k, φ (algebraMap k A c) = 0) ∧
      ∀ j, φ (x j) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (B.coord (e.symm i))
    refine ⟨g ∘ₗ π, fun b hb => by simp [hπ0 b hb], fun c => by simp [hπc c], fun j => ?_⟩
    have hmem : π (x j) ∈ Submodule.span k (Set.range ((fun s : S => π s.1) ∘ a)) :=
      Submodule.subset_span ⟨e.symm j, rfl⟩
    have h1 : g (π (x j)) = B.coord (e.symm i) ⟨π (x j), hmem⟩ := by
      rw [← hg]; rfl
    rw [LinearMap.comp_apply, h1]
    have h2 : (⟨π (x j), hmem⟩ : Submodule.span k (Set.range ((fun s : S => π s.1) ∘ a))) = B (e.symm j) := by
      rw [Module.Basis.span_apply]; rfl
    rw [h2, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [e.symm.injective.eq_iff, eq_comm]
  choose φ hφ0 hφc hφx using hφ
  have hD : ∀ i, ∃ D : Derivation k A A, ∀ b, D b - algebraMap k A (φ i b) ∈ 𝔪 :=
    fun i => hder (φ i) (hφ0 i) (hφc i)
  choose D hD using hD
  refine ⟨n, x, D, hx𝔪, ?_, fun i j => by simpa [hφx, apply_ite] using hD i (x j)⟩
  apply le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 hx𝔪))
  have hfg : (𝔪 : Submodule A A).FG := IsNoetherian.noetherian _
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (maximalIdeal_le_jacobson ⊥) ?_
  have key : Ideal.span (S : Set A) ≤ Ideal.span (Set.range x) ⊔ 𝔪 • 𝔪 := by
    refine Ideal.span_le.2 fun s hs => ?_

    have hmem : π s ∈ Submodule.span k (Set.range ((fun s : S => π s.1) ∘ a)) := by
      rw [hspan]; exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem

    set y := s - ∑ i, algebraMap k A (c i) * (a i).1 with hy
    have hys : s = (∑ i, algebraMap k A (c i) * (a i).1) + y := by rw [hy]; abel
    have hπy : π y = 0 := by
      simp only [hy, map_sub, map_sum]
      rw [sub_eq_zero, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Algebra.smul_def, LinearMap.map_smul]; rfl
    have hyK : y ∈ K0 := (Submodule.Quotient.mk_eq_zero K0).1 hπy
    obtain ⟨u, hu, q, hq, huq⟩ := Submodule.mem_sup.1 hyK
    obtain ⟨c₀, rfl⟩ := LinearMap.mem_range.1 hu
    have hq' : q ∈ 𝔪 ^ 2 := hq
    have hy𝔪 : y ∈ 𝔪 := by
      rw [hy]
      refine Ideal.sub_mem _ (hS ▸ Ideal.subset_span hs) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_)
      exact hS ▸ Ideal.subset_span (a i).2
    have hc₀ : c₀ = 0 := by
      apply hunit
      have : (Algebra.linearMap k A) c₀ = y - q := by rw [← huq]; abel
      rw [Algebra.linearMap_apply] at this
      rw [this]
      exact Ideal.sub_mem _ hy𝔪 (Ideal.pow_le_self two_ne_zero hq')
    have hyq : y = q := by rw [← huq, hc₀, map_zero, zero_add]
    rw [hys]
    refine Submodule.add_mem_sup ?_ ?_
    · refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range.2 ⟨e i, ?_⟩))
      simp [x]
    · rw [hyq, Ideal.smul_eq_mul, ← pow_two]; exact hq'
  exact (le_of_eq hS.symm).trans key

open IsLocalRing in

theorem form_eq_zero [IsLocalRing A] [CharZero k] {n : ℕ} (x : Fin n → A) (D : Fin n → Derivation k A A)
    (hx : ∀ j, x j ∈ maximalIdeal A) (hD : ∀ i j, D i (x j) - (if i = j then 1 else 0) ∈ maximalIdeal A)
    (hunit : ∀ c : k, algebraMap k A c ∈ maximalIdeal A → c = 0) :
    ∀ (d : ℕ) (F : MvPolynomial (Fin n) k), F.IsHomogeneous d → aeval x F ∈ maximalIdeal A ^ (d + 1) → F = 0 := by
  classical
  intro d
  induction d with
  | zero =>
    intro F hF hFm

    have hF' : F = C (F.coeff 0) := by
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hF; exact hF
    rw [hF'] at hFm ⊢
    rw [aeval_C, zero_add, pow_one] at hFm
    rw [hunit _ hFm, C_0]
  | succ d ih =>
    intro F hF hFm

    have hpd : ∀ i, pderiv i F = 0 := by
      intro i
      refine ih _ (isHomogeneous_pderiv F d hF i) ?_

      have h1 : D i (aeval x F) ∈ maximalIdeal A ^ (d + 1) := derivation_apply_mem_pow (D i) _ _ _ hFm
      rw [derivation_aeval] at h1
      have h2 : ∀ j, aeval x (pderiv j F) * (D i (x j) - (if i = j then 1 else 0)) ∈ maximalIdeal A ^ (d + 1) := by
        intro j
        rw [pow_succ]
        exact Ideal.mul_mem_mul (aeval_mem_pow x _ hx _ _ (isHomogeneous_pderiv F d hF j)) (hD i j)
      have h3 : ∑ j, aeval x (pderiv j F) * D i (x j) =
          ∑ j, aeval x (pderiv j F) * (D i (x j) - (if i = j then 1 else 0)) + aeval x (pderiv i F) := by
        have hs : ∑ j, aeval x (pderiv j F) * (if i = j then 1 else 0 : A) = aeval x (pderiv i F) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · simp
        simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_add_cancel]
      rw [h3] at h1
      have h4 : ∑ j, aeval x (pderiv j F) * (D i (x j) - (if i = j then 1 else 0)) ∈ maximalIdeal A ^ (d + 1) :=
        Ideal.sum_mem _ fun j _ => h2 j
      have := Ideal.sub_mem _ h1 h4
      rwa [add_sub_cancel_left] at this

    have hE := hF.sum_X_mul_pderiv
    simp only [hpd, mul_zero, Finset.sum_const_zero] at hE

    have : ((d + 1 : ℕ) : k) • F = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact hE.symm
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero d))

open IsLocalRing in
theorem algebraMap_mem_imp_eq_zero [IsLocalRing A] (c : k) (hc : algebraMap k A c ∈ maximalIdeal A) : c = 0 := by
  by_contra h
  have h1 : algebraMap k A (c⁻¹ * c) ∈ maximalIdeal A := by rw [map_mul]; exact (maximalIdeal A).mul_mem_left _ hc
  rw [inv_mul_cancel₀ h, map_one] at h1
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal A).ne_top h1

open IsLocalRing in

theorem exists_linear_form [IsLocalRing A] {n : ℕ} (x : Fin n → A) (hx : ∀ j, x j ∈ maximalIdeal A)
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A)
    (c : A) (hc : c ∈ Ideal.span (Set.range x)) :
    ∃ G : MvPolynomial (Fin n) k, G.IsHomogeneous 1 ∧ c - aeval x G ∈ maximalIdeal A ^ 2 := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨X j, isHomogeneous_X _ _, by simp⟩
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨G₁, hG₁, h₁⟩ := hy
    obtain ⟨G₂, hG₂, h₂⟩ := hz
    refine ⟨G₁ + G₂, hG₁.add hG₂, ?_⟩
    have : y + z - aeval x (G₁ + G₂) = (y - aeval x G₁) + (z - aeval x G₂) := by rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ h₁ h₂
  | smul r y _ hy =>
    obtain ⟨G, hG, h⟩ := hy
    obtain ⟨r₀, hr₀⟩ := hk r
    refine ⟨C r₀ * G, by simpa using hG.C_mul r₀, ?_⟩
    have e : r • y - aeval x (C r₀ * G) = r * (y - aeval x G) + (r - algebraMap k A r₀) * aeval x G := by
      rw [map_mul, aeval_C, smul_eq_mul]; ring
    rw [e, pow_two]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_mul hr₀ ?_)
    · rw [← pow_two]; exact Ideal.mul_mem_left _ _ h
    · simpa using aeval_mem_pow x _ hx G 1 hG

open IsLocalRing in

theorem exists_form [IsLocalRing A] {n : ℕ} (x : Fin n → A) (hx : ∀ j, x j ∈ maximalIdeal A)
    (hspan : Ideal.span (Set.range x) = maximalIdeal A)
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ maximalIdeal A) :
    ∀ (d : ℕ) (a : A), a ∈ maximalIdeal A ^ d →
      ∃ F : MvPolynomial (Fin n) k, F.IsHomogeneous d ∧ a - aeval x F ∈ maximalIdeal A ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro a _
    obtain ⟨c, hc⟩ := hk a
    exact ⟨C c, isHomogeneous_C _ _, by simpa [aeval_C] using hc⟩
  | succ d ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc => ?_) (fun b c hb hc => ?_)
    · obtain ⟨F, hF, hFb⟩ := ih b hb
      obtain ⟨G, hG, hGc⟩ := exists_linear_form x hx hk c (hspan.symm ▸ hc)
      refine ⟨F * G, hF.mul hG, ?_⟩
      have e : b * c - aeval x (F * G) = (b - aeval x F) * c + aeval x F * (c - aeval x G) := by
        rw [map_mul]; ring
      rw [e]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ]; exact Ideal.mul_mem_mul hFb hc
      · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul (aeval_mem_pow x _ hx F d hF) hGc
    · obtain ⟨F₁, hF₁, h₁⟩ := hb
      obtain ⟨F₂, hF₂, h₂⟩ := hc
      refine ⟨F₁ + F₂, hF₁.add hF₂, ?_⟩
      have e : b + c - aeval x (F₁ + F₂) = (b - aeval x F₁) + (c - aeval x F₂) := by rw [map_add]; ring
      rw [e]; exact Ideal.add_mem _ h₁ h₂

end FormalCartier

open IsLocalRing FormalCartier MvPolynomial in
theorem solution
    (k : Type) [Field k] [CharZero k] (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ IsLocalRing.maximalIdeal A)
    (hder : ∀ φ : A →ₗ[k] k, (∀ a ∈ (IsLocalRing.maximalIdeal A) ^ 2, φ a = 0) → (∀ c : k, φ (algebraMap k A c) = 0) →
      ∃ D : Derivation k A A, ∀ a : A, D a - algebraMap k A (φ a) ∈ IsLocalRing.maximalIdeal A) :
    IsReduced A := by
  classical
  obtain ⟨n, x, D, hx, hspan, hD⟩ := exists_coords (k := k) (A := A) hk hder
  have hunit : ∀ c : k, algebraMap k A c ∈ maximalIdeal A → c = 0 := fun c hc => algebraMap_mem_imp_eq_zero c hc
  refine ⟨fun a ha => ?_⟩
  by_contra hne
  obtain ⟨r, hr⟩ := ha

  have hK : ⨅ i : ℕ, maximalIdeal A ^ i = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top
  have hex : ∃ d, a ∉ maximalIdeal A ^ (d + 1) := by
    by_contra h
    push_neg at h
    have : a ∈ ⨅ i : ℕ, maximalIdeal A ^ i := by
      refine Ideal.mem_iInf.2 fun i => ?_
      cases i with
      | zero => simp
      | succ i => exact h i
    rw [hK] at this
    exact hne this
  let d := Nat.find hex
  have hd1 : a ∉ maximalIdeal A ^ (d + 1) := Nat.find_spec hex
  have hd0 : a ∈ maximalIdeal A ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [h0]; simp
    · have := Nat.find_min hex (m := d - 1) (by omega)
      push_neg at this
      rwa [Nat.sub_add_cancel hpos] at this
  obtain ⟨F, hF, hFa⟩ := exists_form x hx hspan hk d a hd0
  have hF0 : F ≠ 0 := by
    intro h; apply hd1; rw [h, map_zero, sub_zero] at hFa; exact hFa

  have hpow : ∀ r : ℕ, a ^ r - aeval x (F ^ r) ∈ maximalIdeal A ^ (d * r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      have e : a ^ (r + 1) - aeval x (F ^ (r + 1)) = a * (a ^ r - aeval x (F ^ r)) + (a - aeval x F) * aeval x (F ^ r) := by
        simp only [map_pow, map_mul, pow_succ]; ring
      rw [e]
      refine Ideal.add_mem _ ?_ ?_
      · have := Ideal.mul_mem_mul hd0 ihr
        rwa [← pow_add, show d + (d * r + 1) = d * (r + 1) + 1 by ring] at this
      · have := Ideal.mul_mem_mul hFa (aeval_mem_pow x _ hx (F ^ r) (d * r) (hF.pow r))
        rwa [← pow_add, show d + 1 + d * r = d * (r + 1) + 1 by ring] at this
  have hz : aeval x (F ^ r) ∈ maximalIdeal A ^ (d * r + 1) := by
    have := hpow r
    rw [hr, zero_sub] at this
    exact (Ideal.neg_mem_iff _).1 this
  have hFr : F ^ r = 0 := form_eq_zero x D hx hD hunit (d * r) (F ^ r) (hF.pow r) hz
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hr
    exact one_ne_zero hr
  exact hF0 (pow_eq_zero_iff hr0 |>.1 hFr)
end S_IsLocalRing_isReduced_of_forall_exists_derivation_of_charZero
end FermatProofs
end
section

set_option autoImplicit false

theorem IsLocalRing.isReduced_of_forall_exists_derivation_of_charZero
    (k : Type) [Field k] [CharZero k] (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
    (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ IsLocalRing.maximalIdeal A)
    (hder : ∀ φ : A →ₗ[k] k, (∀ a ∈ (IsLocalRing.maximalIdeal A) ^ 2, φ a = 0) → (∀ c : k, φ (algebraMap k A c) = 0) →
      ∃ D : Derivation k A A, ∀ a : A, D a - algebraMap k A (φ a) ∈ IsLocalRing.maximalIdeal A) :
    IsReduced A := by p2m_exact_reverting @_root_.FermatProofs.S_IsLocalRing_isReduced_of_forall_exists_derivation_of_charZero.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isReduced_stalk_one_of_charZero

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (k : Type) [Field k] [CharZero k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    _root_.IsReduced (G.presheaf.stalk ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k))) := by
  set e : ↥G := (L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k) with he
  letI alg : Algebra k (G.presheaf.stalk e) :=
    ((G.presheaf.germ ⊤ e trivial).hom.comp (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
  obtain ⟨hk, hder⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.forall_exists_sub_algebraMap_mem_and_exists_derivation_stalk_one k g L
  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian g
  exact IsLocalRing.isReduced_of_forall_exists_derivation_of_charZero k (G.presheaf.stalk e) hk hder
end S_GoodReductionJacobian_RelativeGroupLaw_isReduced_stalk_one_of_charZero
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.isReduced_stalk_one_of_charZero
    (k : Type) [Field k] [CharZero k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    _root_.IsReduced (G.presheaf.stalk ((L.one (𝟙 (Spec (CommRingCat.of k)))).1 (IsLocalRing.closedPoint k))) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isReduced_stalk_one_of_charZero.solution
end
