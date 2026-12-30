import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Matrix

section quotient
variable {K K' : Type} [Field K] [Field K'] {X : Extension K} {X' : Extension K'}

structure CuspQuotient (Z : X.Level) (Z' : X'.Level) where
  map : Z.R →* Z'.R
  continuous : Continuous map
  surjective : Function.Surjective map
  mem_ker : ∀ r, map r ∈ Z'.proj.ker ↔ r ∈ Z.proj.ker
  map_cuspidal : ∀ r : Z.R, (r : X.E) ∈ X.cuspidal → map r = 1
  mem_of_map_eq_one : ∀ S : Subgroup X.E, IsClosed (S : Set X.E) →
    (∀ r : Z.R, (r : X.E) ∈ X.cuspidal → (r : X.E) ∈ S) → ∀ r, map r = 1 → (r : X.E) ∈ S
  cuspGroups : X'.cuspGroups = ∅

namespace CuspQuotient
variable {Z : X.Level} {Z' : X'.Level} (Q : CuspQuotient Z Z') (ℓ : ℕ) [Fact ℓ.Prime]

def geom : Z.proj.ker →* Z'.proj.ker :=
  (Q.map.comp Z.proj.ker.subtype).codRestrict _ fun x => (Q.mem_ker x).2 x.2

theorem continuous_geom : Continuous Q.geom :=
  (Q.continuous.comp continuous_subtype_val).subtype_mk _

theorem geom_surjective : Function.Surjective Q.geom := by
  rintro ⟨y, hy⟩
  obtain ⟨r, rfl⟩ := Q.surjective y
  exact ⟨⟨r, (Q.mem_ker r).1 hy⟩, rfl⟩

theorem geom_conj (r : Z.R) (x : Z.proj.ker) :
    Q.geom (MulAut.conjNormal r x) = MulAut.conjNormal (Q.map r) (Q.geom x) := by
  apply Subtype.ext
  change Q.map (r * x * r⁻¹) = Q.map r * Q.map x * (Q.map r)⁻¹
  rw [map_mul, map_mul, map_inv]

def inflation : Z'.H1 ℓ →ₗ[ℚ_[ℓ]] Z.H1 ℓ where
  toFun f := ⟨fun x => f.1 (Q.geom x), f.2.1.comp Q.continuous_geom,
    fun x y => by simp only [map_mul, f.2.2.1], fun x hx => by
      have : Q.geom x = 1 := Subtype.ext (Q.map_cuspidal x hx)
      simpa [this] using f.2.2.1 1 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inflation_bijective : Function.Bijective (Q.inflation ℓ) := by
  refine ⟨fun f g h => Subtype.ext (Q.geom_surjective.injective_comp_right
    (congrArg Subtype.val h)), ?_⟩
  rintro ⟨f, hc, ha, h0⟩
  have : CompactSpace Z.proj.ker := Z.toExtension.compactSpace_Δ
  let φ : Z.proj.ker →* Multiplicative ℚ_[ℓ] := .mk' (fun x => .ofAdd (f x)) ha
  let i : Z.proj.ker →* X.E := Z.R.toSubgroup.subtype.comp Z.proj.ker.subtype
  have hi : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  have hker (x) (hx : Q.geom x = 1) : f x = 0 := by
    obtain ⟨y, hy, h⟩ := Q.mem_of_map_eq_one (φ.ker.map i)
      (hi.isClosedMap _ (isClosed_eq hc (continuous_const (y := (0 : ℚ_[ℓ]))) :))
      (fun r hr => ⟨⟨r, (Q.mem_ker r).1 (Q.map_cuspidal r hr ▸ one_mem _)⟩, h0 _ hr, rfl⟩)
      x (congrArg Subtype.val hx)
    obtain rfl : y = x := Subtype.ext (Subtype.ext h)
    exact hy
  choose s hs using Q.geom_surjective
  have hf (x) : f (s (Q.geom x)) = f x := by
    rw [← mul_inv_cancel_left x (s _), ha, hker (x⁻¹ * _) (by simp [hs]), add_zero]
  refine ⟨⟨fun y => f (s y), ?_, ?_, by simp [Extension.cuspidal, Q.cuspGroups]⟩,
    Subtype.ext (funext hf)⟩
  · exact (Q.continuous_geom.isClosedMap.isQuotientMap Q.continuous_geom
      Q.geom_surjective).continuous_iff.2 (hc.congr fun x => (hf x).symm)
  · refine Q.geom_surjective.forall₂.2 fun x y => ?_
    simp only [← map_mul, hf, ha]

def equiv : Z'.H1 ℓ ≃ₗ[ℚ_[ℓ]] Z.H1 ℓ := .ofBijective _ (Q.inflation_bijective ℓ)

theorem equiv_apply (f : Z'.H1 ℓ) (x) : (Q.equiv ℓ f).1 x = f.1 (Q.geom x) := rfl

theorem equiv_symm_apply (f : Z.H1 ℓ) (x) : ((Q.equiv ℓ).symm f).1 (Q.geom x) = f.1 x := by
  rw [← equiv_apply, LinearEquiv.apply_symm_apply]

end CuspQuotient
end quotient

namespace Filling
variable {K : Type} [Field K] {X : Extension K} {Y : X.Level} {X' : Extension Y.L}
  (F : Y.Filling X') (Z : X'.Level)

theorem map_cuspidal (r : Y.R) (h : (r : X.E) ∈ X.cuspidal) : F.map r = 1 :=
  F.ker.ge (subset_closure (Subgroup.subset_closure h))

theorem mem_of_map_eq_one (S : Subgroup X.E) (hS : IsClosed (S : Set X.E))
    (h : ∀ r : Y.R, (r : X.E) ∈ X.cuspidal → (r : X.E) ∈ S) (r : Y.R) (hr : F.map r = 1) :
    (r : X.E) ∈ S :=
  closure_minimal ((Subgroup.closure_le (S.subgroupOf Y.R.toSubgroup)).2 h)
    (hS.preimage continuous_subtype_val) (F.ker.le hr)

def preimage : OpenSubgroup X.E where
  toSubgroup := (Z.R.toSubgroup.comap F.map).map Y.R.toSubgroup.subtype
  isOpen' := Y.R.isOpen.isOpenMap_subtype_val _ (Z.R.isOpen.preimage F.continuous)

theorem preimage_le : preimage F Z ≤ Y.R := by
  rintro _ ⟨r, _, rfl⟩
  exact r.2

def preimageMap : preimage F Z →* Z.R :=
  .mk' (fun r => ⟨F.map ⟨r, preimage_le F Z r.2⟩, by obtain ⟨_, r, h, rfl⟩ := r; exact h⟩)
    fun _ _ => Subtype.ext (map_mul F.map ⟨_, _⟩ ⟨_, _⟩)

theorem preimageMap_surjective : Function.Surjective (preimageMap F Z) := by
  rintro ⟨y, hy⟩
  obtain ⟨r, rfl⟩ := F.surjective y
  exact ⟨⟨r, r, hy, rfl⟩, rfl⟩

def pullback : X.Level :=
  letI : Algebra K Z.L := ((algebraMap Y.L Z.L).comp (algebraMap K Y.L)).toAlgebra
  haveI : IsScalarTower K Y.L Z.L := .of_algebraMap_eq' rfl
  { R := preimage F Z
    L := Z.L
    τ := (Z.τ.restrictScalars K).trans Y.τ
    proj := Z.proj.comp (preimageMap F Z)
    surjective := Z.surjective.comp (preimageMap_surjective F Z)
    proj_apply r x := by
      refine (congrArg Y.τ ?_).trans (Y.proj_apply ⟨r, preimage_le F Z r.2⟩ (Z.τ x))
      rw [← F.proj_map]
      exact Z.proj_apply _ x }

def pullbackQuotient : CuspQuotient (pullback F Z) Z where
  map := preimageMap F Z
  continuous := (F.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  surjective := preimageMap_surjective F Z
  mem_ker _ := .rfl
  map_cuspidal _ h := Subtype.ext (map_cuspidal F _ h)
  mem_of_map_eq_one S hS h r hr := mem_of_map_eq_one F S hS
    (fun x hx => h ⟨x, x, show F.map x ∈ Z.R from map_cuspidal F x hx ▸ one_mem _, rfl⟩ hx)
    ⟨r, preimage_le F Z r.2⟩ (congrArg Subtype.val hr)
  cuspGroups := F.cuspGroups

def topQuotient : CuspQuotient Y X'.topLevel where
  map := F.map.codRestrict _ fun _ => trivial
  continuous := F.continuous.subtype_mk _
  surjective y := (F.surjective y).imp fun _ => Subtype.ext
  mem_ker r := (F.proj_map r).congr_left
  map_cuspidal _ h := Subtype.ext (map_cuspidal F _ h)
  mem_of_map_eq_one S hS h r hr := mem_of_map_eq_one F S hS h r (congrArg Subtype.val hr)
  cuspGroups := F.cuspGroups

variable {Z} {ℓ : ℕ} [Fact ℓ.Prime]

def pullbackLayer (V : Z.Layer ℓ) : (pullback F Z).Layer ℓ where
  N := V.N
  basis := V.basis.map ((pullbackQuotient F Z).equiv ℓ)
  ρ := V.ρ
  conj r x := by
    simp only [Module.Basis.map_apply, CuspQuotient.equiv_apply, CuspQuotient.geom_conj]
    exact V.conj _ _

def topLayer (V : Y.Layer ℓ) : X'.topLevel.Layer ℓ where
  N := V.N
  basis := V.basis.map ((topQuotient F).equiv ℓ).symm
  ρ := V.ρ
  conj r x := by
    obtain ⟨r, rfl⟩ := (topQuotient F).surjective r
    obtain ⟨x, rfl⟩ := (topQuotient F).geom_surjective x
    simp only [Module.Basis.map_apply, ← CuspQuotient.geom_conj, CuspQuotient.equiv_symm_apply]
    rw [V.conj, ← F.proj_map]
    rfl

end Filling

theorem fillingsInherit : FillingsInherit := fun K _ _ _ _ Y _ F =>
  { abelian := fun _ _ h _ V => h _ (Filling.pullbackLayer F V)
    finitelyRamified := fun _ _ h _ V => h _ (Filling.pullbackLayer F V)
    noFiniteConstituent := fun _ _ h _ V => h _ (Filling.pullbackLayer F V)
    weights := fun _ ⟨_, hv, hw⟩ ℓ _ _ V ι hι => hv ℓ _ (Filling.pullbackLayer F V) ι
      fun x hx => hι (algebraMap (𝓞 K) (𝓞 Y.L) x) (hw.over.le hx)
    isAbelian := fun _ _ h V => h _ (Filling.topLayer F V) }

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
