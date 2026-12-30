import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FreeActionGaloisSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FaithfullyFlatMorphismDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackRespectsIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoEquivalence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Ideals.FiniteBasicOpenCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.FiniteGroupQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.PolarisedAbelianSchemes.QuotientPointSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.FiniteGroupQuotientSeparated
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U := by
  classical
  haveI : Fintype G := Fintype.ofFinite G

  have mem_finset_inf : ∀ {ι : Type v} (V : ι → X.Opens) (s : Finset ι) (y : X),
      y ∈ s.inf V ↔ ∀ i ∈ s, y ∈ V i := by
    intro ι V s y
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.inf_cons, Opens.mem_inf, ih, Finset.forall_mem_cons]

  have aff_finset_inf : ∀ {ι : Type v} (V : ι → X.Opens) (_ : ∀ i, IsAffineOpen (V i)) (s : Finset ι),
      s.Nonempty → IsAffineOpen (s.inf V) := by
    intro ι V hV s
    induction s using Finset.cons_induction with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | cons a s ha ih =>
      intro _
      rw [Finset.inf_cons]
      by_cases hs : s.Nonempty
      · exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (hV a) (ih hs)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.inf_empty, inf_top_eq]; exact hV a

  obtain ⟨U₀, hU₀, hxU₀⟩ := hAF (Finset.univ.image fun g : G => (ρ g).hom.base x)
  let V : G → X.Opens := fun g => (ρ g).hom ⁻¹ᵁ U₀
  have hV : ∀ g, IsAffineOpen (V g) := fun g => hU₀.preimage_of_isIso (ρ g).hom
  refine ⟨Finset.univ.inf V, aff_finset_inf V hV _ ⟨1, Finset.mem_univ _⟩, ?_, ?_⟩
  · rw [mem_finset_inf]
    intro g _
    show (ρ g).hom.base x ∈ U₀
    exact hxU₀ _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
  · intro h
    ext y
    constructor
    · intro hy

      have hy' : (ρ h).hom.base y ∈ Finset.univ.inf V := hy
      rw [SetLike.mem_coe, mem_finset_inf]
      intro g _
      have := (mem_finset_inf V _ _).mp hy' (g * h⁻¹) (Finset.mem_univ _)

      show (ρ g).hom.base y ∈ U₀
      have e : (ρ h).hom ≫ (ρ (g * h⁻¹)).hom = (ρ g).hom := by
        rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      rw [← e, Scheme.Hom.comp_base, TopCat.comp_app]
      exact this
    · intro hy
      have hy' : y ∈ Finset.univ.inf V := hy
      show (ρ h).hom.base y ∈ Finset.univ.inf V
      rw [mem_finset_inf]
      intro g _
      have := (mem_finset_inf V _ _).mp hy' (g * h) (Finset.mem_univ _)
      show (ρ g).hom.base ((ρ h).hom.base y) ∈ U₀
      have e : (ρ h).hom ≫ (ρ g).hom = (ρ (g * h)).hom := by
        rw [← Iso.trans_hom, ← Aut.Aut_mul_def, ← map_mul]
      rw [← TopCat.comp_app, ← Scheme.Hom.comp_base, e]
      exact this
end S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated
    {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) [IsSeparated π]
    {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hAF : ∀ F : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_isFinite_flat_etale_of_free_of_quotient

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

namespace FreeActionGaloisExtension

variable {A₀ A : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ A]
variable {G : Type*} [Group G]
variable (σ : G →* (A ≃+* A))

theorem σ_one_apply (x : A) : σ 1 x = x := by rw [map_one]; rfl

theorem σ_mul_apply (g h : G) (x : A) : σ (g * h) x = σ g (σ h x) := by rw [map_mul]; rfl

def σₐ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (g : G) : A ≃ₐ[A₀] A := AlgEquiv.ofRingEquiv (f := σ g) (hσ g)

@[scoped simp] theorem σₐ_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (g : G) (x : A) : σₐ σ hσ g x = σ g x := rfl

noncomputable def m (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (h : G) : A ⊗[A₀] A →ₐ[A₀] A :=
  Algebra.TensorProduct.lift (AlgHom.id A₀ A) ((σₐ σ hσ h : A ≃ₐ[A₀] A) : A →ₐ[A₀] A) (fun _ _ => Commute.all _ _)

@[scoped simp] theorem m_tmul (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (h : G) (a b : A) : m σ hσ h (a ⊗ₜ[A₀] b) = a * σ h b := by
  simp [m, Algebra.TensorProduct.lift_tmul]

noncomputable def φ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) : A ⊗[A₀] A →ₐ[A₀] (G → A) := Pi.algHom _ _ (fun h => m σ hσ h)

@[scoped simp] theorem φ_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (t : A ⊗[A₀] A) (h : G) : φ σ hσ t h = m σ hσ h t := rfl

section Sep
variable [Fintype G] [DecidableEq G]

theorem exists_sep (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r)
    (hfree : ∀ P : Ideal A, P.IsPrime → ∀ g : G, g ≠ 1 → ∃ a : A, a - σ g a ∉ P) :
    ∃ e : A ⊗[A₀] A, ∀ h : G, m σ hσ h e = if h = 1 then 1 else 0 := by
  classical
  have key : ∀ g : G, g ≠ 1 → ∃ s : A ⊗[A₀] A, m σ hσ 1 s = 1 ∧ m σ hσ g s = 0 := by
    intro g hg
    have hI : Ideal.span (Set.range fun a : A => a - σ g a) = ⊤ := by
      by_contra hne
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨a, ha⟩ := hfree P hP.isPrime g hg
      exact ha (hle (Ideal.subset_span ⟨a, rfl⟩))
    have h1 : (1 : A) ∈ Ideal.span (Set.range fun a : A => a - σ g a) := by rw [hI]; trivial
    obtain ⟨n, u, v, huv⟩ := Submodule.mem_span_set'.mp h1
    choose a ha using fun i => (v i).2
    refine ⟨∑ i, u i ⊗ₜ[A₀] a i - (∑ i, u i * a i - 1) ⊗ₜ[A₀] (1 : A), ?_, ?_⟩
    · simp only [map_sub, map_sum, m_tmul, σ_one_apply, mul_one]
      ring
    · simp only [map_sub, map_sum, m_tmul, map_one, mul_one]
      have this : ∑ i, u i * (a i - σ g (a i)) = 1 := by
        rw [← huv]
        exact Finset.sum_congr rfl fun i _ => (congrArg (u i * ·) (ha i)).trans (smul_eq_mul _ _).symm
      have h2 : ∑ i, u i * σ g (a i) = ∑ i, u i * a i - 1 := by
        rw [← this, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]; ring

  let s : G → A ⊗[A₀] A := fun g => if hg : g = 1 then 1 else (key g hg).choose
  have hs1 : ∀ g, m σ hσ 1 (s g) = 1 := by
    intro g
    by_cases hg : g = 1
    · simp [s, hg]
    · simp only [s, dif_neg hg]; exact (key g hg).choose_spec.1
  have hsg : ∀ g, g ≠ 1 → m σ hσ g (s g) = 0 := by
    intro g hg
    simp only [s, dif_neg hg]; exact (key g hg).choose_spec.2
  refine ⟨∏ g ∈ Finset.univ.erase 1, s g, fun h => ?_⟩
  rw [map_prod]
  split_ifs with hh
  · subst hh
    exact Finset.prod_eq_one fun g _ => hs1 g
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩) (hsg h hh)

end Sep

section Main
variable [Fintype G] [DecidableEq G]

theorem key2 (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (h : G) : ∑ p ∈ S, σ h p.1 * p.2 = if h = 1 then 1 else 0 := by
  have := congrArg (σ h) (hS h⁻¹)
  rw [map_sum] at this
  simp only [RingEquiv.map_mul, ← σ_mul_apply, mul_inv_cancel, σ_one_apply, inv_eq_one] at this
  rw [this]
  split_ifs <;> simp

def Tr (c : A) : A := ∑ h, σ h c

theorem Tr_fixed (g : G) (c : A) : σ g (Tr σ c) = Tr σ c := by
  simp only [Tr, map_sum, ← σ_mul_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

noncomputable def tr (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (c : A) : A₀ := (hfix (Tr σ c) (fun g => Tr_fixed σ g c)).choose

theorem algebraMap_tr (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (c : A) : algebraMap A₀ A (tr σ hfix c) = Tr σ c :=
  (hfix (Tr σ c) (fun g => Tr_fixed σ g c)).choose_spec

noncomputable def trₗ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : A →ₗ[A₀] A₀ where
  toFun := tr σ hfix
  map_add' x y := hinj (by simp [algebraMap_tr, Tr, Finset.sum_add_distrib])
  map_smul' r x := hinj (by
    simp only [algebraMap_tr, Tr, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, hσ, Finset.mul_sum])

@[scoped simp] theorem trₗ_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (c : A) : trₗ σ hσ hinj hfix c = tr σ hfix c := rfl

theorem recon (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (b : A) : ∑ p ∈ S, algebraMap A₀ A (tr σ hfix (b * p.1)) * p.2 = b := by
  simp only [algebraMap_tr, Tr, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ h : G, ∑ p ∈ S, σ h b * σ h p.1 * p.2 = σ h b * (if h = 1 then 1 else 0) := by
    intro h
    rw [← key2 σ S hS h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, σ_one_apply]

noncomputable def coord (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : A →ₗ[A₀] (S → A₀) :=
  LinearMap.pi fun p => (trₗ σ hσ hinj hfix).comp (LinearMap.mulRight A₀ p.1.1)

variable (A₀) in
noncomputable def cocoordinateMap (S : Finset (A × A)) : (S → A₀) →ₗ[A₀] A :=
  ∑ p : S, (LinearMap.toSpanSingleton A₀ A p.1.2).comp (LinearMap.proj p)

theorem cocoordinateMap_coord (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : (cocoordinateMap A₀ S).comp (coord σ hσ S hinj hfix) = LinearMap.id := by
  ext b
  simp only [LinearMap.comp_apply, cocoordinateMap, coord, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, LinearMap.toSpanSingleton_apply, trₗ_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
    Algebra.smul_def]
  conv_rhs => rw [← recon σ S hS hfix b]
  exact (Finset.sum_coe_sort S (fun p => algebraMap A₀ A (tr σ hfix (b * p.1)) * p.2))

theorem finite (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : Module.Finite A₀ A :=
  Module.Finite.of_surjective (cocoordinateMap A₀ S) (fun b =>
    ⟨coord σ hσ S hinj hfix b, by
      have := congrArg (fun f => f b) (cocoordinateMap_coord σ hσ S hS hinj hfix); simpa using this⟩)

theorem projective (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : Module.Projective A₀ A :=
  Module.Projective.of_split (coord σ hσ S hinj hfix) (cocoordinateMap A₀ S) (cocoordinateMap_coord σ hσ S hS hinj hfix)

noncomputable def ψ (S : Finset (A × A)) : (G → A) →ₗ[A₀] A ⊗[A₀] A :=
  ∑ g : G, ∑ p ∈ S, ((TensorProduct.mk A₀ A A).flip p.2).comp ((LinearMap.mulRight A₀ (σ g p.1)).comp (LinearMap.proj g))

theorem ψ_apply (S : Finset (A × A)) (c : G → A) : ψ σ S c = ∑ g : G, ∑ p ∈ S, (c g * σ g p.1) ⊗ₜ[A₀] p.2 := by
  simp [ψ, LinearMap.coe_sum]

theorem φ_ψ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (c : G → A) : φ σ hσ (ψ σ S c) = c := by
  funext k
  rw [ψ_apply]
  simp only [φ_apply, map_sum, m_tmul]
  have : ∀ g : G, ∑ p ∈ S, c g * σ g p.1 * σ k p.2 = c g * (if g = k then 1 else 0) := by
    intro g
    have h1 := congrArg (σ g) (hS (g⁻¹ * k))
    rw [map_sum] at h1
    simp only [RingEquiv.map_mul, ← σ_mul_apply, mul_inv_cancel_left, inv_mul_eq_one] at h1
    have h2 : σ g (if g = k then 1 else 0) = if g = k then 1 else 0 := by split_ifs <;> simp
    rw [h2] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem ψ_φ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (t : A ⊗[A₀] A) : ψ σ S (φ σ hσ t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [ψ_apply]
    simp only [φ_apply, m_tmul]
    rw [Finset.sum_comm]
    have : ∀ p ∈ S, ∑ g : G, (a * σ g b * σ g p.1) ⊗ₜ[A₀] p.2 = a ⊗ₜ[A₀] (algebraMap A₀ A (tr σ hfix (b * p.1)) * p.2) := by
      intro p _
      rw [← TensorProduct.sum_tmul]
      have : ∑ g : G, a * σ g b * σ g p.1 = (tr σ hfix (b * p.1)) • a := by
        rw [Algebra.smul_def, algebraMap_tr, Tr, mul_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [map_mul]; ring
      rw [this, TensorProduct.smul_tmul, Algebra.smul_def]
    rw [Finset.sum_congr rfl this, ← TensorProduct.tmul_sum, recon σ S hS hfix b]

noncomputable def galois (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : A ⊗[A₀] A ≃ₗ[A₀] (G → A) :=
  LinearEquiv.ofLinear ((φ σ hσ : A ⊗[A₀] A →ₐ[A₀] (G → A)) : A ⊗[A₀] A →ₗ[A₀] (G → A)) (ψ σ S)
    (LinearMap.ext fun c => φ_ψ σ hσ S hS c)
    (LinearMap.ext fun t => ψ_φ σ hσ S hS hfix t)

theorem galois_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A))
    (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0)
    (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (t : A ⊗[A₀] A) :
    galois σ hσ S hS hfix t = φ σ hσ t := rfl

theorem φ_injective (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : Function.Injective (φ σ hσ) := by
  intro x y hxy
  have := congrArg (ψ (A₀ := A₀) σ S) hxy
  rwa [ψ_φ σ hσ S hS hfix, ψ_φ σ hσ S hS hfix] at this

end Main

end FreeActionGaloisExtension
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_isFinite_flat_etale_of_free_of_quotient.FreeActionGaloisExtension"

open FreeActionGaloisExtension in
theorem FreeActionGaloisExtension.main
    (A₀ A : Type*) [CommRing A₀] [CommRing A] [Algebra A₀ A]
    (G : Type*) [Group G] [Finite G] (σ : G →* (A ≃+* A))
    (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r)
    (hinj : Function.Injective (algebraMap A₀ A))
    (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A))
    (hfree : ∀ P : Ideal A, P.IsPrime → ∀ g : G, g ≠ 1 → ∃ a : A, a - σ g a ∉ P) :
    Module.Finite A₀ A ∧ Module.Projective A₀ A ∧ Module.FaithfullyFlat A₀ A ∧ Algebra.Etale A₀ A ∧
      ∃ e : A ⊗[A₀] A ≃ₗ[A₀] (G → A), ∀ a b : A, e (a ⊗ₜ[A₀] b) = fun g => a * σ g b := by
  classical
  haveI : Fintype G := Fintype.ofFinite G

  obtain ⟨e, he⟩ := exists_sep σ hσ hfree
  obtain ⟨S, hSe⟩ := TensorProduct.exists_finset e
  have hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0 := by
    intro h
    rw [← he h, hSe, map_sum]
    exact Finset.sum_congr rfl fun p _ => (m_tmul σ hσ h p.1 p.2).symm

  haveI hfin : Module.Finite A₀ A := finite σ hσ S hS hinj hfix
  haveI hproj : Module.Projective A₀ A := projective σ hσ S hS hinj hfix

  have hff : Module.FaithfullyFlat A₀ A := by
    rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨inferInstance, fun I hI hI' => ?_⟩
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    haveI : Algebra.IsIntegral A₀ A := Algebra.IsIntegral.of_finite A₀ A
    obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    have h1 : m • (⊤ : Submodule A₀ A) = ⊤ := by
      refine le_antisymm le_top ?_
      calc (⊤ : Submodule A₀ A) = I • ⊤ := hI'.symm
        _ ≤ m • ⊤ := Submodule.smul_mono_left hIm
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at h1
    have h2 : Ideal.map (algebraMap A₀ A) m ≤ Q := Ideal.map_le_iff_le_comap.mpr hQm.ge
    rw [h1, top_le_iff] at h2
    exact hQ.ne_top h2

  have het : Algebra.Etale A₀ A := by
    haveI : Module.FinitePresentation A₀ A := Module.finitePresentation_of_projective A₀ A
    haveI : Algebra.FiniteType A₀ A := Module.Finite.finiteType (R := A₀) A
    haveI : Algebra.FormallyUnramified A₀ A := by
      rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
      refine ⟨e, fun s => ?_, ?_⟩
      · apply φ_injective σ hσ S hS hfix
        rw [map_mul, map_zero]
        funext k
        simp only [Pi.mul_apply, Pi.zero_apply, map_sub, Pi.sub_apply, φ_apply, m_tmul, he k, one_mul, map_one,
          mul_one]
        split_ifs with hk
        · subst hk; simp [σ_one_apply]
        · rw [mul_zero]
      · rw [hSe, map_sum]
        simp only [Algebra.TensorProduct.lmul'_apply_tmul]
        simpa [σ_one_apply] using hS 1
    exact Algebra.Etale.of_formallyUnramified_of_flat
  refine ⟨hfin, hproj, hff, het, ⟨galois σ hσ S hS hfix, fun a b => ?_⟩⟩
  rw [galois_apply]
  funext g
  rw [φ_apply, m_tmul]

theorem solution
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).hom ≫ π = π)
    (isAffineOpen_coverInter : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (exists_place_above₆ : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).hom = x → g = 1) :
    IsFinite π ∧ Flat π ∧ Etale π ∧ LocallyOfFinitePresentation π := by
  classical
  haveI := isAffineOpen_coverInter

  have key : ∀ (U : Y.Opens), IsAffineOpen U →
      (π.app U).hom.Finite ∧ (π.app U).hom.Flat ∧ (π.app U).hom.Etale ∧ (π.app U).hom.FinitePresentation := by
    intro U hU
    obtain ⟨-, σ, -, hσ, hinj', hfix', hfree'⟩ :=
      AlgebraicGeometry.Scheme.exists_ringAut_galois_sections_of_free_of_quotient ρ hadm π hπ isAffineOpen_coverInter hsurj exists_place_above₆ hinj hrange hfree U hU
    letI : Algebra Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
    obtain ⟨hfin, hproj, -, het, -⟩ := FreeActionGaloisExtension.main Γ(Y, U) Γ(X, π ⁻¹ᵁ U) G σ hσ hinj' hfix' hfree'
    haveI := hfin; haveI := hproj; haveI := het
    haveI : Module.FinitePresentation Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := Module.finitePresentation_of_projective _ _
    exact ⟨hfin, (inferInstance : Module.Flat Γ(Y, U) Γ(X, π ⁻¹ᵁ U)), het,
      (inferInstance : Algebra.FinitePresentation Γ(Y, U) Γ(X, π ⁻¹ᵁ U))⟩

  have hP : ∀ (P : MorphismProperty Scheme.{u}) (Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop)
      [HasRingHomProperty P Q], (∀ U : Y.Opens, IsAffineOpen U → Q (π.app U).hom) → P π := by
    intro P Q _ h
    have h1 := (targetAffineLocally_affineAnd_iff' (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso π).mpr ⟨isAffineOpen_coverInter, h⟩
    have h2 := ((targetAffineLocally_affineAnd_iff_affineLocally (HasRingHomProperty.isLocal_ringHomProperty P) π).mp h1).2
    rw [HasRingHomProperty.eq_affineLocally (P := P)]
    exact h2
  refine ⟨⟨fun U hU => (key U hU).1⟩, hP @Flat (fun f => f.Flat) (fun U hU => (key U hU).2.1),
    hP @Etale (fun f => f.Etale) (fun U hU => (key U hU).2.2.1),
    hP @LocallyOfFinitePresentation (fun f => f.FinitePresentation) (fun U hU => (key U hU).2.2.2)⟩
end S_AlgebraicGeometry_Scheme_isFinite_flat_etale_of_free_of_quotient
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

theorem AlgebraicGeometry.Scheme.isFinite_flat_etale_of_free_of_quotient
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).hom ≫ π = π)
    (isAffineOpen_coverInter : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (exists_place_above₆ : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).hom = x → g = 1) :
    IsFinite π ∧ Flat π ∧ Etale π ∧ LocallyOfFinitePresentation π := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_isFinite_flat_etale_of_free_of_quotient.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open TensorProduct

namespace FreeActionGaloisExtension

variable {A₀ A : Type*} [CommRing A₀] [CommRing A] [Algebra A₀ A]
variable {G : Type*} [Group G]
variable (σ : G →* (A ≃+* A))

theorem σ_one_apply (x : A) : σ 1 x = x := by rw [map_one]; rfl

theorem σ_mul_apply (g h : G) (x : A) : σ (g * h) x = σ g (σ h x) := by rw [map_mul]; rfl

def σₐ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (g : G) : A ≃ₐ[A₀] A := AlgEquiv.ofRingEquiv (f := σ g) (hσ g)

@[scoped simp] theorem σₐ_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (g : G) (x : A) : σₐ σ hσ g x = σ g x := rfl

noncomputable def m (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (h : G) : A ⊗[A₀] A →ₐ[A₀] A :=
  Algebra.TensorProduct.lift (AlgHom.id A₀ A) ((σₐ σ hσ h : A ≃ₐ[A₀] A) : A →ₐ[A₀] A) (fun _ _ => Commute.all _ _)

@[scoped simp] theorem m_tmul (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (h : G) (a b : A) : m σ hσ h (a ⊗ₜ[A₀] b) = a * σ h b := by
  simp [m, Algebra.TensorProduct.lift_tmul]

noncomputable def φ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) : A ⊗[A₀] A →ₐ[A₀] (G → A) := Pi.algHom _ _ (fun h => m σ hσ h)

@[scoped simp] theorem φ_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (t : A ⊗[A₀] A) (h : G) : φ σ hσ t h = m σ hσ h t := rfl

section Sep
variable [Fintype G] [DecidableEq G]

theorem exists_sep (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r)
    (hfree : ∀ P : Ideal A, P.IsPrime → ∀ g : G, g ≠ 1 → ∃ a : A, a - σ g a ∉ P) :
    ∃ e : A ⊗[A₀] A, ∀ h : G, m σ hσ h e = if h = 1 then 1 else 0 := by
  classical
  have key : ∀ g : G, g ≠ 1 → ∃ s : A ⊗[A₀] A, m σ hσ 1 s = 1 ∧ m σ hσ g s = 0 := by
    intro g hg
    have hI : Ideal.span (Set.range fun a : A => a - σ g a) = ⊤ := by
      by_contra hne
      obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨a, ha⟩ := hfree P hP.isPrime g hg
      exact ha (hle (Ideal.subset_span ⟨a, rfl⟩))
    have h1 : (1 : A) ∈ Ideal.span (Set.range fun a : A => a - σ g a) := by rw [hI]; trivial
    obtain ⟨n, u, v, huv⟩ := Submodule.mem_span_set'.mp h1
    choose a ha using fun i => (v i).2
    refine ⟨∑ i, u i ⊗ₜ[A₀] a i - (∑ i, u i * a i - 1) ⊗ₜ[A₀] (1 : A), ?_, ?_⟩
    · simp only [map_sub, map_sum, m_tmul, σ_one_apply, mul_one]
      ring
    · simp only [map_sub, map_sum, m_tmul, map_one, mul_one]
      have this : ∑ i, u i * (a i - σ g (a i)) = 1 := by
        rw [← huv]
        exact Finset.sum_congr rfl fun i _ => (congrArg (u i * ·) (ha i)).trans (smul_eq_mul _ _).symm
      have h2 : ∑ i, u i * σ g (a i) = ∑ i, u i * a i - 1 := by
        rw [← this, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h2]; ring

  let s : G → A ⊗[A₀] A := fun g => if hg : g = 1 then 1 else (key g hg).choose
  have hs1 : ∀ g, m σ hσ 1 (s g) = 1 := by
    intro g
    by_cases hg : g = 1
    · simp [s, hg]
    · simp only [s, dif_neg hg]; exact (key g hg).choose_spec.1
  have hsg : ∀ g, g ≠ 1 → m σ hσ g (s g) = 0 := by
    intro g hg
    simp only [s, dif_neg hg]; exact (key g hg).choose_spec.2
  refine ⟨∏ g ∈ Finset.univ.erase 1, s g, fun h => ?_⟩
  rw [map_prod]
  split_ifs with hh
  · subst hh
    exact Finset.prod_eq_one fun g _ => hs1 g
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hh, Finset.mem_univ h⟩) (hsg h hh)

end Sep

section Main
variable [Fintype G] [DecidableEq G]

theorem key2 (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (h : G) : ∑ p ∈ S, σ h p.1 * p.2 = if h = 1 then 1 else 0 := by
  have := congrArg (σ h) (hS h⁻¹)
  rw [map_sum] at this
  simp only [RingEquiv.map_mul, ← σ_mul_apply, mul_inv_cancel, σ_one_apply, inv_eq_one] at this
  rw [this]
  split_ifs <;> simp

def Tr (c : A) : A := ∑ h, σ h c

theorem Tr_fixed (g : G) (c : A) : σ g (Tr σ c) = Tr σ c := by
  simp only [Tr, map_sum, ← σ_mul_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

noncomputable def tr (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (c : A) : A₀ := (hfix (Tr σ c) (fun g => Tr_fixed σ g c)).choose

theorem algebraMap_tr (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (c : A) : algebraMap A₀ A (tr σ hfix c) = Tr σ c :=
  (hfix (Tr σ c) (fun g => Tr_fixed σ g c)).choose_spec

noncomputable def trₗ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : A →ₗ[A₀] A₀ where
  toFun := tr σ hfix
  map_add' x y := hinj (by simp [algebraMap_tr, Tr, Finset.sum_add_distrib])
  map_smul' r x := hinj (by
    simp only [algebraMap_tr, Tr, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, hσ, Finset.mul_sum])

@[scoped simp] theorem trₗ_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (c : A) : trₗ σ hσ hinj hfix c = tr σ hfix c := rfl

theorem recon (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (b : A) : ∑ p ∈ S, algebraMap A₀ A (tr σ hfix (b * p.1)) * p.2 = b := by
  simp only [algebraMap_tr, Tr, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ h : G, ∑ p ∈ S, σ h b * σ h p.1 * p.2 = σ h b * (if h = 1 then 1 else 0) := by
    intro h
    rw [← key2 σ S hS h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, σ_one_apply]

noncomputable def coord (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : A →ₗ[A₀] (S → A₀) :=
  LinearMap.pi fun p => (trₗ σ hσ hinj hfix).comp (LinearMap.mulRight A₀ p.1.1)

variable (A₀) in
noncomputable def cocoordinateMap (S : Finset (A × A)) : (S → A₀) →ₗ[A₀] A :=
  ∑ p : S, (LinearMap.toSpanSingleton A₀ A p.1.2).comp (LinearMap.proj p)

theorem cocoordinateMap_coord (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : (cocoordinateMap A₀ S).comp (coord σ hσ S hinj hfix) = LinearMap.id := by
  ext b
  simp only [LinearMap.comp_apply, cocoordinateMap, coord, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, LinearMap.toSpanSingleton_apply, trₗ_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
    Algebra.smul_def]
  conv_rhs => rw [← recon σ S hS hfix b]
  exact (Finset.sum_coe_sort S (fun p => algebraMap A₀ A (tr σ hfix (b * p.1)) * p.2))

theorem finite (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : Module.Finite A₀ A :=
  Module.Finite.of_surjective (cocoordinateMap A₀ S) (fun b =>
    ⟨coord σ hσ S hinj hfix b, by
      have := congrArg (fun f => f b) (cocoordinateMap_coord σ hσ S hS hinj hfix); simpa using this⟩)

theorem projective (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hinj : Function.Injective (algebraMap A₀ A)) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : Module.Projective A₀ A :=
  Module.Projective.of_split (coord σ hσ S hinj hfix) (cocoordinateMap A₀ S) (cocoordinateMap_coord σ hσ S hS hinj hfix)

noncomputable def ψ (S : Finset (A × A)) : (G → A) →ₗ[A₀] A ⊗[A₀] A :=
  ∑ g : G, ∑ p ∈ S, ((TensorProduct.mk A₀ A A).flip p.2).comp ((LinearMap.mulRight A₀ (σ g p.1)).comp (LinearMap.proj g))

theorem ψ_apply (S : Finset (A × A)) (c : G → A) : ψ σ S c = ∑ g : G, ∑ p ∈ S, (c g * σ g p.1) ⊗ₜ[A₀] p.2 := by
  simp [ψ, LinearMap.coe_sum]

theorem φ_ψ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (c : G → A) : φ σ hσ (ψ σ S c) = c := by
  funext k
  rw [ψ_apply]
  simp only [φ_apply, map_sum, m_tmul]
  have : ∀ g : G, ∑ p ∈ S, c g * σ g p.1 * σ k p.2 = c g * (if g = k then 1 else 0) := by
    intro g
    have h1 := congrArg (σ g) (hS (g⁻¹ * k))
    rw [map_sum] at h1
    simp only [RingEquiv.map_mul, ← σ_mul_apply, mul_inv_cancel_left, inv_mul_eq_one] at h1
    have h2 : σ g (if g = k then 1 else 0) = if g = k then 1 else 0 := by split_ifs <;> simp
    rw [h2] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem ψ_φ (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (t : A ⊗[A₀] A) : ψ σ S (φ σ hσ t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [ψ_apply]
    simp only [φ_apply, m_tmul]
    rw [Finset.sum_comm]
    have : ∀ p ∈ S, ∑ g : G, (a * σ g b * σ g p.1) ⊗ₜ[A₀] p.2 = a ⊗ₜ[A₀] (algebraMap A₀ A (tr σ hfix (b * p.1)) * p.2) := by
      intro p _
      rw [← TensorProduct.sum_tmul]
      have : ∑ g : G, a * σ g b * σ g p.1 = (tr σ hfix (b * p.1)) • a := by
        rw [Algebra.smul_def, algebraMap_tr, Tr, mul_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [map_mul]; ring
      rw [this, TensorProduct.smul_tmul, Algebra.smul_def]
    rw [Finset.sum_congr rfl this, ← TensorProduct.tmul_sum, recon σ S hS hfix b]

noncomputable def galois (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : A ⊗[A₀] A ≃ₗ[A₀] (G → A) :=
  LinearEquiv.ofLinear ((φ σ hσ : A ⊗[A₀] A →ₐ[A₀] (G → A)) : A ⊗[A₀] A →ₗ[A₀] (G → A)) (ψ σ S)
    (LinearMap.ext fun c => φ_ψ σ hσ S hS c)
    (LinearMap.ext fun t => ψ_φ σ hσ S hS hfix t)

theorem galois_apply (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A))
    (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0)
    (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) (t : A ⊗[A₀] A) :
    galois σ hσ S hS hfix t = φ σ hσ t := rfl

theorem φ_injective (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r) (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0) (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A)) : Function.Injective (φ σ hσ) := by
  intro x y hxy
  have := congrArg (ψ (A₀ := A₀) σ S) hxy
  rwa [ψ_φ σ hσ S hS hfix, ψ_φ σ hσ S hS hfix] at this

end Main

section Split
variable [Fintype G] [DecidableEq G]

theorem sum_action_mul_action_eq_ite (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0)
    (g k : G) : ∑ p ∈ S, σ g p.1 * σ k p.2 = if g = k then 1 else 0 := by
  have h1 := congrArg (σ g) (hS (g⁻¹ * k))
  rw [map_sum] at h1
  simp only [RingEquiv.map_mul, ← σ_mul_apply, mul_inv_cancel_left, inv_mul_eq_one] at h1
  have h2 : σ g (if g = k then 1 else 0) = if g = k then 1 else 0 := by split_ifs <;> simp
  rw [h2] at h1
  exact h1

theorem split (hσ : ∀ (g : G) (r : A₀), σ g (algebraMap A₀ A r) = algebraMap A₀ A r)
    (S : Finset (A × A)) (hS : ∀ h : G, ∑ p ∈ S, p.1 * σ h p.2 = if h = 1 then 1 else 0)
    (hfix : ∀ a : A, (∀ g : G, σ g a = a) → a ∈ Set.range (algebraMap A₀ A))
    {C : Type*} [CommRing C] (f₁ f₂ : A →+* C) (hagree : ∀ r : A₀, f₁ (algebraMap A₀ A r) = f₂ (algebraMap A₀ A r)) :
    ∃ ε : G → C, (∑ g, ε g = 1) ∧ ∀ (g : G) (b : A), f₂ b * ε g = f₁ (σ g b) * ε g := by
  refine ⟨fun g => ∑ p ∈ S, f₁ (σ g p.1) * f₂ p.2, ?_, ?_⟩
  ·
    have hrec := recon σ S hS hfix 1
    simp only [one_mul] at hrec
    calc ∑ g, ∑ p ∈ S, f₁ (σ g p.1) * f₂ p.2
        = ∑ p ∈ S, f₁ (Tr σ p.1) * f₂ p.2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Tr, map_sum, Finset.sum_mul]
      _ = ∑ p ∈ S, f₂ (algebraMap A₀ A (tr σ hfix p.1) * p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← algebraMap_tr σ hfix, hagree, map_mul]
      _ = f₂ (∑ p ∈ S, algebraMap A₀ A (tr σ hfix p.1) * p.2) := by rw [map_sum]
      _ = 1 := by rw [hrec, map_one]
  · intro g b

    have hexp : ∀ p ∈ S, f₂ (b * p.2) = ∑ q ∈ S, f₁ (Tr σ (b * p.2 * q.1)) * f₂ q.2 := by
      intro p _
      conv_lhs => rw [← recon σ S hS hfix (b * p.2)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, ← hagree, algebraMap_tr]
    calc f₂ b * ∑ p ∈ S, f₁ (σ g p.1) * f₂ p.2
        = ∑ p ∈ S, f₁ (σ g p.1) * f₂ (b * p.2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
      _ = ∑ p ∈ S, ∑ q ∈ S, f₁ (σ g p.1) * (f₁ (Tr σ (b * p.2 * q.1)) * f₂ q.2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hexp p hp, Finset.mul_sum]
      _ = ∑ q ∈ S, f₁ (∑ p ∈ S, σ g p.1 * Tr σ (b * p.2 * q.1)) * f₂ q.2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by rw [map_mul]; ring
      _ = ∑ q ∈ S, f₁ (σ g (b * q.1)) * f₂ q.2 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 2

          calc ∑ p ∈ S, σ g p.1 * Tr σ (b * p.2 * q.1)
              = ∑ h, σ h (b * q.1) * ∑ p ∈ S, σ g p.1 * σ h p.2 := by
                simp only [Tr, Finset.mul_sum, RingEquiv.map_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p _ => by ring
            _ = σ g (b * q.1) := by
                simp only [sum_action_mul_action_eq_ite σ S hS, mul_ite, mul_one, mul_zero]
                simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
      _ = f₁ (σ g b) * ∑ p ∈ S, f₁ (σ g p.1) * f₂ p.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by rw [RingEquiv.map_mul, map_mul]; ring

end Split

end FreeActionGaloisExtension
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient.FreeActionGaloisExtension"

theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

theorem solution
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).hom ≫ π = π)
    (isAffineOpen_coverInter : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (exists_place_above₆ : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).hom = x → g = 1) :
    (∀ {T : Scheme.{u}} (t₁ t₂ : T ⟶ X), t₁ ≫ π = t₂ ≫ π →
      ∀ p : T, ∃ (g : G) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ g).hom) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ X) (g : G), Nonempty T → t ≫ (ρ g).hom = t → g = 1) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  refine ⟨fun {T} t₁ t₂ ht p => ?_, fun {T} t g hT htg => ?_⟩
  swap
  · obtain ⟨p⟩ := hT
    exact hfree (T.residueField p) (T.fromSpecResidueField p ≫ t) g (by rw [Category.assoc, htg])

  obtain ⟨V, hV, hpV, -⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (Opens.mem_top (π.base (t₁.base p)))
  obtain ⟨hU₀, σ, hσρ, hσ, hinj', hfix', hfree'⟩ :=
    AlgebraicGeometry.Scheme.exists_ringAut_galois_sections_of_free_of_quotient ρ hadm π hπ isAffineOpen_coverInter hsurj exists_place_above₆ hinj hrange hfree V hV
  letI alg : Algebra Γ(Y, V) Γ(X, π ⁻¹ᵁ V) := (π.app V).hom.toAlgebra
  obtain ⟨e, he⟩ := FreeActionGaloisExtension.exists_sep σ hσ hfree'
  obtain ⟨S, hSe⟩ := TensorProduct.exists_finset e
  have hS : ∀ h : G, ∑ q ∈ S, q.1 * σ h q.2 = if h = 1 then 1 else 0 := by
    intro h
    rw [← he h, hSe, map_sum]
    exact Finset.sum_congr rfl fun q _ => (FreeActionGaloisExtension.m_tmul σ hσ h q.1 q.2).symm

  have hp₁ : p ∈ t₁ ⁻¹ᵁ (π ⁻¹ᵁ V) := hpV
  have hp₂ : p ∈ t₂ ⁻¹ᵁ (π ⁻¹ᵁ V) := by
    change p ∈ (t₂ ≫ π) ⁻¹ᵁ V
    rw [← ht]; exact hpV
  obtain ⟨W, hW, hpW, hWle⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (show p ∈ t₁ ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ t₂ ⁻¹ᵁ (π ⁻¹ᵁ V) from ⟨hp₁, hp₂⟩)
  have e₁ : W ≤ t₁ ⁻¹ᵁ (π ⁻¹ᵁ V) := hWle.trans inf_le_left
  have e₂ : W ≤ t₂ ⁻¹ᵁ (π ⁻¹ᵁ V) := hWle.trans inf_le_right

  have hagree : ∀ r : Γ(Y, V), (t₁.appLE (π ⁻¹ᵁ V) W e₁).hom (algebraMap Γ(Y, V) Γ(X, π ⁻¹ᵁ V) r) =
      (t₂.appLE (π ⁻¹ᵁ V) W e₂).hom (algebraMap Γ(Y, V) Γ(X, π ⁻¹ᵁ V) r) := by
    intro r
    change (π.app V ≫ t₁.appLE (π ⁻¹ᵁ V) W e₁).hom r = (π.app V ≫ t₂.appLE (π ⁻¹ᵁ V) W e₂).hom r
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
      appLE_congr_hom ht]
  obtain ⟨ε, hεsum, hεtw⟩ := FreeActionGaloisExtension.split σ hσ S hS hfix' (t₁.appLE (π ⁻¹ᵁ V) W e₁).hom (t₂.appLE (π ⁻¹ᵁ V) W e₂).hom hagree

  have hspan : Ideal.span (Set.range ε) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hεsum]
    exact Ideal.sum_mem _ fun g _ => Ideal.subset_span ⟨g, rfl⟩
  have hsup := AlgebraicGeometry.iSup_basicOpen_of_span_eq_top W (Set.range ε) hspan
  have hpU : ∃ g : G, p ∈ T.basicOpen (ε g) := by
    have : p ∈ ⨆ f ∈ Set.range ε, T.basicOpen f := by rw [hsup]; exact hpW
    simp only [Opens.mem_iSup, Set.mem_range] at this
    obtain ⟨f, ⟨g, rfl⟩, hp⟩ := this
    exact ⟨g, hp⟩
  obtain ⟨g, hpg⟩ := hpU
  refine ⟨g⁻¹, T.basicOpen (ε g), hpg, ?_⟩

  have hUW : T.basicOpen (ε g) ≤ W := T.basicOpen_le _
  have hρU : (π ⁻¹ᵁ V) ≤ (ρ g⁻¹).hom ⁻¹ᵁ (π ⁻¹ᵁ V) := by rw [← Scheme.Hom.comp_preimage, hπ g⁻¹]
  have hpre : (t₁ ≫ (ρ g⁻¹).hom) ⁻¹ᵁ (π ⁻¹ᵁ V) = t₁ ⁻¹ᵁ (π ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, Category.assoc, hπ, Scheme.Hom.comp_preimage]
  have eU₁ : T.basicOpen (ε g) ≤ (t₁ ≫ (ρ g⁻¹).hom) ⁻¹ᵁ (π ⁻¹ᵁ V) := by rw [hpre]; exact hUW.trans e₁
  have eU₂ : T.basicOpen (ε g) ≤ t₂ ⁻¹ᵁ (π ⁻¹ᵁ V) := hUW.trans e₂
  haveI : IsAffine (π ⁻¹ᵁ V) := hU₀
  have key : (t₁ ≫ (ρ g⁻¹).hom).appLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₁ = t₂.appLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₂ := by
    have hcomp₁ : (ρ g⁻¹).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) hρU ≫ t₁.appLE (π ⁻¹ᵁ V) W e₁ ≫ T.presheaf.map (homOfLE hUW).op =
        (t₁ ≫ (ρ g⁻¹).hom).appLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₁ := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
    have hcomp₂ : t₂.appLE (π ⁻¹ᵁ V) W e₂ ≫ T.presheaf.map (homOfLE hUW).op = t₂.appLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₂ :=
      Scheme.Hom.appLE_map _ _ _
    rw [← hcomp₁, ← hcomp₂]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [← hσρ g b]
    haveI := hW.isLocalization_basicOpen (ε g)
    have hu : IsUnit (algebraMap Γ(T, W) Γ(T, T.basicOpen (ε g)) (ε g)) := IsLocalization.Away.algebraMap_isUnit (ε g)
    have htw := congrArg (algebraMap Γ(T, W) Γ(T, T.basicOpen (ε g))) (hεtw g b)
    rw [map_mul, map_mul, hu.mul_left_inj] at htw
    exact htw.symm
  have heq : (t₁ ≫ (ρ g⁻¹).hom).resLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₁ = t₂.resLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₂ :=
    ext_of_isAffine (by rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, key])
  calc (T.basicOpen (ε g)).ι ≫ t₂ = t₂.resLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₂ ≫ (π ⁻¹ᵁ V).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
    _ = (t₁ ≫ (ρ g⁻¹).hom).resLE (π ⁻¹ᵁ V) (T.basicOpen (ε g)) eU₁ ≫ (π ⁻¹ᵁ V).ι := by rw [heq]
    _ = (T.basicOpen (ε g)).ι ≫ t₁ ≫ (ρ g⁻¹).hom := by rw [Scheme.Hom.resLE_comp_ι]
end S_AlgebraicGeometry_Scheme_exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

theorem AlgebraicGeometry.Scheme.exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).hom ≫ π = π)
    (isAffineOpen_coverInter : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (exists_place_above₆ : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).hom = x → g = 1) :
    (∀ {T : Scheme.{u}} (t₁ t₂ : T ⟶ X), t₁ ≫ π = t₂ ≫ π →
      ∀ p : T, ∃ (g : G) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ g).hom) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ X) (g : G), Nonempty T → t ≫ (ρ g).hom = t → g = 1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_finite_flat_and_locally_eq_comp_of_free_of_quotient

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

theorem solution
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).hom ≫ π = π)
    (isAffineOpen_coverInter : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (exists_place_above₆ : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).hom = x → g = 1) :
    IsFinite π ∧ Flat π ∧ Etale π ∧ LocallyOfFinitePresentation π ∧
    (∀ {T : Scheme.{u}} (t₁ t₂ : T ⟶ X), t₁ ≫ π = t₂ ≫ π →
      ∀ p : T, ∃ (g : G) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ g).hom) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ X) (g : G), Nonempty T → t ≫ (ρ g).hom = t → g = 1)  := by
  obtain ⟨h1, h2, h3, h4⟩ := AlgebraicGeometry.Scheme.isFinite_flat_etale_of_free_of_quotient ρ hadm π hπ isAffineOpen_coverInter hsurj exists_place_above₆ hinj hrange hfree
  obtain ⟨h5, h6⟩ := AlgebraicGeometry.Scheme.exists_open_eq_comp_aut_of_comp_eq_of_free_of_quotient ρ hadm π hπ isAffineOpen_coverInter hsurj exists_place_above₆ hinj hrange hfree
  exact ⟨h1, h2, h3, h4, fun t₁ t₂ h p => h5 t₁ t₂ h p, fun t g hT h => h6 t g hT h⟩
end S_AlgebraicGeometry_Scheme_finite_flat_and_locally_eq_comp_of_free_of_quotient
end FermatProofs
end
section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.finite_flat_and_locally_eq_comp_of_free_of_quotient
    {X Y : Scheme.{u}} {G : Type v} [Group G] [Finite G] (ρ : G →* Aut X)
    (hadm : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ g : G, (ρ g).hom ⁻¹ᵁ U = U)
    (π : X ⟶ Y) (hπ : ∀ g : G, (ρ g).hom ≫ π = π)
    (isAffineOpen_coverInter : IsAffineHom π) (hsurj : Function.Surjective π.base)
    (exists_place_above₆ : ∀ x x' : X, π.base x = π.base x' ↔ ∃ g : G, (ρ g).hom.base x = x')
    (hinj : ∀ V : Y.Opens, Function.Injective (π.app V))
    (hrange : ∀ V : Y.Opens, Set.range (π.app V) =
      {s | ∀ g : G, (ρ g).hom.appLE (π ⁻¹ᵁ V) (π ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hπ g]) s = s})
    (hfree : ∀ (K : Type u) [Field K] (x : Spec (CommRingCat.of K) ⟶ X) (g : G), x ≫ (ρ g).hom = x → g = 1) :
    IsFinite π ∧ Flat π ∧ Etale π ∧ LocallyOfFinitePresentation π ∧
    (∀ {T : Scheme.{u}} (t₁ t₂ : T ⟶ X), t₁ ≫ π = t₂ ≫ π →
      ∀ p : T, ∃ (g : G) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ g).hom) ∧
    (∀ {T : Scheme.{u}} (t : T ⟶ X) (g : G), Nonempty T → t ≫ (ρ g).hom = t → g = 1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_finite_flat_and_locally_eq_comp_of_free_of_quotient.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_framedPt_comp_eq_of_iso_of_finite_free_transitive

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem solution
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X₁ X₂ : FramedPolarisedAbelianScheme g N n S) (h₁ : Θ S X₁) (h₂ : Θ S X₂),
      PolarisedAbelianScheme.Iso X₁.toPolarisedAbelianScheme X₂.toPolarisedAbelianScheme →
      (ptΘ S s X₁ h₁).1 ≫ q = (ptΘ S s X₂ h₂).1 ≫ q := by
  intro S _ s X₁ X₂ h₁ h₂ hiso
  obtain ⟨m, r, hr, hloc⟩ := htrans S s X₁ X₂ h₁ h₂ hiso
  apply Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of S) r hr).openCover
  intro j
  show Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ ((ptΘ S s X₁ h₁).1 ≫ q) =
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ ((ptΘ S s X₂ h₂).1 ≫ q)
  obtain ⟨Y, hY⟩ := hΘBC (algebraMap S (Localization.Away (r j))) X₁
  obtain ⟨Y', hY'⟩ := hΘBC (algebraMap S (Localization.Away (r j))) X₂
  have hΘY : Θ _ Y := hΘbc S _ s (algebraMap S (Localization.Away (r j))) X₁ Y hY h₁
  have hΘY' : Θ _ Y' := hΘbc S _ s (algebraMap S (Localization.Away (r j))) X₂ Y' hY' h₂
  obtain ⟨γ, hγ⟩ := hloc j Y Y' hY hY'
  have e1 := hpt_pullback S (Localization.Away (r j)) (algebraMap S (Localization.Away (r j))) s
    (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) rfl X₁ Y h₁ hΘY hY
  have e2 := hpt_pullback S (Localization.Away (r j)) (algebraMap S (Localization.Away (r j))) s
    (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) rfl X₂ Y' h₂ hΘY' hY'
  have e3 := hpt_iso (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s)
    _ _ (hactΘ _ _ γ Y hΘY) hΘY' hγ
  have e4 := hact_pt (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s)
    γ Y hΘY
  rw [← Category.assoc, ← e1, ← Category.assoc, ← e2, ← congrArg Subtype.val e3, e4, Category.assoc, hq γ]
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_framedPt_comp_eq_of_iso_of_finite_free_transitive
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.framedPt_comp_eq_of_iso_of_finite_free_transitive
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X₁ X₂ : FramedPolarisedAbelianScheme g N n S) (h₁ : Θ S X₁) (h₂ : Θ S X₂),
      PolarisedAbelianScheme.Iso X₁.toPolarisedAbelianScheme X₂.toPolarisedAbelianScheme →
      (ptΘ S s X₁ h₁).1 ≫ q = (ptΘ S s X₂ h₂).1 ≫ q := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_framedPt_comp_eq_of_iso_of_finite_free_transitive.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_pt_comp_eq_of_finite_free_transitive

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace FreeQuotientPointExistence

theorem epi_of_faithfullyFlat {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    {Y : Scheme.{0}} (ψ₁ ψ₂ : Spec (CommRingCat.of A) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ ψ₁ = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ ψ₂) :
    ψ₁ = ψ₂ := by
  set p := Spec.map (CommRingCat.ofHom (algebraMap A B)) with hp
  set q₁ := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B)) with hq₁
  set q₂ := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom) with hq₂
  have sqp : IsPullback p (𝟙 _) (𝟙 (Spec (CommRingCat.of A))) p := IsPullback.of_vert_isIso ⟨by simp⟩
  have sq₁ : IsPullback q₁ (𝟙 _) (𝟙 (Spec (CommRingCat.of B))) q₁ := IsPullback.of_vert_isIso ⟨by simp⟩
  have sq₂ : IsPullback q₂ (𝟙 _) (𝟙 (Spec (CommRingCat.of B))) q₂ := IsPullback.of_vert_isIso ⟨by simp⟩
  have hq : q₁ ≫ p = q₂ ≫ p := by
    simp only [hp, hq₁, hq₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext a
    change (algebraMap A B a) ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] (algebraMap A B a)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨φ, -, huniq⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat
    (𝟙 (Spec (CommRingCat.of A))) (𝟙 (Spec (CommRingCat.of B))) p sqp (𝟙 _) q₁ q₂ sq₁ sq₂ hq (p ≫ ψ₁)
    (by rw [← Category.assoc, hq, Category.assoc])
  exact (huniq ψ₁ rfl).trans (huniq ψ₂ h.symm).symm

theorem isPullback_val {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S')
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') :
    PolarisedAbelianScheme.IsPullback φ X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme := by
  obtain ⟨gA, hg, hmul, hP, polarization_condition, -⟩ := h
  exact ⟨gA, hg, hmul, hP, polarization_condition⟩

end FreeQuotientPointExistence

theorem solution
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ)
    (horbit : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X₁ X₂ : FramedPolarisedAbelianScheme g N n S) (h₁ : Θ S X₁) (h₂ : Θ S X₂),
      PolarisedAbelianScheme.Iso X₁.toPolarisedAbelianScheme X₂.toPolarisedAbelianScheme →
      (ptΘ S s X₁ h₁).1 ≫ q = (ptΘ S s X₂ h₂).1 ≫ q) :
    ∃ (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM),
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (X' : FramedPolarisedAbelianScheme g N n S') (hX' : Θ S' X'),
        PolarisedAbelianScheme.IsPullback φ U.val X'.toPolarisedAbelianScheme →
        (ptΘ S' s' X' hX').1 ≫ q = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
        (U U' : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S),
        PolarisedAbelianScheme.Satisfying.Iso U U' → pt S s U = pt S s U') ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (U' : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S'),
        PolarisedAbelianScheme.Satisfying.IsPullback φ U U' →
        (pt S' s' U').1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1) := by
  classical

  have key : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S),
      ∃ φ : SchemeHomOver s πM,
        ∀ (S'' : Type) [CommRing S''] (ψ : S →+* S'') (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of 𝒪)),
          Spec.map (CommRingCat.ofHom ψ) ≫ s = s'' →
          ∀ (X'' : FramedPolarisedAbelianScheme g N n S'') (hX'' : Θ S'' X''),
            PolarisedAbelianScheme.IsPullback ψ U.val X''.toPolarisedAbelianScheme →
            (ptΘ S'' s'' X'' hX'').1 ≫ q = Spec.map (CommRingCat.ofHom ψ) ≫ φ.1 := by
    intro S _ s U
    obtain ⟨S', _, _, hff, X', hX', hpb'⟩ := hsurj S s U.val U.prop

    let p : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom (algebraMap S S'))
    let iL : S' →+* S' ⊗[S] S' := Algebra.TensorProduct.includeLeftRingHom
    let iR : S' →+* S' ⊗[S] S' := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom
    let q₁ : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ Spec (CommRingCat.of S') := Spec.map (CommRingCat.ofHom iL)
    let q₂ : Spec (CommRingCat.of (S' ⊗[S] S')) ⟶ Spec (CommRingCat.of S') := Spec.map (CommRingCat.ofHom iR)
    have hc : iL.comp (algebraMap S S') = iR.comp (algebraMap S S') := by
      ext a
      change (algebraMap S S' a) ⊗ₜ[S] (1 : S') = (1 : S') ⊗ₜ[S] (algebraMap S S' a)
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hq : q₁ ≫ p = q₂ ≫ p := by
      change Spec.map (CommRingCat.ofHom iL) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) =
        Spec.map (CommRingCat.ofHom iR) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hc]
    have sqp : IsPullback p (𝟙 _) (𝟙 (Spec (CommRingCat.of S))) p := IsPullback.of_vert_isIso ⟨by simp⟩
    have sq₁ : IsPullback q₁ (𝟙 _) (𝟙 (Spec (CommRingCat.of S'))) q₁ := IsPullback.of_vert_isIso ⟨by simp⟩
    have sq₂ : IsPullback q₂ (𝟙 _) (𝟙 (Spec (CommRingCat.of S'))) q₂ := IsPullback.of_vert_isIso ⟨by simp⟩

    obtain ⟨X₁, hX₁⟩ := hΘBC iL X'
    obtain ⟨X₂, hX₂⟩ := hΘBC iR X'
    have hΘ₁ : Θ (S' ⊗[S] S') X₁ := hΘbc S' (S' ⊗[S] S') (p ≫ s) iL X' X₁ hX₁ hX'
    have hΘ₂ : Θ (S' ⊗[S] S') X₂ := hΘbc S' (S' ⊗[S] S') (p ≫ s) iR X' X₂ hX₂ hX'
    have hu₁ : PolarisedAbelianScheme.IsPullback (iL.comp (algebraMap S S')) U.val X₁.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S S') iL U.val _ _ hpb'
        (FreeQuotientPointExistence.isPullback_val iL X' X₁ hX₁)
    have hu₂ : PolarisedAbelianScheme.IsPullback (iL.comp (algebraMap S S')) U.val X₂.toPolarisedAbelianScheme :=
      (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (S := S) (S' := S' ⊗[S] S')).1 _ _ _ _ hc.symm
        (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S S') iR U.val _ _ hpb'
          (FreeQuotientPointExistence.isPullback_val iR X' X₂ hX₂))
    have hiso : PolarisedAbelianScheme.Iso X₁.toPolarisedAbelianScheme X₂.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ U.val _ _ hu₁ hu₂
    have e₁ := hpt_pullback S' (S' ⊗[S] S') iL (p ≫ s) (q₁ ≫ p ≫ s) rfl X' X₁ hX' hΘ₁ hX₁
    have e₂ := hpt_pullback S' (S' ⊗[S] S') iR (p ≫ s) (q₁ ≫ p ≫ s)
      (by rw [← Category.assoc, ← hq, Category.assoc]) X' X₂ hX' hΘ₂ hX₂
    have horb := horbit (S' ⊗[S] S') (q₁ ≫ p ≫ s) X₁ X₂ hΘ₁ hΘ₂ hiso
    have hφ' : q₁ ≫ ((ptΘ S' (p ≫ s) X' hX').1 ≫ q) = q₂ ≫ ((ptΘ S' (p ≫ s) X' hX').1 ≫ q) := by
      change (Spec.map (CommRingCat.ofHom iL) ≫ (ptΘ S' (p ≫ s) X' hX').1) ≫ q =
        (Spec.map (CommRingCat.ofHom iR) ≫ (ptΘ S' (p ≫ s) X' hX').1) ≫ q
      rw [← e₁, ← e₂]
      exact horb

    obtain ⟨φ, hφ, -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat
      (𝟙 (Spec (CommRingCat.of S))) (𝟙 (Spec (CommRingCat.of S'))) p sqp (𝟙 _) q₁ q₂ sq₁ sq₂ hq
      ((ptΘ S' (p ≫ s) X' hX').1 ≫ q) hφ'
    have hφπ : φ ≫ πM = s := by
      apply FreeQuotientPointExistence.epi_of_faithfullyFlat (A := S) (B := S')
      change p ≫ φ ≫ πM = p ≫ s
      rw [← Category.assoc, hφ, Category.assoc, hqπ, (ptΘ S' (p ≫ s) X' hX').2]
    refine ⟨⟨φ, hφπ⟩, ?_⟩

    intro S'' _ ψ s'' hss X'' hX'' hpb''
    letI : Algebra S S'' := ψ.toAlgebra
    let jL : S'' →+* S'' ⊗[S] S' := algebraMap S'' (S'' ⊗[S] S')
    let jR : S' →+* S'' ⊗[S] S' := (Algebra.TensorProduct.includeRight : S' →ₐ[S] S'' ⊗[S] S').toRingHom
    have hcomm : jL.comp ψ = jR.comp (algebraMap S S') := by
      ext a
      change (ψ a) ⊗ₜ[S] (1 : S') = (1 : S'') ⊗ₜ[S] (algebraMap S S' a)
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rfl
    obtain ⟨Y₁, hY₁⟩ := hΘBC jL X''
    obtain ⟨Y₂, hY₂⟩ := hΘBC jR X'
    have hΘY₁ : Θ (S'' ⊗[S] S') Y₁ := hΘbc S'' (S'' ⊗[S] S') s'' jL X'' Y₁ hY₁ hX''
    have hΘY₂ : Θ (S'' ⊗[S] S') Y₂ := hΘbc S' (S'' ⊗[S] S') (p ≫ s) jR X' Y₂ hY₂ hX'
    have hv₁ : PolarisedAbelianScheme.IsPullback (jL.comp ψ) U.val Y₁.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans ψ jL U.val _ _ hpb'' (FreeQuotientPointExistence.isPullback_val jL X'' Y₁ hY₁)
    have hv₂ : PolarisedAbelianScheme.IsPullback (jL.comp ψ) U.val Y₂.toPolarisedAbelianScheme :=
      (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (S := S) (S' := S'' ⊗[S] S')).1 _ _ _ _ hcomm.symm
        (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S S') jR U.val _ _ hpb'
          (FreeQuotientPointExistence.isPullback_val jR X' Y₂ hY₂))
    have hisoY : PolarisedAbelianScheme.Iso Y₁.toPolarisedAbelianScheme Y₂.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ U.val _ _ hv₁ hv₂
    have hsC : Spec.map (CommRingCat.ofHom jR) ≫ (p ≫ s) = Spec.map (CommRingCat.ofHom jL) ≫ s'' := by
      rw [← hss, ← Category.assoc, ← Category.assoc]
      change (Spec.map (CommRingCat.ofHom jR) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))) ≫ s =
        (Spec.map (CommRingCat.ofHom jL) ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ s
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomm]
    have f₁ := hpt_pullback S'' (S'' ⊗[S] S') jL s'' (Spec.map (CommRingCat.ofHom jL) ≫ s'') rfl X'' Y₁ hX'' hΘY₁ hY₁
    have f₂ := hpt_pullback S' (S'' ⊗[S] S') jR (p ≫ s) (Spec.map (CommRingCat.ofHom jL) ≫ s'') hsC X' Y₂ hX' hΘY₂ hY₂
    have horbY := horbit (S'' ⊗[S] S') (Spec.map (CommRingCat.ofHom jL) ≫ s'') Y₁ Y₂ hΘY₁ hΘY₂ hisoY
    apply FreeQuotientPointExistence.epi_of_faithfullyFlat (A := S'') (B := S'' ⊗[S] S')
    change Spec.map (CommRingCat.ofHom jL) ≫ (ptΘ S'' s'' X'' hX'').1 ≫ q = Spec.map (CommRingCat.ofHom jL) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ φ
    rw [← Category.assoc, ← f₁, horbY, f₂, Category.assoc]
    change Spec.map (CommRingCat.ofHom jR) ≫ (ptΘ S' (p ≫ s) X' hX').1 ≫ q = _
    rw [← hφ, ← Category.assoc, ← Category.assoc]
    change (Spec.map (CommRingCat.ofHom jR) ≫ Spec.map (CommRingCat.ofHom (algebraMap S S'))) ≫ φ =
      (Spec.map (CommRingCat.ofHom jL) ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ φ
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomm]
  choose pt hpt using key
  refine ⟨pt, ?_, ?_, ?_⟩
  ·
    intro S S' _ _ φ s s' hss U X' hX' hpb
    exact hpt S s U S' φ s' hss X' hX' hpb
  ·
    intro S _ s U U' hUU'
    obtain ⟨S₁, _, _, hff₁, X₁, hX₁, hpb₁⟩ := hsurj S s U.val U.prop
    obtain ⟨S₂, _, _, hff₂, X₂, hX₂, hpb₂⟩ := hsurj S s U'.val U'.prop
    let jL : S₁ →+* S₁ ⊗[S] S₂ := Algebra.TensorProduct.includeLeftRingHom
    let jR : S₂ →+* S₁ ⊗[S] S₂ := (Algebra.TensorProduct.includeRight : S₂ →ₐ[S] S₁ ⊗[S] S₂).toRingHom
    have hL : jL.comp (algebraMap S S₁) = algebraMap S (S₁ ⊗[S] S₂) := RingHom.ext fun a => rfl
    have hR : jR.comp (algebraMap S S₂) = algebraMap S (S₁ ⊗[S] S₂) := by
      ext a
      change (1 : S₁) ⊗ₜ[S] (algebraMap S S₂ a) = (algebraMap S S₁ a) ⊗ₜ[S] (1 : S₂)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    obtain ⟨Y₁, hY₁⟩ := hΘBC jL X₁
    obtain ⟨Y₂, hY₂⟩ := hΘBC jR X₂
    have hΘY₁ : Θ (S₁ ⊗[S] S₂) Y₁ := hΘbc S₁ (S₁ ⊗[S] S₂) (Spec.map (CommRingCat.ofHom (algebraMap S S₁)) ≫ s) jL X₁ Y₁ hY₁ hX₁
    have hΘY₂ : Θ (S₁ ⊗[S] S₂) Y₂ := hΘbc S₂ (S₁ ⊗[S] S₂) (Spec.map (CommRingCat.ofHom (algebraMap S S₂)) ≫ s) jR X₂ Y₂ hY₂ hX₂
    have hv₁ : PolarisedAbelianScheme.IsPullback (algebraMap S (S₁ ⊗[S] S₂)) U.val Y₁.toPolarisedAbelianScheme :=
      (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (S := S) (S' := S₁ ⊗[S] S₂)).1 _ _ _ _ hL
        (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S S₁) jL U.val _ _ hpb₁ (FreeQuotientPointExistence.isPullback_val jL X₁ Y₁ hY₁))
    have hv₂ : PolarisedAbelianScheme.IsPullback (algebraMap S (S₁ ⊗[S] S₂)) U'.val Y₂.toPolarisedAbelianScheme :=
      (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (S := S) (S' := S₁ ⊗[S] S₂)).1 _ _ _ _ hR
        (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans (algebraMap S S₂) jR U'.val _ _ hpb₂ (FreeQuotientPointExistence.isPullback_val jR X₂ Y₂ hY₂))
    have hisoY : PolarisedAbelianScheme.Iso Y₁.toPolarisedAbelianScheme Y₂.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback_of_iso (algebraMap S (S₁ ⊗[S] S₂)) hv₁ hv₂ hUU'
    have g₁ := hpt S s U (S₁ ⊗[S] S₂) (algebraMap S (S₁ ⊗[S] S₂))
      (Spec.map (CommRingCat.ofHom (algebraMap S (S₁ ⊗[S] S₂))) ≫ s) rfl Y₁ hΘY₁ hv₁
    have g₂ := hpt S s U' (S₁ ⊗[S] S₂) (algebraMap S (S₁ ⊗[S] S₂))
      (Spec.map (CommRingCat.ofHom (algebraMap S (S₁ ⊗[S] S₂))) ≫ s) rfl Y₂ hΘY₂ hv₂
    have horbY := horbit (S₁ ⊗[S] S₂) (Spec.map (CommRingCat.ofHom (algebraMap S (S₁ ⊗[S] S₂))) ≫ s) Y₁ Y₂ hΘY₁ hΘY₂ hisoY
    haveI : Module.FaithfullyFlat S (S₁ ⊗[S] S₂) := by
      first
        | infer_instance
        | exact Module.FaithfullyFlat.trans S S₁ (S₁ ⊗[S] S₂)
    apply Subtype.ext
    apply FreeQuotientPointExistence.epi_of_faithfullyFlat (A := S) (B := S₁ ⊗[S] S₂)
    rw [← g₁, ← g₂]
    exact horbY
  ·
    intro S S' _ _ φ s s' hss U U' hpb
    obtain ⟨S₂, _, _, hff₂, X₂, hX₂, hpb₂⟩ := hsurj S' s' U'.val U'.prop
    have g₁ := hpt S' s' U' S₂ (algebraMap S' S₂) (Spec.map (CommRingCat.ofHom (algebraMap S' S₂)) ≫ s') rfl X₂ hX₂ hpb₂
    have hss₂ : Spec.map (CommRingCat.ofHom ((algebraMap S' S₂).comp φ)) ≫ s =
        Spec.map (CommRingCat.ofHom (algebraMap S' S₂)) ≫ s' := by
      rw [← hss, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    have g₂ := hpt S s U S₂ ((algebraMap S' S₂).comp φ) (Spec.map (CommRingCat.ofHom (algebraMap S' S₂)) ≫ s') hss₂ X₂ hX₂
      (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans φ (algebraMap S' S₂) U.val U'.val _ hpb hpb₂)
    apply FreeQuotientPointExistence.epi_of_faithfullyFlat (A := S') (B := S₂)
    rw [← g₁, g₂, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_pt_comp_eq_of_finite_free_transitive
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding existsUnique_comp_eq_of_isPullback_of_faithfullyFlat open NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_pt_comp_eq_of_finite_free_transitive
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ)
    (horbit : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X₁ X₂ : FramedPolarisedAbelianScheme g N n S) (h₁ : Θ S X₁) (h₂ : Θ S X₂),
      PolarisedAbelianScheme.Iso X₁.toPolarisedAbelianScheme X₂.toPolarisedAbelianScheme →
      (ptΘ S s X₁ h₁).1 ≫ q = (ptΘ S s X₂ h₂).1 ≫ q) :
    ∃ (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM),
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (X' : FramedPolarisedAbelianScheme g N n S') (hX' : Θ S' X'),
        PolarisedAbelianScheme.IsPullback φ U.val X'.toPolarisedAbelianScheme →
        (ptΘ S' s' X' hX').1 ≫ q = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
        (U U' : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S),
        PolarisedAbelianScheme.Satisfying.Iso U U' → pt S s U = pt S s U') ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (U' : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S'),
        PolarisedAbelianScheme.Satisfying.IsPullback φ U U' →
        (pt S' s' U').1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_pt_comp_eq_of_finite_free_transitive.solution
end
section

namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_iso_of_pt_eq_of_finite_free_transitive

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

namespace FreeQuotientInjectivity

theorem iso_toPolarisedAbelianScheme {g N n : ℕ} {S : Type} [CommRing S] {X X' : FramedPolarisedAbelianScheme g N n S}
    (h : FramedPolarisedAbelianScheme.Iso X X') :
    PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme := by
  obtain ⟨e, he, -, hhom, hP, hloc⟩ := h
  exact ⟨e, he, hhom, hP, hloc⟩

theorem isPullback_toPolarisedAbelianScheme₂ {g N n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] {φ : S →+* S'}
    {X : FramedPolarisedAbelianScheme g N n S} {X' : FramedPolarisedAbelianScheme g N n S'}
    (h : FramedPolarisedAbelianScheme.IsPullback φ X X') :
    PolarisedAbelianScheme.IsPullback φ X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme := by
  obtain ⟨gA, hg, hhom, hP, polarization_condition, -⟩ := h
  exact ⟨gA, hg, hhom, hP, polarization_condition⟩

theorem exists_specMap_away_eq_comp_ι {S : Type} [CommRing S] (U : (Spec (CommRingCat.of S)).Opens) (g : S)
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum S)) ⊆ (U : Set (Spec (CommRingCat.of S)))) :
    ∃ k : Spec (CommRingCat.of (Localization.Away g)) ⟶ U,
      k ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g))) := by
  refine ⟨IsOpenImmersion.lift U.ι (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g)))) ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  rw [Scheme.Opens.range_ι]
  rintro x ⟨y, rfl⟩
  apply hg
  have : (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away g)))).base y ∈
      Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away g))) := ⟨y, rfl⟩
  rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at this

end FreeQuotientInjectivity

theorem solution
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ)

    (hqfin : IsFinite q) (hqflat : Flat q) (hqet : Etale q) (hqsurj : Function.Surjective q.base)
    (hqloc : ∀ {T : Scheme.{0}} (t₁ t₂ : T ⟶ HΘ), t₁ ≫ q = t₂ ≫ q →
      ∀ p : T, ∃ (γ : Γ) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ γ).hom)
    (hquniq : ∀ {T : Scheme.{0}} (t : T ⟶ HΘ) (γ : Γ), Nonempty T → t ≫ (ρ γ).hom = t → γ = 1)
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM)
    (hpt : (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (X' : FramedPolarisedAbelianScheme g N n S') (hX' : Θ S' X'),
        PolarisedAbelianScheme.IsPullback φ U.val X'.toPolarisedAbelianScheme →
        (ptΘ S' s' X' hX').1 ≫ q = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1)) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (U U' : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S), pt S s U = pt S s U' →
      PolarisedAbelianScheme.Satisfying.Iso U U' := by
  intro S _ s U U' hUU'
  classical

  have hunit : ∀ (T : Type) [CommRing T] (τ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of 𝒪)), IsUnit ((n : ℕ) : T) := by
    intro T _ τ
    have := hn'.map (Spec.preimage τ).hom
    rwa [map_natCast] at this

  obtain ⟨S₁, _, _, hff₁, X₁, hΘ₁, hpb₁⟩ := hsurj S s U.val U.prop
  obtain ⟨u₂, hu₂⟩ := hBC (algebraMap S S₁) U'.val
  have hQ₂ : Q S₁ u₂ := property_baseChange _ _ _ _ _ hu₂ U'.prop
  obtain ⟨S₂, _, _, hff₂, X₂, hΘ₂, hpb₂⟩ :=
    hsurj S₁ (Spec.map (CommRingCat.ofHom (algebraMap S S₁)) ≫ s) u₂ hQ₂
  haveI := hff₁
  haveI := hff₂

  letI algS₂ : Algebra S S₂ := ((algebraMap S₁ S₂).comp (algebraMap S S₁)).toAlgebra
  haveI : IsScalarTower S S₁ S₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.FaithfullyFlat S S₂ := Module.FaithfullyFlat.trans S S₁ S₂
  have halg : (algebraMap S S₂ : S →+* S₂) = (algebraMap S₁ S₂).comp (algebraMap S S₁) := rfl
  let s₂ : Spec (CommRingCat.of S₂) ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap S S₂)) ≫ s

  obtain ⟨X₁', hX₁'⟩ := hΘBC (algebraMap S₁ S₂) X₁
  have hΘ₁' : Θ S₂ X₁' := hΘbc S₁ S₂ (Spec.map (CommRingCat.ofHom (algebraMap S S₁)) ≫ s) _ X₁ X₁' hX₁' hΘ₁

  have hP1 : PolarisedAbelianScheme.IsPullback (algebraMap S S₂) U.val X₁'.toPolarisedAbelianScheme := by
    rw [halg]
    exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hpb₁ (FreeQuotientInjectivity.isPullback_toPolarisedAbelianScheme₂ hX₁')
  have hP2 : PolarisedAbelianScheme.IsPullback (algebraMap S S₂) U'.val X₂.toPolarisedAbelianScheme := by
    rw [halg]
    exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hu₂ hpb₂

  have ht : (ptΘ S₂ s₂ X₁' hΘ₁').1 ≫ q = (ptΘ S₂ s₂ X₂ hΘ₂).1 ≫ q := by
    rw [hpt S S₂ (algebraMap S S₂) s s₂ rfl U X₁' hΘ₁' hP1, hpt S S₂ (algebraMap S S₂) s s₂ rfl U' X₂ hΘ₂ hP2, hUU']

  have hcov : ∀ 𝔭 : PrimeSpectrum S₂, ∃ r : S₂, r ∉ 𝔭.asIdeal ∧ ∃ γ : Γ,
      Spec.map (CommRingCat.ofHom (algebraMap S₂ (Localization.Away r))) ≫ (ptΘ S₂ s₂ X₂ hΘ₂).1 =
        Spec.map (CommRingCat.ofHom (algebraMap S₂ (Localization.Away r))) ≫ (ptΘ S₂ s₂ X₁' hΘ₁').1 ≫ (ρ γ).hom := by
    intro 𝔭
    obtain ⟨γ, Uo, h𝔭, hUo⟩ := hqloc _ _ ht 𝔭
    obtain ⟨_, ⟨r, rfl⟩, hr𝔭, hrU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h𝔭 Uo.isOpen
    obtain ⟨k, hk⟩ := FreeQuotientInjectivity.exists_specMap_away_eq_comp_ι Uo r hrU
    refine ⟨r, hr𝔭, γ, ?_⟩
    rw [← hk, Category.assoc, hUo, Category.assoc]
  obtain ⟨m, r, hr, hγ⟩ := Ideal.exists_finset_span_eq_top_of_forall_prime_exists_not_mem _ hcov

  have hlociso : ∀ (i : Fin m) (v v' : PolarisedAbelianScheme g (N + 1) n (Localization.Away (r i))),
      PolarisedAbelianScheme.IsPullback (algebraMap S₂ (Localization.Away (r i))) X₁'.toPolarisedAbelianScheme v →
      PolarisedAbelianScheme.IsPullback (algebraMap S₂ (Localization.Away (r i))) X₂.toPolarisedAbelianScheme v' →
      PolarisedAbelianScheme.Iso v v' := by
    intro i v v' hv hv'
    obtain ⟨γ, hγ⟩ := hγ i
    let B := Localization.Away (r i)
    let sB : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of 𝒪) := Spec.map (CommRingCat.ofHom (algebraMap S₂ B)) ≫ s₂
    obtain ⟨Y₁, hY₁⟩ := hΘBC (algebraMap S₂ B) X₁'
    obtain ⟨Y₂, hY₂⟩ := hΘBC (algebraMap S₂ B) X₂
    have hΘY₁ : Θ B Y₁ := hΘbc S₂ B s₂ _ X₁' Y₁ hY₁ hΘ₁'
    have hΘY₂ : Θ B Y₂ := hΘbc S₂ B s₂ _ X₂ Y₂ hY₂ hΘ₂
    have e1 := hpt_pullback S₂ B (algebraMap S₂ B) s₂ sB rfl X₁' Y₁ hΘ₁' hΘY₁ hY₁
    have e2 := hpt_pullback S₂ B (algebraMap S₂ B) s₂ sB rfl X₂ Y₂ hΘ₂ hΘY₂ hY₂
    have e3 := hact_pt B sB γ Y₁ hΘY₁
    have hpteq : ptΘ B sB (act B sB γ Y₁) (hactΘ B sB γ Y₁ hΘY₁) = ptΘ B sB Y₂ hΘY₂ := by
      apply Subtype.ext
      rw [e3, e2, e1, Category.assoc, hγ]
    have hisoF := hpt_injective B sB _ _ _ _ hpteq
    have hisoY : PolarisedAbelianScheme.Iso Y₁.toPolarisedAbelianScheme Y₂.toPolarisedAbelianScheme := by
      rw [← hact_val B sB γ Y₁]
      exact FreeQuotientInjectivity.iso_toPolarisedAbelianScheme hisoF

    have h1 : PolarisedAbelianScheme.Iso v Y₁.toPolarisedAbelianScheme :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ hv (FreeQuotientInjectivity.isPullback_toPolarisedAbelianScheme₂ hY₁)
    have h3 : PolarisedAbelianScheme.Iso Y₂.toPolarisedAbelianScheme v' :=
      AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ (FreeQuotientInjectivity.isPullback_toPolarisedAbelianScheme₂ hY₂) hv'
    have T := (AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := N + 1) (n := n) (S := B)).2.2
    exact T _ _ _ (T _ _ _ h1 hisoY) h3

  have hisoS₂ : PolarisedAbelianScheme.Iso X₁'.toPolarisedAbelianScheme X₂.toPolarisedAbelianScheme :=
    (hyp285 hn (hunit S₂ s₂) r hr (fun i => Localization.Away (r i))).2 _ _ hlociso

  have hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g (N + 1) n (S₂ ⊗[S] S₂)),
      PolarisedAbelianScheme.IsPullback
        (Algebra.TensorProduct.includeLeft : S₂ →ₐ[S] S₂ ⊗[S] S₂).toRingHom X₁'.toPolarisedAbelianScheme v₁ →
      PolarisedAbelianScheme.IsPullback
        (Algebra.TensorProduct.includeRight : S₂ →ₐ[S] S₂ ⊗[S] S₂).toRingHom X₁'.toPolarisedAbelianScheme v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ := by
    intro v₁ v₂ hv₁ hv₂
    have k1 := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hP1 hv₁
    have k2 := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hP1 hv₂
    have hL : (Algebra.TensorProduct.includeLeft : S₂ →ₐ[S] S₂ ⊗[S] S₂).toRingHom.comp (algebraMap S S₂) =
        algebraMap S (S₂ ⊗[S] S₂) := (Algebra.TensorProduct.includeLeft : S₂ →ₐ[S] S₂ ⊗[S] S₂).comp_algebraMap
    have hR : (Algebra.TensorProduct.includeRight : S₂ →ₐ[S] S₂ ⊗[S] S₂).toRingHom.comp (algebraMap S S₂) =
        algebraMap S (S₂ ⊗[S] S₂) := (Algebra.TensorProduct.includeRight : S₂ →ₐ[S] S₂ ⊗[S] S₂).comp_algebraMap
    have C := (AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (g := g) (d := N + 1) (n := n)
      (S := S) (S' := S₂ ⊗[S] S₂)).1
    exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_isPullback_of_isPullback _ _ _ _ (C _ _ _ _ hL k1) (C _ _ _ _ hR k2)
  exact (hEFF hn (hunit S s) S₂ X₁'.toPolarisedAbelianScheme hdesc).2 U.val U'.val _ _ hP1 hP2 hisoS₂
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_iso_of_pt_eq_of_finite_free_transitive
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.iso_of_pt_eq_of_finite_free_transitive
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme)

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : HΘ ⟶ M)
    (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q) (hqπ : q ≫ πM = πΘ)

    (hqfin : IsFinite q) (hqflat : Flat q) (hqet : Etale q) (hqsurj : Function.Surjective q.base)
    (hqloc : ∀ {T : Scheme.{0}} (t₁ t₂ : T ⟶ HΘ), t₁ ≫ q = t₂ ≫ q →
      ∀ p : T, ∃ (γ : Γ) (U : T.Opens), p ∈ U ∧ U.ι ≫ t₂ = U.ι ≫ t₁ ≫ (ρ γ).hom)
    (hquniq : ∀ {T : Scheme.{0}} (t : T ⟶ HΘ) (γ : Γ), Nonempty T → t ≫ (ρ γ).hom = t → γ = 1)
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM)
    (hpt : (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
        (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
        Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
        ∀ (U : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S) (X' : FramedPolarisedAbelianScheme g N n S') (hX' : Θ S' X'),
        PolarisedAbelianScheme.IsPullback φ U.val X'.toPolarisedAbelianScheme →
        (ptΘ S' s' X' hX').1 ≫ q = Spec.map (CommRingCat.ofHom φ) ≫ (pt S s U).1)) :
    ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (U U' : PolarisedAbelianScheme.Satisfying g (N + 1) n Q S), pt S s U = pt S s U' →
      PolarisedAbelianScheme.Satisfying.Iso U U' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_iso_of_pt_eq_of_finite_free_transitive.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_isFineModuli_framed_of_finite_free_transitive_of_three_le
attribute [-instance] PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem solution
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM)
      (q : HΘ ⟶ M) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q),
      (PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n Q M πM pt ∧
        IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
        (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)) ∧

      (q ≫ πM = πΘ ∧ IsFinite q ∧ Flat q ∧ Function.Surjective q.base ∧
        (∀ x x' : HΘ, q.base x = q.base x' ↔ ∃ γ : Γ, (ρ γ).hom.base x = x') ∧
        (∀ V : M.Opens, Function.Injective (q.app V)) ∧
        (∀ V : M.Opens, Set.range (q.app V) =
          {t | ∀ γ : Γ, (ρ γ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq γ]) t = t}) ∧
        (∀ U : HΘ.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : M.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U))  := by
  classical
  haveI : Fintype Γ := Fintype.ofFinite Γ

  have hfree_pt : ∀ (K : Type) [Field K] (x : Spec (CommRingCat.of K) ⟶ HΘ) (γ : Γ), x ≫ (ρ γ).hom = x → γ = 1 := by
    intro K _ x γ hx
    obtain ⟨X, hX, hXx⟩ := hpt_surjective K (x ≫ πΘ) ⟨x, rfl⟩
    refine hfree K (x ≫ πΘ) γ X hX (hpt_injective K (x ≫ πΘ) _ _ (hactΘ K _ γ X hX) hX ?_)
    apply Subtype.ext
    rw [hact_pt K (x ≫ πΘ) γ X hX, hXx]
    exact hx

  have hadm := AlgebraicGeometry.Scheme.exists_isAffineOpen_mem_forall_preimage_eq_of_forall_finset_of_isSeparated πΘ ρ hAF
  obtain ⟨M, q, hq, hqint, hqaff, hqsurj, hqfib, hqinj, hqrange, hqdesc, hquniv⟩ :=
    AlgebraicGeometry.Scheme.exists_quotient_of_finite_of_forall_exists_isAffineOpen_invariant ρ hadm
  obtain ⟨πM, hqπ, -⟩ := hquniv (Spec (CommRingCat.of 𝒪)) πΘ hρ

  obtain ⟨hqfin, hqflat, hqet, hqfp, hqloc, hquniq⟩ := AlgebraicGeometry.Scheme.finite_flat_and_locally_eq_comp_of_free_of_quotient ρ hadm q hq hqaff hqsurj hqfib hqinj hqrange hfree_pt

  obtain ⟨hsepM, hqcM, hfpM, hAFM⟩ := AlgebraicGeometry.Scheme.isSeparated_quasiCompact_locallyOfFinitePresentation_of_quotient_of_finite 𝒪 HΘ M πΘ πM hsep hqc hfp hAF Γ ρ hρ q hq hqπ hqfin hqflat hqfp hqsurj hqfib hqdesc hqloc

  have horbit := AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.framedPt_comp_eq_of_iso_of_finite_free_transitive g N n hn 𝒪 hn' Q property_baseChange hQdesc hyp285 hEFF hBC Θ hΘQ hΘiso hΘbc hΘBC HΘ πΘ ptΘ hpt_iso hpt_pullback hpt_surjective hpt_injective hsep hqc hfp hAF Γ ρ hρ act hactΘ hact_val hact_pt hfree htrans hsurj M πM q hq hqπ
  obtain ⟨pt, hchar, hpt_iso', hpt_pb'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_pt_comp_eq_of_finite_free_transitive g N n hn 𝒪 hn' Q property_baseChange hQdesc hyp285 hEFF hBC Θ hΘQ hΘiso hΘbc hΘBC HΘ πΘ ptΘ hpt_iso hpt_pullback hpt_surjective hpt_injective hsep hqc hfp hAF Γ ρ hρ act hactΘ hact_val hact_pt hfree htrans hsurj M πM q hq hqπ horbit

  have hsurjM := AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_pt_eq_of_finite_free_transitive g N n hn 𝒪 hn' Q property_baseChange hQdesc hyp285 hEFF hBC Θ hΘQ hΘiso hΘbc hΘBC HΘ πΘ ptΘ hpt_iso hpt_pullback hpt_surjective hpt_injective hsep hqc hfp hAF Γ ρ hρ act hactΘ hact_val hact_pt hfree htrans hsurj M πM q hq hqπ hqfin hqflat hqet hqsurj hqloc hquniq pt hchar
  have hinjM := AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.iso_of_pt_eq_of_finite_free_transitive g N n hn 𝒪 hn' Q property_baseChange hQdesc hyp285 hEFF hBC Θ hΘQ hΘiso hΘbc hΘBC HΘ πΘ ptΘ hpt_iso hpt_pullback hpt_surjective hpt_injective hsep hqc hfp hAF Γ ρ hρ act hactΘ hact_val hact_pt hfree htrans hsurj M πM q hq hqπ hqfin hqflat hqet hqsurj hqloc hquniq pt hchar
  exact ⟨M, πM, pt, q, hq, ⟨⟨hpt_iso', hpt_pb', hsurjM, hinjM⟩, hsepM, hqcM, hfpM, hAFM⟩,
    hqπ, hqfin, hqflat, hqsurj, hqfib, hqinj, hqrange, hqdesc⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_isFineModuli_framed_of_finite_free_transitive_of_three_le
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal
attribute [-instance] PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_of_isFineModuli_framed_of_finite_free_transitive_of_three_le
    (g N n : ℕ) (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g (N + 1) n S → Prop)

    (property_baseChange : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ (S S' : Type) [CommRing S] [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g (N + 1) n S) (u' : PolarisedAbelianScheme g (N + 1) n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hyp285 : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
      (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)],
      (∀ (u : ∀ i, PolarisedAbelianScheme g d n (B i)),
      (∀ (i j : Fin k) (C : Type) [CommRing C] [Algebra S C] [IsLocalization.Away (r i * r j) C]
      (ρ₁ : B i →ₐ[S] C) (ρ₂ : B j →ₐ[S] C) (v₁ v₂ : PolarisedAbelianScheme g d n C),
      PolarisedAbelianScheme.IsPullback ρ₁.toRingHom (u i) v₁ →
      PolarisedAbelianScheme.IsPullback ρ₂.toRingHom (u j) v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂) →
      ∃ u₀ : PolarisedAbelianScheme g d n S, ∀ (i : Fin k) (v : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v → PolarisedAbelianScheme.Iso v (u i)) ∧
      (∀ (u₀ u₀' : PolarisedAbelianScheme g d n S),
      (∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') →
      PolarisedAbelianScheme.Iso u₀ u₀'))
    (hEFF : ∀ {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
      (S' : Type) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S S']
      (u' : PolarisedAbelianScheme g d n S')
      (hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S')),
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁ →
      PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂),
      (∃ u : PolarisedAbelianScheme g d n S, ∀ v : PolarisedAbelianScheme g d n S',
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u v → PolarisedAbelianScheme.Iso v u') ∧
      (∀ (u₁ u₂ : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₁ v₁ →
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u₂ v₂ →
      PolarisedAbelianScheme.Iso v₁ v₂ → PolarisedAbelianScheme.Iso u₁ u₂))
    (hBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g (N + 1) n S),
      ∃ u' : PolarisedAbelianScheme g (N + 1) n S', PolarisedAbelianScheme.IsPullback φ u u')
    (Θ : ∀ (S : Type) [CommRing S], FramedPolarisedAbelianScheme g N n S → Prop)
    (hΘQ : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Q S X.toPolarisedAbelianScheme)
    (hΘiso : ∀ (S : Type) [CommRing S] (X X' : FramedPolarisedAbelianScheme g N n S),
      FramedPolarisedAbelianScheme.Iso X X' → Θ S X → Θ S X')
    (hΘbc : ∀ (S S' : Type) [CommRing S] [CommRing S'] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (φ : S →+* S')
      (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' → Θ S X → Θ S' X')
    (hΘBC : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : FramedPolarisedAbelianScheme g N n S),
      ∃ X' : FramedPolarisedAbelianScheme g N n S', FramedPolarisedAbelianScheme.IsPullback φ X X')
    (HΘ : Scheme.{0}) (πΘ : HΘ ⟶ Spec (CommRingCat.of 𝒪))
    (ptΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → SchemeHomOver s πΘ)
    (hpt_iso : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'),
      FramedPolarisedAbelianScheme.Iso X X' → ptΘ S s X hX = ptΘ S s X' hX')
    (hpt_pullback : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪)),
      Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
      ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S') (hX : Θ S X) (hX' : Θ S' X'),
      FramedPolarisedAbelianScheme.IsPullback φ X X' →
      (ptΘ S' s' X' hX').1 = Spec.map (CommRingCat.ofHom φ) ≫ (ptΘ S s X hX).1)
    (hpt_surjective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (x : SchemeHomOver s πΘ),
      ∃ (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X), ptΘ S s X hX = x)
    (hpt_injective : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X) (hX' : Θ S X'), ptΘ S s X hX = ptΘ S s X' hX' →
      FramedPolarisedAbelianScheme.Iso X X')
    (hsep : IsSeparated πΘ) (hqc : QuasiCompact πΘ) (hfp : LocallyOfFinitePresentation πΘ)
    (hAF : ∀ F : Finset HΘ, ∃ U : HΘ.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (Γ : Type) [Group Γ] [Finite Γ] (ρ : Γ →* Aut HΘ) (hρ : ∀ γ : Γ, (ρ γ).hom ≫ πΘ = πΘ)
    (act : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) →
      Γ → FramedPolarisedAbelianScheme g N n S → FramedPolarisedAbelianScheme g N n S)
    (hactΘ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S (act S s γ X))
    (hact_val : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S),
      (act S s γ X).toPolarisedAbelianScheme = X.toPolarisedAbelianScheme)
    (hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (γ : Γ) (X : FramedPolarisedAbelianScheme g N n S) (hX : Θ S X),
      (ptΘ S s (act S s γ X) (hactΘ S s γ X hX)).1 = (ptΘ S s X hX).1 ≫ (ρ γ).hom)

    (hfree : ∀ (S : Type) [CommRing S] [Nontrivial S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)) (γ : Γ)
      (X : FramedPolarisedAbelianScheme g N n S), Θ S X → FramedPolarisedAbelianScheme.Iso (act S s γ X) X → γ = 1)

    (htrans : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (X X' : FramedPolarisedAbelianScheme g N n S), Θ S X → Θ S X' →
      PolarisedAbelianScheme.Iso X.toPolarisedAbelianScheme X'.toPolarisedAbelianScheme →
      ∃ (m : ℕ) (r : Fin m → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ (j : Fin m)
        (Y Y' : FramedPolarisedAbelianScheme g N n (Localization.Away (r j))),
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X Y →
        FramedPolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r j))) X' Y' →
        ∃ γ : Γ, FramedPolarisedAbelianScheme.Iso
          (act (Localization.Away (r j)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r j)))) ≫ s) γ Y) Y')

    (hsurj : ∀ (S : Type) [CommRing S] (_s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
      (u : PolarisedAbelianScheme g (N + 1) n S), Q S u →
      ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'), Module.FaithfullyFlat S S' ∧
        ∃ X' : FramedPolarisedAbelianScheme g N n S', Θ S' X' ∧
          PolarisedAbelianScheme.IsPullback (algebraMap S S') u X'.toPolarisedAbelianScheme) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g (N + 1) n Q S → SchemeHomOver s πM)
      (q : HΘ ⟶ M) (hq : ∀ γ : Γ, (ρ γ).hom ≫ q = q),
      (PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n Q M πM pt ∧
        IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
        (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)) ∧

      (q ≫ πM = πΘ ∧ IsFinite q ∧ Flat q ∧ Function.Surjective q.base ∧
        (∀ x x' : HΘ, q.base x = q.base x' ↔ ∃ γ : Γ, (ρ γ).hom.base x = x') ∧
        (∀ V : M.Opens, Function.Injective (q.app V)) ∧
        (∀ V : M.Opens, Set.range (q.app V) =
          {t | ∀ γ : Γ, (ρ γ).hom.appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, hq γ]) t = t}) ∧
        (∀ U : HΘ.Opens, IsAffineOpen U → (∀ γ : Γ, (ρ γ).hom ⁻¹ᵁ U = U) → ∃ V : M.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ V = U)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_isFineModuli_framed_of_finite_free_transitive_of_three_le.solution
end
