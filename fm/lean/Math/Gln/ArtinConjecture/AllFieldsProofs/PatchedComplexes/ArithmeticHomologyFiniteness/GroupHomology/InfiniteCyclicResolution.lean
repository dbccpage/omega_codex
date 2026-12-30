import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

open Rep Finsupp
namespace InfiniteCyclicFiniteHomology
variable (k : Type) [CommRing k]
abbrev InfiniteCyclicGroup := Multiplicative ℤ
def g0 : InfiniteCyclicGroup := Multiplicative.ofAdd 1

def GeneratorSubId : leftRegular k InfiniteCyclicGroup ⟶ leftRegular k InfiniteCyclicGroup := applyAsHom (leftRegular k InfiniteCyclicGroup) g0 - 𝟙 _
def aug : leftRegular k InfiniteCyclicGroup ⟶ trivial k InfiniteCyclicGroup k := leftRegularHom _ 1

lemma cyclicDifferential_comp_aug : GeneratorSubId k ≫ aug k = 0 := by
  ext x
  simp [GeneratorSubId, aug, sub_hom, applyAsHom]

lemma fix_zero (x : MonoidAlgebra k InfiniteCyclicGroup) (hx : (leftRegular k InfiniteCyclicGroup).ρ g0 x = x) : x = 0 := by
  have step : ∀ h : InfiniteCyclicGroup, x.coeff h = x.coeff (g0⁻¹ * h) := by
    intro h
    have := congrArg (fun y : MonoidAlgebra k InfiniteCyclicGroup => y.coeff h) hx
    simp only [Representation.coeff_ofMulAction, smul_eq_mul] at this
    exact this.symm
  have const : ∀ n : ℤ, x.coeff (Multiplicative.ofAdd n) = x.coeff 1 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [step, ← ih]; congr 1
      apply Multiplicative.toAdd.injective; simp [g0]
    | pred m ih =>
      rw [← ih, step (Multiplicative.ofAdd (-(m:ℤ)))]; congr 1
      apply Multiplicative.toAdd.injective; simp [g0]; ring
  have all : ∀ h : InfiniteCyclicGroup, x.coeff h = x.coeff 1 := fun h => const (Multiplicative.toAdd h)
  by_contra hne
  have h1 : x.coeff 1 ≠ 0 := by
    intro h0
    apply hne
    ext h
    rw [all h, h0]; rfl
  have hs : (x.coeff.support : Set InfiniteCyclicGroup) = Set.univ := by
    ext h; simp [all h, h1]
  have : (Set.univ : Set InfiniteCyclicGroup).Finite := hs ▸ x.coeff.support.finite_toSet
  exact Set.infinite_univ this

lemma cyclicDifferential_apply (x : MonoidAlgebra k InfiniteCyclicGroup) : (GeneratorSubId k).hom x = (leftRegular k InfiniteCyclicGroup).ρ g0 x - x := by
  simp [GeneratorSubId, sub_hom, applyAsHom]

lemma cyclicDifferential_injective : Function.Injective (GeneratorSubId k).hom := by
  intro x y hxy
  have : (leftRegular k InfiniteCyclicGroup).ρ g0 (x - y) = x - y := by
    have h2 : (GeneratorSubId k).hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [cyclicDifferential_apply, sub_eq_zero] at h2
    exact h2
  exact sub_eq_zero.1 (fix_zero k _ this)

lemma single_sub_mem (n : ℤ) (r : k) :
    MonoidAlgebra.single (Multiplicative.ofAdd n) r - MonoidAlgebra.single 1 r ∈ LinearMap.range (GeneratorSubId k).hom.toLinearMap := by
  have key : ∀ h : InfiniteCyclicGroup, (GeneratorSubId k).hom (MonoidAlgebra.single h r) = MonoidAlgebra.single (g0 * h) r - MonoidAlgebra.single h r := by
    intro h
    rw [cyclicDifferential_apply]
    simp
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have e : MonoidAlgebra.single (Multiplicative.ofAdd ((m:ℤ) + 1)) r - MonoidAlgebra.single 1 r =
        (GeneratorSubId k).hom (MonoidAlgebra.single (Multiplicative.ofAdd (m:ℤ)) r) +
          (MonoidAlgebra.single (Multiplicative.ofAdd (m:ℤ)) r - MonoidAlgebra.single 1 r) := by
      rw [key]
      have : g0 * Multiplicative.ofAdd (m:ℤ) = Multiplicative.ofAdd ((m:ℤ) + 1) := by
        apply Multiplicative.toAdd.injective; simp [g0]; ring
      rw [this]; abel
    rw [e]
    exact add_mem ⟨_, rfl⟩ ih
  | pred m ih =>
    have e : MonoidAlgebra.single (Multiplicative.ofAdd (-(m:ℤ) - 1)) r - MonoidAlgebra.single 1 r =
        -(GeneratorSubId k).hom (MonoidAlgebra.single (Multiplicative.ofAdd (-(m:ℤ) - 1)) r) +
          (MonoidAlgebra.single (Multiplicative.ofAdd (-(m:ℤ))) r - MonoidAlgebra.single 1 r) := by
      rw [key]
      have : g0 * Multiplicative.ofAdd (-(m:ℤ) - 1) = Multiplicative.ofAdd (-(m:ℤ)) := by
        apply Multiplicative.toAdd.injective; simp [g0]
      rw [this]; abel
    rw [e]
    exact add_mem (neg_mem ⟨_, rfl⟩) ih

lemma ker_aug_le (x : MonoidAlgebra k InfiniteCyclicGroup) (hx : (aug k).hom x = 0) :
    x ∈ LinearMap.range (GeneratorSubId k).hom.toLinearMap := by
  have hx' : (x.coeff.sum fun _ r => r) = 0 := by
    simpa [aug] using hx
  have : x = x.coeff.sum (fun g r => MonoidAlgebra.single g r - MonoidAlgebra.single 1 r) := by
    ext g
    by_cases hg : g = 1
    · simp_all [sum_apply', MonoidAlgebra.coeff_finsuppSum]
    · simp_all [sum_apply', MonoidAlgebra.coeff_finsuppSum]
  rw [this]
  exact Submodule.finsuppSum_mem _ _ _ _ fun g _ => single_sub_mem k (Multiplicative.toAdd g) (x.coeff g)

lemma down_rel_one_zero : (ComplexShape.down ℕ).Rel 1 0 := rfl

abbrev InfiniteCyclicResolutionComplex : ChainComplex (Rep k InfiniteCyclicGroup) ℕ := HomologicalComplex.double (GeneratorSubId k) down_rel_one_zero

abbrev e0 : (InfiniteCyclicResolutionComplex k).X 1 ≅ leftRegular k InfiniteCyclicGroup := HomologicalComplex.doubleXIso₀ (GeneratorSubId k) down_rel_one_zero
abbrev e1 : (InfiniteCyclicResolutionComplex k).X 0 ≅ leftRegular k InfiniteCyclicGroup := HomologicalComplex.doubleXIso₁ (GeneratorSubId k) down_rel_one_zero (by decide)

lemma cyclicResolution_d_one_zero : (InfiniteCyclicResolutionComplex k).d 1 0 = (e0 k).hom ≫ GeneratorSubId k ≫ (e1 k).inv :=
  HomologicalComplex.double_d _ _ _

def πz : InfiniteCyclicResolutionComplex k ⟶ (ChainComplex.single₀ (Rep k InfiniteCyclicGroup)).obj (trivial k InfiniteCyclicGroup k) :=
  ((InfiniteCyclicResolutionComplex k).toSingle₀Equiv _).symm ⟨(e1 k).hom ≫ aug k, by
    rw [cyclicResolution_d_one_zero]; simp [cyclicDifferential_comp_aug]⟩

lemma cyclicResolution_isZero_of_two_le (n : ℕ) (h : 2 ≤ n) : IsZero ((InfiniteCyclicResolutionComplex k).X n) :=
  HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega)

lemma πz_quasiIso : QuasiIso (πz k) where
  quasiIsoAt m := by
    match m with
    | 0 =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ ((InfiniteCyclicResolutionComplex k).shape _ _ (by simp)) rfl rfl]
      constructor
      · let S' : ShortComplex (Rep k InfiniteCyclicGroup) := ShortComplex.mk (GeneratorSubId k) (aug k) (cyclicDifferential_comp_aug k)
        refine ShortComplex.exact_of_iso (S₁ := S') (ShortComplex.isoMk (e0 k).symm (e1 k).symm (Iso.refl _) ?_ ?_) ?_
        · simp only [S', cyclicResolution_d_one_zero, Iso.symm_hom, HomologicalComplex.shortComplexFunctor'_obj_f]
          exact Iso.inv_hom_id_assoc _ _
        · simp [S', πz, ChainComplex.toSingle₀Equiv]
          exact Iso.inv_hom_id_assoc _ _
        · apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
          rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          ext x
          constructor
          · rintro ⟨y, rfl⟩
            change (aug k).hom ((GeneratorSubId k).hom y) = 0
            have h := Rep.comp_apply (GeneratorSubId k) (aug k) y
            rw [cyclicDifferential_comp_aug] at h
            exact h.symm
          · intro hx
            change (aug k).hom x = 0 at hx
            obtain ⟨y, hy⟩ := ker_aug_le k x hx
            exact ⟨y, hy⟩
      · rw [Rep.epi_iff_surjective]
        intro x
        refine ⟨(e1 k).inv.hom (MonoidAlgebra.single (1 : InfiniteCyclicGroup) (show k from x)), ?_⟩
        simp [πz, ChainComplex.toSingle₀Equiv]
        change (aug k).hom ((e1 k).hom.hom ((e1 k).inv.hom (MonoidAlgebra.single (1 : InfiniteCyclicGroup) (show k from x)))) = x
        rw [show (e1 k).hom.hom ((e1 k).inv.hom (MonoidAlgebra.single (1 : InfiniteCyclicGroup) (show k from x))) = MonoidAlgebra.single (1 : InfiniteCyclicGroup) (show k from x) from
          hom_inv_apply _ _ (e1 k) _]
        simp only [aug]
        simp
        exact (show ∀ r : k, ((MonoidAlgebra.single (1:InfiniteCyclicGroup) r).coeff.sum fun _ r => r) = r from
          fun r => by rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]) (show k from x)
    | 1 =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
      rw [ShortComplex.exact_iff_mono _ ((cyclicResolution_isZero_of_two_le k 2 le_rfl).eq_of_src _ _)]
      simp only [HomologicalComplex.shortComplexFunctor'_obj_g, cyclicResolution_d_one_zero]
      have : Mono (GeneratorSubId k) := (Rep.mono_iff_injective _).2 (cyclicDifferential_injective k)
      have hc : Mono ((e0 k).hom ≫ GeneratorSubId k ≫ (e1 k).inv) := by infer_instance
      exact hc
    | m + 2 =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 3) (m + 2) (m + 1) (by simp) (by simp)]
      exact ShortComplex.exact_of_isZero_X₂ _ (cyclicResolution_isZero_of_two_le k (m + 2) (by omega))

def infiniteCyclicResolution : ProjectiveResolution (trivial k InfiniteCyclicGroup k) where
  complex := InfiniteCyclicResolutionComplex k
  projective n := by
    match n with
    | 0 => exact Projective.of_iso (e1 k).symm (inferInstanceAs (Projective (leftRegular k InfiniteCyclicGroup)))
    | 1 => exact Projective.of_iso (e0 k).symm (inferInstanceAs (Projective (leftRegular k InfiniteCyclicGroup)))
    | n + 2 => exact (cyclicResolution_isZero_of_two_le k (n + 2) (by omega)).projective
  π := πz k
  quasiIso := πz_quasiIso k

lemma coinv_fin {R : Type} [CommRing R] (A : Rep.{0} R InfiniteCyclicGroup) [Module.Finite R A] (B : Rep.{0} R InfiniteCyclicGroup)
    (e : B ≅ leftRegular R InfiniteCyclicGroup) : Module.Finite R (((Rep.coinvariantsTensor R InfiniteCyclicGroup).obj A).obj B) := by
  have e2 : ((Rep.coinvariantsTensor R InfiniteCyclicGroup).obj A).obj B ≅ ModuleCat.of R A :=
    ((Rep.coinvariantsTensor R InfiniteCyclicGroup).obj A).mapIso e ≪≫
      (Representation.coinvariantsTprodLeftRegularLEquiv A.ρ).toModuleIso
  exact Module.Finite.equiv e2.symm.toLinearEquiv

lemma coinv_fin0 {R : Type} [CommRing R] (A : Rep.{0} R InfiniteCyclicGroup) (B : Rep.{0} R InfiniteCyclicGroup)
    (h : IsZero B) : Module.Finite R (((Rep.coinvariantsTensor R InfiniteCyclicGroup).obj A).obj B) := by
  have hz := Functor.map_isZero ((Rep.coinvariantsTensor R InfiniteCyclicGroup).obj A) h
  have : Subsingleton (((Rep.coinvariantsTensor R InfiniteCyclicGroup).obj A).obj B) := ModuleCat.isZero_iff_subsingleton.1 hz
  infer_instance
end InfiniteCyclicFiniteHomology

theorem finHom_multiplicative_int {R : Type} [CommRing R] [IsNoetherianRing R] : FinHom R (Multiplicative ℤ) := by
  intro A hA n
  let P := InfiniteCyclicFiniteHomology.infiniteCyclicResolution R
  have hX : ∀ i, Module.Finite R ((HomologicalComplex.coinvariantsTensorObj A P.complex).X i) := by
    intro i
    match i with
    | 0 => exact InfiniteCyclicFiniteHomology.coinv_fin A _ (InfiniteCyclicFiniteHomology.e1 R)
    | 1 => exact InfiniteCyclicFiniteHomology.coinv_fin A _ (InfiniteCyclicFiniteHomology.e0 R)
    | i + 2 => exact InfiniteCyclicFiniteHomology.coinv_fin0 A _ (InfiniteCyclicFiniteHomology.cyclicResolution_isZero_of_two_le R (i + 2) (by omega))
  have hc : Module.Finite R ((HomologicalComplex.coinvariantsTensorObj A P.complex).cycles n) :=
    Module.Finite.of_injective ((HomologicalComplex.coinvariantsTensorObj A P.complex).iCycles n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have hh : Module.Finite R ((HomologicalComplex.coinvariantsTensorObj A P.complex).homology n) :=
    Module.Finite.of_surjective ((HomologicalComplex.coinvariantsTensorObj A P.complex).homologyπ n).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  exact Module.Finite.equiv (groupHomologyIso A n P).symm.toLinearEquiv

end ArtinAllFieldsProofs.NeatLevelResolution
