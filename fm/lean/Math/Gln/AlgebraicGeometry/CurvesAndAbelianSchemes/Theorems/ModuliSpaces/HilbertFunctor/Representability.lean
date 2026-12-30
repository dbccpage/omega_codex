import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GradedPieceBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Grassmannian.RepresentableProjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GeneratedInOneDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfProjectivePieces
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.MacaulayGrowth.HilbertFunctionPolynomialBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Projective.AffineOpenContainingFiniteSet
section
namespace FermatProofs.S_Module_exists_ideal_forall_projective_and_rankAtStalk_eq_iff

set_option autoImplicit false

open scoped TensorProduct
open TensorProduct

namespace FittingClosed

section Modules

variable {A : Type} [CommRing A]

theorem exists_equiv_prod_ker {Q₁ Q₂ : Type} [AddCommGroup Q₁] [Module A Q₁] [AddCommGroup Q₂] [Module A Q₂]
    [Module.Projective A Q₂] (π : Q₁ →ₗ[A] Q₂) (hπ : Function.Surjective π) :
    ∃ e : Q₁ ≃ₗ[A] Q₂ × LinearMap.ker π, ∀ x, (e x).1 = π x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hs' : ∀ y, π (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  refine ⟨{ toFun := fun x => (π x, ⟨x - s (π x), by simp [hs']⟩)
            invFun := fun yk => s yk.1 + yk.2
            map_add' := fun x y => by ext <;> simp [map_add]; abel
            map_smul' := fun a x => by ext <;> simp [map_smul, smul_sub]
            left_inv := fun x => by simp
            right_inv := fun yk => by
              obtain ⟨y, k, hk⟩ := yk
              have hk' : π k = 0 := hk
              ext <;> simp [hs', hk'] }, fun x => rfl⟩

theorem nontrivial_of_primeSpectrum (q : PrimeSpectrum A) : Nontrivial A :=
  not_subsingleton_iff_nontrivial.mp fun _ => (IsEmpty.false q)

end Modules

section Core

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}

def syz (ε : (Fin r → A) →ₗ[A] M) : Ideal A :=
  ⨆ i : Fin r, (LinearMap.ker ε).map (LinearMap.proj i)

theorem apply_mem_syzygyIdeal (ε : (Fin r → A) →ₗ[A] M) {k : Fin r → A} (hk : ε k = 0) (i : Fin r) :
    k i ∈ syz ε := by
  refine Submodule.mem_iSup_of_mem i ?_
  exact Submodule.mem_map_of_mem (f := LinearMap.proj i) (LinearMap.mem_ker.mpr hk)

theorem syzygyIdeal_le_iff (ε : (Fin r → A) →ₗ[A] M) (J : Ideal A) :
    syz ε ≤ J ↔ ∀ k : Fin r → A, ε k = 0 → ∀ i, k i ∈ J := by
  constructor
  · intro h k hk i
    exact h (apply_mem_syzygyIdeal ε hk i)
  · intro h
    refine iSup_le fun i => ?_
    rintro _ ⟨k, hk, rfl⟩
    exact h k (LinearMap.mem_ker.mp hk) i

variable (C : Type) [CommRing C] [Algebra A C]

theorem piScalarRight_tmul (c : C) (k : Fin r → A) :
    piScalarRight A C C (Fin r) (c ⊗ₜ[A] k) = fun i => algebraMap A C (k i) * c := by
  classical
  rw [piScalarRight_apply, piScalarRightHom_tmul]
  funext i
  rw [Algebra.smul_def]

theorem core_equiv (ε : (Fin r → A) →ₗ[A] M) (hε : Function.Surjective ε)
    (h : ∀ a ∈ syz ε, algebraMap A C a = 0) :
    ∃ e : (C ⊗[A] M) ≃ₗ[C] (Fin r → C),
      ∀ k : Fin r → A, e ((1 : C) ⊗ₜ[A] ε k) = fun i => algebraMap A C (k i) := by
  classical
  set g : C ⊗[A] (Fin r → A) →ₗ[C] C ⊗[A] M := ε.baseChange C with hg
  have hgs : Function.Surjective g := by
    rw [hg, LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective C hε

  have hex : Function.Exact ((LinearMap.ker ε).subtype.lTensor C) (ε.lTensor C) :=
    lTensor_exact C (LinearMap.exact_subtype_ker_map ε) hε
  have hzero : (LinearMap.ker ε).subtype.lTensor C = 0 := by
    apply TensorProduct.ext'
    intro c k
    rw [LinearMap.lTensor_tmul, LinearMap.zero_apply]
    apply (piScalarRight A C C (Fin r)).injective
    rw [map_zero, piScalarRight_tmul]
    funext i
    rw [Pi.zero_apply, Submodule.subtype_apply, h _ (apply_mem_syzygyIdeal ε (LinearMap.mem_ker.mp k.2) i), zero_mul]
  have hgi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : (ε.lTensor C) x = 0 := by
      rw [← LinearMap.baseChange_eq_ltensor]; exact hx
    obtain ⟨y, hy⟩ := (hex x).mp hx'
    rw [← hy, hzero, LinearMap.zero_apply]
  let E : C ⊗[A] (Fin r → A) ≃ₗ[C] C ⊗[A] M := LinearEquiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨E.symm ≪≫ₗ piScalarRight A C C (Fin r), fun k => ?_⟩
  have hk : E ((1 : C) ⊗ₜ[A] k) = (1 : C) ⊗ₜ[A] ε k := by
    change g ((1 : C) ⊗ₜ[A] k) = _
    rw [hg, LinearMap.baseChange_tmul]
  rw [LinearEquiv.trans_apply, ← hk, LinearEquiv.symm_apply_apply, piScalarRight_tmul]
  funext i
  rw [mul_one]

theorem core_vanish (ε : (Fin r → A) →ₗ[A] M) (hε : Function.Surjective ε)
    [Module.Projective C (C ⊗[A] M)] (hrank : ∀ q : PrimeSpectrum C, Module.rankAtStalk (C ⊗[A] M) q = r) :
    ∀ a ∈ syz ε, algebraMap A C a = 0 := by
  classical
  change syz ε ≤ RingHom.ker (algebraMap A C)
  rw [syzygyIdeal_le_iff]
  intro k hk i
  rw [RingHom.mem_ker]
  rcases subsingleton_or_nontrivial C with hC | hC
  · exact Subsingleton.elim _ _
  set g : C ⊗[A] (Fin r → A) →ₗ[C] C ⊗[A] M := ε.baseChange C with hg
  have hgs : Function.Surjective g := by
    rw [hg, LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective C hε
  haveI : Module.Finite A M := Module.Finite.of_surjective ε hε
  haveI : Module.Finite C (C ⊗[A] M) := Module.Finite.base_change A C M
  haveI : Module.Finite C (C ⊗[A] (Fin r → A)) := Module.Finite.base_change A C _
  obtain ⟨E, hE⟩ := exists_equiv_prod_ker g hgs

  haveI : Module.Finite C (LinearMap.ker g) :=
    Module.Finite.of_surjective ((LinearMap.snd C _ _).comp E.toLinearMap) fun x => ⟨E.symm (0, x), by simp⟩
  haveI : Module.Projective C (LinearMap.ker g) :=
    Module.Projective.of_split (E.symm.toLinearMap.comp (LinearMap.inr C _ _))
      ((LinearMap.snd C _ _).comp E.toLinearMap) (by ext x; simp)
  haveI : Module.Flat C (LinearMap.ker g) := Module.Flat.of_projective
  haveI : Module.Flat C (C ⊗[A] M) := Module.Flat.of_projective
  have hrk : Module.rankAtStalk (R := C) (LinearMap.ker g) = 0 := by
    funext q
    have h1 := congrFun (Module.rankAtStalk_eq_of_equiv (M := C ⊗[A] (Fin r → A))
      (N := C ⊗[A] M × LinearMap.ker g) E) q
    rw [Module.rankAtStalk_prod, Pi.add_apply, hrank q,
      Module.rankAtStalk_eq_of_equiv (piScalarRight A C C (Fin r)), Module.rankAtStalk_eq_finrank_of_free,
      Module.finrank_fin_fun] at h1
    simp only [Pi.natCast_apply, Nat.cast_id] at h1
    simp only [Pi.zero_apply]
    omega
  have hsub : Subsingleton (LinearMap.ker g) := Module.rankAtStalk_eq_zero_iff_subsingleton.mp hrk
  have hmem : (1 : C) ⊗ₜ[A] k ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, hg, LinearMap.baseChange_tmul, hk, tmul_zero]
  have h0 : (1 : C) ⊗ₜ[A] k = 0 :=
    congrArg (fun x : LinearMap.ker g => (x : C ⊗[A] (Fin r → A))) (Subsingleton.elim (⟨_, hmem⟩ : LinearMap.ker g) 0)
  have h1 : (fun j => algebraMap A C (k j) * 1) = 0 := by
    rw [← piScalarRight_tmul, h0, map_zero]
  have := congrFun h1 i
  simpa using this

end Core

section Chart

noncomputable def pres (A : Type) [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}
    (A' : Type) [CommRing A'] [Algebra A A'] (m : Fin r → M) : (Fin r → A') →ₗ[A'] A' ⊗[A] M :=
  Fintype.linearCombination A' fun i => (1 : A') ⊗ₜ[A] m i

noncomputable def chartIdeal (A : Type) [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}
    (A' : Type) [CommRing A'] [Algebra A A'] (m : Fin r → M) : Ideal A' :=
  syz (pres A A' m)

def IsChart (A : Type) [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}
    (A' : Type) [CommRing A'] [Algebra A A'] (m : Fin r → M) : Prop :=
  Submodule.span A' (Set.range fun i => (1 : A') ⊗ₜ[A] m i) = ⊤

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}

theorem pres_surjective {A' : Type} [CommRing A'] [Algebra A A'] {m : Fin r → M} (hm : IsChart A A' m) :
    Function.Surjective (pres A A' m) := by
  rw [← LinearMap.range_eq_top, pres, Fintype.range_linearCombination]
  exact hm

theorem chart_equiv {A' : Type} [CommRing A'] [Algebra A A'] {m : Fin r → M}
    (C : Type) [CommRing C] [Algebra A C] [Algebra A' C] [IsScalarTower A A' C]
    (hm : IsChart A A' m) (h : ∀ a ∈ chartIdeal A A' m, algebraMap A' C a = 0) :
    Nonempty ((C ⊗[A] M) ≃ₗ[C] (Fin r → C)) := by
  obtain ⟨e, -⟩ := core_equiv C (pres A A' m) (pres_surjective hm) h
  exact ⟨(AlgebraTensorModule.cancelBaseChange A A' C C M).symm ≪≫ₗ e⟩

theorem chart_vanish {A' : Type} [CommRing A'] [Algebra A A'] {m : Fin r → M}
    (C : Type) [CommRing C] [Algebra A C] [Algebra A' C] [IsScalarTower A A' C]
    (hm : IsChart A A' m) [Module.Projective C (C ⊗[A] M)]
    (hrank : ∀ q : PrimeSpectrum C, Module.rankAtStalk (C ⊗[A] M) q = r) :
    ∀ a ∈ chartIdeal A A' m, algebraMap A' C a = 0 := by
  let e := AlgebraTensorModule.cancelBaseChange A A' C C M
  haveI : Module.Projective C (C ⊗[A'] (A' ⊗[A] M)) := Module.Projective.of_equiv e.symm
  have hrank' : ∀ q : PrimeSpectrum C, Module.rankAtStalk (C ⊗[A'] (A' ⊗[A] M)) q = r := fun q => by
    rw [Module.rankAtStalk_eq_of_equiv e]; exact hrank q
  exact core_vanish C (pres A A' m) (pres_surjective hm) hrank'

end Chart

section LocalGen

variable (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ)

omit [Module.Finite A M] in

theorem span_one_tmul_eq_top (L : Type) [CommRing L] [Algebra A L] :
    Submodule.span L (Set.range fun x : M => (1 : L) ⊗ₜ[A] x) = ⊤ := by
  have h := Submodule.baseChange_top (R := A) (M := M) L
  rw [Submodule.baseChange_eq_span, Submodule.map_top, LinearMap.coe_range] at h
  exact h

theorem exists_chart (p : PrimeSpectrum A)
    (hr : Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] M) ≤ r) :
    ∃ f : A, f ∉ p.asIdeal ∧ ∃ m : Fin r → M, IsChart A (Localization.Away f) m := by
  classical
  let κ := p.asIdeal.ResidueField

  let S : Set (κ ⊗[A] M) := Set.range fun x : M => (1 : κ) ⊗ₜ[A] x
  have hS : Submodule.span κ S = ⊤ := span_one_tmul_eq_top A M κ
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent κ S
  rw [hS] at hbspan
  have hbfin : b.Finite := hbli.set_finite_of_isNoetherian
  obtain ⟨n, ι, hι⟩ := hbfin.fin_embedding
  haveI : Fintype b := hbfin.fintype
  have hn : n ≤ r := by
    have h1 : Fintype.card b ≤ Module.finrank κ (κ ⊗[A] M) := hbli.fintype_card_le_finrank
    have h2 : Fintype.card (Fin n) = Fintype.card b := by
      refine Fintype.card_congr (Equiv.ofBijective (fun i => ⟨ι i, hι ▸ Set.mem_range_self i⟩) ⟨?_, ?_⟩)
      · intro i j hij
        exact ι.injective (congrArg Subtype.val hij)
      · rintro ⟨y, hy⟩
        rw [← hι] at hy
        obtain ⟨i, rfl⟩ := hy
        exact ⟨i, rfl⟩
    rw [Fintype.card_fin] at h2
    have hr' : Module.finrank κ (κ ⊗[A] M) ≤ r := hr
    omega
  have hιS : ∀ i : Fin n, ∃ x : M, (1 : κ) ⊗ₜ[A] x = ι i := fun i => by
    have : ι i ∈ b := hι ▸ Set.mem_range_self i
    exact hbS this
  choose x hx using hιS
  let m : Fin r → M := fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else 0
  have hxm : ∀ i : Fin n, x i ∈ Set.range m := fun i => by
    refine ⟨⟨i, lt_of_lt_of_le i.2 hn⟩, ?_⟩
    simp [m]

  let N : Submodule A M := Submodule.span A (Set.range m)
  let Q := M ⧸ N
  have hzero : (N.mkQ).baseChange κ = 0 := by
    refine LinearMap.ext_on hbspan ?_
    intro y hy
    rw [← hι] at hy
    obtain ⟨i, rfl⟩ := hy
    rw [← hx i, LinearMap.baseChange_tmul, LinearMap.zero_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span (hxm i)), tmul_zero]
  have hsub : Subsingleton (κ ⊗[A] Q) := by
    refine ⟨fun y z => ?_⟩
    have hsurj : Function.Surjective ((N.mkQ).baseChange κ) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective κ (Submodule.mkQ_surjective N)
    obtain ⟨y', rfl⟩ := hsurj y
    obtain ⟨z', rfl⟩ := hsurj z
    rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]
  have hp : p ∉ Module.support A Q := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact hsub
  rw [Module.mem_support_iff_of_finite, SetLike.not_le_iff_exists] at hp
  obtain ⟨f, hfann, hfp⟩ := hp
  refine ⟨f, hfp, m, ?_⟩

  let L := Localization.Away f
  let T : Submodule L (L ⊗[A] M) := Submodule.span L (Set.range fun i => (1 : L) ⊗ₜ[A] m i)
  have hT : ∀ y : M, (1 : L) ⊗ₜ[A] y ∈ T := fun y => by
    have hfy : f • y ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp hfann _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hfy
    have hmem : (1 : L) ⊗ₜ[A] (f • y) ∈ T := by
      rw [← hc, tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [tmul_smul, ← algebraMap_smul L (c i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have hunit : IsUnit (algebraMap A L f) := IsLocalization.Away.algebraMap_isUnit f
    obtain ⟨l, hl⟩ := hunit.exists_left_inv
    have h1 : (1 : L) ⊗ₜ[A] y = l • (algebraMap A L f • ((1 : L) ⊗ₜ[A] y)) := by
      rw [← mul_smul, hl, one_smul]
    rw [h1]
    refine Submodule.smul_mem _ _ ?_
    rw [algebraMap_smul, ← tmul_smul]
    exact hmem
  change T = ⊤
  rw [eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul c y =>
    have : c ⊗ₜ[A] y = c • ((1 : L) ⊗ₜ[A] y) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (hT y)
  | add y z hy hz => exact Submodule.add_mem _ hy hz

end LocalGen

section Compat

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {r : ℕ}

theorem compat (g g' : A) (m m' : Fin r → M) (hm : IsChart A (Localization.Away g) m)
    (hm' : IsChart A (Localization.Away g') m') (a : A)
    (ha : algebraMap A (Localization.Away g) a ∈ chartIdeal A (Localization.Away g) m) :
    ∃ N : ℕ, algebraMap A (Localization.Away g') (a * g ^ N) ∈ chartIdeal A (Localization.Away g') m' := by
  classical
  let A' := Localization.Away g'
  let I' : Ideal A' := chartIdeal A A' m'
  let Q := A' ⧸ I'
  let gbar : Q := Ideal.Quotient.mk I' (algebraMap A A' g)
  let C := Localization.Away gbar

  have hI' : ∀ x ∈ I', algebraMap A' C x = 0 := fun x hx => by
    rw [IsScalarTower.algebraMap_apply A' Q C, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  obtain ⟨e⟩ := chart_equiv C hm' hI'
  haveI : Module.Projective C (C ⊗[A] M) := Module.Projective.of_equiv e.symm
  have hrank : ∀ q : PrimeSpectrum C, Module.rankAtStalk (C ⊗[A] M) q = r := fun q => by
    haveI := nontrivial_of_primeSpectrum q
    rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_eq_finrank_of_free, Module.finrank_fin_fun]
    rfl

  have hgC : algebraMap A C g = algebraMap Q C gbar := by
    rw [IsScalarTower.algebraMap_apply A A' C, IsScalarTower.algebraMap_apply A' Q C, Ideal.Quotient.algebraMap_eq]
  have hunit : IsUnit (algebraMap A C g) := by
    rw [hgC]; exact IsLocalization.Away.algebraMap_isUnit gbar
  letI : Algebra (Localization.Away g) C := (IsLocalization.Away.lift g hunit).toAlgebra
  haveI : IsScalarTower A (Localization.Away g) C :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq g hunit x).symm
  have hvan := chart_vanish C hm hrank _ ha
  rw [← IsScalarTower.algebraMap_apply A (Localization.Away g) C, IsScalarTower.algebraMap_apply A A' C,
    IsScalarTower.algebraMap_apply A' Q C, IsLocalization.map_eq_zero_iff (Submonoid.powers gbar) C] at hvan
  obtain ⟨⟨s, N, hs⟩, hN⟩ := hvan
  refine ⟨N, ?_⟩
  change algebraMap A A' (a * g ^ N) ∈ I'
  have hgQ : algebraMap A Q g = gbar := by
    rw [IsScalarTower.algebraMap_apply A A' Q, Ideal.Quotient.algebraMap_eq]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply A A' Q,
    map_mul, map_pow, hgQ, IsScalarTower.algebraMap_apply A A' Q a, mul_comm]
  have hs' : gbar ^ N = s := hs
  rw [hs']
  exact hN

end Compat

section Glue

variable (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ)

theorem main
    (hr : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] M) ≤ r) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (B ⊗[A] M) ∧ ∀ q : PrimeSpectrum B, Module.rankAtStalk (B ⊗[A] M) q = r) ↔
        ∀ a ∈ 𝔞, algebraMap A B a = 0 := by
  classical

  choose f hf m hm using fun p : PrimeSpectrum A => exists_chart A M r p (hr p)
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra h
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ h
    exact hf ⟨𝔪, h𝔪.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s, hs, hstop⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  have hcov : ∀ g ∈ (s : Set A), ∃ mg : Fin r → M, IsChart A (Localization.Away g) mg := fun g hg => by
    obtain ⟨p, rfl⟩ := hs hg
    exact ⟨m p, hm p⟩
  choose! mg hmg using hcov

  let 𝔞g : ∀ g : A, Ideal (Localization.Away g) := fun g => chartIdeal A (Localization.Away g) (mg g)
  let 𝔞 : Ideal A := ⨅ g ∈ s, (𝔞g g).comap (algebraMap A (Localization.Away g))
  have mem𝔞 : ∀ a : A, a ∈ 𝔞 ↔ ∀ g ∈ s, algebraMap A (Localization.Away g) a ∈ 𝔞g g := fun a => by
    simp only [𝔞, Submodule.mem_iInf, Ideal.mem_comap]
  refine ⟨𝔞, fun B _ _ => ?_⟩

  have comp_eq_chart : ∀ J : Ideal B, J ≠ ⊤ → ∃ g ∈ s, algebraMap A B g ∉ J := fun J hJ => by
    by_contra! h
    apply hJ
    rw [eq_top_iff, ← Ideal.map_top (algebraMap A B), ← hstop, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact h g hg

  have hfree : (∀ a ∈ 𝔞, algebraMap A B a = 0) → ∀ (C : Type) [CommRing C] [Algebra A C] [Algebra B C]
      [IsScalarTower A B C], ∀ g ∈ s, IsUnit (algebraMap A C g) → Nonempty ((C ⊗[A] M) ≃ₗ[C] (Fin r → C)) := by
    intro hvan C _ _ _ _ g hg hunit
    letI : Algebra (Localization.Away g) C := (IsLocalization.Away.lift g hunit).toAlgebra
    haveI : IsScalarTower A (Localization.Away g) C :=
      IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq g hunit x).symm
    refine chart_equiv C (hmg g hg) fun x hx => ?_
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
    obtain ⟨t, k, rfl⟩ := t
    have hspec := IsLocalization.mk'_spec (Localization.Away g) a (⟨g ^ k, k, rfl⟩ : Submonoid.powers g)
    have ha : algebraMap A (Localization.Away g) a ∈ 𝔞g g := by
      rw [← hspec]; exact Ideal.mul_mem_right _ _ hx

    have hN : ∀ g' ∈ (s : Set A), ∃ N : ℕ, ∀ n, N ≤ n →
        algebraMap A (Localization.Away g') (a * g ^ n) ∈ 𝔞g g' := fun g' hg' => by
      obtain ⟨N, hN⟩ := compat g g' (mg g) (mg g') (hmg g hg) (hmg g' hg') a ha
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, ← mul_assoc, map_mul]
      exact Ideal.mul_mem_right _ _ hN
    choose! N hN using hN
    have hmem : a * g ^ (s.sup N) ∈ 𝔞 := by
      rw [mem𝔞]
      intro g' hg'
      exact hN g' hg' _ (Finset.le_sup hg')
    have h0 : algebraMap A C a = 0 := by
      have := congrArg (algebraMap B C) (hvan _ hmem)
      rw [← IsScalarTower.algebraMap_apply, map_zero, map_mul, map_pow] at this
      exact (IsUnit.mul_left_eq_zero (hunit.pow _)).mp this
    have hspecC := congrArg (algebraMap (Localization.Away g) C) hspec
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, h0, map_pow] at hspecC
    exact (IsUnit.mul_left_eq_zero (hunit.pow _)).mp hspecC
  constructor
  ·
    rintro ⟨hproj, hrank⟩ a ha
    haveI := hproj
    haveI : Module.Finite B (B ⊗[A] M) := Module.Finite.base_change A B M
    apply eq_zero_of_localization
    intro J hJ
    obtain ⟨g, hg, hgJ⟩ := comp_eq_chart J hJ.ne_top
    let C := Localization.AtPrime J
    have hunit : IsUnit (algebraMap A C g) := by
      rw [IsScalarTower.algebraMap_apply A B C]
      exact IsLocalization.map_units C (⟨algebraMap A B g, hgJ⟩ : J.primeCompl)
    letI : Algebra (Localization.Away g) C := (IsLocalization.Away.lift g hunit).toAlgebra
    haveI : IsScalarTower A (Localization.Away g) C :=
      IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq g hunit x).symm
    let e : C ⊗[B] (B ⊗[A] M) ≃ₗ[C] C ⊗[A] M := AlgebraTensorModule.cancelBaseChange A B C C M
    haveI : Module.Projective C (C ⊗[A] M) := Module.Projective.of_equiv e
    have hrankC : ∀ q : PrimeSpectrum C, Module.rankAtStalk (C ⊗[A] M) q = r := fun q => by
      rw [← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_baseChange, hrank]
    have := chart_vanish C (hmg g hg) hrankC _ ((mem𝔞 a).mp ha g hg)
    rwa [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B C] at this
  ·
    intro hvan
    have hfree := hfree hvan
    let Nmod := B ⊗[A] M

    have hstopB : Ideal.span ((algebraMap A B) '' (s : Set A)) = ⊤ := by
      rw [← Ideal.map_span, hstop, Ideal.map_top]
    haveI : Module.FinitePresentation B Nmod := by
      refine Module.FinitePresentation.of_localizationSpan _ hstopB ?_
      rintro ⟨_, g, hg, rfl⟩
      let C := Localization.Away (algebraMap A B g)
      have hunit : IsUnit (algebraMap A C g) := by
        rw [IsScalarTower.algebraMap_apply A B C]
        exact IsLocalization.Away.algebraMap_isUnit _
      obtain ⟨e⟩ := hfree C g hg hunit
      let e' : LocalizedModule.Away (algebraMap A B g) Nmod ≃ₗ[C] (Fin r → C) :=
        LocalizedModule.equivTensorProduct (Submonoid.powers (algebraMap A B g)) Nmod ≪≫ₗ
          AlgebraTensorModule.cancelBaseChange A B C C M ≪≫ₗ e
      exact Module.FinitePresentation.of_equiv e'.symm
    refine ⟨?_, fun q => ?_⟩
    · refine Module.projective_of_localization_maximal fun J hJ => ?_
      obtain ⟨g, hg, hgJ⟩ := comp_eq_chart J hJ.ne_top
      let C := Localization.AtPrime J
      have hunit : IsUnit (algebraMap A C g) := by
        rw [IsScalarTower.algebraMap_apply A B C]
        exact IsLocalization.map_units C (⟨algebraMap A B g, hgJ⟩ : J.primeCompl)
      obtain ⟨e⟩ := hfree C g hg hunit
      let e' : LocalizedModule J.primeCompl Nmod ≃ₗ[C] (Fin r → C) :=
        LocalizedModule.equivTensorProduct J.primeCompl Nmod ≪≫ₗ
          AlgebraTensorModule.cancelBaseChange A B C C M ≪≫ₗ e
      exact Module.Projective.of_equiv e'.symm
    · rw [Module.rankAtStalk_eq_finrank_tensorProduct]
      obtain ⟨g, hg, hgJ⟩ := comp_eq_chart q.asIdeal q.2.ne_top
      let C := Localization.AtPrime q.asIdeal
      have hunit : IsUnit (algebraMap A C g) := by
        rw [IsScalarTower.algebraMap_apply A B C]
        exact IsLocalization.map_units C (⟨algebraMap A B g, hgJ⟩ : q.asIdeal.primeCompl)
      obtain ⟨e⟩ := hfree C g hg hunit
      rw [(AlgebraTensorModule.cancelBaseChange A B C C M ≪≫ₗ e).finrank_eq, Module.finrank_fin_fun]

end Glue

end FittingClosed

theorem solution
    (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ)
    (hr : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] M) ≤ r) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (B ⊗[A] M) ∧ ∀ q : PrimeSpectrum B, Module.rankAtStalk (B ⊗[A] M) q = r) ↔
        ∀ a ∈ 𝔞, algebraMap A B a = 0 :=
  FittingClosed.main A M r hr
end S_Module_exists_ideal_forall_projective_and_rankAtStalk_eq_iff
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

theorem Module.exists_ideal_forall_projective_and_rankAtStalk_eq_iff
    (A : Type) [CommRing A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] (r : ℕ)
    (hr : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] M) ≤ r) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (B ⊗[A] M) ∧ ∀ q : PrimeSpectrum B, Module.rankAtStalk (B ⊗[A] M) q = r) ↔
        ∀ a ∈ 𝔞, algebraMap A B a = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_Module_exists_ideal_forall_projective_and_rankAtStalk_eq_iff.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_ideal_forall_projective_piece_succ_iff

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HilbertHomogeneousPieces

variable {n : ℕ}

theorem finite_homogeneousSubmodule (R : Type) [CommRing R] (d : ℕ) :
    Module.Finite R ↥(homogeneousSubmodule (Fin (n + 1)) R d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R {x : Fin (n + 1) →₀ ℕ | x.degree = d})

theorem finite_piece (R : Type) [CommRing R] (J : Ideal (MvPolynomial (Fin (n + 1)) R)) (d : ℕ) :
    Module.Finite R (piece J d) := by
  haveI := finite_homogeneousSubmodule (n := n) R d
  exact Module.Finite.quotient R _

theorem span_homogeneous (A : Type) [CommRing A] (s : Set (MvPolynomial (Fin (n + 1)) A)) (m : ℕ)
    (hs : ∀ p ∈ s, p.IsHomogeneous m) :
    ∀ p ∈ Ideal.span s, ∀ d : ℕ, homogeneousComponent d p ∈ Ideal.span s := by
  intro p hp d
  have H := Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) A) s (fun x hx => ⟨m, hs x hx⟩)
  have := H d hp
  rwa [show (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) p d : MvPolynomial (Fin (n + 1)) A) =
      homogeneousComponent d p from MvPolynomial.decomposition.decompose'_apply p d] at this

end HilbertHomogeneousPieces

open HilbertHomogeneousPieces in
theorem solution
    (n m q r : ℕ)
    (hmax : ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s) →
      Module.finrank K (piece J m) = q → Module.finrank K (piece J (m + 1)) ≤ r)
    (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ I = Ideal.span s)
    (hproj : Module.Projective A (piece I m))
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I m) p = q) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) ∧
        ∀ 𝔮 : PrimeSpectrum B,
          Module.rankAtStalk (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) 𝔮 = r) ↔
      ∀ a ∈ 𝔞, algebraMap A B a = 0 := by
  obtain ⟨s, hs, rfl⟩ := hI
  have hIhom := span_homogeneous A s m hs
  haveI : Module.Finite A (piece (Ideal.span s) m) := finite_piece A _ m
  haveI : Module.Finite A (piece (Ideal.span s) (m + 1)) := finite_piece A _ (m + 1)
  haveI := hproj

  have exists_place_above₆ : ∀ 𝔭 : PrimeSpectrum A,
      Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[A] piece (Ideal.span s) (m + 1)) ≤ r := by
    intro 𝔭
    obtain ⟨-, exists_opens_agree_mem⟩ := AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map
      n A 𝔭.asIdeal.ResidueField (Ideal.span s) hIhom
    obtain ⟨e₁, -⟩ := exists_opens_agree_mem (m + 1)
    obtain ⟨e₀, -⟩ := exists_opens_agree_mem m
    rw [e₁.finrank_eq]
    refine hmax 𝔭.asIdeal.ResidueField _ ⟨MvPolynomial.map (algebraMap A 𝔭.asIdeal.ResidueField) '' s, ?_,
      Ideal.map_span _ _⟩ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (hs p hp).map _
    · rw [← e₀.finrank_eq, ← hrank 𝔭, Module.rankAtStalk_eq]
  obtain ⟨𝔞, h𝔞⟩ :=
    Module.exists_ideal_forall_projective_and_rankAtStalk_eq_iff A (piece (Ideal.span s) (m + 1)) r exists_place_above₆
  refine ⟨𝔞, fun B _ _ => ?_⟩
  obtain ⟨-, hpieceB⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_linearEquiv_baseChange_piece_map n A B (Ideal.span s) hIhom
  obtain ⟨eB, -⟩ := hpieceB (m + 1)
  rw [← h𝔞 B]
  have hrk := Module.rankAtStalk_eq_of_equiv eB
  constructor
  · rintro ⟨hP, hR⟩
    haveI := hP
    exact ⟨Module.Projective.of_equiv eB.symm, fun 𝔮 => by rw [congrFun hrk 𝔮, hR 𝔮]⟩
  · rintro ⟨hP, hR⟩
    haveI := hP
    exact ⟨Module.Projective.of_equiv eB, fun 𝔮 => by rw [← congrFun hrk 𝔮, hR 𝔮]⟩
end S_AlgebraicGeometry_HilbertFunctor_exists_ideal_forall_projective_piece_succ_iff
end FermatProofs
end
section

set_option autoImplicit false

open MvPolynomial AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

theorem AlgebraicGeometry.HilbertFunctor.exists_ideal_forall_projective_piece_succ_iff
    (n m q r : ℕ)
    (hmax : ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous m) ∧ J = Ideal.span s) →
      Module.finrank K (piece J m) = q → Module.finrank K (piece J (m + 1)) ≤ r)
    (A : Type) [CommRing A] (I : Ideal (MvPolynomial (Fin (n + 1)) A))
    (hI : ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ I = Ideal.span s)
    (hproj : Module.Projective A (piece I m))
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (piece I m) p = q) :
    ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra A B],
      (Module.Projective B (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) ∧
        ∀ 𝔮 : PrimeSpectrum B,
          Module.rankAtStalk (piece (I.map (MvPolynomial.map (algebraMap A B))) (m + 1)) 𝔮 = r) ↔
      ∀ a ∈ 𝔞, algebraMap A B a = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_ideal_forall_projective_piece_succ_iff.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_exists_isClosedImmersion_represents_of_forall_exists_ideal

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite

namespace ClosedRep

universe u

section Generalities

theorem section_eq_zero_of_cover {Y : Scheme.{0}} {V : Y.Opens} (s : Γ(Y, V)) {ι : Type} (U : ι → Y.Opens)
    (hU : ∀ i, U i ≤ V) (hcov : V ≤ ⨆ i, U i)
    (h : ∀ i, (Y.presheaf.map (homOfLE (hU i)).op).hom s = 0) : s = 0 := by
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf U V (fun i => homOfLE (hU i)) hcov s 0 fun i => ?_
  rw [map_zero]
  exact h i

variable {R : Type} [CommRing R]

theorem algebraMap_comm_of_Spec {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (ψ : A →+* B)
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) (r : R) :
    ψ (algebraMap R A r) = algebraMap R B r := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
  have := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  simp only [CommRingCat.hom_ofHom] at this
  exact RingHom.congr_fun this r

def algHomOfSpec {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (ψ : A →+* B)
    (h : Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) : A →ₐ[R] B :=
  { ψ with commutes' := fun r => algebraMap_comm_of_Spec ψ h r }

@[scoped simp] theorem algHomOfSpec_toRingHom {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (ψ : A →+* B) (h) : (algHomOfSpec (R := R) ψ h).toRingHom = ψ := rfl

theorem algHomOfSpec_apply {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (ψ : A →+* B) (h) (x : A) : algHomOfSpec (R := R) ψ h x = ψ x := rfl

end Generalities

section Setting

variable {R : Type} [CommRing R]
  (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
  (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B], (A →ₐ[R] B) → F A → F B)
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R))
  (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
    F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
  (W : ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)

def PtNatural : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A),
    (pt B (Fmap A B φ s)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).1

def Closed : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), ∃ 𝔞 : Ideal A,
    ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B), W B (Fmap A B φ s) ↔ ∀ a ∈ 𝔞, φ a = 0

variable {F Fmap p pt W}

theorem Fmap_id (hn : PtNatural F Fmap p pt) (A : Type) [CommRing A] [Algebra R A] (s : F A) :
    Fmap A A (AlgHom.id R A) s = s := by
  apply (pt A).injective
  apply Subtype.ext
  rw [hn]
  change Spec.map (CommRingCat.ofHom (RingHom.id A)) ≫ _ = _
  rw [CommRingCat.ofHom_id]
  erw [Spec.map_id]
  exact Category.id_comp _

theorem Fmap_comp (hn : PtNatural F Fmap p pt) (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) (s : F A) :
    Fmap B C ψ (Fmap A B φ s) = Fmap A C (ψ.comp φ) s := by
  apply (pt C).injective
  apply Subtype.ext
  rw [hn, hn, hn, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem eq_of_pt_eq (A : Type) [CommRing A] [Algebra R A] (s t : F A) (h : (pt A s).1 = (pt A t).1) : s = t :=
  (pt A).injective (Subtype.ext h)

noncomputable def cl (hc : Closed F Fmap W) (A : Type) [CommRing A] [Algebra R A] (s : F A) : Ideal A :=
  (hc A s).choose

theorem cl_spec (hc : Closed F Fmap W) (A : Type) [CommRing A] [Algebra R A] (s : F A)
    (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) :
    W B (Fmap A B φ s) ↔ ∀ a ∈ cl hc A s, φ a = 0 :=
  (hc A s).choose_spec B φ

theorem ideal_unique (A : Type) [CommRing A] [Algebra R A] (𝔞 𝔟 : Ideal A)
    (P : ∀ (B : Type) [CommRing B] [Algebra R B], (A →ₐ[R] B) → Prop)
    (h𝔞 : ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B), P B φ ↔ ∀ a ∈ 𝔞, φ a = 0)
    (h𝔟 : ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B), P B φ ↔ ∀ a ∈ 𝔟, φ a = 0) :
    𝔞 = 𝔟 := by
  have key : ∀ (𝔞 𝔟 : Ideal A),
      (∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B), P B φ ↔ ∀ a ∈ 𝔞, φ a = 0) →
      (∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B), P B φ ↔ ∀ a ∈ 𝔟, φ a = 0) → 𝔞 ≤ 𝔟 := by
    intro 𝔞 𝔟 h𝔞 h𝔟 a ha
    have h1 : ∀ b ∈ 𝔟, Ideal.Quotient.mkₐ R 𝔟 b = 0 := fun b hb =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr hb
    have h2 := ((h𝔞 (A ⧸ 𝔟) (Ideal.Quotient.mkₐ R 𝔟)).mp ((h𝔟 (A ⧸ 𝔟) (Ideal.Quotient.mkₐ R 𝔟)).mpr h1)) a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  exact le_antisymm (key 𝔞 𝔟 h𝔞 h𝔟) (key 𝔟 𝔞 h𝔟 h𝔞)

theorem W_iff_cl_eq_bot (hn : PtNatural F Fmap p pt) (hc : Closed F Fmap W) (A : Type) [CommRing A]
    [Algebra R A] (s : F A) : W A s ↔ cl hc A s = ⊥ := by
  have h := cl_spec hc A s A (AlgHom.id R A)
  rw [Fmap_id hn] at h
  rw [h, Submodule.eq_bot_iff]
  rfl

theorem cl_map (hn : PtNatural F Fmap p pt) (hc : Closed F Fmap W) (A B : Type) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (s : F A) :
    cl hc B (Fmap A B φ s) = (cl hc A s).map φ.toRingHom := by
  refine ideal_unique B _ _ (fun C _ _ ψ => W C (Fmap B C ψ (Fmap A B φ s))) (fun C _ _ ψ => cl_spec hc B _ C ψ)
    fun C _ _ ψ => ?_
  rw [Fmap_comp hn, cl_spec hc A s C (ψ.comp φ)]
  constructor
  · intro h b hb
    have : (cl hc A s).map φ.toRingHom ≤ RingHom.ker ψ.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact h a ha
    exact this hb
  · intro h a ha
    exact h _ (Ideal.mem_map_of_mem φ.toRingHom ha)

end Setting

section Charts

variable {R : Type} [CommRing R] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R))

noncomputable def ρ (U : X.affineOpens) : CommRingCat.of R ⟶ Γ(X, U) :=
  Spec.preimage (U.2.fromSpec ≫ p)

@[reducible] noncomputable def algU (U : X.affineOpens) : Algebra R Γ(X, U) := (ρ p U).hom.toAlgebra

theorem fromSpec_over (U : X.affineOpens) :
    letI := algU p U
    U.2.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) := by
  change _ = Spec.map (ρ p U)
  rw [ρ, Spec.map_preimage]

noncomputable abbrev Da (A : Type) [CommRing A] (a : A) : (Spec (CommRingCat.of A)).Opens :=
  (Spec (CommRingCat.of A)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)

theorem isAffineOpen_specBasicOpen (A : Type) [CommRing A] (a : A) : IsAffineOpen (Da A a) :=
  (isAffineOpen_top (Spec (CommRingCat.of A))).basicOpen _

noncomputable def θ' (A : Type) [CommRing A] (a : A) : CommRingCat.of A ⟶ Γ(Spec (CommRingCat.of A), Da A a) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op

theorem θ'_apply (A : Type) [CommRing A] (a : A) (x : A) :
    (θ' A a).hom x = ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom x) := rfl

@[reducible] noncomputable def algL (A : Type) [CommRing A] [Algebra R A] (a : A) :
    Algebra R Γ(Spec (CommRingCat.of A), Da A a) :=
  ((θ' A a).hom.comp (algebraMap R A)).toAlgebra

noncomputable def θ (A : Type) [CommRing A] [Algebra R A] (a : A) :
    letI := algL (R := R) A a
    A →ₐ[R] Γ(Spec (CommRingCat.of A), Da A a) :=
  letI := algL (R := R) A a
  { (θ' A a).hom with commutes' := fun _ => rfl }

theorem fromSpec_specBasicOpen_eq_specMap (A : Type) [CommRing A] (a : A) : (isAffineOpen_specBasicOpen A a).fromSpec = Spec.map (θ' A a) := by
  rw [← IsAffineOpen.map_fromSpec (isAffineOpen_top _) (isAffineOpen_specBasicOpen A a) (homOfLE le_top).op,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

end Charts

section Sheaf

variable {R : Type} [CommRing R]
  {F : ∀ (A : Type) [CommRing A] [Algebra R A], Type}
  {Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B], (A →ₐ[R] B) → F A → F B}
  {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {pt : ∀ (A : Type) [CommRing A] [Algebra R A],
    F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}}
  {W : ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop}
  (hn : PtNatural F Fmap p pt) (hc : Closed F Fmap W)

variable (pt) in

noncomputable def sU (U : X.affineOpens) : letI := algU p U; F Γ(X, U) :=
  letI := algU p U
  (pt Γ(X, U)).symm ⟨U.2.fromSpec, fromSpec_over p U⟩

theorem point_affineOpenSection (U : X.affineOpens) : letI := algU p U; (pt Γ(X, U) (sU pt U)).1 = U.2.fromSpec := by
  letI := algU p U
  change (pt Γ(X, U) ((pt Γ(X, U)).symm _)).1 = _
  rw [Equiv.apply_symm_apply]

variable (p) in

noncomputable def resAlg (U V : X.affineOpens) (h : V.1 ≤ U.1) :
    letI := algU p U; letI := algU p V; Γ(X, U) →ₐ[R] Γ(X, V) :=
  letI := algU p U; letI := algU p V
  algHomOfSpec (X.presheaf.map (homOfLE h).op).hom (by
    change Spec.map (X.presheaf.map (homOfLE h).op) ≫ Spec.map (ρ p U) = Spec.map (ρ p V)
    rw [ρ, ρ, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, IsAffineOpen.map_fromSpec U.2 V.2])

include hn in
theorem functorMap_restrict_affineOpenSection (U V : X.affineOpens) (h : V.1 ≤ U.1) :
    letI := algU p U; letI := algU p V
    Fmap Γ(X, U) Γ(X, V) (resAlg p U V h) (sU pt U) = sU pt V := by
  letI := algU p U; letI := algU p V
  apply eq_of_pt_eq (pt := pt)
  rw [hn, point_affineOpenSection, point_affineOpenSection]
  exact IsAffineOpen.map_fromSpec U.2 V.2 (homOfLE h).op

noncomputable def J : X.IdealSheafData where
  ideal U := letI := algU p U; cl hc Γ(X, U) (sU pt U)
  map_ideal_basicOpen U f := by
    letI := algU p U; letI := algU p (X.affineBasicOpen f)
    have h := cl_map hn hc Γ(X, U) Γ(X, X.affineBasicOpen f)
      (resAlg p U (X.affineBasicOpen f) (X.basicOpen_le f)) (sU pt U)
    rw [functorMap_restrict_affineOpenSection hn] at h
    exact h.symm

section Key

variable (A : Type) [CommRing A] [Algebra R A] (s : F A)

include hn in

theorem local_iff (U : X.affineOpens) (a : A) (ha : Da A a ≤ (pt A s).1 ⁻¹ᵁ U.1) :
    letI := algU p U
    (∀ x ∈ cl hc Γ(X, U) (sU pt U), ((pt A s).1.appLE U.1 (Da A a) ha).hom x = 0) ↔
      ∀ x ∈ cl hc A s, (θ' A a).hom x = 0 := by
  letI := algU p U; letI := algL (R := R) A a
  let g := (pt A s).1
  have hg : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)) := (pt A s).2
  let ψ' : Γ(X, U.1) ⟶ Γ(Spec (CommRingCat.of A), Da A a) := g.appLE U.1 (Da A a) ha
  have hP1 : Spec.map ψ' ≫ U.2.fromSpec = (isAffineOpen_specBasicOpen A a).fromSpec ≫ g :=
    IsAffineOpen.SpecMap_appLE_fromSpec g U.2 (isAffineOpen_specBasicOpen A a) ha

  let ψ : Γ(X, U) →ₐ[R] Γ(Spec (CommRingCat.of A), Da A a) := algHomOfSpec ψ'.hom (by
    change Spec.map ψ' ≫ Spec.map (ρ p U) = Spec.map (CommRingCat.ofHom ((θ' A a).hom.comp (algebraMap R A)))
    rw [ρ, Spec.map_preimage, ← Category.assoc, hP1, Category.assoc, hg, fromSpec_specBasicOpen_eq_specMap, ← Spec.map_comp,
      CommRingCat.ofHom_comp, CommRingCat.ofHom_hom])

  have hP2 : Fmap Γ(X, U) Γ(Spec (CommRingCat.of A), Da A a) ψ (sU pt U) =
      Fmap A Γ(Spec (CommRingCat.of A), Da A a) (θ (R := R) A a) s := by
    apply eq_of_pt_eq (pt := pt)
    rw [hn, hn, point_affineOpenSection]
    change Spec.map ψ' ≫ U.2.fromSpec = Spec.map (θ' A a) ≫ (pt A s).1
    rw [hP1, fromSpec_specBasicOpen_eq_specMap]
  have h1 := cl_spec hc Γ(X, U) (sU pt U) Γ(Spec (CommRingCat.of A), Da A a) ψ
  have h2 := cl_spec hc A s Γ(Spec (CommRingCat.of A), Da A a) (θ (R := R) A a)
  rw [hP2, h2] at h1
  exact h1.symm

theorem preimage_le_iSup (g : Spec (CommRingCat.of A) ⟶ X) (U : X.Opens) :
    g ⁻¹ᵁ U ≤ ⨆ a : {a : A // Da A a ≤ g ⁻¹ᵁ U}, Da A a.1 := by
  intro q hq
  obtain ⟨f, hf, hqf⟩ := (isAffineOpen_top (Spec (CommRingCat.of A))).exists_basicOpen_le ⟨q, hq⟩ trivial
  let a : A := (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom f
  have ha : (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a = f := by
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom f = f
    rw [Iso.hom_inv_id]; rfl
  have hDa : Da A a = (Spec (CommRingCat.of A)).basicOpen f := by rw [Da, ha]
  have h1 : Da A a ≤ g ⁻¹ᵁ U := by rw [hDa]; exact hf
  have h2 : q ∈ Da A a := by rw [hDa]; exact hqf
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, h1⟩, h2⟩

include hn in

theorem J_le_ker_iff : J hn hc ≤ (pt A s).1.ker ↔ W A s := by
  let g := (pt A s).1
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff, W_iff_cl_eq_bot hn hc]
  constructor
  ·
    intro hJ
    rw [Submodule.eq_bot_iff]
    intro x hx
    let e := Scheme.ΓSpecIso (CommRingCat.of A)
    suffices h : e.inv.hom x = 0 by
      have := congrArg e.hom.hom h
      rw [map_zero] at this
      rw [← this]
      change x = (e.inv ≫ e.hom).hom x
      rw [Iso.inv_hom_id]; rfl
    let ι := Σ' (U : X.affineOpens), {a : A // Da A a ≤ g ⁻¹ᵁ U.1}
    refine section_eq_zero_of_cover (e.inv.hom x) (fun i : ι => Da A i.2.1) (fun _ => le_top) ?_ ?_
    · intro q _
      obtain ⟨_, ⟨U, hU, rfl⟩, hqU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g q)) isOpen_univ
      have hq : q ∈ g ⁻¹ᵁ U := hqU
      have := preimage_le_iSup A g U hq
      obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp this
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, a⟩, ha⟩
    · rintro ⟨U, a, ha⟩
      have hloc := (local_iff hn hc A s U a ha).mp (fun y hy => by
        have hy0 : (g.app U.1).hom y = 0 := hJ U hy
        change (g.app U.1 ≫ (Spec (CommRingCat.of A)).presheaf.map (homOfLE ha).op).hom y = 0
        rw [CommRingCat.hom_comp, RingHom.comp_apply, hy0, map_zero]) x hx
      exact hloc
  ·
    intro hs U x hx
    rw [RingHom.mem_ker]
    refine section_eq_zero_of_cover _ (fun a : {a : A // Da A a ≤ g ⁻¹ᵁ U.1} => Da A a.1) (fun a => a.2)
      (preimage_le_iSup A g U.1) fun a => ?_
    have hloc := (local_iff hn hc A s U a.1 a.2).mpr (fun y hy => by
      rw [hs] at hy
      rw [(Submodule.mem_bot A).mp hy, map_zero]) x hx
    exact hloc

end Key

end Sheaf

theorem main (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
      F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
    (pt_natural : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : F A),
      (pt B (Fmap A B φ s)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).1)
    (W : ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (closed : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), ∃ 𝔞 : Ideal A,
      ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
        W B (Fmap A B φ s) ↔ ∀ a ∈ 𝔞, φ a = 0) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X)
      (ptZ : ∀ (A : Type) [CommRing A] [Algebra R A],
        {s : F A // W A s} ≃
          {g : Spec (CommRingCat.of A) ⟶ Z //
            g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      IsClosedImmersion ι ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] (s : {s : F A // W A s}),
        (ptZ A s).1 ≫ ι = (pt A s.1).1 := by
  have hn : PtNatural F Fmap p pt := pt_natural
  have hc : Closed F Fmap W := closed
  let 𝒥 : X.IdealSheafData := J hn hc
  let Z := 𝒥.subscheme
  let ι := 𝒥.subschemeι
  have hker : ι.ker = 𝒥 := 𝒥.ker_subschemeι
  have key : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), ι.ker ≤ (pt A s).1.ker ↔ W A s := by
    intro A _ _ s
    rw [hker]
    exact J_le_ker_iff hn hc A s
  let fwd : ∀ (A : Type) [CommRing A] [Algebra R A], {s : F A // W A s} →
      {g : Spec (CommRingCat.of A) ⟶ Z // g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
    fun A _ _ s => ⟨IsClosedImmersion.lift ι (pt A s.1).1 ((key A s.1).mpr s.2), by
      rw [← Category.assoc, IsClosedImmersion.lift_fac]; exact (pt A s.1).2⟩
  have bwdW : ∀ (A : Type) [CommRing A] [Algebra R A]
      (g : {g : Spec (CommRingCat.of A) ⟶ Z // g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      W A ((pt A).symm ⟨g.1 ≫ ι, by rw [Category.assoc]; exact g.2⟩) := by
    intro A _ _ g
    rw [← key, Equiv.apply_symm_apply]
    exact Scheme.Hom.le_ker_comp _ _
  let bwd : ∀ (A : Type) [CommRing A] [Algebra R A],
      {g : Spec (CommRingCat.of A) ⟶ Z // g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))} →
      {s : F A // W A s} :=
    fun A _ _ g => ⟨(pt A).symm ⟨g.1 ≫ ι, by rw [Category.assoc]; exact g.2⟩, bwdW A g⟩
  refine ⟨Z, ι, fun A _ _ => { toFun := fwd A, invFun := bwd A, left_inv := ?_, right_inv := ?_ },
    inferInstance, ?_⟩
  · intro s
    apply Subtype.ext
    change (pt A).symm _ = s.1
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    exact IsClosedImmersion.lift_fac _ _ _
  · intro g
    apply Subtype.ext
    change IsClosedImmersion.lift ι _ _ = g.1
    rw [← cancel_mono ι, IsClosedImmersion.lift_fac, Equiv.apply_symm_apply]
  · intro A _ _ s
    exact IsClosedImmersion.lift_fac _ _ _

end ClosedRep
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_exists_isClosedImmersion_represents_of_forall_exists_ideal.ClosedRep"

theorem solution
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
      F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
    (pt_natural : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : F A),
      (pt B (Fmap A B φ s)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).1)
    (W : ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (closed : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), ∃ 𝔞 : Ideal A,
      ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
        W B (Fmap A B φ s) ↔ ∀ a ∈ 𝔞, φ a = 0) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X)
      (ptZ : ∀ (A : Type) [CommRing A] [Algebra R A],
        {s : F A // W A s} ≃
          {g : Spec (CommRingCat.of A) ⟶ Z //
            g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      IsClosedImmersion ι ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] (s : {s : F A // W A s}),
        (ptZ A s).1 ≫ ι = (pt A s.1).1 :=
  ClosedRep.main R F Fmap X p pt pt_natural W closed
end S_AlgebraicGeometry_Scheme_exists_isClosedImmersion_represents_of_forall_exists_ideal
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_isClosedImmersion_represents_of_forall_exists_ideal
    (R : Type) [CommRing R]
    (F : ∀ (A : Type) [CommRing A] [Algebra R A], Type)
    (Fmap : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
      (A →ₐ[R] B) → F A → F B)
    (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] [Algebra R A],
      F A ≃ {g : Spec (CommRingCat.of A) ⟶ X // g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))})
    (pt_natural : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (φ : A →ₐ[R] B) (s : F A),
      (pt B (Fmap A B φ s)).1 = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (pt A s).1)
    (W : ∀ (A : Type) [CommRing A] [Algebra R A], F A → Prop)
    (closed : ∀ (A : Type) [CommRing A] [Algebra R A] (s : F A), ∃ 𝔞 : Ideal A,
      ∀ (B : Type) [CommRing B] [Algebra R B] (φ : A →ₐ[R] B),
        W B (Fmap A B φ s) ↔ ∀ a ∈ 𝔞, φ a = 0) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ X)
      (ptZ : ∀ (A : Type) [CommRing A] [Algebra R A],
        {s : F A // W A s} ≃
          {g : Spec (CommRingCat.of A) ⟶ Z //
            g ≫ ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))}),
      IsClosedImmersion ι ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] (s : {s : F A // W A s}),
        (ptZ A s).1 ≫ ι = (pt A s.1).1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_exists_isClosedImmersion_represents_of_forall_exists_ideal.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HilbertRepresentabilityGotzmann

variable {R₀ : Type} [CommRing R₀] {n : ℕ} {m : ℕ}

variable (R₀ n m) in

abbrev Sm : Type := ↥(homogeneousSubmodule (Fin (n + 1)) R₀ m)

theorem finite_homogeneousSubmodule (R : Type) [CommRing R] (d : ℕ) :
    Module.Finite R ↥(homogeneousSubmodule (Fin (n + 1)) R d) := by
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {x : Fin (n + 1) →₀ ℕ | x.degree = d} :=
    ((Finsupp.finite_of_degree_le d).subset fun x (hx : x.degree = d) => le_of_eq hx).to_subtype
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport R {x : Fin (n + 1) →₀ ℕ | x.degree = d})

scoped instance finite_formsOfDegree : Module.Finite R₀ (Sm R₀ n m) := finite_homogeneousSubmodule R₀ m

private theorem _root_.HilbertRepresentabilityGotzmann.finite_piece (R : Type) [CommRing R] (J : Ideal (MvPolynomial (Fin (n + 1)) R)) (d : ℕ) :
    Module.Finite R (piece J d) := by
  haveI := finite_homogeneousSubmodule (n := n) R d
  exact Module.Finite.quotient R _

p2m_export "HilbertRepresentabilityGotzmann" "finite_piece"
theorem degree_eq_of_mem_support {R : Type} [CommRing R] {p : MvPolynomial (Fin (n + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) {s : Fin (n + 1) →₀ ℕ} (hs : s ∈ p.support) : s.degree = d := by
  have h := hp (mem_support_iff.mp hs)
  have : (Finsupp.degree s : ℕ) = Finsupp.weight (fun _ => 1) s := by
    rw [Finsupp.degree_eq_weight_one]
  rw [this]
  exact h

section Theta

variable (A : Type) [CommRing A] [Algebra R₀ A]

variable (R₀ n m) in

noncomputable def theta : A ⊗[R₀] Sm R₀ n m →ₗ[A] MvPolynomial (Fin (n + 1)) A :=
  (MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) R₀ A).toLinearEquiv.toLinearMap ∘ₗ
    ((homogeneousSubmodule (Fin (n + 1)) R₀ m).subtype.baseChange A)

theorem theta_tmul (a : A) (p : Sm R₀ n m) :
    theta R₀ n m A (a ⊗ₜ[R₀] p) = a • MvPolynomial.map (algebraMap R₀ A) (p : MvPolynomial (Fin (n + 1)) R₀) := by
  simp [theta, LinearMap.baseChange_tmul, MvPolynomial.algebraTensorAlgEquiv_tmul]

theorem theta_mem (x : A ⊗[R₀] Sm R₀ n m) : theta R₀ n m A x ∈ homogeneousSubmodule (Fin (n + 1)) A m := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a p =>
    rw [theta_tmul]
    exact Submodule.smul_mem _ a ((show (p : MvPolynomial (Fin (n + 1)) R₀).IsHomogeneous m from p.2).map _)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

variable (R₀ m) in

noncomputable def w : (Fin (n + 1) →₀ ℕ) → A ⊗[R₀] Sm R₀ n m := fun s =>
  if hs : s.degree = m then
    (1 : A) ⊗ₜ[R₀] (⟨monomial s (1 : R₀), isHomogeneous_monomial (1 : R₀) hs⟩ : Sm R₀ n m)
  else 0

variable (R₀ m) in

noncomputable def lam : MvPolynomial (Fin (n + 1)) A →ₗ[A] A ⊗[R₀] Sm R₀ n m :=
  (MvPolynomial.basisMonomials (Fin (n + 1)) A).constr A (w R₀ m A)

theorem lam_monomial (s : Fin (n + 1) →₀ ℕ) (a : A) : lam R₀ m A (monomial s a) = a • w R₀ m A s := by
  have h1 : (monomial s a : MvPolynomial (Fin (n + 1)) A) = a • (MvPolynomial.basisMonomials (Fin (n + 1)) A) s := by
    rw [MvPolynomial.coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, lam, Module.Basis.constr_basis]

theorem lam_map (p : Sm R₀ n m) :
    lam R₀ m A (MvPolynomial.map (algebraMap R₀ A) (p : MvPolynomial (Fin (n + 1)) R₀)) = (1 : A) ⊗ₜ[R₀] p := by
  classical
  have hp : (p : MvPolynomial (Fin (n + 1)) R₀).IsHomogeneous m := p.2
  have hw : ∀ s : Fin (n + 1) →₀ ℕ,
      (monomial s (coeff s (p : MvPolynomial (Fin (n + 1)) R₀)) : MvPolynomial (Fin (n + 1)) R₀).IsHomogeneous m := by
    intro s
    by_cases hs : coeff s (p : MvPolynomial (Fin (n + 1)) R₀) = 0
    · rw [hs, monomial_zero]
      exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_monomial _ (degree_eq_of_mem_support hp (mem_support_iff.mpr hs))
  let u : (Fin (n + 1) →₀ ℕ) → Sm R₀ n m := fun s => ⟨monomial s (coeff s (p : MvPolynomial (Fin (n + 1)) R₀)), hw s⟩
  have hp_sum : p = ∑ s ∈ (p : MvPolynomial (Fin (n + 1)) R₀).support, u s := by
    apply Subtype.ext
    simp only [u, AddSubmonoidClass.coe_finsetSum]
    exact (p : MvPolynomial (Fin (n + 1)) R₀).as_sum
  have hmap : MvPolynomial.map (algebraMap R₀ A) (p : MvPolynomial (Fin (n + 1)) R₀) =
      ∑ s ∈ (p : MvPolynomial (Fin (n + 1)) R₀).support,
        monomial s (algebraMap R₀ A (coeff s (p : MvPolynomial (Fin (n + 1)) R₀))) := by
    conv_lhs => rw [(p : MvPolynomial (Fin (n + 1)) R₀).as_sum]
    simp only [map_sum, map_monomial]
  have hterm : ∀ s ∈ (p : MvPolynomial (Fin (n + 1)) R₀).support,
      lam R₀ m A (monomial s (algebraMap R₀ A (coeff s (p : MvPolynomial (Fin (n + 1)) R₀)))) =
        (1 : A) ⊗ₜ[R₀] u s := by
    intro s hs
    have hsd : s.degree = m := degree_eq_of_mem_support hp hs
    rw [lam_monomial]
    simp only [w, dif_pos hsd]
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      show algebraMap R₀ A (coeff s (p : MvPolynomial (Fin (n + 1)) R₀)) =
        coeff s (p : MvPolynomial (Fin (n + 1)) R₀) • (1 : A) by rw [Algebra.smul_def, mul_one],
      TensorProduct.smul_tmul]
    congr 1
    apply Subtype.ext
    change coeff s (p : MvPolynomial (Fin (n + 1)) R₀) • monomial s (1 : R₀) = monomial s (coeff s (p : MvPolynomial (Fin (n + 1)) R₀))
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmap, map_sum, Finset.sum_congr rfl hterm, ← TensorProduct.tmul_sum, ← hp_sum]

theorem lam_theta (x : A ⊗[R₀] Sm R₀ n m) : lam R₀ m A (theta R₀ n m A x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a p => rw [theta_tmul, map_smul, lam_map, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem theta_injective : Function.Injective (theta R₀ n m A) :=
  Function.LeftInverse.injective (lam_theta A)

variable (R₀) in
theorem theta_surjective (q : MvPolynomial (Fin (n + 1)) A) (hq : q.IsHomogeneous m) :
    ∃ x : A ⊗[R₀] Sm R₀ n m, theta R₀ n m A x = q := by
  classical
  refine ⟨∑ s ∈ q.support, coeff s q • w R₀ m A s, ?_⟩
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsd : s.degree = m := degree_eq_of_mem_support hq hs
  simp only [w, dif_pos hsd, map_smul, theta_tmul, one_smul, map_monomial, map_one, smul_monomial, smul_eq_mul,
    mul_one]

variable (R₀ n m) in

noncomputable def thetaE : A ⊗[R₀] Sm R₀ n m ≃ₗ[A] ↥(homogeneousSubmodule (Fin (n + 1)) A m) :=
  LinearEquiv.ofBijective ((theta R₀ n m A).codRestrict _ (theta_mem A))
    ⟨fun x y hxy => theta_injective A (congrArg Subtype.val hxy),
     fun q => by
      obtain ⟨x, hx⟩ := theta_surjective R₀ A (q : MvPolynomial (Fin (n + 1)) A) q.2
      exact ⟨x, Subtype.ext hx⟩⟩

@[scoped simp] theorem thetaE_apply_coe (x : A ⊗[R₀] Sm R₀ n m) :
    ((thetaE R₀ n m A x : ↥(homogeneousSubmodule (Fin (n + 1)) A m)) : MvPolynomial (Fin (n + 1)) A) =
      theta R₀ n m A x := rfl

end Theta

section SpanPiece

variable {A : Type} [CommRing A]

theorem decompose_eq (q : MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) A) q d : MvPolynomial (Fin (n + 1)) A) =
      homogeneousComponent d q :=
  MvPolynomial.decomposition.decompose'_apply q d

theorem homogeneousComponent_mem_of_mem_span (V : Submodule A (MvPolynomial (Fin (n + 1)) A))
    (hV : V ≤ (homogeneousSubmodule (Fin (n + 1)) A m))
    {q : MvPolynomial (Fin (n + 1)) A} (hq : q ∈ Ideal.span (V : Set (MvPolynomial (Fin (n + 1)) A))) :
    homogeneousComponent m q ∈ V ∧ ∀ d, d < m → homogeneousComponent d q = 0 := by
  revert hq
  refine fun hq => Submodule.span_induction
    (p := fun q _ => homogeneousComponent m q ∈ V ∧ ∀ d, d < m → homogeneousComponent d q = 0) ?_ ?_ ?_ ?_ hq
  · intro v hv
    have hvm : v ∈ homogeneousSubmodule (Fin (n + 1)) A m := hV hv
    refine ⟨?_, fun d hd => ?_⟩
    · rw [homogeneousComponent_of_mem hvm, if_pos rfl]; exact hv
    · rw [homogeneousComponent_of_mem hvm, if_neg (Nat.ne_of_lt hd)]
  · exact ⟨by simp, fun d _ => by simp⟩
  · intro x y _ _ hx hy
    exact ⟨by simpa [map_add] using V.add_mem hx.1 hy.1, fun d hd => by simp [map_add, hx.2 d hd, hy.2 d hd]⟩
  · intro g x _ hx
    have key : ∀ d, d ≤ m → homogeneousComponent d (g • x) =
        homogeneousComponent 0 g * homogeneousComponent d x := by
      intro d hd
      rw [smul_eq_mul, ← sum_homogeneousComponent g, Finset.sum_mul, map_sum]
      rw [Finset.sum_eq_single 0]
      · have h0 : homogeneousComponent 0 g ∈ homogeneousSubmodule (Fin (n + 1)) A 0 := homogeneousComponent_mem 0 g
        have := DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
          (b := x) h0 (Nat.zero_le d)
        rw [decompose_eq, decompose_eq, Nat.sub_zero] at this
        rw [this, sum_homogeneousComponent]
      · intro i _ hi
        have hgi : homogeneousComponent i g ∈ homogeneousSubmodule (Fin (n + 1)) A i := homogeneousComponent_mem i g
        by_cases hid : i ≤ d
        · have := DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
            (b := x) hgi hid
          rw [decompose_eq, decompose_eq] at this
          rw [this, hx.2 (d - i) (by omega), mul_zero]
        · have := DirectSum.coe_decompose_mul_of_left_mem_of_not_le (𝒜 := homogeneousSubmodule (Fin (n + 1)) A)
            (b := x) hgi hid
          rw [decompose_eq] at this
          exact this
      · intro h
        simp at h
    refine ⟨?_, fun d hd => ?_⟩
    · rw [key m le_rfl, homogeneousComponent_zero, ← smul_eq_C_mul]
      exact V.smul_mem _ hx.1
    · rw [key d hd.le, hx.2 d hd, mul_zero]

theorem mem_of_mem_span_of_isHomogeneous (V : Submodule A (MvPolynomial (Fin (n + 1)) A))
    (hV : V ≤ (homogeneousSubmodule (Fin (n + 1)) A m))
    {q : MvPolynomial (Fin (n + 1)) A} (hq : q ∈ Ideal.span (V : Set (MvPolynomial (Fin (n + 1)) A)))
    (hqm : q.IsHomogeneous m) : q ∈ V := by
  have := (homogeneousComponent_mem_of_mem_span V hV hq).1
  rwa [homogeneousComponent_of_mem (show q ∈ homogeneousSubmodule (Fin (n + 1)) A m from hqm), if_pos rfl] at this

end SpanPiece

section IdealOf

variable (A : Type) [CommRing A] [Algebra R₀ A]

noncomputable def formsOf (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) : Submodule A (MvPolynomial (Fin (n + 1)) A) :=
  N.map (theta R₀ n m A)

theorem formsOf_le (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) :
    formsOf A N ≤ homogeneousSubmodule (Fin (n + 1)) A m := by
  rintro _ ⟨x, -, rfl⟩
  exact theta_mem A x

noncomputable def idealOf (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) : Ideal (MvPolynomial (Fin (n + 1)) A) :=
  Ideal.span (formsOf A N : Set (MvPolynomial (Fin (n + 1)) A))

theorem idealOf_generated (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) :
    ∃ s : Set (MvPolynomial (Fin (n + 1)) A), (∀ p ∈ s, p.IsHomogeneous m) ∧ idealOf A N = Ideal.span s :=
  ⟨formsOf A N, fun p hp => formsOf_le A N hp, rfl⟩

theorem theta_mem_idealOf {N : Submodule A (A ⊗[R₀] Sm R₀ n m)} {x : A ⊗[R₀] Sm R₀ n m} (hx : x ∈ N) :
    theta R₀ n m A x ∈ idealOf A N :=
  Ideal.subset_span ⟨x, hx, rfl⟩

noncomputable abbrev K (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) : Submodule A ↥(homogeneousSubmodule (Fin (n + 1)) A m) :=
  Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A m).subtype ((idealOf A N).restrictScalars A)

theorem map_thetaE_eq_K (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) :
    N.map (thetaE R₀ n m A).toLinearMap = K A N := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem, LinearEquiv.coe_coe,
      thetaE_apply_coe]
    exact theta_mem_idealOf A hx
  · intro hq
    have hq' : (q : MvPolynomial (Fin (n + 1)) A) ∈ idealOf A N := by simpa using hq
    have hqV : (q : MvPolynomial (Fin (n + 1)) A) ∈ formsOf A N :=
      mem_of_mem_span_of_isHomogeneous (formsOf A N) (formsOf_le A N) hq' q.2
    obtain ⟨x, hx, hxq⟩ := hqV
    exact ⟨x, hx, Subtype.ext hxq⟩

noncomputable def pieceEquiv (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) :
    ((A ⊗[R₀] Sm R₀ n m) ⧸ N) ≃ₗ[A] piece (idealOf A N) m :=
  Submodule.Quotient.equiv N (K A N) (thetaE R₀ n m A) (map_thetaE_eq_K A N)

theorem comap_K_eq (N : Submodule A (A ⊗[R₀] Sm R₀ n m)) :
    (K A N).comap (thetaE R₀ n m A).toLinearMap = N := by
  rw [← map_thetaE_eq_K, Submodule.comap_map_eq_of_injective (thetaE R₀ n m A).injective]

end IdealOf

section Natural

variable {k : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra R₀ A] [Algebra R₀ B]

theorem theta_cancel_tmul [Algebra A B] [IsScalarTower R₀ A B] (b : B) (x : A ⊗[R₀] Sm R₀ n m) :
    theta R₀ n m B (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ A B B (Sm R₀ n m) (b ⊗ₜ[A] x)) =
      b • MvPolynomial.map (algebraMap A B) (theta R₀ n m A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a p =>
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, theta_tmul, theta_tmul,
      MvPolynomial.smul_eq_C_mul (MvPolynomial.map (algebraMap R₀ A) _) a, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R₀ A B, ← MvPolynomial.smul_eq_C_mul,
      Algebra.smul_def a b, mul_comm, ← smul_eq_mul, smul_assoc]
  | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy, smul_add]

theorem idealOf_map (φ : A →ₐ[R₀] B) (N : Module.Grassmannian A (A ⊗[R₀] Sm R₀ n m) k) :
    idealOf B (Module.Grassmannian.map φ N).toSubmodule =
      (idealOf A N.toSubmodule).map (MvPolynomial.map φ.toRingHom) := by
  letI : Algebra A B := φ.toAlgebra
  letI : IsScalarTower R₀ A B := IsScalarTower.of_algebraMap_eq' <| IsScalarTower.algebraMap_eq R₀ A B
  have hφ : (algebraMap A B) = φ.toRingHom := rfl
  have hker : (Module.Grassmannian.map φ N).toSubmodule =
      LinearMap.ker (Module.Grassmannian.baseChangeMkQ B N.toSubmodule) :=
    Module.Grassmannian.map_toSubmodule φ N
  apply le_antisymm
  ·
    rw [idealOf, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [hker] at hy
    have hy' : (TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ A B B (Sm R₀ n m)).symm y ∈
        LinearMap.ker (LinearMap.lTensor B N.toSubmodule.mkQ) := by
      rw [LinearMap.mem_ker, ← LinearMap.baseChange_eq_ltensor]
      simpa [Module.Grassmannian.baseChangeMkQ] using hy
    rw [lTensor_mkQ] at hy'
    obtain ⟨t, ht⟩ := hy'
    have hyt : y = TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ A B B (Sm R₀ n m)
        (LinearMap.lTensor B N.toSubmodule.subtype t) := by
      rw [ht, LinearEquiv.apply_symm_apply]
    rw [hyt]
    clear hyt ht hy
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      rw [SetLike.mem_coe, LinearMap.lTensor_tmul, theta_cancel_tmul, Submodule.coe_subtype, hφ,
        MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (theta_mem_idealOf A x.2))
    | add x y hx hy =>
      simp only [map_add, SetLike.mem_coe] at hx hy ⊢
      exact Ideal.add_mem _ hx hy
  ·
    rw [Ideal.map_le_iff_le_comap, idealOf, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have hmem : TensorProduct.AlgebraTensorModule.cancelBaseChange R₀ A B B (Sm R₀ n m) ((1 : B) ⊗ₜ[A] x) ∈
        (Module.Grassmannian.map φ N).toSubmodule := by
      rw [hker, LinearMap.mem_ker]
      simp [Module.Grassmannian.baseChangeMkQ, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    have := theta_mem_idealOf B hmem
    rwa [theta_cancel_tmul, one_smul, hφ] at this

end Natural

section Points

variable (h : ℕ → ℕ) (A : Type) [CommRing A] [Algebra R₀ A]

variable (R₀ n m) in

abbrev FG : Type := Module.Grassmannian A (A ⊗[R₀] Sm R₀ n m) (h m)

def W (N : FG R₀ n m h A) : Prop :=
  Module.Projective A (piece (idealOf A N.toSubmodule) (m + 1)) ∧
    ∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (piece (idealOf A N.toSubmodule) (m + 1)) 𝔮 = h (m + 1)

theorem projective_piece_idealOf (N : FG R₀ n m h A) : Module.Projective A (piece (idealOf A N.toSubmodule) m) :=
  Module.Projective.of_equiv (pieceEquiv A N.toSubmodule)

theorem rankAtStalk_piece_idealOf (N : FG R₀ n m h A) (p : PrimeSpectrum A) :
    Module.rankAtStalk (piece (idealOf A N.toSubmodule) m) p = h m :=
  (congrFun (Module.rankAtStalk_eq_of_equiv (pieceEquiv A N.toSubmodule)) p).symm.trans (N.rankAtStalk_eq p)

variable (m) in

noncomputable abbrev KP (P : Point A n h) : Submodule A ↥(homogeneousSubmodule (Fin (n + 1)) A m) :=
  Submodule.comap (homogeneousSubmodule (Fin (n + 1)) A m).subtype (P.I.restrictScalars A)

variable (R₀ m) in

noncomputable def grOf (P : Point A n h) : FG R₀ n m h A :=
  haveI := P.finite_piece m
  haveI := P.projective_piece m
  let N : Submodule A (A ⊗[R₀] Sm R₀ n m) := (KP m h A P).comap (thetaE R₀ n m A).toLinearMap
  have hN : N.map (thetaE R₀ n m A).toLinearMap = KP m h A P :=
    Submodule.map_comap_eq_of_surjective (thetaE R₀ n m A).surjective _
  let e : ((A ⊗[R₀] Sm R₀ n m) ⧸ N) ≃ₗ[A] piece P.I m := Submodule.Quotient.equiv N (KP m h A P) (thetaE R₀ n m A) hN
  { toSubmodule := N
    finite_quotient := Module.Finite.equiv e.symm
    projective_quotient := Module.Projective.of_equiv e.symm
    rankAtStalk_eq := fun p => (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans (P.rankAtStalk_piece m p) }

variable (R₀ m) in
theorem grOf_toSubmodule (P : Point A n h) :
    (grOf R₀ m h A P).toSubmodule = (KP m h A P).comap (thetaE R₀ n m A).toLinearMap := rfl

variable (R₀ m) in
theorem formsOf_grOf (P : Point A n h) :
    (formsOf A (grOf R₀ m h A P).toSubmodule : Set (MvPolynomial (Fin (n + 1)) A)) =
      {p | p ∈ P.I ∧ p.IsHomogeneous m} := by
  ext q
  simp only [formsOf, grOf_toSubmodule, Submodule.map_coe, Set.mem_image, SetLike.mem_coe, Submodule.mem_comap,
    LinearEquiv.coe_coe, Submodule.coe_subtype, Submodule.restrictScalars_mem, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa using hx, theta_mem A x⟩
  · rintro ⟨hqI, hqm⟩
    obtain ⟨x, hx⟩ := theta_surjective R₀ A q hqm
    refine ⟨x, ?_, hx⟩
    simpa [hx] using hqI

variable (R₀ m) in
theorem idealOf_grOf (hgen : ∀ P : Point A n h, P.I = Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m})
    (P : Point A n h) : idealOf A (grOf R₀ m h A P).toSubmodule = P.I := by
  rw [idealOf, formsOf_grOf R₀ m h A P, ← hgen P]

variable (R₀ m) in
theorem W_grOf (hgen : ∀ P : Point A n h, P.I = Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m})
    (P : Point A n h) : W h A (grOf R₀ m h A P) := by
  refine ⟨?_, ?_⟩
  · rw [idealOf_grOf R₀ m h A hgen]; exact P.projective_piece (m + 1)
  · rw [idealOf_grOf R₀ m h A hgen]; exact P.rankAtStalk_piece (m + 1)

theorem grOf_eq_of_I_eq (P : Point A n h) (N : FG R₀ n m h A) (hPN : P.I = idealOf A N.toSubmodule) :
    grOf R₀ m h A P = N := by
  apply Module.Grassmannian.ext
  rw [grOf_toSubmodule R₀ m h A P]
  have : KP m h A P = K A N.toSubmodule := by
    simp only [KP, K, hPN]
  rw [this, comap_K_eq]

variable (R₀ m) in

noncomputable def equivW (hgen : ∀ P : Point A n h, P.I = Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m})
    (hpers : ∀ N : FG R₀ n m h A, W h A N → ∃ P : Point A n h, P.I = idealOf A N.toSubmodule) :
    Point A n h ≃ {N : FG R₀ n m h A // W h A N} where
  toFun P := ⟨grOf R₀ m h A P, W_grOf R₀ m h A hgen P⟩
  invFun N := (hpers N.1 N.2).choose
  left_inv P := by
    apply Point.ext
    exact (hpers (grOf R₀ m h A P) (W_grOf R₀ m h A hgen P)).choose_spec.trans (idealOf_grOf R₀ m h A hgen P)
  right_inv N := by
    apply Subtype.ext
    exact grOf_eq_of_I_eq h A _ _ (hpers N.1 N.2).choose_spec

theorem equivW_apply (hgen : ∀ P : Point A n h, P.I = Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m})
    (hpers : ∀ N : FG R₀ n m h A, W h A N → ∃ P : Point A n h, P.I = idealOf A N.toSubmodule) (P : Point A n h) :
    (equivW R₀ m h A hgen hpers P).1 = grOf R₀ m h A P := rfl

end Points

end HilbertRepresentabilityGotzmann
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth.HilbertRepresentabilityGotzmann"

open HilbertRepresentabilityGotzmann in
theorem solution
    (n m : ℕ) (h : ℕ → ℕ) (h₁ : ∀ d, d < m → h d = Nat.choose (n + d) n)
    (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
    (h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = h e ∧ Module.finrank K (piece J (e + 1)) = h (e + 1)) :
    (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
        ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I) ∧
    ∃ (Hilb : Scheme.{0})
      (pt : ∀ (A : Type) [CommRing A], Point A n h ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h) (Q : Point B n h),
          Q.I = Ideal.map (MvPolynomial.map φ) P.I →
          pt B Q = Spec.map (CommRingCat.ofHom φ) ≫ pt A P) ∧
      ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
        IsClosedImmersion ι := by

  have hbc : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
      ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I := by
    intro A B _ _ φ P
    letI : Algebra A B := φ.toAlgebra
    exact AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_map n h A B P
  refine ⟨hbc, ?_⟩

  have hgen : ∀ (A : Type) [CommRing A] (P : Point A n h), P.I = Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m} :=
    fun A _ P => AlgebraicGeometry.HilbertFunctor.Point.I_eq_span_of_forall_finrank_piece_succ_le n m h h₁ h₂ A P
  have hpers : ∀ (A : Type) [CommRing A] (N : FG ℤ n m h A), W h A N →
      ∃ P : Point A n h, P.I = idealOf A N.toSubmodule := fun A _ N hW =>
    AlgebraicGeometry.HilbertFunctor.exists_point_I_eq_of_projective_piece_succ n m h h₁ h₂ h₃ A
      (idealOf A N.toSubmodule) (idealOf_generated A N.toSubmodule)
      ⟨projective_piece_idealOf h A N, rankAtStalk_piece_idealOf h A N⟩ hW

  obtain ⟨Gr, p, ptG, hnatG, N₀, ιG, hιG, -⟩ :=
    @Module.Grassmannian.exists_scheme_represents_and_isClosedImmersion_toProjSpace ℤ _ (Sm ℤ n m) _
      (Submodule.module _) finite_formsOfDegree (h m)

  have hclosed : ∀ (A : Type) [CommRing A] [Algebra ℤ A] (N : FG ℤ n m h A),
      ∃ 𝔞 : Ideal A, ∀ (B : Type) [CommRing B] [Algebra ℤ B] (φ : A →ₐ[ℤ] B),
        W h B (Module.Grassmannian.map φ N) ↔ ∀ a ∈ 𝔞, φ a = 0 := by
    intro A _ _ N
    obtain ⟨𝔞, h𝔞⟩ := AlgebraicGeometry.HilbertFunctor.exists_ideal_forall_projective_piece_succ_iff n m (h m)
      (h (m + 1)) (h₂ m le_rfl) A (idealOf A N.toSubmodule) (idealOf_generated A N.toSubmodule)
      (projective_piece_idealOf h A N) (rankAtStalk_piece_idealOf h A N)
    refine ⟨𝔞, fun B _ _ φ => ?_⟩
    letI : Algebra A B := φ.toAlgebra
    have key := h𝔞 B
    rw [W, idealOf_map φ N]
    exact key

  obtain ⟨Z, ι, ptZ, hι, hptZ⟩ :=
    AlgebraicGeometry.Scheme.exists_isClosedImmersion_represents_of_forall_exists_ideal ℤ (FG ℤ n m h)
      (fun A B _ _ _ _ φ N => Module.Grassmannian.map φ N) Gr p ptG hnatG (fun A _ _ N => W h A N) hclosed
  haveI := hι
  haveI := hιG

  let pt : ∀ (A : Type) [CommRing A], Point A n h ≃ (Spec (CommRingCat.of A) ⟶ Z) := fun A _ =>
    (equivW ℤ m h A (hgen A) (hpers A)).trans
      ((ptZ A).trans (Equiv.subtypeUnivEquiv fun g => specZIsTerminal.hom_ext _ _))
  refine ⟨Z, pt, ?_, N₀, ι ≫ ιG, inferInstance⟩
  intro A B _ _ φ P Q hPQ

  have hQ : grOf ℤ m h B Q = Module.Grassmannian.map φ.toIntAlgHom (grOf ℤ m h A P) := by
    apply grOf_eq_of_I_eq
    rw [idealOf_map, idealOf_grOf ℤ m h A (hgen A), hPQ]
    rfl
  rw [← cancel_mono ι]
  change (ptZ B ⟨grOf ℤ m h B Q, _⟩).1 ≫ ι = (Spec.map (CommRingCat.ofHom φ) ≫ (ptZ A ⟨grOf ℤ m h A P, _⟩).1) ≫ ι
  rw [Category.assoc, hptZ, hptZ]
  change (ptG B (grOf ℤ m h B Q)).1 = Spec.map (CommRingCat.ofHom φ.toIntAlgHom.toRingHom) ≫ (ptG A (grOf ℤ m h A P)).1
  rw [← hnatG A B φ.toIntAlgHom (grOf ℤ m h A P), hQ]
end S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth
end FermatProofs
end
section
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth
    (n m : ℕ) (h : ℕ → ℕ) (h₁ : ∀ d, d < m → h d = Nat.choose (n + d) n)
    (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
    (h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = h e ∧ Module.finrank K (piece J (e + 1)) = h (e + 1)) :
    (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
        ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I) ∧
    ∃ (Hilb : Scheme.{0})
      (pt : ∀ (A : Type) [CommRing A], Point A n h ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h) (Q : Point B n h),
          Q.I = Ideal.map (MvPolynomial.map φ) P.I →
          pt B Q = Spec.map (CommRingCat.ofHom φ) ≫ pt A P) ∧
      ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
        IsClosedImmersion ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
          (x : Point A n (hilbertFunctionOf n P m)),
          ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
      ∃ (Hilb : Scheme.{0})
        (pt : ∀ (A : Type) [CommRing A],
          Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
            y.I = Ideal.map (MvPolynomial.map φ) x.I →
            pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
        ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
          IsClosedImmersion ι := by
  obtain ⟨D₀, hD⟩ := MvPolynomial.exists_forall_finrank_piece_succ_le_eval_and_exists_eq_eval n P hP
  refine ⟨D₀, fun m hm => ?_⟩

  have hlow : ∀ d, d < m → hilbertFunctionOf n P m d = Nat.choose (n + d) n := by
    intro d hd
    simp [hilbertFunctionOf, hd]
  have hcast : ∀ e, m ≤ e → (hilbertFunctionOf n P m e : ℚ) = P.eval (e : ℚ) := by
    intro e he
    obtain ⟨K, _, J, -, hJe, -⟩ := (hD e (le_trans hm he)).2
    have hnot : ¬ e < m := not_lt.mpr he
    simp only [hilbertFunctionOf, hnot, if_false]
    rw [← hJe, Int.floor_natCast, Int.toNat_natCast]
  have hcast' : ∀ e, m ≤ e → (hilbertFunctionOf n P m (e + 1) : ℚ) = P.eval ((e : ℚ) + 1) := by
    intro e he
    have := hcast (e + 1) (by omega)
    simpa [Nat.cast_succ] using this
  have h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = hilbertFunctionOf n P m e →
      Module.finrank K (piece J (e + 1)) ≤ hilbertFunctionOf n P m (e + 1) := by
    intro e he K _ J hs hJe
    have h1 := (hD e (le_trans hm he)).1 K J hs (by rw [hJe, hcast e he])
    rw [← hcast' e he] at h1
    exact_mod_cast h1
  have h₃ : ∀ e, m ≤ e → ∃ (K : Type) (_ : Field K) (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) ∧
      Module.finrank K (piece J e) = hilbertFunctionOf n P m e ∧
      Module.finrank K (piece J (e + 1)) = hilbertFunctionOf n P m (e + 1) := by
    intro e he
    obtain ⟨K, inst, J, hs, hJe, hJe1⟩ := (hD e (le_trans hm he)).2
    refine ⟨K, inst, J, hs, ?_, ?_⟩
    · have : (Module.finrank K (piece J e) : ℚ) = hilbertFunctionOf n P m e := by rw [hJe, hcast e he]
      exact_mod_cast this
    · have : (Module.finrank K (piece J (e + 1)) : ℚ) = hilbertFunctionOf n P m (e + 1) := by
        rw [hJe1, hcast' e he]
      exact_mod_cast this
  exact AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_and_isClosedImmersion_toProjSpace_of_maximal_growth
    n m (hilbertFunctionOf n P m) hlow h₂ h₃
end S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf
end FermatProofs
end
section
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
          (x : Point A n (hilbertFunctionOf n P m)),
          ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
      ∃ (Hilb : Scheme.{0})
        (pt : ∀ (A : Type) [CommRing A],
          Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
            y.I = Ideal.map (MvPolynomial.map φ) x.I →
            pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
        ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
          IsClosedImmersion ι := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      ∃ (Hilb : Scheme.{0}) (p : Hilb ⟶ Spec (CommRingCat.of ℤ))
        (pt : ∀ (A : Type) [CommRing A],
          Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)),
            ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
            y.I = Ideal.map (MvPolynomial.map φ) x.I ↔
            pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
        (∀ (A : Type) [CommRing A] (x : Point A n (hilbertFunctionOf n P m)),
            pt A x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) ∧
        IsProper p ∧ LocallyOfFinitePresentation p ∧
        (∀ F : Finset Hilb, ∃ U : Hilb.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
          IsClosedImmersion ι ∧ ι ≫ ProjSpace.π ℤ N = p := by
  obtain ⟨D₀, hD₀⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf
      n P hP
  refine ⟨D₀, fun m hm => ?_⟩
  obtain ⟨hbc, Hilb, pt, hnat, N, ι, hι⟩ := hD₀ m hm
  haveI : IsClosedImmersion ι := hι

  refine ⟨Hilb, ι ≫ ProjSpace.π ℤ N, pt, hbc, ?_, ?_, ?_, ?_, ?_, N, ι, hι, rfl⟩
  ·
    intro A B _ _ φ x y
    refine ⟨hnat A B φ x y, fun h => ?_⟩
    obtain ⟨y', hy'⟩ := hbc A B φ x
    have hyy' : y' = y := (pt B).injective ((hnat A B φ x y' hy').trans h.symm)
    rw [← hyy']
    exact hy'
  ·
    intro A _ x
    exact specZIsTerminal.hom_ext _ _
  ·
    infer_instance
  ·
    haveI : IsNoetherianRing (CommRingCat.of ℤ) := inferInstanceAs (IsNoetherianRing ℤ)
    haveI : IsLocallyNoetherian (Spec (CommRingCat.of ℤ)) := inferInstance
    infer_instance
  ·
    intro F
    exact AlgebraicGeometry.exists_isAffineOpen_forall_mem_of_isAffineHom_proj
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ) ι F
end S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf
end FermatProofs
end
section
attribute [-simp] CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst

set_option autoImplicit false

open MvPolynomial CategoryTheory AlgebraicGeometry open AlgebraicGeometry.HilbertFunctor hiding exists_scheme_represents_and_isClosedImmersion_toProjSpace_hilbertFunctionOf
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.HilbertFunctor.exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf
    (n : ℕ) (P : Polynomial ℚ)
    (hP : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ D₀ : ℕ, ∀ m : ℕ, D₀ ≤ m →
      ∃ (Hilb : Scheme.{0}) (p : Hilb ⟶ Spec (CommRingCat.of ℤ))
        (pt : ∀ (A : Type) [CommRing A],
          Point A n (hilbertFunctionOf n P m) ≃ (Spec (CommRingCat.of A) ⟶ Hilb)),
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)),
            ∃ y : Point B n (hilbertFunctionOf n P m), y.I = Ideal.map (MvPolynomial.map φ) x.I) ∧
        (∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B)
            (x : Point A n (hilbertFunctionOf n P m)) (y : Point B n (hilbertFunctionOf n P m)),
            y.I = Ideal.map (MvPolynomial.map φ) x.I ↔
            pt B y = Spec.map (CommRingCat.ofHom φ) ≫ pt A x) ∧
        (∀ (A : Type) [CommRing A] (x : Point A n (hilbertFunctionOf n P m)),
            pt A x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap ℤ A))) ∧
        IsProper p ∧ LocallyOfFinitePresentation p ∧
        (∀ F : Finset Hilb, ∃ U : Hilb.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        ∃ (N : ℕ) (ι : Hilb ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ)),
          IsClosedImmersion ι ∧ ι ≫ ProjSpace.π ℤ N = p := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_HilbertFunctor_exists_scheme_represents_isProper_locallyOfFinitePresentation_hilbertFunctionOf.solution
end
