import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.IdempotentLifting
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeHopfAlgebras.JacobianGlobalSectionsHopfAlgebra
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HopfAlgebras.CartierReducedness
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian"

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul nsmul_succ nsmul_natural IsTorsionPoint isTorsionPoint_def torsionSubset mem_torsionSubset isTorsionPoint_unit idPoint schemeNsmul schemeNsmul_over schemeKer schemeKerStr pointGroup one_natural mul_assoc mul_one one mul_natural inv one_mul inv_mul_cancel mul"
namespace KerGrp
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f) (n : ℕ)

noncomputable abbrev unit : (Spec (CommRingCat.of R)) ⟶ J := (L.one (𝟙 (Spec (CommRingCat.of R)))).1

private noncomputable abbrev _root_.GoodReductionJacobian.RelativeGroupLaw.KerGrp.fst : L.schemeKer n ⟶ J := pullback.fst (L.schemeNsmul n) (unit L)
p2m_export "GoodReductionJacobian.RelativeGroupLaw.KerGrp" "fst"

noncomputable abbrev k : L.schemeKer n ⟶ (Spec (CommRingCat.of R)) := fst L n ≫ f

noncomputable abbrev incl : SchemeHomOver (k L n) f := ⟨fst L n, rfl⟩

theorem unit_comp_f : unit L ≫ f = 𝟙 (Spec (CommRingCat.of R)) := (L.one (𝟙 (Spec (CommRingCat.of R)))).2

theorem k_eq_schemeKerStr : k L n = L.schemeKerStr n := by
  change fst L n ≫ f = pullback.snd (L.schemeNsmul n) (unit L)
  have h := pullback.condition (f := L.schemeNsmul n) (g := unit L)
  have h2 : fst L n ≫ L.schemeNsmul n ≫ f = pullback.snd (L.schemeNsmul n) (unit L) ≫ unit L ≫ f := by
    rw [← Category.assoc, h, Category.assoc]
  rwa [L.schemeNsmul_over, unit_comp_f, Category.comp_id] at h2

scoped instance mono_unit : Mono (unit L) := by
  haveI : IsSplitMono (unit L) := IsSplitMono.mk' ⟨f, unit_comp_f L⟩
  infer_instance

scoped instance mono_fst : Mono (fst L n) := pullback.fst_of_mono

variable {T : Scheme.{u}} (t : T ⟶ (Spec (CommRingCat.of R)))

theorem nsmul_coe (x : SchemeHomOver t f) : (L.nsmul t n x).1 = x.1 ≫ L.schemeNsmul n := by
  have h := L.nsmul_natural f t x.1 x.2 n idPoint
  have hx : GoodReductionJacobian.schemeHomOverComp x.1 x.2 (idPoint : SchemeHomOver f f) = x := by
    apply Subtype.ext
    simp
  rw [hx] at h
  rw [← h]
  rfl

theorem one_coe : (L.one t).1 = t ≫ unit L := by
  have h := L.one_natural (𝟙 (Spec (CommRingCat.of R))) t t (Category.comp_id t)
  rw [← h]
  rfl

theorem isTorsionPoint_iff_comp (x : SchemeHomOver t f) :
    L.IsTorsionPoint t n x ↔ x.1 ≫ L.schemeNsmul n = t ≫ unit L := by
  rw [L.isTorsionPoint_def]
  constructor
  · intro h
    rw [← nsmul_coe, h, one_coe]
  · intro h
    apply Subtype.ext
    rw [nsmul_coe, h, one_coe]

noncomputable abbrev ι (y : SchemeHomOver t (k L n)) : SchemeHomOver t f :=
  NeronModelInfra.schemeHomOverComp y (incl L n)

theorem ι_coe (y : SchemeHomOver t (k L n)) : (ι L n t y).1 = y.1 ≫ fst L n := rfl

theorem ι_injective : Function.Injective (ι L n t) := by
  intro y y' h
  have h1 : y.1 ≫ fst L n = y'.1 ≫ fst L n := by rw [← ι_coe, ← ι_coe, h]
  exact Subtype.ext ((cancel_mono _).mp h1)

theorem ι_mem (y : SchemeHomOver t (k L n)) : ι L n t y ∈ L.torsionSubset t n := by
  rw [L.mem_torsionSubset, isTorsionPoint_iff_comp, ι_coe, Category.assoc, pullback.condition,
    ← Category.assoc]
  congr 1
  have h2 : y.1 ≫ k L n = t := y.2
  have h3 : k L n = pullback.snd (L.schemeNsmul n) (unit L) := k_eq_schemeKerStr L n
  exact (congrArg (fun g => y.1 ≫ g) h3).symm.trans h2

private noncomputable def _root_.GoodReductionJacobian.RelativeGroupLaw.KerGrp.lift (x : SchemeHomOver t f) (hx : x ∈ L.torsionSubset t n) : SchemeHomOver t (k L n) :=
  ⟨pullback.lift x.1 t ((isTorsionPoint_iff_comp L n t x).mp hx), by
    change pullback.lift _ _ _ ≫ fst L n ≫ f = t
    rw [← Category.assoc, pullback.lift_fst, x.2]⟩

p2m_export "GoodReductionJacobian.RelativeGroupLaw.KerGrp" "lift"
@[scoped simp] theorem ι_lift (x : SchemeHomOver t f) (hx : x ∈ L.torsionSubset t n) :
    ι L n t (lift L n t x hx) = x := by
  apply Subtype.ext
  rw [ι_coe]
  exact pullback.lift_fst _ _ _

theorem lift_ι (y : SchemeHomOver t (k L n)) : lift L n t (ι L n t y) (ι_mem L n t y) = y :=
  ι_injective L n t (ι_lift L n t _ _)

variable (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ (Spec (CommRingCat.of R))) (x y : SchemeHomOver t f), L.mul t x y = L.mul t y x)

theorem nsmul_eq_pow (x : SchemeHomOver t f) :
    L.nsmul t n x = (letI := L.pointGroup t; x ^ n) := by
  letI := L.pointGroup t
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [L.nsmul_succ, pow_succ]
    change L.mul t (L.nsmul t m x) x = L.mul t (x ^ m) x
    rw [ih]

include hcomm in
theorem mul_mem {x y : SchemeHomOver t f} (hx : x ∈ L.torsionSubset t n) (hy : y ∈ L.torsionSubset t n) :
    L.mul t x y ∈ L.torsionSubset t n := by
  letI := L.pointGroup t
  haveI : Std.Commutative (α := SchemeHomOver t f) (· * ·) := ⟨fun a b => hcomm t a b⟩
  rw [L.mem_torsionSubset, L.isTorsionPoint_def, nsmul_eq_pow] at hx hy ⊢
  change (x * y) ^ n = 1
  change x ^ n = 1 at hx
  change y ^ n = 1 at hy
  rw [Commute.mul_pow (hcomm t x y), hx, hy]
  exact _root_.mul_one (1 : SchemeHomOver t f)

theorem one_mem : L.one t ∈ L.torsionSubset t n := L.isTorsionPoint_unit t n

theorem inv_mem {x : SchemeHomOver t f} (hx : x ∈ L.torsionSubset t n) : L.inv t x ∈ L.torsionSubset t n := by
  letI := L.pointGroup t
  rw [L.mem_torsionSubset, L.isTorsionPoint_def, nsmul_eq_pow] at hx ⊢
  change x⁻¹ ^ n = 1
  change x ^ n = 1 at hx
  rw [inv_pow, hx, inv_one]

noncomputable def law : RelativeGroupLaw R (k L n) where
  mul t y y' := lift L n t (L.mul t (ι L n t y) (ι L n t y')) (mul_mem L n t hcomm (ι_mem L n t y) (ι_mem L n t y'))
  one t := lift L n t (L.one t) (one_mem L n t)
  inv t y := lift L n t (L.inv t (ι L n t y)) (inv_mem L n t (ι_mem L n t y))
  mul_assoc t x y z := by
    apply ι_injective L n t
    simp only [ι_lift]
    exact L.mul_assoc t _ _ _
  one_mul t x := by
    apply ι_injective L n t
    simp only [ι_lift]
    exact L.one_mul t _
  mul_one t x := by
    apply ι_injective L n t
    simp only [ι_lift]
    exact L.mul_one t _
  inv_mul_cancel t x := by
    apply ι_injective L n t
    simp only [ι_lift]
    exact L.inv_mul_cancel t _
  mul_natural t t' ψ hψ x y := by
    apply ι_injective L n t'
    have hι : ∀ z : SchemeHomOver t (k L n),
        ι L n t' (GoodReductionJacobian.schemeHomOverComp ψ hψ z) =
          GoodReductionJacobian.schemeHomOverComp ψ hψ (ι L n t z) := by
      intro z
      apply Subtype.ext
      simp
    rw [hι, ι_lift, ι_lift, L.mul_natural t t' ψ hψ, hι, hι]

theorem ι_law_mul (y y' : SchemeHomOver t (k L n)) :
    ι L n t ((law L n hcomm).mul t y y') = L.mul t (ι L n t y) (ι L n t y') :=
  ι_lift L n t _ (mul_mem L n t hcomm (ι_mem L n t y) (ι_mem L n t y'))

end GoodReductionJacobian.RelativeGroupLaw.KerGrp
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian.RelativeGroupLaw.KerGrp"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian"

open _root_.GoodReductionJacobian.RelativeGroupLaw _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.GoodReductionJacobian.RelativeGroupLaw in

theorem solution
    {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) :
    ∃ LK : RelativeGroupLaw R (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f),
      pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f = L.schemeKerStr n ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f)),
        LK.mul t x y = LK.mul t y x) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f)),
        NeronModelInfra.schemeHomOverComp (LK.mul t x y) (⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩ : SchemeHomOver (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩)
            (NeronModelInfra.schemeHomOverComp y ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        Function.Injective (fun y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) =>
          NeronModelInfra.schemeHomOverComp y (⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩ : SchemeHomOver (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) f))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
        x ∈ L.torsionSubset t n ↔
          ∃ y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f), NeronModelInfra.schemeHomOverComp y ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩ = x) := by
  refine ⟨KerGrp.law L n hcomm, KerGrp.k_eq_schemeKerStr L n, ?_, ?_, ?_, ?_⟩
  · intro T t x y
    apply KerGrp.ι_injective L n t
    rw [KerGrp.ι_law_mul, KerGrp.ι_law_mul]
    exact hcomm t _ _
  · intro T t x y
    exact KerGrp.ι_law_mul L n t hcomm x y
  · intro T t
    exact KerGrp.ι_injective L n t
  · intro T t x
    constructor
    · intro hx
      exact ⟨KerGrp.lift L n t x hx, KerGrp.ι_lift L n t x hx⟩
    · rintro ⟨y, rfl⟩
      exact KerGrp.ι_mem L n t y
end S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff
    {R : Type u} [CommRing R] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) :
    ∃ LK : RelativeGroupLaw R (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f),
      pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f = L.schemeKerStr n ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f)),
        LK.mul t x y = LK.mul t y x) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f)),
        NeronModelInfra.schemeHomOverComp (LK.mul t x y) (⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩ : SchemeHomOver (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) f) =
          L.mul t (NeronModelInfra.schemeHomOverComp x ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩)
            (NeronModelInfra.schemeHomOverComp y ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        Function.Injective (fun y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) =>
          NeronModelInfra.schemeHomOverComp y (⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩ : SchemeHomOver (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) f))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f),
        x ∈ L.torsionSubset t n ↔
          ∃ y : SchemeHomOver t (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f), NeronModelInfra.schemeHomOverComp y ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩ = x) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff.solution
end
section
namespace FermatProofs.S_HenselianLocalRing_exists_isIdempotentElem_moduleFinite_quotient_of_quasiFinite

set_option autoImplicit false

namespace FinitePart

open IsLocalRing

theorem exists_isIdempotentElem_notMem_iff {C : Type*} [CommRing C] [IsArtinianRing C]
    (T : Set (Ideal C)) :
    ∃ e : C, IsIdempotentElem e ∧ ∀ 𝔫 : Ideal C, 𝔫.IsMaximal → (e ∉ 𝔫 ↔ 𝔫 ∈ T) := by
  classical
  let χ : (∀ I : MaximalSpectrum C, C ⧸ I.asIdeal) := fun I => if I.asIdeal ∈ T then 1 else 0
  have hχ : IsIdempotentElem χ := by
    rw [IsIdempotentElem]
    funext I
    simp only [Pi.mul_apply, χ]
    split_ifs <;> simp
  let y : C ⧸ nilradical C := (IsArtinianRing.quotNilradicalEquivPi C).symm χ
  have hy : IsIdempotentElem y := hχ.map _
  obtain ⟨e, he, hey⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (nilradical C))
    (fun x hx => by
      rw [Ideal.mk_ker] at hx
      exact mem_nilradical.mp hx)
    y (RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective y)) hy
  refine ⟨e, he, fun 𝔫 h𝔫 => ?_⟩
  let I : MaximalSpectrum C := ⟨𝔫, h𝔫⟩
  have h1 : (IsArtinianRing.quotNilradicalEquivPi C (Ideal.Quotient.mk _ e)) I =
      Ideal.Quotient.mk 𝔫 e := rfl
  rw [hey] at h1
  have h2 : (IsArtinianRing.quotNilradicalEquivPi C) y = χ := by
    simp only [y, AlgEquiv.apply_symm_apply]
  rw [h2] at h1

  haveI : 𝔫.IsMaximal := h𝔫
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h1]
  simp only [χ, I]
  constructor
  · intro h
    by_contra hT
    rw [if_neg hT] at h
    exact h rfl
  · intro h
    rw [if_pos h]
    exact one_ne_zero

section finiteAlg

theorem map_maximalIdeal_le_of_isMaximal {R : Type*} [CommRing R] [IsLocalRing R]
    {A : Type*} [CommRing A] [Algebra R A] [Module.Finite R A] (𝔑 : Ideal A) [𝔑.IsMaximal] :
    (maximalIdeal R).map (algebraMap R A) ≤ 𝔑 := by
  rw [Ideal.map_le_iff_le_comap]
  have : (𝔑.comap (algebraMap R A)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal 𝔑
  rw [IsLocalRing.eq_maximalIdeal this]

theorem exists_isIdempotentElem_notMem_iff_of_moduleFinite (R : Type*) [CommRing R] [HenselianLocalRing R]
    {A : Type*} [CommRing A] [Algebra R A] [Module.Finite R A] (T : Set (Ideal A)) :
    ∃ ε : A, IsIdempotentElem ε ∧ ∀ 𝔑 : Ideal A, 𝔑.IsMaximal → (ε ∉ 𝔑 ↔ 𝔑 ∈ T) := by
  set 𝔪A : Ideal A := (maximalIdeal R).map (algebraMap R A) with h𝔪A
  set κ := ResidueField R

  let j : κ →+* A ⧸ 𝔪A := Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk 𝔪A).comp (algebraMap R A)) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha)
  letI : Algebra κ (A ⧸ 𝔪A) := j.toAlgebra
  haveI : IsScalarTower R κ (A ⧸ 𝔪A) := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  haveI : Module.Finite κ (A ⧸ 𝔪A) := Module.Finite.of_restrictScalars_finite R κ (A ⧸ 𝔪A)
  haveI : IsArtinianRing (A ⧸ 𝔪A) := IsArtinianRing.of_finite κ (A ⧸ 𝔪A)

  set Tbar : Set (Ideal (A ⧸ 𝔪A)) := {𝔫 | 𝔫.comap (Ideal.Quotient.mk 𝔪A) ∈ T} with hTbar
  obtain ⟨ē, hē, hēT⟩ := exists_isIdempotentElem_notMem_iff Tbar

  obtain ⟨ε, ⟨hε, hεē⟩, -⟩ :=
    HenselianLocalRing.existsUnique_isIdempotentElem_mk_eq_of_moduleFinite (R := R) ē hē
  refine ⟨ε, hε, fun 𝔑 h𝔑 => ?_⟩
  haveI : 𝔑.IsMaximal := h𝔑
  have hle : 𝔪A ≤ 𝔑 := map_maximalIdeal_le_of_isMaximal 𝔑
  have hsurj : Function.Surjective (Ideal.Quotient.mk 𝔪A) := Ideal.Quotient.mk_surjective

  have hcomap : (𝔑.map (Ideal.Quotient.mk 𝔪A)).comap (Ideal.Quotient.mk 𝔪A) = 𝔑 := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hle]
  have hmax : (𝔑.map (Ideal.Quotient.mk 𝔪A)).IsMaximal := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj h𝔑 with h | h
    · exfalso
      apply h𝔑.ne_top
      rw [← hcomap, h, Ideal.comap_top]
    · exact h
  have hmem : ε ∈ 𝔑 ↔ ē ∈ 𝔑.map (Ideal.Quotient.mk 𝔪A) := by
    rw [← hεē, ← Ideal.mem_comap, hcomap]
  rw [hmem, hēT _ hmax, hTbar, Set.mem_setOf_eq, hcomap]

end finiteAlg

section finitePart

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {S : Type*} [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [Algebra.QuasiFinite R S]

theorem exists_finitePart :
    ∃ e : S, IsIdempotentElem e ∧
      Module.Finite R (S ⧸ Ideal.span ({1 - e} : Set S)) ∧
      ∀ 𝔮 : Ideal S, 𝔮.IsPrime → 𝔮.comap (algebraMap R S) = maximalIdeal R → e ∉ 𝔮 := by
  classical

  set T : Set (Ideal S) := (maximalIdeal R).primesOver S with hT
  have hTfin : T.Finite := Algebra.QuasiFinite.finite_primesOver (maximalIdeal R)
  have hTmem : ∀ 𝔮 : Ideal S, 𝔮 ∈ T ↔ 𝔮.IsPrime ∧ 𝔮.comap (algebraMap R S) = maximalIdeal R := by
    intro 𝔮
    rw [hT, Ideal.primesOver, Set.mem_setOf_eq, Ideal.liesOver_iff, Ideal.under_def, eq_comm]

  obtain ⟨X, hX⟩ := Algebra.FiniteType.out (R := R) (A := S)

  have hZMT : ∀ 𝔮 ∈ T, ∃ r ∉ 𝔮, IsIntegral R r ∧ ∀ x : S, ∃ m : ℕ, IsIntegral R (r ^ m * x) := by
    intro 𝔮 h𝔮
    haveI : 𝔮.IsPrime := ((hTmem 𝔮).mp h𝔮).1
    exact Algebra.zariskisMainProperty_iff.mp (Algebra.ZariskisMainProperty.of_finiteType 𝔮)
  choose! r hr𝔮 hrint hrx using hZMT
  choose! m hm using hrx

  set G : Set S := (r '' T) ∪ ((fun p : Ideal S × S => r p.1 ^ m p.1 p.2 * p.2) '' (T ×ˢ (↑X : Set S)))
    with hG
  have hFiniteAdelicSubgroup : G.Finite :=
    (hTfin.image r).union ((hTfin.prod X.finite_toSet).image _)
  have hGint : ∀ g ∈ G, IsIntegral R g := by
    rintro g (⟨𝔮, h𝔮, rfl⟩ | ⟨⟨𝔮, x⟩, ⟨h𝔮, -⟩, rfl⟩)
    · exact hrint 𝔮 h𝔮
    · exact hm 𝔮 h𝔮 x
  set A : Subalgebra R S := Algebra.adjoin R G with hA
  haveI hAfin : Module.Finite R A :=
    ⟨(Submodule.fg_top _).mpr (fg_adjoin_of_finite hFiniteAdelicSubgroup hGint)⟩
  have hrA : ∀ 𝔮 ∈ T, r 𝔮 ∈ A := fun 𝔮 h𝔮 =>
    Algebra.subset_adjoin (Or.inl ⟨𝔮, h𝔮, rfl⟩)
  have hrxA : ∀ 𝔮 ∈ T, ∀ x ∈ X, r 𝔮 ^ m 𝔮 x * x ∈ A := fun 𝔮 h𝔮 x hx =>
    Algebra.subset_adjoin (Or.inr ⟨⟨𝔮, x⟩, ⟨h𝔮, hx⟩, rfl⟩)

  set TA : Set (Ideal A) := (fun 𝔮 : Ideal S => 𝔮.comap (A.val : A →+* S)) '' T with hTA
  obtain ⟨ε, hε, hεT⟩ := exists_isIdempotentElem_notMem_iff_of_moduleFinite R TA

  have hkey : ∀ x ∈ X, (ε : S) * x ∈ A := by
    intro x hx

    let J : Ideal A :=
      { carrier := {a : A | (a : S) * x ∈ A}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq, Subalgebra.coe_add, add_mul]
          exact A.add_mem ha hb
        zero_mem' := by simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero, zero_mul]; exact A.zero_mem
        smul_mem' := fun c {a} ha => by
          simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
          exact A.mul_mem c.2 ha }
    have hJmem : ∀ a : A, a ∈ J ↔ (a : S) * x ∈ A := fun a => Iff.rfl

    have htop : J ⊔ Ideal.span {1 - ε} = ⊤ := by
      by_contra hne
      obtain ⟨𝔑, h𝔑, hle⟩ := Ideal.exists_le_maximal _ hne
      have h1ε : 1 - ε ∈ 𝔑 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have hε𝔑 : ε ∉ 𝔑 := by
        intro h
        apply h𝔑.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : A) = (1 - ε) + ε := by ring
        rw [this]
        exact 𝔑.add_mem h1ε h
      obtain ⟨𝔮, h𝔮T, rfl⟩ := (hεT 𝔑 h𝔑).mp hε𝔑

      have hrJ : (⟨r 𝔮 ^ m 𝔮 x, A.pow_mem (hrA 𝔮 h𝔮T) _⟩ : A) ∈ J := by
        rw [hJmem]
        exact hrxA 𝔮 h𝔮T x hx
      have hr𝔑 := hle (Ideal.mem_sup_left hrJ)
      rw [Ideal.mem_comap] at hr𝔑
      haveI : 𝔮.IsPrime := ((hTmem 𝔮).mp h𝔮T).1
      exact hr𝔮 𝔮 h𝔮T (Ideal.IsPrime.mem_of_pow_mem ‹𝔮.IsPrime› _ hr𝔑)
    have h1 : (1 : A) ∈ J ⊔ Ideal.span {1 - ε} := htop ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have hεJ : ε ∈ J := by
      have : ε = ε * a := by
        calc ε = ε * (a + c * (1 - ε)) := by rw [hab, mul_one]
          _ = ε * a + c * (ε - ε * ε) := by ring
          _ = ε * a := by rw [hε.eq, sub_self, mul_zero, add_zero]
      rw [this]
      exact J.mul_mem_left ε ha
    exact (hJmem ε).mp hεJ

  set e : S := (ε : S) with he
  have heid : IsIdempotentElem e := by
    rw [IsIdempotentElem, he, ← Subalgebra.coe_mul, hε.eq]
  set φ : A →ₐ[R] S ⧸ Ideal.span ({1 - e} : Set S) :=
    (Ideal.Quotient.mkₐ R (Ideal.span ({1 - e} : Set S))).comp A.val with hφ
  have hφsurj : Function.Surjective φ := by
    have hrange : φ.range = ⊤ := by
      have hψ : Function.Surjective (Ideal.Quotient.mkₐ R (Ideal.span ({1 - e} : Set S))) :=
        Ideal.Quotient.mkₐ_surjective R _
      have htop' : Algebra.adjoin R
          ((Ideal.Quotient.mkₐ R (Ideal.span ({1 - e} : Set S))) '' (↑X : Set S)) = ⊤ := by
        rw [Algebra.adjoin_image, hX, Algebra.map_top, AlgHom.range_eq_top]
        exact hψ
      rw [eq_top_iff, ← htop', Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨e * x, hkey x hx⟩, ?_⟩
      change φ ⟨e * x, hkey x hx⟩ = Ideal.Quotient.mkₐ R (Ideal.span ({1 - e} : Set S)) x
      rw [hφ, AlgHom.comp_apply, Subalgebra.coe_val, Ideal.Quotient.mkₐ_eq_mk]
      change Ideal.Quotient.mk (Ideal.span ({1 - e} : Set S)) (e * x) = _
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
      exact ⟨-x, by ring⟩
    intro y
    have : y ∈ φ.range := hrange ▸ Algebra.mem_top
    exact this
  refine ⟨e, heid, Module.Finite.of_surjective φ.toLinearMap hφsurj, ?_⟩
  intro 𝔮 h𝔮 h𝔮m he𝔮
  have h𝔮T : 𝔮 ∈ T := (hTmem 𝔮).mpr ⟨h𝔮, h𝔮m⟩
  have hmax : (𝔮.comap (A.val : A →+* S)).IsMaximal := by
    haveI : (𝔮.comap (A.val : A →+* S)).IsPrime := Ideal.comap_isPrime _ 𝔮
    apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R)
    rw [Ideal.comap_comap]
    have : (A.val : A →+* S).comp (algebraMap R A) = algebraMap R S := A.val.comp_algebraMap
    rw [this, h𝔮m]
    exact IsLocalRing.maximalIdeal.isMaximal R
  have := (hεT _ hmax).mpr ⟨𝔮, h𝔮T, rfl⟩
  exact this he𝔮

end finitePart

end FinitePart

universe u v

theorem solution
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] :
    ∃ e : S, IsIdempotentElem e ∧
      Module.Finite R (S ⧸ Ideal.span ({1 - e} : Set S)) ∧
      ∀ 𝔮 : Ideal S, 𝔮.IsPrime → 𝔮.comap (algebraMap R S) = IsLocalRing.maximalIdeal R → e ∉ 𝔮 :=
  FinitePart.exists_finitePart
end S_HenselianLocalRing_exists_isIdempotentElem_moduleFinite_quotient_of_quasiFinite
end FermatProofs
end
section

universe u v

theorem HenselianLocalRing.exists_isIdempotentElem_moduleFinite_quotient_of_quasiFinite
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {S : Type v} [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] :
    ∃ e : S, IsIdempotentElem e ∧
      Module.Finite R (S ⧸ Ideal.span ({1 - e} : Set S)) ∧
      ∀ 𝔮 : Ideal S, 𝔮.IsPrime → 𝔮.comap (algebraMap R S) = IsLocalRing.maximalIdeal R → e ∉ 𝔮 := by p2m_exact_reverting @_root_.FermatProofs.S_HenselianLocalRing_exists_isIdempotentElem_moduleFinite_quotient_of_quasiFinite.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_disjoint_cover_of_locallyQuasiFinite_of_henselianLocalRing

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.opensRange_homOfLE Spec.map_preimage Surjective Spec.map_apply IsProper Scheme.Opens.range_ι Scheme.Hom LocallyQuasiFinite UniversallyClosed IsFinite QuasiCompact isPullback_morphismRestrict LocallyOfFiniteType Spec Spec.map Scheme QuasiCompact.compactSpace_of_compactSpace IsOpenImmersion universallyClosed_eq IsSeparated Spec.preimage HasRingHomProperty.Spec_iff Scheme.Hom.continuous IsFinite.SpecMap_iff Scheme.Opens.ι_apply IsAffineOpen Scheme.homOfLE_ι_assoc Scheme.Opens HasRingHomProperty Scheme.Hom.isoOpensRange_hom_ι IsFinite.of_isProper_of_locallyQuasiFinite Scheme.Hom.comp_apply Scheme.Hom.coe_opensRange"
p2m_open "AlgebraicGeometry"

namespace QFHens

theorem universallyClosed_of_finite_cover {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} [Finite ι]
    {V : ι → Scheme.{u}} (q : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (q i)]
    (hcov : ⋃ i, Set.range (q i) = Set.univ) (hUC : ∀ i, UniversallyClosed (q i ≫ f)) :
    UniversallyClosed f := by

  let U : ι → X.Opens := fun i ↦ (q i).opensRange
  have hU : ∀ i, UniversallyClosed ((U i).ι ≫ f) := fun i ↦ by
    have e : (U i).ι = (q i).isoOpensRange.inv ≫ q i :=
      (Iso.eq_inv_comp _).mpr (Scheme.Hom.isoOpensRange_hom_ι (q i))
    rw [e, Category.assoc, MorphismProperty.cancel_left_of_respectsIso @UniversallyClosed]
    exact hUC i
  have hUcov : ⋃ i, (U i : Set X) = Set.univ := by
    simpa only [U, Scheme.Hom.coe_opensRange] using hcov
  rw [universallyClosed_eq]
  intro X' Y' i₁ i₂ f' H

  have exists_opens_agree_mem : ∀ i, IsClosedMap ((i₁ ⁻¹ᵁ U i).ι ≫ f') := fun i ↦ by
    have sq : IsPullback ((i₁ ⁻¹ᵁ U i).ι ≫ f') (i₁ ∣_ U i) i₂ ((U i).ι ≫ f) :=
      ((isPullback_morphismRestrict i₁ (U i)).paste_vert H.flip).flip
    have := hU i
    rw [universallyClosed_eq] at this
    exact this _ _ _ sq

  have hcovX' : ∀ x : X', ∃ i, x ∈ i₁ ⁻¹ᵁ U i := fun x ↦ by
    have hx : i₁ x ∈ ⋃ i, (U i : Set X) := hUcov ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩

  intro C hC
  have : f' '' C = ⋃ i, ((i₁ ⁻¹ᵁ U i).ι ≫ f') '' (((i₁ ⁻¹ᵁ U i).ι) ⁻¹' C) := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Scheme.Hom.comp_apply,
      Scheme.Opens.ι_apply]
    constructor
    · rintro ⟨x, hxC, rfl⟩
      obtain ⟨i, hi⟩ := hcovX' x
      exact ⟨i, ⟨x, hi⟩, hxC, rfl⟩
    · rintro ⟨i, x, hxC, rfl⟩
      exact ⟨x.1, hxC, rfl⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun i ↦ exists_opens_agree_mem i _ (hC.preimage (Scheme.Hom.continuous _))

theorem affine_piece {R : Type u} [CommRing R] [HenselianLocalRing R] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of R)) [LocallyOfFiniteType g] [LocallyQuasiFinite g] [IsSeparated g]
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ V : X.Opens, V ≤ U ∧ IsFinite (V.ι ≫ g) ∧ IsClosed (V : Set X) ∧
      ∀ x : X, x ∈ U → g x = IsLocalRing.closedPoint R → x ∈ V := by
  classical
  let φ : CommRingCat.of R ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ g)
  have hφ : Spec.map φ = hU.fromSpec ≫ g := Spec.map_preimage _
  letI alg : Algebra R Γ(X, U) := φ.hom.toAlgebra
  haveI : Algebra.FiniteType R Γ(X, U) := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  haveI : Algebra.QuasiFinite R Γ(X, U) := by
    have : LocallyQuasiFinite (Spec.map φ) := by rw [hφ]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mp this
  obtain ⟨e, he, hfin, hprime⟩ :=
    HenselianLocalRing.exists_isIdempotentElem_moduleFinite_quotient_of_quasiFinite
      (R := R) (S := Γ(X, U))

  let L : Type u := Localization.Away e
  let ψ : Spec (.of L) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) L)) ≫ hU.fromSpec
  have hψg : ψ ≫ g = Spec.map (φ ≫ CommRingCat.ofHom (algebraMap Γ(X, U) L)) := by
    simp only [ψ, Category.assoc, ← hφ, Spec.map_comp]
  haveI hfinψ : IsFinite (ψ ≫ g) := by
    rw [hψg, IsFinite.SpecMap_iff, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    suffices hL : Module.Finite R L by
      have h := RingHom.finite_algebraMap.mpr hL
      rwa [IsScalarTower.algebraMap_eq R Γ(X, U) L] at h
    have h1 : algebraMap Γ(X, U) L (1 - e) = 0 := by
      have hu := IsLocalization.Away.algebraMap_isUnit (S := L) e
      rw [← hu.mul_left_eq_zero, ← map_mul, sub_mul, one_mul, he.eq, sub_self, map_zero]
    have hker : ∀ a ∈ Ideal.span ({1 - e} : Set Γ(X, U)),
        (IsScalarTower.toAlgHom R Γ(X, U) L) a = 0 := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [h1]
    let qh : (Γ(X, U) ⧸ Ideal.span ({1 - e} : Set Γ(X, U))) →ₐ[R] L :=
      Ideal.Quotient.liftₐ _ (IsScalarTower.toAlgHom R Γ(X, U) L) hker
    have hsurj : Function.Surjective qh := by
      intro y
      obtain ⟨s, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he (S := L) y
      exact ⟨Ideal.Quotient.mk _ s, rfl⟩
    exact Module.Finite.of_surjective qh.toLinearMap hsurj
  refine ⟨ψ.opensRange, ?_, ?_, ?_, ?_⟩
  ·
    change (ψ.opensRange : Set X) ⊆ U
    rw [Scheme.Hom.coe_opensRange, ← hU.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ y).symm⟩
  ·
    rw [(Iso.eq_inv_comp _).mpr (Scheme.Hom.isoOpensRange_hom_ι ψ), Category.assoc,
      MorphismProperty.cancel_left_of_respectsIso @IsFinite]
    exact hfinψ
  ·
    rw [Scheme.Hom.coe_opensRange]
    have : UniversallyClosed ψ := .of_comp_of_isSeparated ψ g
    exact ψ.isClosedMap.isClosed_range
  ·
    intro x hxU hgx
    change x ∈ (ψ.opensRange : Set X)
    rw [Scheme.Hom.coe_opensRange]
    set p := hU.primeIdealOf ⟨x, hxU⟩ with hpdef
    have hp : hU.fromSpec p = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    have hep : e ∉ p.asIdeal := by
      refine hprime p.asIdeal inferInstance ?_
      change Ideal.comap φ.hom p.asIdeal = _
      rw [← PrimeSpectrum.comap_asIdeal, ← Spec.map_apply, hφ, Scheme.Hom.comp_apply, hp, hgx]
      rfl
    have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) L))) =
        (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum Γ(X, U))) := by
      rw [← PrimeSpectrum.localization_away_comap_range L e]
      congr 1
    obtain ⟨y, hy⟩ : p ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) L))) := by
      rw [hrange]; exact hep
    exact ⟨y, by rw [Scheme.Hom.comp_apply, hy, hp]⟩

end QFHens

end AlgebraicGeometry

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_disjoint_cover_of_locallyQuasiFinite_of_henselianLocalRing.AlgebraicGeometry"

theorem solution
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of R))
    [LocallyOfFiniteType g] [LocallyQuasiFinite g] [IsSeparated g] [QuasiCompact g] :
    ∃ (Xf X' : Scheme.{u}) (i : Xf ⟶ X) (j : X' ⟶ X) (_ : IsOpenImmersion i)
      (_ : IsOpenImmersion j),
      IsFinite (i ≫ g) ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      Disjoint (Set.range i) (Set.range j) ∧
      IsLocalRing.closedPoint R ∉ Set.range (j ≫ g) := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace g

  obtain ⟨t, ht⟩ : ∃ t : Finset X.affineOpens, ∀ x : X, ∃ W ∈ t, x ∈ (W : X.Opens) := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun W : X.affineOpens ↦ ((W : X.Opens) : Set X)) (fun W ↦ (W : X.Opens).isOpen)
      (fun x _ ↦ by
        obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
        exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hxW⟩)
    refine ⟨t, fun x ↦ ?_⟩
    simpa [Set.mem_iUnion] using ht (Set.mem_univ x)
  choose V hVle hVfin hVcl hVmem using fun W : X.affineOpens ↦ QFHens.affine_piece g W.2
  let Xf : X.Opens := ⨆ W : t, V W.1
  have hXfcl : IsClosed (Xf : Set X) := by
    rw [Opens.coe_iSup]
    exact isClosed_iUnion_of_finite fun W ↦ hVcl W.1
  let Xo : X.Opens := ⟨(Xf : Set X)ᶜ, hXfcl.isOpen_compl⟩
  have hsp : ∀ x : X, g x = IsLocalRing.closedPoint R → x ∈ Xf := fun x hx ↦ by
    obtain ⟨W, hWt, hxW⟩ := ht x
    exact Opens.mem_iSup.mpr ⟨⟨W, hWt⟩, hVmem W x hxW hx⟩

  haveI : UniversallyClosed (Xf.ι ≫ g) := by
    refine QFHens.universallyClosed_of_finite_cover (Xf.ι ≫ g)
      (fun W : t ↦ X.homOfLE (le_iSup (fun W : t ↦ V W.1) W)) ?_ fun W ↦ ?_
    · apply Set.eq_univ_of_forall
      intro x
      obtain ⟨W, hW⟩ := Opens.mem_iSup.mp x.2
      refine Set.mem_iUnion.mpr ⟨W, ?_⟩
      rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
      show Xf.ι x ∈ V W.1
      rw [Scheme.Opens.ι_apply]
      exact hW
    · rw [Scheme.homOfLE_ι_assoc]
      haveI := hVfin W.1
      infer_instance
  haveI : IsProper (Xf.ι ≫ g) := {}
  have hfin : IsFinite (Xf.ι ≫ g) := IsFinite.of_isProper_of_locallyQuasiFinite _
  refine ⟨Xf, Xo, Xf.ι, Xo.ι, inferInstance, inferInstance, hfin, ?_, ?_, ?_⟩
  · rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact Set.union_compl_self _
  · rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact disjoint_compl_right
  · rintro ⟨y, hy⟩
    rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] at hy
    exact y.2 (hsp _ hy)
end S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_disjoint_cover_of_locallyQuasiFinite_of_henselianLocalRing
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

theorem AlgebraicGeometry.exists_isFinite_isOpenImmersion_disjoint_cover_of_locallyQuasiFinite_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of R))
    [LocallyOfFiniteType g] [LocallyQuasiFinite g] [IsSeparated g] [QuasiCompact g] :
    ∃ (Xf X' : Scheme.{u}) (i : Xf ⟶ X) (j : X' ⟶ X) (_ : IsOpenImmersion i)
      (_ : IsOpenImmersion j),
      IsFinite (i ≫ g) ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      Disjoint (Set.range i) (Set.range j) ∧
      IsLocalRing.closedPoint R ∉ Set.range (j ≫ g) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_disjoint_cover_of_locallyQuasiFinite_of_henselianLocalRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_isClosed_cover_isEmpty_pullback_of_locallyQuasiFinite_of_henselianLocalRing

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of R))
    [LocallyOfFiniteType g] [LocallyQuasiFinite g] [IsSeparated g] [QuasiCompact g] :
    ∃ (Xf X' : Scheme.{u}) (i : Xf ⟶ X) (j : X' ⟶ X) (_ : IsOpenImmersion i)
      (_ : IsOpenImmersion j),
      IsFinite (i ≫ g) ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      Disjoint (Set.range i) (Set.range j) ∧
      IsLocalRing.closedPoint R ∉ Set.range (j ≫ g) ∧
      IsClosed (Set.range i) ∧
      IsEmpty ↑(pullback (j ≫ g)
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by
  obtain ⟨Xf, X', i, j, hi, hj, hfin, hcov, hdisj, hnot⟩ :=
    AlgebraicGeometry.exists_isFinite_isOpenImmersion_disjoint_cover_of_locallyQuasiFinite_of_henselianLocalRing g
  refine ⟨Xf, X', i, j, hi, hj, hfin, hcov, hdisj, hnot, ?_, ?_⟩
  ·
    have hc : Set.range i = (Set.range j)ᶜ := by
      ext x
      refine ⟨fun hx hx' => Set.disjoint_left.mp hdisj hx hx', fun hx => ?_⟩
      exact ((hcov.symm ▸ Set.mem_univ x : x ∈ Set.range i ∪ Set.range j)).resolve_right hx
    rw [hc, isClosed_compl_iff]
    exact j.isOpenEmbedding.isOpen_range
  ·
    refine Scheme.isEmpty_pullback _ _ (Set.disjoint_left.mpr ?_)
    rintro _ ⟨y, rfl⟩ ⟨s, hs⟩
    refine hnot ⟨y, ?_⟩
    rw [← hs, Spec.map_apply, CommRingCat.hom_ofHom, IsLocalRing.PrimeSpectrum.comap_residue]
end S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_isClosed_cover_isEmpty_pullback_of_locallyQuasiFinite_of_henselianLocalRing
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

theorem AlgebraicGeometry.exists_isFinite_isOpenImmersion_isClosed_cover_isEmpty_pullback_of_locallyQuasiFinite_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of R))
    [LocallyOfFiniteType g] [LocallyQuasiFinite g] [IsSeparated g] [QuasiCompact g] :
    ∃ (Xf X' : Scheme.{u}) (i : Xf ⟶ X) (j : X' ⟶ X) (_ : IsOpenImmersion i)
      (_ : IsOpenImmersion j),
      IsFinite (i ≫ g) ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      Disjoint (Set.range i) (Set.range j) ∧
      IsLocalRing.closedPoint R ∉ Set.range (j ≫ g) ∧
      IsClosed (Set.range i) ∧
      IsEmpty ↑(pullback (j ≫ g)
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_isFinite_isOpenImmersion_isClosed_cover_isEmpty_pullback_of_locallyQuasiFinite_of_henselianLocalRing.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X Xf X' T : Scheme.{u}} (g : X ⟶ Spec (.of R))
    (i : Xf ⟶ X) [IsOpenImmersion i] (j : X' ⟶ X)
    (hcover : Set.range i ∪ Set.range j = Set.univ)
    (hempty : IsLocalRing.closedPoint R ∉ Set.range (j ≫ g))
    (f : T ⟶ X) [UniversallyClosed (f ≫ g)] :
    ∃! f' : T ⟶ Xf, f' ≫ i = f := by
  have hicl : IsClosed (Set.range i)ᶜ := by
    rw [isClosed_compl_iff, ← Scheme.Hom.coe_opensRange]
    exact i.opensRange.isOpen
  have hrange : Set.range f ⊆ Set.range i := by
    by_contra hne
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Set.not_subset.mp hne

    have hZ : IsClosed (f ⁻¹' (Set.range i)ᶜ) := hicl.preimage f.continuous
    have himg : IsClosed ((f ≫ g) '' (f ⁻¹' (Set.range i)ᶜ)) := (f ≫ g).isClosedMap _ hZ
    have hmem : IsLocalRing.closedPoint R ∈ (f ≫ g) '' (f ⁻¹' (Set.range i)ᶜ) :=
      (IsLocalRing.specializes_closedPoint ((f ≫ g) t)).mem_closed himg ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hzc⟩ := hmem
    have hzj : f z ∈ Set.range j :=
      ((hcover.symm ▸ Set.mem_univ (f z) : f z ∈ Set.range i ∪ Set.range j)).resolve_left hz
    obtain ⟨x', hx'⟩ := hzj
    exact hempty ⟨x', by rw [Scheme.Hom.comp_apply, hx', ← Scheme.Hom.comp_apply, hzc]⟩
  refine ⟨IsOpenImmersion.lift i f hrange, IsOpenImmersion.lift_fac i f hrange, fun f' hf' ↦ ?_⟩
  rw [← cancel_mono i, hf', IsOpenImmersion.lift_fac]
end S_AlgebraicGeometry_existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

theorem AlgebraicGeometry.existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range
    {R : Type u} [CommRing R] [IsLocalRing R]
    {X Xf X' T : Scheme.{u}} (g : X ⟶ Spec (.of R))
    (i : Xf ⟶ X) [IsOpenImmersion i] (j : X' ⟶ X)
    (hcover : Set.range i ∪ Set.range j = Set.univ)
    (hempty : IsLocalRing.closedPoint R ∉ Set.range (j ≫ g))
    (f : T ⟶ X) [UniversallyClosed (f ≫ g)] :
    ∃! f' : T ⟶ Xf, f' ≫ i = f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_finitePart_schemeKer_of_henselianLocalRing
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HenselianFinitePart

variable {R : Type u} [CommRing R]

theorem inv_natural {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) := by
  letI := G.pointGroup t'
  have h : G.mul t' (GoodReductionJacobian.schemeHomOverComp ψ hψ (G.inv t x))
      (GoodReductionJacobian.schemeHomOverComp ψ hψ x) = G.one t' := by
    rw [← G.mul_natural, G.inv_mul_cancel, G.one_natural]
  exact inv_eq_of_mul_eq_one_left h |>.symm

theorem exists_hopfAlgebra_finitePart_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {K : Scheme.{u}} {gK : K ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType gK] [LocallyQuasiFinite gK] [IsSeparated gK] [QuasiCompact gK] [Flat gK]
    (LK : RelativeGroupLaw R gK)
    (hcommK : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t gK),
      LK.mul t x y = LK.mul t y x) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra R H),
      Module.Finite R H ∧ Module.Flat R H ∧ Coalgebra.IsCocomm R H ∧
      ∃ (j : Spec (CommRingCat.of H) ⟶ K)
        (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
          WithConv (H →ₐ[R] T) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) gK),
        j ≫ gK = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
        IsOpenImmersion j ∧ IsClosedImmersion j ∧
        (∀ x : ↥K, gK.base x = IsLocalRing.closedPoint R → x ∈ Set.range j.base) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
          (e T φ).1 = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T], Function.Injective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] [Module.Finite R T], Function.Surjective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (H →ₐ[R] T)),
          e T (φ * ψ) = LK.mul _ (e T φ) (e T ψ)) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
            (g : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
          (e T' (.toConv (g.comp φ.ofConv))).1 = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).1) := by
  classical

  obtain ⟨Xf, X', i, j', hi, hj', hfin, hcover, hdisj, hempty, hclosed, hemptyfib⟩ :=
    AlgebraicGeometry.exists_isFinite_isOpenImmersion_isClosed_cover_isEmpty_pullback_of_locallyQuasiFinite_of_henselianLocalRing gK
  haveI := hi; haveI := hj'; haveI := hfin
  let iF : SchemeHomOver (i ≫ gK) gK := ⟨i, rfl⟩

  have hinjF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      Function.Injective (fun x : SchemeHomOver t (i ≫ gK) => NeronModelInfra.schemeHomOverComp x iF) := by
    intro T t x y hxy
    apply Subtype.ext
    exact (cancel_mono i).mp (congrArg Subtype.val hxy)

  have hPcond : pullback.fst (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK) = pullback.snd (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK) :=
    pullback.condition
  let p1 : SchemeHomOver (pullback.fst (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK)) gK :=
    ⟨pullback.fst (i ≫ gK) (i ≫ gK) ≫ i, by rw [Category.assoc]⟩
  let p2 : SchemeHomOver (pullback.fst (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK)) gK :=
    ⟨pullback.snd (i ≫ gK) (i ≫ gK) ≫ i, by rw [Category.assoc, ← hPcond]⟩
  let M : SchemeHomOver (pullback.fst (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK)) gK := LK.mul _ p1 p2
  haveI : UniversallyClosed (M.1 ≫ gK) := by rw [M.2]; infer_instance
  obtain ⟨m', hm', -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range
    gK i j' hcover hempty M.1

  let O1 : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) gK := LK.one (𝟙 _)
  haveI : UniversallyClosed (O1.1 ≫ gK) := by rw [O1.2]; infer_instance
  obtain ⟨o', ho', -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range
    gK i j' hcover hempty O1.1

  let Iv : SchemeHomOver (i ≫ gK) gK := LK.inv (i ≫ gK) iF
  haveI : UniversallyClosed (Iv.1 ≫ gK) := by rw [Iv.2]; infer_instance
  obtain ⟨v', hv', -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range
    gK i j' hcover hempty Iv.1
  have hm'K : m' ≫ i ≫ gK = pullback.fst (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK) := by rw [← Category.assoc, hm', M.2]
  have ho'K : o' ≫ i ≫ gK = 𝟙 _ := by rw [← Category.assoc, ho', O1.2]
  have hv'K : v' ≫ i ≫ gK = i ≫ gK := by rw [← Category.assoc, hv', Iv.2]

  let mulF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      SchemeHomOver t (i ≫ gK) → SchemeHomOver t (i ≫ gK) → SchemeHomOver t (i ≫ gK) := fun t x y =>
    ⟨pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ m', by
      rw [Category.assoc, hm'K, ← Category.assoc, pullback.lift_fst]; exact x.2⟩
  let oneF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)), SchemeHomOver t (i ≫ gK) := fun t =>
    ⟨t ≫ o', by rw [Category.assoc, ho'K, Category.comp_id]⟩
  let invF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      SchemeHomOver t (i ≫ gK) → SchemeHomOver t (i ≫ gK) :=
    fun t x => ⟨x.1 ≫ v', by rw [Category.assoc, hv'K]; exact x.2⟩

  have hmulF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ gK)),
      NeronModelInfra.schemeHomOverComp (mulF t x y) iF =
        LK.mul t (NeronModelInfra.schemeHomOverComp x iF) (NeronModelInfra.schemeHomOverComp y iF) := by
    intro T t x y
    have hψ : pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ (pullback.fst (i ≫ gK) (i ≫ gK) ≫ (i ≫ gK)) = t := by
      rw [← Category.assoc, pullback.lift_fst]; exact x.2
    have hn := LK.mul_natural _ t (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ p1 p2
    have h1 : GoodReductionJacobian.schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ p1 =
        NeronModelInfra.schemeHomOverComp x iF := Subtype.ext (by
      show pullback.lift x.1 y.1 _ ≫ pullback.fst (i ≫ gK) (i ≫ gK) ≫ i = x.1 ≫ i
      rw [← Category.assoc, pullback.lift_fst])
    have h2 : GoodReductionJacobian.schemeHomOverComp (pullback.lift x.1 y.1 (x.2.trans y.2.symm)) hψ p2 =
        NeronModelInfra.schemeHomOverComp y iF := Subtype.ext (by
      show pullback.lift x.1 y.1 _ ≫ pullback.snd (i ≫ gK) (i ≫ gK) ≫ i = y.1 ≫ i
      rw [← Category.assoc, pullback.lift_snd])
    rw [h1, h2] at hn
    rw [← hn]
    apply Subtype.ext
    show (pullback.lift x.1 y.1 _ ≫ m') ≫ i = pullback.lift x.1 y.1 _ ≫ M.1
    rw [Category.assoc, hm']
  have honeF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      NeronModelInfra.schemeHomOverComp (oneF t) iF = LK.one t := by
    intro T t
    have hn := LK.one_natural (𝟙 _) t t (Category.comp_id t)
    rw [← hn]
    apply Subtype.ext
    show (t ≫ o') ≫ i = t ≫ O1.1
    rw [Category.assoc, ho']
  have hinvF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t (i ≫ gK)),
      NeronModelInfra.schemeHomOverComp (invF t x) iF = LK.inv t (NeronModelInfra.schemeHomOverComp x iF) := by
    intro T t x
    have hn := inv_natural LK (i ≫ gK) t x.1 x.2 iF
    have h1 : GoodReductionJacobian.schemeHomOverComp x.1 x.2 iF = NeronModelInfra.schemeHomOverComp x iF := rfl
    rw [h1] at hn
    rw [← hn]
    apply Subtype.ext
    show (x.1 ≫ v') ≫ i = x.1 ≫ Iv.1
    rw [Category.assoc, hv']
  have hcompF : ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
      (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (z : SchemeHomOver t (i ≫ gK)),
      NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ z) iF =
        GoodReductionJacobian.schemeHomOverComp ψ hψ (NeronModelInfra.schemeHomOverComp z iF) :=
    fun t t' ψ hψ z => Subtype.ext (Category.assoc _ _ _)

  let LF : RelativeGroupLaw R (i ≫ gK) :=
    { mul := mulF
      one := oneF
      inv := invF
      mul_assoc := fun t x y z => hinjF t (by
        show NeronModelInfra.schemeHomOverComp (mulF t (mulF t x y) z) iF =
          NeronModelInfra.schemeHomOverComp (mulF t x (mulF t y z)) iF
        rw [hmulF, hmulF, hmulF, hmulF, LK.mul_assoc])
      one_mul := fun t x => hinjF t (by
        show NeronModelInfra.schemeHomOverComp (mulF t (oneF t) x) iF = NeronModelInfra.schemeHomOverComp x iF
        rw [hmulF, honeF, LK.one_mul])
      mul_one := fun t x => hinjF t (by
        show NeronModelInfra.schemeHomOverComp (mulF t x (oneF t)) iF = NeronModelInfra.schemeHomOverComp x iF
        rw [hmulF, honeF, LK.mul_one])
      inv_mul_cancel := fun t x => hinjF t (by
        show NeronModelInfra.schemeHomOverComp (mulF t (invF t x) x) iF = NeronModelInfra.schemeHomOverComp (oneF t) iF
        rw [hmulF, hinvF, LK.inv_mul_cancel, honeF])
      mul_natural := fun t t' ψ hψ x y => hinjF t' (by
        show NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ (mulF t x y)) iF =
          NeronModelInfra.schemeHomOverComp (mulF t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x)
            (GoodReductionJacobian.schemeHomOverComp ψ hψ y)) iF
        rw [hcompF, hmulF, hmulF, LK.mul_natural, hcompF, hcompF]) }
  have hLFmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ gK)),
      LF.mul t x y = mulF t x y := fun t x y => rfl
  have hLFone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)), LF.one t = oneF t := fun t => rfl
  have hcommF : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t (i ≫ gK)),
      LF.mul t x y = LF.mul t y x := fun t x y => hinjF t (by
    show NeronModelInfra.schemeHomOverComp (mulF t x y) iF = NeronModelInfra.schemeHomOverComp (mulF t y x) iF
    rw [hmulF, hmulF, hcommK])

  haveI : IsAffineHom (i ≫ gK) := inferInstance
  haveI : Flat (i ≫ gK) := inferInstance
  haveI : LocallyOfFiniteType (i ≫ gK) := inferInstance
  letI : Algebra R Γ(Xf, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (i ≫ gK).appTop).hom.toAlgebra
  haveI : IsAffine Xf := isAffine_of_isAffineHom (i ≫ gK)
  obtain ⟨H, _instCommRing₂, _instHopf, hHft, hHflat, hHcocomm, iso, eF, heF_formula, heF_mul, heF_nat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_algEquiv_globalSections_of_isAffineHom LF hcommF

  have hMF : Module.Finite R H := by
    have h1 : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (i ≫ gK).appTop).hom.Finite := by
      have hfa : ((i ≫ gK).appTop).hom.Finite := Scheme.Hom.finite_appTop (i ≫ gK)
      have hfi : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv).hom.Finite :=
        RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2
      exact hfa.comp hfi
    haveI : Module.Finite R Γ(Xf, ⊤) := h1
    exact Module.Finite.equiv iso.symm.toLinearEquiv

  let j₀ : Spec (CommRingCat.of H) ⟶ Xf :=
    Spec.map (CommRingCat.ofHom (iso.symm : Γ(Xf, ⊤) →ₐ[R] H).toRingHom) ≫ Xf.isoSpec.inv
  haveI : IsIso (Spec.map (CommRingCat.ofHom (iso.symm : Γ(Xf, ⊤) →ₐ[R] H).toRingHom)) := by
    show IsIso (Spec.map (iso.symm.toRingEquiv.toCommRingCatIso).hom)
    infer_instance
  haveI : IsIso j₀ := by show IsIso (_ ≫ _); infer_instance
  have heF1 : ∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
      (eF T φ).1 = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j₀ := by
    intro T _ _ φ
    rw [heF_formula]
    show Spec.map (CommRingCat.ofHom ((φ.ofConv.comp (iso.symm : Γ(Xf, ⊤) →ₐ[R] H)).toRingHom)) ≫ Xf.isoSpec.inv =
      Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (iso.symm : Γ(Xf, ⊤) →ₐ[R] H).toRingHom) ≫ Xf.isoSpec.inv
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  refine ⟨H, _instCommRing₂, _instHopf, hMF, hHflat, hHcocomm, j₀ ≫ i,
    fun T _ _ φ => NeronModelInfra.schemeHomOverComp (eF T φ) iF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h2 := (eF H (WithConv.toConv (AlgHom.id R H))).2
    rw [heF1] at h2
    have hid : Spec.map (CommRingCat.ofHom (WithConv.toConv (AlgHom.id R H)).ofConv.toRingHom) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (RingHom.id H)) = _
      rw [CommRingCat.ofHom_id]; exact Spec.map_id _
    rw [hid, Category.id_comp] at h2
    simpa only [Category.assoc] using h2
  · infer_instance
  ·
    have hrange : Set.range (j₀ ≫ i).base = Set.range i.base := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      have : Function.Surjective j₀.base := j₀.surjective
      rw [this.range_eq, Set.image_univ]
    have hcl : IsClosed (Set.range (j₀ ≫ i).base) := by rw [hrange]; exact hclosed
    exact IsClosedImmersion.of_isPreimmersion _ hcl
  ·
    intro x hx
    have hxU : x ∈ Set.range i.base ∪ Set.range j'.base := by
      have : x ∈ (Set.univ : Set K) := Set.mem_univ x
      rw [← hcover] at this
      exact this
    rcases hxU with ⟨z, rfl⟩ | ⟨y, rfl⟩
    · have : Function.Surjective j₀.base := j₀.surjective
      obtain ⟨w, rfl⟩ := this z
      exact ⟨w, by rw [Scheme.Hom.comp_apply]⟩
    · exfalso
      apply hempty
      exact ⟨y, by rw [Scheme.Hom.comp_apply]; exact hx⟩
  ·
    intro T _ _ φ
    show (eF T φ).1 ≫ i = _
    rw [heF1, Category.assoc]
  ·
    intro T _ _ φ ψ h
    exact (eF T).injective (hinjF _ h)
  ·
    intro T _ _ _ y
    haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹_›)
    haveI : UniversallyClosed (y.1 ≫ gK) := by rw [y.2]; infer_instance
    obtain ⟨y', hy', -⟩ := AlgebraicGeometry.existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range
      gK i j' hcover hempty y.1
    let z : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) (i ≫ gK) :=
      ⟨y', by rw [← Category.assoc, hy']; exact y.2⟩
    refine ⟨(eF T).symm z, ?_⟩
    show NeronModelInfra.schemeHomOverComp (eF T ((eF T).symm z)) iF = y
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hy'
  ·
    intro T _ _ φ ψ
    show NeronModelInfra.schemeHomOverComp (eF T (φ * ψ)) iF = _
    rw [heF_mul, hLFmul, hmulF]
  ·
    intro T T' _ _ _ _ g φ
    show (eF T' _).1 ≫ i = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (eF T φ).1 ≫ i
    rw [heF_nat, Category.assoc]

end HenselianFinitePart

open HenselianFinitePart in
theorem solution
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f] [LocallyOfFiniteType f]
    (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) [LocallyQuasiFinite (L.schemeKerStr n)] [QuasiCompact (L.schemeKerStr n)] [Flat (L.schemeKerStr n)] :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra R H),
      Module.Finite R H ∧ Module.Flat R H ∧ Coalgebra.IsCocomm R H ∧
      ∃ (j : Spec (CommRingCat.of H) ⟶ L.schemeKer n)
        (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
          WithConv (H →ₐ[R] T) → L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n),

        j ≫ L.schemeKerStr n = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
        IsOpenImmersion j ∧ IsClosedImmersion j ∧

        (∀ x : ↥(L.schemeKer n), (L.schemeKerStr n).base x = IsLocalRing.closedPoint R → x ∈ Set.range j.base) ∧

        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
          ((e T φ).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j ≫
              pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T], Function.Injective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] [Module.Finite R T], Function.Surjective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (H →ₐ[R] T)),
          ((e T (φ * ψ)).val : SchemeHomOver _ f) = L.mul _ (e T φ).val (e T ψ).val) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
            (g : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
          ((e T' (.toConv (g.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).val.1) := by
  classical
  obtain ⟨LK, hstr, hcommK, hhomK, hinjK, hiffK⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_relativeGroupLaw_schemeKer_forall_mem_torsionSubset_iff L hcomm n

  haveI : IsClosedImmersion (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
    have : IsClosedImmersion ((L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) := by
      rw [(L.one (𝟙 _)).2]; infer_instance
    exact IsClosedImmersion.of_comp _ f
  haveI : LocallyQuasiFinite (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) := by
    rw [hstr]; infer_instance
  haveI : QuasiCompact (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) := by
    rw [hstr]; infer_instance
  haveI : Flat (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) := by
    rw [hstr]; infer_instance
  haveI : LocallyOfFiniteType (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) :=
    inferInstance
  haveI : IsSeparated (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) :=
    inferInstance
  obtain ⟨H, _instCommRing₂, _instHopf, hMF, hHflat, hHcocomm, j, eK, hj, hjo, hjc, hjfib, heK1, hinj, hsurj, hmul, hnat⟩ :=
    exists_hopfAlgebra_finitePart_of_henselianLocalRing LK hcommK
  let ιK : SchemeHomOver (pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) f :=
    ⟨pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1, rfl⟩
  refine ⟨H, _instCommRing₂, _instHopf, hMF, hHflat, hHcocomm, j,
    fun T _ _ φ => ⟨NeronModelInfra.schemeHomOverComp (eK T φ) ιK, (hiffK _ _).mpr ⟨eK T φ, rfl⟩⟩,
    ?_, hjo, hjc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hj, hstr]
  · intro x hx
    apply hjfib x
    rw [hstr]; exact hx
  · intro T _ _ φ
    show (eK T φ).1 ≫ _ = _
    rw [heK1, Category.assoc]
  · intro T _ _ φ ψ h
    apply hinj T
    apply hinjK
    exact congrArg Subtype.val h
  · intro T _ _ _ x
    obtain ⟨y, hy⟩ := (hiffK _ _).mp x.2
    obtain ⟨φ, hφ⟩ := hsurj T y
    refine ⟨φ, Subtype.ext ?_⟩
    show NeronModelInfra.schemeHomOverComp (eK T φ) ιK = x.1
    rw [hφ, hy]
  · intro T _ _ φ ψ
    show NeronModelInfra.schemeHomOverComp (eK T (φ * ψ)) ιK = _
    rw [hmul, hhomK]
  · intro T T' _ _ _ _ g φ
    show (eK T' _).1 ≫ _ = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (eK T φ).1 ≫ _
    rw [hnat, Category.assoc]

end S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_finitePart_schemeKer_of_henselianLocalRing
end FermatProofs
end
section
attribute [-simp] NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits open AlgebraicGeometry hiding exists_isFinite_isOpenImmersion_isClosed_cover_isEmpty_pullback_of_locallyQuasiFinite_of_henselianLocalRing existsUnique_comp_eq_of_universallyClosed_of_closedPoint_notMem_range open NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_finitePart_schemeKer_of_henselianLocalRing
    {R : Type u} [CommRing R] [HenselianLocalRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} [IsSeparated f] [LocallyOfFiniteType f]
    (L : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) [LocallyQuasiFinite (L.schemeKerStr n)] [QuasiCompact (L.schemeKerStr n)] [Flat (L.schemeKerStr n)] :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra R H),
      Module.Finite R H ∧ Module.Flat R H ∧ Coalgebra.IsCocomm R H ∧
      ∃ (j : Spec (CommRingCat.of H) ⟶ L.schemeKer n)
        (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
          WithConv (H →ₐ[R] T) → L.torsionSubset (Spec.map (CommRingCat.ofHom (algebraMap R T))) n),

        j ≫ L.schemeKerStr n = Spec.map (CommRingCat.ofHom (algebraMap R H)) ∧
        IsOpenImmersion j ∧ IsClosedImmersion j ∧

        (∀ x : ↥(L.schemeKer n), (L.schemeKerStr n).base x = IsLocalRing.closedPoint R → x ∈ Set.range j.base) ∧

        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ : WithConv (H →ₐ[R] T)),
          ((e T φ).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j ≫
              pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of R)))).1) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T], Function.Injective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] [Module.Finite R T], Function.Surjective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra R T] (φ ψ : WithConv (H →ₐ[R] T)),
          ((e T (φ * ψ)).val : SchemeHomOver _ f) = L.mul _ (e T φ).val (e T ψ).val) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
            (g : T →ₐ[R] T') (φ : WithConv (H →ₐ[R] T)),
          ((e T' (.toConv (g.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).val.1) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_finitePart_schemeKer_of_henselianLocalRing.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_iso_of_isClosedImmersion_of_isFinite_of_subgroup
attribute [-simp] NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian"

namespace FiniteSubgroupHopfAlgebra

variable {k : Type u} [Field k] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}

def OneMem (L : RelativeGroupLaw k f) {C : Scheme.{u}} (ι : C ⟶ A) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)), ∃ P₀ : T ⟶ C, P₀ ≫ ι = (L.one t).1

def MulMem (L : RelativeGroupLaw k f) {C : Scheme.{u}} (ι : C ⟶ A) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      (∃ P₀ : T ⟶ C, P₀ ≫ ι = P.1) → (∃ Q₀ : T ⟶ C, Q₀ ≫ ι = Q.1) →
        (∃ R₀ : T ⟶ C, R₀ ≫ ι = (L.mul t P Q).1) ∧ (∃ S₀ : T ⟶ C, S₀ ≫ ι = (L.inv t P).1)

variable (L : RelativeGroupLaw k f) {C : Scheme.{u}} (ι : C ⟶ A) [IsClosedImmersion ι]

def toA {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (ι ≫ f)) : SchemeHomOver t f :=
  ⟨x.1 ≫ ι, by rw [Category.assoc]; exact x.2⟩

@[scoped simp] theorem toA_val {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (ι ≫ f)) :
    (toA ι x).1 = x.1 ≫ ι := rfl

theorem toA_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} :
    Function.Injective (toA (f := f) ι (T := T) (t := t)) := by
  intro x y h
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa [cancel_mono] using this

theorem toA_comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t (ι ≫ f)) :
    toA ι (schemeHomOverComp ψ hψ x) = schemeHomOverComp ψ hψ (toA ι x) :=
  Subtype.ext (Category.assoc _ _ _)

theorem toA_mem {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (x : SchemeHomOver t (ι ≫ f)) :
    ∃ P₀ : T ⟶ C, P₀ ≫ ι = (toA ι x).1 :=
  ⟨x.1, rfl⟩

section ops

variable (hone : OneMem L ι) (hmul : MulMem L ι)

noncomputable def mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)) :
    SchemeHomOver t (ι ≫ f) :=
  ⟨(hmul t (toA ι x) (toA ι y) (toA_mem ι x) (toA_mem ι y)).1.choose, by
    rw [← Category.assoc, (hmul t (toA ι x) (toA ι y) (toA_mem ι x) (toA_mem ι y)).1.choose_spec]
    exact (L.mul t (toA ι x) (toA ι y)).2⟩

theorem toA_mulPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)) :
    toA ι (mulPt L ι hmul t x y) = L.mul t (toA ι x) (toA ι y) :=
  Subtype.ext (hmul t (toA ι x) (toA ι y) (toA_mem ι x) (toA_mem ι y)).1.choose_spec

noncomputable def onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) : SchemeHomOver t (ι ≫ f) :=
  ⟨(hone t).choose, by
    rw [← Category.assoc, (hone t).choose_spec]
    exact (L.one t).2⟩

theorem toA_onePt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toA ι (onePt L ι hone t) = L.one t :=
  Subtype.ext (hone t).choose_spec

noncomputable def invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (ι ≫ f)) :
    SchemeHomOver t (ι ≫ f) :=
  ⟨(hmul t (toA ι x) (toA ι x) (toA_mem ι x) (toA_mem ι x)).2.choose, by
    rw [← Category.assoc, (hmul t (toA ι x) (toA ι x) (toA_mem ι x) (toA_mem ι x)).2.choose_spec]
    exact (L.inv t (toA ι x)).2⟩

theorem toA_invPt {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (ι ≫ f)) :
    toA ι (invPt L ι hmul t x) = L.inv t (toA ι x) :=
  Subtype.ext (hmul t (toA ι x) (toA ι x) (toA_mem ι x) (toA_mem ι x)).2.choose_spec

end ops

noncomputable def restrict (hone : OneMem L ι) (hmul : MulMem L ι) : RelativeGroupLaw k (ι ≫ f) where
  mul t x y := mulPt L ι hmul t x y
  one t := onePt L ι hone t
  inv t x := invPt L ι hmul t x
  mul_assoc t x y z := toA_injective ι (by
    rw [toA_mulPt, toA_mulPt, toA_mulPt, toA_mulPt, L.mul_assoc])
  one_mul t x := toA_injective ι (by rw [toA_mulPt, toA_onePt, L.one_mul])
  mul_one t x := toA_injective ι (by rw [toA_mulPt, toA_onePt, L.mul_one])
  inv_mul_cancel t x := toA_injective ι (by rw [toA_mulPt, toA_invPt, L.inv_mul_cancel, toA_onePt])
  mul_natural t t' ψ hψ x y := toA_injective ι (by
    rw [toA_comp, toA_mulPt, L.mul_natural, toA_mulPt, toA_comp, toA_comp])

variable (hone : OneMem L ι) (hmul : MulMem L ι)

theorem toA_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)) :
    toA ι ((restrict L ι hone hmul).mul t x y) = L.mul t (toA ι x) (toA ι y) :=
  toA_mulPt L ι hmul t x y

theorem toA_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    toA ι ((restrict L ι hone hmul).one t) = L.one t :=
  toA_onePt L ι hone t

theorem toA_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t (ι ≫ f)) :
    toA ι ((restrict L ι hone hmul).inv t x) = L.inv t (toA ι x) :=
  toA_invPt L ι hmul t x

theorem restrict_comm
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f), L.mul t x y = L.mul t y x)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t (ι ≫ f)) :
    (restrict L ι hone hmul).mul t x y = (restrict L ι hone hmul).mul t y x :=
  toA_injective ι (by rw [toA_mul, toA_mul, hcomm])

theorem schemeNsmul_zero : (restrict L ι hone hmul).schemeNsmul 0 =
    (ι ≫ f) ≫ ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 := by
  show ((restrict L ι hone hmul).nsmul (ι ≫ f) 0 RelativeGroupLaw.idPoint).1 = _
  rw [RelativeGroupLaw.nsmul_zero]
  exact (congrArg Subtype.val ((restrict L ι hone hmul).one_natural (𝟙 (Spec (CommRingCat.of k))) (ι ≫ f) (ι ≫ f)
    (Category.comp_id _))).symm

theorem pullback_fst_comp_eq_schemeKerStr (n : ℕ) :
    pullback.fst ((restrict L ι hone hmul).schemeNsmul n)
        ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ (ι ≫ f) =
      (restrict L ι hone hmul).schemeKerStr n := by
  have he : ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ (ι ≫ f) = 𝟙 _ :=
    ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).2
  calc pullback.fst ((restrict L ι hone hmul).schemeNsmul n)
          ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 ≫ (ι ≫ f)
      = pullback.fst ((restrict L ι hone hmul).schemeNsmul n)
          ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 ≫
            ((restrict L ι hone hmul).schemeNsmul n ≫ (ι ≫ f)) := by
        rw [RelativeGroupLaw.schemeNsmul_over]
    _ = (pullback.snd ((restrict L ι hone hmul).schemeNsmul n)
          ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 ≫
            ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1) ≫ (ι ≫ f) := by
        rw [← Category.assoc, pullback.condition]
    _ = (restrict L ι hone hmul).schemeKerStr n := by
        rw [Category.assoc, he, Category.comp_id]

theorem isIso_pullback_fst_zero :
    IsIso (pullback.fst ((restrict L ι hone hmul).schemeNsmul 0)
      ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1) := by
  have h0 := schemeNsmul_zero L ι hone hmul
  refine ⟨⟨pullback.lift (𝟙 C) (ι ≫ f) (by rw [Category.id_comp, h0]), ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact pullback_fst_comp_eq_schemeKerStr L ι hone hmul 0
  · rw [pullback.lift_fst]

variable [IsFinite (ι ≫ f)]

theorem isFinite_schemeKerStr (n : ℕ) : IsFinite ((restrict L ι hone hmul).schemeKerStr n) := by
  rw [← pullback_fst_comp_eq_schemeKerStr L ι hone hmul n]
  haveI : IsClosedImmersion ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).1 :=
    isClosedImmersion_of_comp_eq_id (ι ≫ f) _ ((restrict L ι hone hmul).one (𝟙 (Spec (CommRingCat.of k)))).2
  infer_instance

theorem flat_schemeKerStr (n : ℕ) : Flat ((restrict L ι hone hmul).schemeKerStr n) := by
  infer_instance

section Main

variable {k : Type u} [Field k]

theorem exists_algHom_of_over {H T : Type u} [CommRing H] [Algebra k H] [CommRing T] [Algebra k T]
    (y : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of H))
    (hy : y ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = Spec.map (CommRingCat.ofHom (algebraMap k T))) :
    ∃ φ : H →ₐ[k] T, Spec.map (CommRingCat.ofHom φ.toRingHom) = y := by
  let ψ : CommRingCat.of H ⟶ CommRingCat.of T := Spec.preimage y
  have hψ : Spec.map ψ = y := Spec.map_preimage y
  have hcomp : CommRingCat.ofHom (algebraMap k H) ≫ ψ = CommRingCat.ofHom (algebraMap k T) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hy]
  refine ⟨{ toRingHom := ψ.hom, commutes' := fun c => ?_ }, ?_⟩
  · have := congrArg (fun g => (CommRingCat.Hom.hom g) c) hcomp
    simpa using this
  · change Spec.map (CommRingCat.ofHom ψ.hom) = y
    simpa using hψ

theorem main {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f), L.mul t x y = L.mul t y x)
    {C : Scheme.{u}} (ι : C ⟶ A) [IsClosedImmersion ι] [IsFinite (ι ≫ f)]
    (hone : OneMem L ι) (hmul : MulMem L ι) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H),
      Module.Finite k H ∧ Coalgebra.IsCocomm k H ∧
      ∃ (j : Spec (CommRingCat.of H) ⟶ C)
        (e : ∀ (T : Type u) [CommRing T] [Algebra k T],
          WithConv (H →ₐ[k] T) →
            {P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k T))) f // ∃ P₀ : _ ⟶ C, P₀ ≫ ι = P.1}),
        IsIso j ∧
        j ≫ ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k H)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T] (φ : WithConv (H →ₐ[k] T)),
          ((e T φ).val : SchemeHomOver _ f).1 = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j ≫ ι) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T], Function.Bijective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T] (φ ψ : WithConv (H →ₐ[k] T)),
          ((e T (φ * ψ)).val : SchemeHomOver _ f) = L.mul _ (e T φ).val (e T ψ).val) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
            (g : T →ₐ[k] T') (φ : WithConv (H →ₐ[k] T)),
          ((e T' (.toConv (g.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).val.1) := by
  classical
  set LC := restrict L ι hone hmul with hLC

  haveI : IsAffineHom (ι ≫ f) := inferInstance
  haveI : IsSeparated (ι ≫ f) := inferInstance
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  haveI hfinK : IsFinite (LC.schemeKerStr 0) := isFinite_schemeKerStr L ι hone hmul 0
  haveI : LocallyQuasiFinite (LC.schemeKerStr 0) := inferInstance
  haveI : QuasiCompact (LC.schemeKerStr 0) := inferInstance
  haveI : Flat (LC.schemeKerStr 0) := flat_schemeKerStr L ι hone hmul 0
  obtain ⟨H, instCommRing₂, instHopf, hfin, hflat, hcoc, j, e, hj, hopen, hclosed, hcover, hpts, hinj, hsurj, hmulE, hnat⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_finitePart_schemeKer_of_henselianLocalRing
      LC (fun t x y => restrict_comm L ι hone hmul hcomm t x y) 0

  have hjsurj : Function.Surjective j.base := by
    intro x
    obtain ⟨y, hy⟩ := hcover x (Subsingleton.elim _ _)
    exact ⟨y, hy⟩
  haveI : IsIso j := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    ext x
    simp only [Scheme.Hom.opensRange, TopologicalSpace.Opens.coe_mk, Set.mem_range, TopologicalSpace.Opens.coe_top,
      Set.mem_univ, iff_true]
    exact hjsurj x
  haveI hfst : IsIso (pullback.fst (LC.schemeNsmul 0) (LC.one (𝟙 (Spec (CommRingCat.of k)))).1) :=
    isIso_pullback_fst_zero L ι hone hmul
  set p₁ := pullback.fst (LC.schemeNsmul 0) (LC.one (𝟙 (Spec (CommRingCat.of k)))).1 with hp₁
  have hp₁str : p₁ ≫ (ι ≫ f) = LC.schemeKerStr 0 := pullback_fst_comp_eq_schemeKerStr L ι hone hmul 0

  let jC : Spec (CommRingCat.of H) ⟶ C := j ≫ p₁
  have hjC : jC ≫ ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k H)) := by
    simp only [jC, Category.assoc]
    rw [hp₁str, hj]

  let e' : ∀ (T : Type u) [CommRing T] [Algebra k T], WithConv (H →ₐ[k] T) →
      {P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k T))) f // ∃ P₀ : _ ⟶ C, P₀ ≫ ι = P.1} :=
    fun T _ _ φ => ⟨toA ι (e T φ).val, (e T φ).val.1, rfl⟩
  refine ⟨H, instCommRing₂, instHopf, hfin, hcoc, jC, e', inferInstance, hjC, ?_, ?_, ?_, ?_⟩
  ·
    intro T _ _ φ
    show ((e T φ).val).1 ≫ ι = _
    rw [hpts T φ]
    simp only [jC, Category.assoc]
  ·
    intro T _ _
    constructor
    · intro φ ψ h
      apply hinj T
      apply Subtype.ext
      apply toA_injective ι
      exact congrArg Subtype.val h
    · rintro ⟨P, P₀, hP₀⟩

      have hP₀t : P₀ ≫ (ι ≫ f) = Spec.map (CommRingCat.ofHom (algebraMap k T)) := by
        rw [← Category.assoc, hP₀]; exact P.2
      let y : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of H) := P₀ ≫ inv p₁ ≫ inv j
      have hy : y ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = Spec.map (CommRingCat.ofHom (algebraMap k T)) := by
        rw [← hjC]
        simp only [y, jC, Category.assoc, IsIso.inv_hom_id_assoc]
        exact hP₀t
      obtain ⟨φ, hφ⟩ := exists_algHom_of_over y hy
      refine ⟨WithConv.toConv φ, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      show ((e T (WithConv.toConv φ)).val).1 ≫ ι = P.1
      rw [hpts T, ← hP₀]
      simp only [hφ, y, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  ·
    intro T _ _ φ ψ
    show toA ι (e T (φ * ψ)).val = L.mul _ (toA ι (e T φ).val) (toA ι (e T ψ).val)
    rw [hmulE T φ ψ, toA_mul]
  ·
    intro T T' _ _ _ _ g φ
    show ((e T' (.toConv (g.comp φ.ofConv))).val).1 ≫ ι = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ((e T φ).val.1 ≫ ι)
    rw [hnat T T' g φ, Category.assoc]

end Main

end FiniteSubgroupHopfAlgebra
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_iso_of_isClosedImmersion_of_isFinite_of_subgroup.FiniteSubgroupHopfAlgebra"

theorem solution
    {k : Type u} [Field k]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    {C : Scheme.{u}} (ι : C ⟶ A) [IsClosedImmersion ι] [IsFinite (ι ≫ f)]
    (hone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)), ∃ P₀ : T ⟶ C, P₀ ≫ ι = (L.one t).1)
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      (∃ P₀ : T ⟶ C, P₀ ≫ ι = P.1) → (∃ Q₀ : T ⟶ C, Q₀ ≫ ι = Q.1) →
        (∃ R₀ : T ⟶ C, R₀ ≫ ι = (L.mul t P Q).1) ∧ (∃ S₀ : T ⟶ C, S₀ ≫ ι = (L.inv t P).1)) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H),
      Module.Finite k H ∧ Coalgebra.IsCocomm k H ∧
      ∃ (j : Spec (CommRingCat.of H) ⟶ C)
        (e : ∀ (T : Type u) [CommRing T] [Algebra k T],
          WithConv (H →ₐ[k] T) →
            {P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k T))) f // ∃ P₀ : _ ⟶ C, P₀ ≫ ι = P.1}),
        IsIso j ∧
        j ≫ ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k H)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T] (φ : WithConv (H →ₐ[k] T)),
          ((e T φ).val : SchemeHomOver _ f).1 = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j ≫ ι) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T], Function.Bijective (e T)) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T] (φ ψ : WithConv (H →ₐ[k] T)),
          ((e T (φ * ψ)).val : SchemeHomOver _ f) = L.mul _ (e T φ).val (e T ψ).val) ∧
        (∀ (T T' : Type u) [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
            (g : T →ₐ[k] T') (φ : WithConv (H →ₐ[k] T)),
          ((e T' (.toConv (g.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).val.1) :=
  FiniteSubgroupHopfAlgebra.main L hcomm ι hone hmul
end S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_iso_of_isClosedImmersion_of_isFinite_of_subgroup
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.exists_hopfAlgebra_iso_of_isClosedImmersion_of_isFinite_of_subgroup
    {k : Type u} [Field k]
    {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of k)} (L : RelativeGroupLaw k f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    {C : Scheme.{u}} (ι : C ⟶ A) [IsClosedImmersion ι] [IsFinite (ι ≫ f)]
    (hone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)), ∃ P₀ : T ⟶ C, P₀ ≫ ι = (L.one t).1)
    (hmul : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      (∃ P₀ : T ⟶ C, P₀ ≫ ι = P.1) → (∃ Q₀ : T ⟶ C, Q₀ ≫ ι = Q.1) →
        (∃ R₀ : T ⟶ C, R₀ ≫ ι = (L.mul t P Q).1) ∧ (∃ S₀ : T ⟶ C, S₀ ≫ ι = (L.inv t P).1)) :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H),
      Module.Finite k H ∧ Coalgebra.IsCocomm k H ∧
      ∃ (j : Spec (CommRingCat.of H) ⟶ C)
        (e : ∀ (T : Type u) [CommRing T] [Algebra k T],
          WithConv (H →ₐ[k] T) →
            {P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap k T))) f // ∃ P₀ : _ ⟶ C, P₀ ≫ ι = P.1}),
        IsIso j ∧

        j ≫ ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k H)) ∧

        (∀ (T : Type u) [CommRing T] [Algebra k T] (φ : WithConv (H →ₐ[k] T)),
          ((e T φ).val : SchemeHomOver _ f).1 = Spec.map (CommRingCat.ofHom φ.ofConv.toRingHom) ≫ j ≫ ι) ∧
        (∀ (T : Type u) [CommRing T] [Algebra k T], Function.Bijective (e T)) ∧

        (∀ (T : Type u) [CommRing T] [Algebra k T] (φ ψ : WithConv (H →ₐ[k] T)),
          ((e T (φ * ψ)).val : SchemeHomOver _ f) = L.mul _ (e T φ).val (e T ψ).val) ∧

        (∀ (T T' : Type u) [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
            (g : T →ₐ[k] T') (φ : WithConv (H →ₐ[k] T)),
          ((e T' (.toConv (g.comp φ.ofConv))).val : SchemeHomOver _ f).1 =
            Spec.map (CommRingCat.ofHom g.toRingHom) ≫ (e T φ).val.1) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_hopfAlgebra_iso_of_isClosedImmersion_of_isFinite_of_subgroup.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace BijHomIsoSol

section Hom

variable {k : Type u} [Field k] {G H : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)}
  {h : H ⟶ Spec (CommRingCat.of k)} (LG : RelativeGroupLaw k g) (LH : RelativeGroupLaw k h)
  (p : SchemeHomOver g h)
  (hp : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g),
    NeronModelInfra.schemeHomOverComp (LG.mul t x y) p =
      LH.mul t (NeronModelInfra.schemeHomOverComp x p) (NeronModelInfra.schemeHomOverComp y p))

include hp in
theorem comp_one {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) :
    NeronModelInfra.schemeHomOverComp (LG.one t) p = LH.one t := by
  letI := LH.pointGroup t
  have e : NeronModelInfra.schemeHomOverComp (LG.one t) p * NeronModelInfra.schemeHomOverComp (LG.one t) p =
      NeronModelInfra.schemeHomOverComp (LG.one t) p := by
    show LH.mul t _ _ = _
    rw [← hp, LG.one_mul]
  exact mul_right_cancel (e.trans (one_mul _).symm)

include hp in
theorem comp_inv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t g) :
    NeronModelInfra.schemeHomOverComp (LG.inv t x) p = LH.inv t (NeronModelInfra.schemeHomOverComp x p) := by
  letI := LH.pointGroup t
  have e : NeronModelInfra.schemeHomOverComp (LG.inv t x) p * NeronModelInfra.schemeHomOverComp x p = 1 := by
    show LH.mul t _ _ = LH.one t
    rw [← hp, LG.inv_mul_cancel, comp_one LG LH p hp]
  exact eq_inv_of_mul_eq_one_left e

end Hom

section Algebra

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A]

theorem exists_algHom_ker_eq [Module.Finite k A] (m : Ideal A) [m.IsMaximal] :
    ∃ ψ : A →ₐ[k] k, RingHom.ker ψ = m := by
  haveI : Module.Finite k (A ⧸ m) := inferInstance
  haveI : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  have hbij : Function.Bijective (algebraMap k (A ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext x
  simp only [RingHom.mem_ker, AlgHom.coe_comp, AlgEquiv.coe_algHom, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem algebraMap_bijective_of_subsingleton_algHom [Module.Finite k A] [IsReduced A]
    (h1 : Subsingleton (A →ₐ[k] k)) (h2 : Nonempty (A →ₐ[k] k)) : Function.Bijective (algebraMap k A) := by
  obtain ⟨φ⟩ := h2
  haveI : Nontrivial A := φ.toRingHom.domain_nontrivial
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A

  haveI : IsLocalRing A := by
    apply IsLocalRing.of_unique_max_ideal
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    refine ⟨m, hm, fun m' hm' => ?_⟩
    obtain ⟨ψ, hψ⟩ := exists_algHom_ker_eq (k := k) m
    obtain ⟨ψ', hψ'⟩ := exists_algHom_ker_eq (k := k) m'
    rw [← hψ, ← hψ', Subsingleton.elim ψ ψ']
  have hF : IsField A := IsArtinianRing.isField_of_isReduced_of_isLocalRing A
  haveI : IsDomain A := hF.isDomain
  haveI : Algebra.IsIntegral k A := Algebra.IsIntegral.of_finite k A
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Algebra

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)}
  (LG : RelativeGroupLaw k g) (hcG : LG.IsCommutative)
  {H : Scheme.{u}} {h : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType h] [IsReduced H]
  (LH : RelativeGroupLaw k h)
  (p : SchemeHomOver g h) [IsProper p.1]
  (hp : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g),
    NeronModelInfra.schemeHomOverComp (LG.mul t x y) p =
      LH.mul t (NeronModelInfra.schemeHomOverComp x p) (NeronModelInfra.schemeHomOverComp y p))
  (hbij : Function.Bijective fun x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g =>
    NeronModelInfra.schemeHomOverComp x p)

local notation "S" => Spec (CommRingCat.of k)

include hcG hp hbij in
theorem main : IsIso p.1 := by
  classical

  have he : (LH.one (𝟙 S)).1 ≫ h = 𝟙 S := (LH.one (𝟙 S)).2
  haveI : IsClosedImmersion (LH.one (𝟙 S)).1 := isClosedImmersion_of_comp_eq_id (Y := S) h _ he
  let N : Scheme.{u} := pullback p.1 (LH.one (𝟙 S)).1
  let ιN : N ⟶ G := pullback.fst p.1 (LH.one (𝟙 S)).1
  let nS : N ⟶ S := pullback.snd p.1 (LH.one (𝟙 S)).1
  haveI : IsClosedImmersion ιN := inferInstance
  haveI : IsProper nS := inferInstance
  have hpg : p.1 ≫ h = g := p.2
  have hιg : ιN ≫ g = nS := by
    rw [← hpg, ← Category.assoc, pullback.condition, Category.assoc, he, Category.comp_id]

  have one_eq : ∀ {T : Scheme.{u}} (t : T ⟶ S), (LH.one t).1 = t ≫ (LH.one (𝟙 S)).1 := by
    intro T t
    have := LH.one_natural (𝟙 S) t t (Category.comp_id t)
    exact (congrArg Subtype.val this).symm

  have factors_iff : ∀ {T : Scheme.{u}} (t : T ⟶ S) (x : SchemeHomOver t g),
      (∃ P₀ : T ⟶ N, P₀ ≫ ιN = x.1) ↔ NeronModelInfra.schemeHomOverComp x p = LH.one t := by
    intro T t x
    constructor
    · rintro ⟨P₀, hP₀⟩
      apply Subtype.ext
      have ht : P₀ ≫ nS = t := by rw [← hιg, ← Category.assoc, hP₀]; exact x.2
      show x.1 ≫ p.1 = (LH.one t).1
      rw [one_eq, ← hP₀, Category.assoc, pullback.condition, ← Category.assoc, ht]
    · intro hx
      have hx' : x.1 ≫ p.1 = t ≫ (LH.one (𝟙 S)).1 := by rw [← one_eq]; exact congrArg Subtype.val hx
      exact ⟨pullback.lift x.1 t hx', pullback.lift_fst _ _ _⟩

  obtain ⟨x₀, hx₀⟩ := hbij.2 (LH.one (𝟙 S))
  have hN1 : Subsingleton (SchemeHomOver (𝟙 S) nS) := by
    refine ⟨fun a b => ?_⟩
    have ha : NeronModelInfra.schemeHomOverComp (⟨a.1 ≫ ιN, by rw [Category.assoc, hιg]; exact a.2⟩ :
        SchemeHomOver (𝟙 S) g) p = LH.one (𝟙 S) := (factors_iff (𝟙 S) _).mp ⟨a.1, rfl⟩
    have hb : NeronModelInfra.schemeHomOverComp (⟨b.1 ≫ ιN, by rw [Category.assoc, hιg]; exact b.2⟩ :
        SchemeHomOver (𝟙 S) g) p = LH.one (𝟙 S) := (factors_iff (𝟙 S) _).mp ⟨b.1, rfl⟩
    have := hbij.1 (ha.trans hb.symm)
    apply Subtype.ext
    rw [← cancel_mono ιN]
    exact congrArg Subtype.val this
  have hN2 : Nonempty (SchemeHomOver (𝟙 S) nS) := by
    obtain ⟨P₀, hP₀⟩ := (factors_iff (𝟙 S) x₀).mpr hx₀
    exact ⟨⟨P₀, by rw [← hιg, ← Category.assoc, hP₀]; exact x₀.2⟩⟩

  haveI : LocallyOfFiniteType nS := inferInstance
  haveI : JacobsonSpace N := LocallyOfFiniteType.jacobsonSpace (Y := S) nS
  have hclosed : (closedPoints N).Subsingleton := by
    intro a ha b hb
    have := congrArg (fun q => ((pointEquivClosedPoint nS) q).1)
      (hN1.elim ((pointEquivClosedPoint nS).symm ⟨a, ha⟩) ((pointEquivClosedPoint nS).symm ⟨b, hb⟩))
    simpa using this
  have hfin : (closedPoints N).Finite := hclosed.finite
  have hcl : closedPoints N = Set.univ := by
    rw [← Set.univ_subset_iff, ← closure_closedPoints, closure_subset_iff_isClosed,
      ← (closedPoints N).biUnion_of_singleton]
    exact hfin.isClosed_biUnion fun _ ↦ id
  haveI : Finite N := Set.finite_univ_iff.mp (hcl ▸ hfin)
  haveI : LocallyQuasiFinite nS := .of_finite_preimage_singleton nS fun _ => Set.toFinite _
  haveI : IsFinite nS := IsFinite.of_isProper_of_locallyQuasiFinite nS
  haveI : IsFinite (ιN ≫ g) := by rw [hιg]; infer_instance

  have hone' : ∀ {T : Scheme.{u}} (t : T ⟶ S), ∃ P₀ : T ⟶ N, P₀ ≫ ιN = (LG.one t).1 := by
    intro T t
    exact (factors_iff t (LG.one t)).mpr (comp_one LG LH p hp t)
  have hmul' : ∀ {T : Scheme.{u}} (t : T ⟶ S) (P Q : SchemeHomOver t g),
      (∃ P₀ : T ⟶ N, P₀ ≫ ιN = P.1) → (∃ Q₀ : T ⟶ N, Q₀ ≫ ιN = Q.1) →
        (∃ R₀ : T ⟶ N, R₀ ≫ ιN = (LG.mul t P Q).1) ∧ (∃ S₀ : T ⟶ N, S₀ ≫ ιN = (LG.inv t P).1) := by
    intro T t P Q hP hQ
    rw [factors_iff] at hP hQ ⊢
    constructor
    · rw [hp, hP, hQ, LH.one_mul]
    · rw [factors_iff, comp_inv LG LH p hp, hP]
      letI := LH.pointGroup t
      exact inv_one
  obtain ⟨A, _, _, hAfin, -, j, e, hjiso, hjstr, -, hebij, -, -⟩ :=
    RelativeGroupLaw.exists_hopfAlgebra_iso_of_isClosedImmersion_of_isFinite_of_subgroup LG
      (fun t x y => hcG t x y) ιN hone' hmul'
  haveI : Module.Finite k A := hAfin
  haveI : Algebra.FiniteType k A := inferInstance
  haveI : _root_.IsReduced A := HopfAlgebra.isReduced_of_finiteType_of_charZero k A

  have hs1 : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 S := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]; exact Spec.map_id _
  have key : ∀ s : S ⟶ S, s = 𝟙 S →
      Subsingleton {P : SchemeHomOver s g // ∃ P₀ : S ⟶ N, P₀ ≫ ιN = P.1} ∧
        Nonempty {P : SchemeHomOver s g // ∃ P₀ : S ⟶ N, P₀ ≫ ιN = P.1} := by
    rintro s rfl
    refine ⟨⟨fun a b => Subtype.ext (hbij.1 ?_)⟩, ⟨⟨x₀, (factors_iff (𝟙 S) x₀).mpr hx₀⟩⟩⟩
    exact (((factors_iff (𝟙 S) a.1).mp a.2).trans ((factors_iff (𝟙 S) b.1).mp b.2).symm)
  obtain ⟨hsub, hne⟩ := key _ hs1
  have hA1 : Subsingleton (A →ₐ[k] k) := ⟨fun φ ψ =>
    WithConv.toConv_injective ((hebij k).1 (hsub.elim _ _))⟩
  have hA2 : Nonempty (A →ₐ[k] k) := by
    obtain ⟨P⟩ := hne
    obtain ⟨φ, -⟩ := (hebij k).2 P
    exact ⟨φ.ofConv⟩
  have hAk : Function.Bijective (algebraMap k A) := algebraMap_bijective_of_subsingleton_algHom hA1 hA2

  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    have : IsIso (CommRingCat.ofHom (algebraMap k A)) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact hAk
    infer_instance
  haveI : IsIso j := hjiso
  haveI : IsIso nS := by
    have e1 : j ≫ nS = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by rw [← hjstr, hιg]
    have e2 : nS = inv j ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
      rw [← e1, IsIso.inv_hom_id_assoc]
    rw [e2]
    infer_instance

  have ker_trivial : ∀ {T : Scheme.{u}} (t : T ⟶ S) (x : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp x p = LH.one t → x = LG.one t := by
    intro T t x hx
    obtain ⟨P₀, hP₀⟩ := (factors_iff t x).mpr hx
    obtain ⟨O₀, hO₀⟩ := hone' t
    have h1 : P₀ ≫ nS = t := by rw [← hιg, ← Category.assoc, hP₀]; exact x.2
    have h2 : O₀ ≫ nS = t := by rw [← hιg, ← Category.assoc, hO₀]; exact (LG.one t).2
    have h3 : P₀ = O₀ := by rw [← cancel_mono nS, h1, h2]
    apply Subtype.ext
    rw [← hP₀, h3, hO₀]
  haveI : Mono p.1 := by
    refine ⟨fun {T} a b hab => ?_⟩
    let t : T ⟶ S := a ≫ g
    let xa : SchemeHomOver t g := ⟨a, rfl⟩
    let xb : SchemeHomOver t g := ⟨b, by
      show b ≫ g = a ≫ g
      rw [← hpg, ← Category.assoc, ← hab, Category.assoc]⟩
    have hpx : NeronModelInfra.schemeHomOverComp xa p = NeronModelInfra.schemeHomOverComp xb p := Subtype.ext hab
    letI := LG.pointGroup t
    letI := LH.pointGroup t
    have hd : NeronModelInfra.schemeHomOverComp (xa * xb⁻¹) p = LH.one t := by
      show NeronModelInfra.schemeHomOverComp (LG.mul t xa (LG.inv t xb)) p = LH.one t
      rw [hp, comp_inv LG LH p hp, hpx]
      exact mul_inv_cancel _
    have := ker_trivial t _ hd
    have hab' : xa = xb := by
      have h' : xa * xb⁻¹ = 1 := this
      rw [← mul_inv_eq_one]
      exact h'
    exact congrArg Subtype.val hab'
  haveI : IsClosedImmersion p.1 := (IsClosedImmersion.iff_isProper_and_mono p.1).mpr ⟨inferInstance, inferInstance⟩

  haveI : JacobsonSpace H := LocallyOfFiniteType.jacobsonSpace (Y := S) h
  haveI : Surjective p.1 := by
    refine ⟨fun y => ?_⟩
    have hsub : closedPoints H ⊆ Set.range p.1 := by
      intro y hy
      obtain ⟨x, hx⟩ := hbij.2 ⟨pointOfClosedPoint h y hy, pointOfClosedPoint_comp h y hy⟩
      refine ⟨x.1 (IsLocalRing.closedPoint k), ?_⟩
      have hx' : x.1 ≫ p.1 = pointOfClosedPoint h y hy := congrArg Subtype.val hx
      rw [← Scheme.Hom.comp_apply, hx', pointOfClosedPoint_apply]
    have hrange : Set.range p.1 = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← closure_closedPoints (X := H)]
      exact closure_minimal hsub p.1.isClosedMap.isClosed_range
    exact (Set.eq_univ_iff_forall.mp hrange) y
  exact isIso_of_isClosedImmersion_of_surjective p.1

end Main

end BijHomIsoSol

end

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} (LG : RelativeGroupLaw k g) (hcG : LG.IsCommutative)
    {H : Scheme.{u}} {h : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType h] [IsReduced H]
    (LH : RelativeGroupLaw k h)
    (p : SchemeHomOver g h) [IsProper p.1]
    (hp : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) p =
        LH.mul t (NeronModelInfra.schemeHomOverComp x p) (NeronModelInfra.schemeHomOverComp y p))
    (hbij : Function.Bijective fun x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g =>
      NeronModelInfra.schemeHomOverComp x p) :
    IsIso p.1 :=
  BijHomIsoSol.main LG hcG LH p hp hbij
end S_GoodReductionJacobian_RelativeGroupLaw_isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of k)} (LG : RelativeGroupLaw k g) (hcG : LG.IsCommutative)
    {H : Scheme.{u}} {h : H ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType h] [IsReduced H]
    (LH : RelativeGroupLaw k h)
    (p : SchemeHomOver g h) [IsProper p.1]
    (hp : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t g),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) p =
        LH.mul t (NeronModelInfra.schemeHomOverComp x p) (NeronModelInfra.schemeHomOverComp y p))
    (hbij : Function.Bijective fun x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) g =>
      NeronModelInfra.schemeHomOverComp x p) :
    IsIso p.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isIso_of_isProper_of_bijective_schemeHomOverComp_of_charZero.solution
end
