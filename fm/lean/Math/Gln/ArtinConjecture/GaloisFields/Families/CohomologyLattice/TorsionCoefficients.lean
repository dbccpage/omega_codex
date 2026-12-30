import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Mathlib
set_option autoImplicit false
open CategoryTheory groupCohomology
noncomputable section
namespace ArtinGaloisProofs.CohomologyLatticeFinite

section cochains
variable {k k' G : Type} [CommRing k] [CommRing k'] [Group G] {A : Rep k G} {A' : Rep k' G}

theorem d_nat (q : A →+ A') (hq : ∀ g a, q (A.ρ g a) = A'.ρ g (q a)) (i j : ℕ) (z : (Fin i → G) → A) :
    ((inhomogeneousCochains A').d i j).hom (fun t => q (z t)) =
      fun t => q ((((inhomogeneousCochains A).d i j).hom z : (Fin j → G) → A) t) := by
  by_cases h : i + 1 = j
  · subst h
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    funext g
    rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, map_add, map_sum, hq]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
    rcases neg_one_pow_eq_or k ((x : ℕ) + 1) with e | e <;>
      rcases Nat.even_or_odd ((x : ℕ) + 1) with hp | hp <;> simp [hp.neg_one_pow]
  · rw [(inhomogeneousCochains A').shape _ _ h, (inhomogeneousCochains A).shape _ _ h]
    funext t
    exact (map_zero q).symm
end cochains

section he
variable {R : Type} [CommRing R] {K C : CochainComplex (ModuleCat R) ℕ}

theorem homotopyEquiv_cycle (e : HomotopyEquiv K C) (i : ℕ) (z : K.X i) (hz : (K.d i (i + 1)).hom z = 0) :
    (C.d i (i + 1)).hom ((e.hom.f i).hom z) = 0 ∧
      ∃ y : K.X (i - 1), (e.inv.f i).hom ((e.hom.f i).hom z) = z + (K.d (i - 1) i).hom y := by
  constructor
  · have h := congrArg (fun f => f.hom z) (e.hom.comm i (i + 1))
    refine h.trans ?_
    show (e.hom.f (i + 1)).hom ((K.d i (i + 1)).hom z) = 0
    rw [hz, map_zero]
  · have h := congrArg (fun f => f.hom z) (e.homotopyHomInvId.comm i)
    refine ⟨(e.homotopyHomInvId.hom i (i - 1)).hom z, ?_⟩
    refine h.trans ?_
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)]
    cases i with
    | zero => simp [hz, prevD]
    | succ n =>
      rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)]
      simp [hz, add_comm]
end he

section valuation
variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]

theorem ker_fg {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [Module.Finite R P]
    [Module.IsTorsionFree R Q] (f : P →ₗ[R] Q) : (LinearMap.ker f).FG := by
  have : Module.IsTorsionFree R (LinearMap.range f) := inferInstance
  have : Module.Flat R (LinearMap.range f) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    infer_instance
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  have := Module.finitePresentation_of_projective R (LinearMap.range f)
  have h := Module.FinitePresentation.fg_ker f.rangeRestrict f.surjective_rangeRestrict
  rwa [LinearMap.ker_rangeRestrict] at h
end valuation

section lem5
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (ρ : Representation R U M)

theorem coh_fg [IsDomain R] [ValuationRing R] [Module.Finite R M] [Module.IsTorsionFree R M]
    (C : CochainComplex (ModuleCat R) ℕ)
    (hC : ∀ i, ∃ (r : ℕ) (s : C.X i →ₗ[R] (Fin r → M)) (t : (Fin r → M) →ₗ[R] C.X i), t ∘ₗ s = LinearMap.id)
    (e : HomotopyEquiv (LevelCochainComplex₃ D U ρ) C) (i : ℕ) :
    ∃ T : Set ((LevelCochainComplex₃ D U ρ).X i), T.Finite ∧ (∀ x ∈ T, ((LevelCochainComplex₃ D U ρ).d i (i + 1)).hom x = 0) ∧
      ∀ z, ((LevelCochainComplex₃ D U ρ).d i (i + 1)).hom z = 0 →
        z ∈ Submodule.span R T ⊔ LinearMap.range ((LevelCochainComplex₃ D U ρ).d (i - 1) i).hom := by
  obtain ⟨r, s, t, hts⟩ := hC i
  obtain ⟨r', s', t', hts'⟩ := hC (i + 1)
  let f : (Fin r → M) →ₗ[R] (Fin r' → M) := s' ∘ₗ (C.d i (i + 1)).hom ∘ₗ t
  obtain ⟨S, hSf, hS⟩ := Submodule.fg_def.1 (ker_fg f)
  let g : (Fin r → M) →ₗ[R] (LevelCochainComplex₃ D U ρ).X i := (e.inv.f i).hom ∘ₗ t
  refine ⟨g '' S, hSf.image g, ?_, fun z hz => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ LinearMap.ker f := hS ▸ Submodule.subset_span hx
    have h0 : (C.d i (i + 1)).hom (t x) = 0 := by
      have h1 := congrArg t' (LinearMap.mem_ker.1 hx')
      rw [map_zero] at h1
      rw [← h1]
      exact (LinearMap.congr_fun hts' _).symm
    have h := congrArg (fun φ => φ.hom (t x)) (e.inv.comm i (i + 1))
    refine h.trans ?_
    show (e.inv.f (i + 1)).hom ((C.d i (i + 1)).hom (t x)) = 0
    rw [h0, map_zero]
  · obtain ⟨h1, y, hy⟩ := homotopyEquiv_cycle e i z hz
    have hk : s ((e.hom.f i).hom z) ∈ LinearMap.ker f := by
      show s' ((C.d i (i + 1)).hom (t (s _))) = 0
      rw [show t (s ((e.hom.f i).hom z)) = _ from LinearMap.congr_fun hts _, LinearMap.id_apply, h1, map_zero]
    have e1 : z = g (s ((e.hom.f i).hom z)) + ((LevelCochainComplex₃ D U ρ).d (i - 1) i).hom (-y) := by
      show z = (e.inv.f i).hom (t (s _)) + _
      rw [show t (s ((e.hom.f i).hom z)) = _ from LinearMap.congr_fun hts _, LinearMap.id_apply, hy, map_neg,
        add_neg_cancel_right]
    rw [e1]
    refine Submodule.add_mem_sup ?_ ⟨_, rfl⟩
    rw [← Submodule.map_span, hS]
    exact Submodule.mem_map_of_mem hk

theorem coh_tors [IsDomain R] (hM : ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m = 0)
    (C : CochainComplex (ModuleCat R) ℕ)
    (hC : ∀ i, ∃ (r : ℕ) (s : C.X i →ₗ[R] (Fin r → M)) (t : (Fin r → M) →ₗ[R] C.X i), t ∘ₗ s = LinearMap.id)
    (e : HomotopyEquiv (LevelCochainComplex₃ D U ρ) C) (i : ℕ) (z : (LevelCochainComplex₃ D U ρ).X i) (hz : ((LevelCochainComplex₃ D U ρ).d i (i + 1)).hom z = 0) :
    ∃ a : R, a ≠ 0 ∧ a • z ∈ LinearMap.range ((LevelCochainComplex₃ D U ρ).d (i - 1) i).hom := by
  obtain ⟨r, s, t, hts⟩ := hC i
  obtain ⟨-, y, hy⟩ := homotopyEquiv_cycle e i z hz
  choose a ha ha' using fun j => hM (s ((e.hom.f i).hom z) j)
  refine ⟨∏ j, a j, Finset.prod_ne_zero_iff.2 fun j _ => ha j, -((∏ j, a j) • y), ?_⟩
  have h0 : (∏ j, a j) • s ((e.hom.f i).hom z) = 0 := by
    funext j
    rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, ha', smul_zero, Pi.zero_apply]
  have h1 : (∏ j, a j) • z + (∏ j, a j) • ((LevelCochainComplex₃ D U ρ).d (i - 1) i).hom y = 0 := by
    rw [← smul_add, ← hy]
    have h2 := congrArg (fun v => (e.inv.f i).hom (t v)) h0
    simp only [map_smul, map_zero] at h2
    rwa [show t (s ((e.hom.f i).hom z)) = _ from LinearMap.congr_fun hts _, LinearMap.id_apply] at h2
  rw [map_neg, map_smul]
  exact (eq_neg_of_add_eq_zero_left h1).symm
end lem5

end ArtinGaloisProofs.CohomologyLatticeFinite
