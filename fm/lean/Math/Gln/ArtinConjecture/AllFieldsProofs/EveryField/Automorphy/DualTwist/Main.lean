import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.DualTwist.HeckeOperators
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.DualTwistP4
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Matrix CategoryTheory

set_option maxHeartbeats 1000000

variable {p N d : ℕ} {E : CharactersWithLocalConditions.Fld} [NumberField E] (X : Side p E) {T : Set (Pl E)} {J : Subgroup (GA E N)}
  {W : Rep.{0} ℂ J} (D : Ext p N d T J W)

theorem ideal_kill {M : Type} [AddCommGroup M] [Module ℂ M] {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)} {z : MonoidAlgebra ℂ (ArithmeticGroupCohomology.GLa E N)}
    (hz : z ∈ L.ideal) (F : ArithmeticGroupCohomology.Level.sub M L) : ArithmeticGroupCohomology.transl M z F.1 = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    funext g
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply]
    simp only [ArithmeticGroupCohomology.transl, MonoidAlgebra.lift_single]
    simp [F.2 k g]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

variable {Sj : Finset (AdelicSymplecticBasics.Pl E)} (a : (CohomologyComparison.dualTwistLevel X T J).Act (AutomorphicCohomology.TS Sj N))

def Ext.dualCompactIndEquiv : Module.Dual ℂ (compactIndMaximalTame p E N T J W) ≃+ ArithmeticGroupCohomology.Fn a (Fin d → ℂ) := D.iso X

def fn {M : Type} [AddCommGroup M] [Module ℂ M] (F : ArithmeticGroupCohomology.Fn a M) : GA E N → M := Subtype.val F

theorem fn_ext {M : Type} [AddCommGroup M] [Module ℂ M] {F G : ArithmeticGroupCohomology.Fn a M} (h : fn X a F = fn X a G) : F = G := Subtype.ext h

theorem fn_iso (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) : fn X a (D.dualCompactIndEquiv X a c) = (D.toFn X c).1 := rfl

theorem fn_smul (t : AutomorphicCohomology.TS Sj N) (F : ArithmeticGroupCohomology.Fn a (Fin d → ℂ)) :
    fn X a (t • F) = ArithmeticGroupCohomology.transl (Fin d → ℂ) (a.op t) (fn X a F) := rfl

theorem toFn_smul (r : ℂ) (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) : (D.toFn X (r • c)).1 = r • (D.toFn X c).1 := by
  funext g
  exact mulVec_smul (D.TwistedContragredientOfDatum X g) r (D.val c (X.nat g))

theorem algMap_smul (r : ℂ) (F : ArithmeticGroupCohomology.Fn a (Fin d → ℂ)) :
    fn X a ((algebraMap ℂ (AutomorphicCohomology.TS Sj N) r) • F) = r • fn X a F :=
  congrArg Subtype.val (LinearMap.congr_fun ((a.toEnd (Fin d → ℂ)).commutes r) F)

theorem sph_smul (ha : AutomorphicCohomology.IsSph a) (q : { v // v ∉ Sj } × Fin N) (F : ArithmeticGroupCohomology.Fn a (Fin d → ℂ)) (g : GA E N) :
    fn X a ((MvPolynomial.X q : AutomorphicCohomology.TS Sj N) • F) g =
      ∑ h ∈ (finite_orbit_integralGL_quotient q.1.1 (UnitaryTraceFormula.tk q.1.1 N (q.2.1 + 1))).toFinset, fn X a F (g * ArithmeticGroupCohomology.localToAdelicGL q.1.1 h.out) := by
  rw [fn_smul]
  have h : ArithmeticGroupCohomology.transl (Fin d → ℂ) (a.op (MvPolynomial.X q) - ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL q.1.1) (SymplecticTransfer.IntegralGLSubgroup q.1.1 (Fin N))
      (UnitaryTraceFormula.tk q.1.1 N (q.2.1 + 1))) (fn X a F) = 0 := ideal_kill (M := Fin d → ℂ) (ha q) F
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  rw [h, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ (finite_orbit_integralGL_quotient _ _), map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ArithmeticGroupCohomology.transl, MonoidAlgebra.lift_single, one_smul]
  rfl

variable {ι : Type} (v : ι → AdelicSymplecticBasics.Pl E) (k : ι → ℕ)

theorem heckeP_eq (j : ι) (f : GA E N → W) (y : GA E N) :
    CohomologyComparison.hk (N := N) v k j f y = ((-1) ^ k j * (Ideal.absNorm (v j).asIdeal : ℤ) ^ (k j).choose 2) • heckeT (v j) (k j) f y := rfl

include D in
theorem op_zero (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) (j : ι) (hv : v j ∉ T) (h0 : k j = 0)
    (g' : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W)
    (hg : ∀ f : compactIndMaximalTame p E N T J W, (g' f : GA E N → W) = CohomologyComparison.hk (N := N) v k j f) : g' = LinearMap.id := by
  have hd : ∀ x u, g' (D.dlt x u) = D.dlt x u := fun x u => Subtype.ext (by
    rw [hg, CohomologyComparison.hk, h0]
    exact ((spherical_cosetDelta D hT hv x u).heckeP (R := ℂ) (i := 0)).trans (HeckeOperators.Sph.zero (spherical_cosetDelta D hT hv x u)))
  refine LinearMap.ext fun φ => ?_
  conv_lhs => rw [D.eq_sum_cosetDelta φ, map_sum]
  exact (Finset.sum_congr rfl fun q _ => hd _ _).trans (D.eq_sum_cosetDelta φ).symm

theorem op_big (j : ι) (hN : ¬ k j ≤ N) (g' : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W)
    (hg : ∀ f : compactIndMaximalTame p E N T J W, (g' f : GA E N → W) = CohomologyComparison.hk (N := N) v k j f) : g' = 0 :=
  LinearMap.ext fun f => Subtype.ext (funext fun y => by
    rw [hg, heckeP_eq, heckeT, if_neg hN]
    simp)

theorem gen (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) (ha : AutomorphicCohomology.IsSph a) (j : ι) (hS : v j ∉ Sj)
    (hv : v j ∉ T) (g' : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W)
    (hg : ∀ f : compactIndMaximalTame p E N T J W, (g' f : GA E N → W) = CohomologyComparison.hk (N := N) v k j f) (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) :
    D.dualCompactIndEquiv X a (c ∘ₗ g') = CohomologyComparison.psi (N := N) Sj v k (FreeAlgebra.ι ℂ j) • D.dualCompactIndEquiv X a c := by
  rw [CohomologyComparison.psi, FreeAlgebra.lift_ι_apply]
  split_ifs with h1 h0
  · refine fn_ext X a (funext fun g => ?_)
    rw [fn_iso, Algebra.smul_def, mul_smul, algMap_smul, Pi.smul_apply, sph_smul X a ha]
    refine (toFn_hecke X D hT hv (i := k j) h1.2.2 ((-1) ^ k j * (Ideal.absNorm (v j).asIdeal : ℤ) ^ (k j).choose 2) c _ g' rfl
      (fun f => (hg f).trans (funext fun y => heckeP_eq v k j _ y)) g).trans ?_
    simp only [Nat.sub_add_cancel h1.2.1, fn_iso]
    push_cast
    rfl
  · rw [one_smul, op_zero D v k hT j hv h0 g' hg]
    exact congrArg (D.dualCompactIndEquiv X a) (LinearMap.comp_id c)
  · rw [op_big v k j (fun le => h1 ⟨hS, Nat.one_le_iff_ne_zero.2 h0, le⟩) g' hg, zero_smul]
    exact (congrArg (D.dualCompactIndEquiv X a) (LinearMap.comp_zero c)).trans (map_zero _)

theorem smul_add' {A B M : Type} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [AddCommMonoid M] [Module B M]
    (φ : A →ₐ[ℂ] B) (x y : A) (m : M) : φ (x + y) • m = φ x • m + φ y • m := by rw [map_add, add_smul]

theorem all (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers E) ∈ w.asIdeal)) (ha : AutomorphicCohomology.IsSph a)
    (hS : ∀ j, v j ∉ Sj) (hv : ∀ j, v j ∉ T)
    (hl : ∀ j, ∃ g : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W, ∀ f : compactIndMaximalTame p E N T J W,
      (g f : GA E N → W) = CohomologyComparison.hk (N := N) v k j f)
    (t : FreeAlgebra ℂ ι) : ∀ c : Module.Dual ℂ (compactIndMaximalTame p E N T J W),
    D.dualCompactIndEquiv X a (c ∘ₗ CohomologyComparison.hEnd (compactIndMaximalTame p E N T J W) (CohomologyComparison.hk v k) hl t) = CohomologyComparison.psi (N := N) Sj v k t • D.dualCompactIndEquiv X a c := by
  induction t using FreeAlgebra.induction with
  | grade0 r =>
    intro c
    rw [AlgHom.commutes, AlgHom.commutes]
    refine fn_ext X a ?_
    rw [algMap_smul, fn_iso, fn_iso]
    exact (congrArg (fun c' => (D.toFn X c').1) (LinearMap.ext fun f => map_smul c r f)).trans (toFn_smul X D r c)
  | grade1 j =>
    intro c
    rw [CohomologyComparison.hEnd, FreeAlgebra.lift_ι_apply]
    exact gen X D a v k hT ha j (hS j) (hv j) _ (hl j).choose_spec c
  | mul x y hx hy =>
    intro c
    rw [map_mul, map_mul, mul_comm (CohomologyComparison.psi Sj v k x), mul_smul]
    exact (hy _).trans (congrArg _ (hx c))
  | add x y hx hy =>
    intro c
    rw [map_add (CohomologyComparison.hEnd (compactIndMaximalTame p E N T J W) (CohomologyComparison.hk v k) hl)]
    refine Eq.trans ?_ (smul_add' (CohomologyComparison.psi (N := N) Sj v k) x y (D.dualCompactIndEquiv X a c)).symm
    exact ((congrArg (D.dualCompactIndEquiv X a) (LinearMap.comp_add _ _ c)).trans (map_add _ _ _)).trans (congrArg₂ (· + ·) (hx c) (hy c))

theorem function_coefficientAction_apply {Γ : Type} [Group Γ] {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M)
    (f : Γ →* ArithmeticGroupCohomology.GLa E N) (γ : Γ) (F : ArithmeticGroupCohomology.Fn a M) (g : GA E N) :
    fn X a (AutomorphicCohomology.coefficientRepresentation a ρ f γ F) g = ρ γ (fn X a F ((f γ)⁻¹ * g)) := rfl

theorem d_comm {k k' G : Type} [CommRing k] [CommRing k'] [Group G] (A : Rep.{0} k G) (B : Rep.{0} k' G) (e : A ≃+ B)
    (he : ∀ g x, e (A.ρ g x) = B.ρ g (e x)) (i j : ℕ) (f : (Fin i → G) → A) (g : Fin j → G) :
    e (((groupCohomology.inhomogeneousCochains A).d i j).hom f g) =
      ((groupCohomology.inhomogeneousCochains B).d i j).hom (fun g => e (f g)) g := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def,
      inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, map_add, map_sum]
    refine congrArg₂ (· + ·) (he _ _) (Finset.sum_congr rfl fun x _ => ?_)
    rw [show ((-1 : k) ^ ((x : ℕ) + 1)) = (((-1 : ℤ) ^ ((x : ℕ) + 1) : ℤ) : k) by push_cast; rfl,
      show ((-1 : k') ^ ((x : ℕ) + 1)) = (((-1 : ℤ) ^ ((x : ℕ) + 1) : ℤ) : k') by push_cast; rfl,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  · rw [(groupCohomology.inhomogeneousCochains A).shape i j hij, (groupCohomology.inhomogeneousCochains B).shape i j hij]
    exact map_zero e

theorem val_dual (σ : Finset ℕ)
    (hs : ∀ (γ : GeneralLinearOver E N), ∀ f ∈ compactIndMaximalTame p E N T J W, (X.sys (compactIndMaximalTame p E N T J W) ∅).ρ γ f ∈ compactIndMaximalTame p E N T J W)
    (γ : AutomorphicCohomology.standardParabolic E N σ) (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) (x : GA E N) :
    D.val ((CohomologyComparison.parabolicSubmoduleRep X (compactIndMaximalTame p E N T J W) σ hs).dual γ c) x = D.val c (X.emb (γ⁻¹ : AutomorphicCohomology.standardParabolic E N σ).1 * x) := by
  funext b
  exact congrArg c (Subtype.ext (D.rho_cosetDelta X (γ⁻¹ : AutomorphicCohomology.standardParabolic E N σ).1 x _))

theorem equiv (σ : Finset ℕ)
    (hs : ∀ (γ : GeneralLinearOver E N), ∀ f ∈ compactIndMaximalTame p E N T J W, (X.sys (compactIndMaximalTame p E N T J W) ∅).ρ γ f ∈ compactIndMaximalTame p E N T J W)
    (γ : AutomorphicCohomology.standardParabolic E N σ) (c : Module.Dual ℂ (compactIndMaximalTame p E N T J W)) :
    D.dualCompactIndEquiv X a ((CohomologyComparison.parabolicSubmoduleRep X (compactIndMaximalTame p E N T J W) σ hs).dual γ c) =
      AutomorphicCohomology.coefficientRepresentation a (AutomorphicCohomology.matRep (((D.TwistedContragredientOfDatum X).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)).comp (AutomorphicCohomology.standardParabolic E N σ).subtype))
        ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) γ (D.dualCompactIndEquiv X a c) := by
  refine fn_ext X a (funext fun g => ?_)
  rw [function_coefficientAction_apply, fn_iso, fn_iso]
  show D.TwistedContragredientOfDatum X g *ᵥ D.val ((CohomologyComparison.parabolicSubmoduleRep X _ σ hs).dual γ c) (X.nat g) =
    D.TwistedContragredientOfDatum X (rat γ.1) *ᵥ (D.TwistedContragredientOfDatum X ((rat γ.1)⁻¹ * g) *ᵥ D.val c (X.nat ((rat γ.1)⁻¹ * g)))
  rw [mulVec_mulVec, ← map_mul (D.TwistedContragredientOfDatum X), mul_inv_cancel_left, val_dual]
  congr 2
  rw [map_mul X.nat, Subgroup.coe_inv, ← map_inv rat]
  rfl

theorem cohom {n : ℕ} (σ : Finset ℕ)
    (hs : ∀ (γ : GeneralLinearOver E N), ∀ f ∈ compactIndMaximalTame p E N T J W, (X.sys (compactIndMaximalTame p E N T J W) ∅).ρ γ f ∈ compactIndMaximalTame p E N T J W)
    (φ : compactIndMaximalTame p E N T J W →ₗ[ℂ] compactIndMaximalTame p E N T J W) (t : AutomorphicCohomology.TS Sj N)
    (hφ : ∀ c, D.dualCompactIndEquiv X a (c ∘ₗ φ) = t • D.dualCompactIndEquiv X a c)
    (h0 : ∀ x : AutomorphicCohomology.coefficientCohomology a (AutomorphicCohomology.matRep (((D.TwistedContragredientOfDatum X).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)).comp (AutomorphicCohomology.standardParabolic E N σ).subtype))
        ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype) n, t • x = 0) :
    CohomologyComparison.CoK (CohomologyComparison.parabolicSubmoduleRep X (compactIndMaximalTame p E N T J W) σ hs) φ n := by
  intro c hc
  let e := D.dualCompactIndEquiv X a
  let A := Rep.of (CohomologyComparison.parabolicSubmoduleRep X (compactIndMaximalTame p E N T J W) σ hs).dual
  let B := AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep (((D.TwistedContragredientOfDatum X).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)).comp (AutomorphicCohomology.standardParabolic E N σ).subtype))
    ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N).comp (AutomorphicCohomology.standardParabolic E N σ).subtype)
  have comm := d_comm A B e fun γ c => equiv X D a σ hs γ c
  let C : (Fin n → AutomorphicCohomology.standardParabolic E N σ) → B := fun g => e (c g)
  have hC : ((groupCohomology.inhomogeneousCochains B).d n (n + 1)).hom C = 0 := funext fun g => by
    rw [← comm n (n + 1) c g, hc]
    exact map_zero e
  rw [groupCohomology.inhomogeneousCochains.d_def] at hC
  let z : groupCohomology.cocycles B n := groupCohomology.cocyclesMk C hC
  have hz : (groupCohomology.π B n).hom (t • z) = 0 := (map_smul _ _ _).trans (h0 _)
  obtain ⟨i, hi⟩ : ∃ i, (ComplexShape.up ℕ).prev n = i := ⟨_, rfl⟩
  have hi' : i = n - 1 := by cases n <;> simp [← hi]
  subst hi'
  have ex := (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
    ((groupCohomology.inhomogeneousCochains B).toCycles_comp_homologyπ (n - 1) n))
      ((groupCohomology.inhomogeneousCochains B).homologyIsCokernel (n - 1) n hi))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex (t • z) hz
  refine ⟨fun g => e.symm (b g), funext fun g => e.injective ?_⟩
  rw [comm, hφ]
  simp only [AddEquiv.apply_symm_apply]
  have hiz : (groupCohomology.iCocycles B n).hom z = C := groupCohomology.iCocycles_mk C hC
  have := congrArg (fun w => (groupCohomology.iCocycles B n).hom w g) hb
  simp only [map_smul, hiz] at this
  refine this.symm.trans ?_
  exact congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((groupCohomology.inhomogeneousCochains B).toCycles_i (n - 1) n)) b) g

end ArtinAllFieldsProofs.EfAuto.DualTwistP4

namespace ArtinAllFieldsProofs.EfAuto

theorem dualTwist_holds : CohomologyComparison.DualTwist := by
  intro p N _ E _ X T J W ιc hT hJ hW σ hσ
  obtain ⟨d, m, k, τ, P, b, Φ, hΦ, hpart, hj⟩ := DualTwistP4.exists_ext hT hJ hW
  let D : DualTwistP4.Ext p N d T J W := ⟨b, Φ, hpart, hj, ⟨(Fact.out : p.Prime).ne_zero⟩, hJ⟩
  refine ⟨d, (D.TwistedContragredientOfDatum X).comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N), DualTwistP4.coefficientRep_algebraic τ X k P Φ hΦ, ?_⟩
  intro Sj ι v kk hS hv _ hs hl a ha n t h0
  exact DualTwistP4.cohom X D a σ hs _ _ (DualTwistP4.all X D a v kk hT ha hS hv hl t) h0

end ArtinAllFieldsProofs.EfAuto
