import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.AffineBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.ReesGrading

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

universe u v

section Ring

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def awayEvalHom (φ : R →+* S) (s : S) : Polynomial R →+* Localization.Away s :=
  Polynomial.eval₂RingHom
    (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
    (Localization.Away.invSelf s)

theorem awayEvalHom_monomial (φ : R →+* S) (s : S) (n : ℕ) (r : R) :
    awayEvalHom φ s (Polynomial.monomial n r) =
      algebraMap S (Localization.Away s) (φ r) * Localization.Away.invSelf s ^ n := by
  simp [awayEvalHom]

theorem exists_mul_pow_of_mem_pow (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ∃ c : S, φ r = c * s ^ n := by
  have hmem : φ r ∈ Ideal.span {s ^ n} := by
    have h1 : φ r ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hr
    rwa [Ideal.map_pow, hI, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, by rw [hc, mul_comm]⟩

private theorem algebraMap_mul_invSelf {T : Type v} [CommRing T] (t : T) :
    algebraMap T (Localization.Away t) t * Localization.Away.invSelf t = 1 := by
  have h : Localization.Away.invSelf t
      = Localization.mk 1 ⟨t, Submonoid.mem_powers t⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

theorem exists_awayEval_eq (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (p : ↥(reesAlgebra I)) :
    ∃ c : S, algebraMap S (Localization.Away s) c = awayEvalHom φ s (p : Polynomial R) := by
  have hmem : ∀ i : ℕ, (p : Polynomial R).coeff i ∈ I ^ i := by
    have hp := p.2
    rw [mem_reesAlgebra_iff] at hp
    exact hp
  have key : ∀ i : ℕ, ∃ c : S, φ ((p : Polynomial R).coeff i) = c * s ^ i := fun i =>
    exists_mul_pow_of_mem_pow I φ s hI i ((p : Polynomial R).coeff i) (hmem i)
  choose c hc using key
  refine ⟨∑ i ∈ Finset.range ((p : Polynomial R).natDegree + 1), c i, ?_⟩
  have hEval : awayEvalHom φ s (p : Polynomial R) =
      Polynomial.eval₂
        (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
        (Localization.Away.invSelf s) (p : Polynomial R) := rfl
  rw [map_sum, hEval, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, hc i, map_mul, map_pow, mul_assoc, ← mul_pow,
    algebraMap_mul_invSelf s, one_pow, mul_one]

def reesLiftFun (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (_hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) : S :=
  (exists_awayEval_eq I φ s hI p).choose

theorem reesLiftFun_spec (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    algebraMap S (Localization.Away s) (reesLiftFun I φ s hI hs p) =
      awayEvalHom φ s (p : Polynomial R) :=
  (exists_awayEval_eq I φ s hI p).choose_spec

private theorem reesLiftFun_one (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    reesLiftFun I φ s hI hs 1 = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesLiftFun_spec I φ s hI hs 1]
  simp

private theorem reesLiftFun_mul (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    reesLiftFun I φ s hI hs (p * q) = reesLiftFun I φ s hI hs p * reesLiftFun I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p * q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) * (q : Polynomial R) := rfl
  rw [map_mul, reesLiftFun_spec, reesLiftFun_spec, reesLiftFun_spec, hcoe, map_mul]

private theorem reesLiftFun_zero (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    reesLiftFun I φ s hI hs 0 = 0 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesLiftFun_spec I φ s hI hs 0]
  simp

private theorem reesLiftFun_add (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    reesLiftFun I φ s hI hs (p + q) = reesLiftFun I φ s hI hs p + reesLiftFun I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p + q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) + (q : Polynomial R) := rfl
  rw [map_add, reesLiftFun_spec, reesLiftFun_spec, reesLiftFun_spec, hcoe, map_add]

def reesLift (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    ↥(reesAlgebra I) →+* S where
  toFun := reesLiftFun I φ s hI hs
  map_one' := reesLiftFun_one I φ s hI hs
  map_mul' := reesLiftFun_mul I φ s hI hs
  map_zero' := reesLiftFun_zero I φ s hI hs
  map_add' := reesLiftFun_add I φ s hI hs

theorem reesLift_apply (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    reesLift I φ s hI hs p = reesLiftFun I φ s hI hs p := rfl

theorem reesLift_algebraMap (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) (r : R) :
    reesLift I φ s hI hs (algebraMap R ↥(reesAlgebra I) r) = φ r := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesLift_apply, reesLiftFun_spec I φ s hI hs]
  have hcoe : ((algebraMap R ↥(reesAlgebra I) r : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.C r := rfl
  rw [hcoe]
  simp [awayEvalHom]

theorem reesLift_reesDegOneElt (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (b : R) (hb : b ∈ I) (hbs : φ b = s) :
    reesLift I φ s hI hs (reesDegOneElt I b hb) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesLift_apply, reesLiftFun_spec I φ s hI hs, map_one, reesDegOneElt_coe,
    awayEvalHom_monomial, hbs, pow_one]
  exact algebraMap_mul_invSelf s

theorem reesLift_reesGen (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (a : ↥I) (ha : φ (a : R) = s) :
    reesLift I φ s hI hs (reesGen I a) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [reesLift_apply, reesLiftFun_spec I φ s hI hs, reesGen_coe, awayEvalHom_monomial, ha,
    pow_one, algebraMap_mul_invSelf,
    map_one (algebraMap S (Localization.Away s))]

end Ring

section Scheme

variable {R : Type u} [CommRing R]

def specGlobalHom {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom

theorem specGlobalHom_eq {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    specGlobalHom g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := rfl

private def awayValHom {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J) :
    HomogeneousLocalization.Away (reesGrading J) (reesGen J a) →+*
      Localization.Away (reesGen J a) where
  toFun := HomogeneousLocalization.val
  map_one' := by simp
  map_mul' := fun p q => by simp
  map_zero' := by simp
  map_add' := fun p q => by simp

private theorem awayValHom_apply {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J)
    (p : HomogeneousLocalization.Away (reesGrading J) (reesGen J a)) :
    awayValHom J a p = HomogeneousLocalization.val p := rfl

private theorem isUnit_reesLift_powers {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    ∀ y : Submonoid.powers (reesGen J a),
      IsUnit (reesLift J φ (φ (a : B)) hgen hnzd (y : ↥(reesAlgebra J))) := by
  intro y
  obtain ⟨n, hn⟩ := y.2
  have hy : (y : ↥(reesAlgebra J)) = reesGen J a ^ n := hn.symm
  rw [hy, map_pow, reesLift_reesGen J φ (φ (a : B)) hgen hnzd a rfl, one_pow]
  exact isUnit_one

private def chartLift {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    HomogeneousLocalization.Away (reesGrading J) (reesGen J a) →+* T :=
  RingHom.comp
    (IsLocalization.lift (S := Localization.Away (reesGen J a))
      (g := reesLift J φ (φ (a : B)) hgen hnzd) (isUnit_reesLift_powers J φ a hgen hnzd))
    (awayValHom J a)

private theorem chartLift_chartRingHom {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) (r : B) :
    chartLift J φ a hgen hnzd (chartRingHom J a r) = φ r := by
  have hcoe : ((algebraMap B ↥(reesAlgebra J) r : ↥(reesAlgebra J)) : Polynomial B)
      = Polynomial.C r := rfl
  have h1 : ((reesDegZeroEquiv J r : ↥(reesGrading J 0)) : ↥(reesAlgebra J))
      = algebraMap B ↥(reesAlgebra J) r := by
    apply Subtype.ext
    rw [reesDegZeroEquiv_coe_coe, hcoe]
  have hz : HomogeneousLocalization.val
        (HomogeneousLocalization.fromZeroRingHom (reesGrading J)
          (Submonoid.powers (reesGen J a)) (reesDegZeroEquiv J r))
      = Localization.mk ((reesDegZeroEquiv J r : ↥(reesGrading J 0)) : ↥(reesAlgebra J)) 1 := rfl
  have hval : HomogeneousLocalization.val (chartRingHom J a r)
      = algebraMap ↥(reesAlgebra J) (Localization.Away (reesGen J a))
          (algebraMap B ↥(reesAlgebra J) r) := by
    rw [chartRingHom_apply, hz, h1, Localization.mk_one_eq_algebraMap]
  unfold chartLift
  rw [RingHom.comp_apply, awayValHom_apply, hval, IsLocalization.lift_eq,
    reesLift_algebraMap]

theorem exists_lift_affineBlowup (I : Ideal R) {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of R)) (a : ↥I)
    (hgen : Ideal.map (specGlobalHom g) I = Ideal.span {specGlobalHom g (a : R)})
    (hnzd : specGlobalHom g (a : R) ∈ nonZeroDivisors Γ(W, ⊤)) :
    ∃ h : W ⟶ affineBlowup I,
      h ≫ AffineBlowup.toSpec I = g ∧
        Set.range h.base ⊆ Set.range (affineBlowupChart I a).base := by
  refine ⟨W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (chartLift I (specGlobalHom g) a hgen hnzd)) ≫
        affineBlowupChart I a, ?_, ?_⟩
  · have h2 : affineBlowupChart I a ≫ AffineBlowup.toSpec I
        = Spec.map (CommRingCat.ofHom (chartRingHom I a)) := by
      rw [affineBlowupChart_comp_toSpec, algebraMap_chart_eq]
    have h3 : CommRingCat.ofHom (chartRingHom I a) ≫
          CommRingCat.ofHom (chartLift I (specGlobalHom g) a hgen hnzd)
        = CommRingCat.ofHom (specGlobalHom g) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom
        (RingHom.ext fun r => chartLift_chartRingHom I (specGlobalHom g) a hgen hnzd r)
    have nat : W.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec (CommRingCat.of R)).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality]
    have tri : (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = 𝟙 (Spec (CommRingCat.of R)) := by
      simp
    rw [Category.assoc, Category.assoc, h2, ← Spec.map_comp, h3, specGlobalHom_eq,
      CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, nat, Category.assoc, tri,
      Category.comp_id]
  · rintro x ⟨w, rfl⟩
    exact ⟨(W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (chartLift I (specGlobalHom g) a hgen hnzd))).base w,
      by simp⟩

end Scheme

end Hironaka
