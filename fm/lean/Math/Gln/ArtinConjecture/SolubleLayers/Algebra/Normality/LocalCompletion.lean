import Mathlib
noncomputable section
namespace ArtinSoluble

structure Reduction (A B : Type) [CommRing A] [CommRing B] where
  u : A
  π : A →+* B
  surj : Function.Surjective π
  ker : ∀ a, π a = 0 ↔ u ∣ a
  reg : ∀ a, u * a = 0 → a = 0

namespace PrincComp
open AdicCompletion
variable {R : Type} [CommRing R] (u : R)

theorem dvd_iff_eval (n : ℕ) (z : AdicCompletion (Ideal.span {u}) R) :
    algebraMap R _ u ^ n ∣ z ↔ evalₐ _ n z = 0 := by
  have h := SetLike.ext_iff.1 (pow_smul_top_eq_ker_eval (I := Ideal.span {u}) (M := R) (n := n) ⟨{u}, by simp⟩) z
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, LinearMap.mem_ker] at h
  have e : Ideal.map (algebraMap R (AdicCompletion (Ideal.span {u}) R)) (Ideal.span {u} ^ n) = Ideal.span {algebraMap R _ u ^ n} := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  rw [e, Ideal.mem_span_singleton] at h
  rw [h]
  constructor <;> intro h0
  · rw [← factor_eval_eq_evalₐ _ z (by simp), h0]; rfl
  · rw [← factor_evalₐ_eq_eval _ z (by simp), h0]; exact RingHom.map_zero _

theorem dvd_iff (n : ℕ) (a : R) :
    algebraMap R (AdicCompletion (Ideal.span {u}) R) u ^ n ∣ algebraMap R _ a ↔ u ^ n ∣ a := by
  rw [dvd_iff_eval, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem approx (n : ℕ) (z : AdicCompletion (Ideal.span {u}) R) :
    ∃ a : R, algebraMap R _ u ^ n ∣ z - algebraMap R _ a := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ _ n z)
  exact ⟨a, by rw [dvd_iff_eval, map_sub, AlgHom.commutes, ← ha]; exact sub_self _⟩

theorem exists_lift {S : Type} [CommRing S] (I : Ideal S) [IsAdicComplete I S] (f : R →+* S) (h : f u ∈ I) :
    ∃ F : AdicCompletion (Ideal.span {u}) R →+* S, ∀ a, F (algebraMap R _ a) = f a := by
  have hle (n : ℕ) : Ideal.span {u} ^ n ≤ (I ^ n).comap f := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; simpa using Ideal.pow_mem_pow h n
  let g (n : ℕ) := (Ideal.quotientMap (I ^ n) f (hle n)).comp (evalₐ (Ideal.span {u}) n).toRingHom
  have hg (n a) : g n (algebraMap R _ a) = Ideal.Quotient.mk _ (f a) := by simp [g]
  have hg' (n z a) (h : algebraMap R _ u ^ n ∣ z - algebraMap R _ a) : g n z = Ideal.Quotient.mk _ (f a) := by
    rw [← hg, ← sub_eq_zero, ← map_sub]
    change Ideal.quotientMap (I ^ n) f (hle n) (evalₐ _ n _) = 0
    rw [(dvd_iff_eval u n _).1 h, RingHom.map_zero]
  refine ⟨IsAdicComplete.liftRingHom I g (fun {m n} hmn => RingHom.ext fun z => ?_), fun a => ?_⟩
  · obtain ⟨a, ha⟩ := approx u n z
    rw [RingHom.comp_apply, hg' n z a ha, hg' m z a ((pow_dvd_pow _ hmn).trans ha)]; rfl
  · rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, IsAdicComplete.mk_liftRingHom, hg]
end PrincComp

namespace Reduction
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] (r : Reduction A B) (y : PrimeSpectrum B)

@[simp] theorem π_u : r.π r.u = 0 := (r.ker _).2 dvd_rfl

abbrev Loc : Type := Localization.AtPrime (y.asIdeal.comap r.π)

def O : Type := AdicCompletion (Ideal.span {algebraMap A (r.Loc y) r.u}) (r.Loc y)

instance : CommRing (r.O y) := inferInstanceAs (CommRing (AdicCompletion _ _))

def ofLoc : r.Loc y →+* r.O y := algebraMap (r.Loc y) (AdicCompletion _ (r.Loc y))

instance {C : Type} [CommRing C] [Algebra C A] : Algebra C (r.O y) := inferInstanceAs (Algebra C (AdicCompletion _ _))

instance {C D : Type} [CommRing C] [CommRing D] [Algebra C A] [Algebra D A] [Algebra C D] [IsScalarTower C D A] :
    IsScalarTower C D (r.O y) :=
  .of_algebraMap_eq fun c => congrArg (r.ofLoc y) (IsScalarTower.algebraMap_apply C D (r.Loc y) c)

@[simp] theorem ofLoc_algebraMap (a : A) : r.ofLoc y (algebraMap A _ a) = algebraMap A _ a := rfl

abbrev uO : r.O y := algebraMap A _ r.u

instance : IsAdicComplete (Ideal.span {r.uO y}) (r.O y) := by
  have := AdicCompletion.isAdicComplete_self (Ideal.span {algebraMap A (r.Loc y) r.u}) (Submodule.fg_span_singleton _)
  rw [Ideal.map_span, Set.image_singleton] at this
  exact this

theorem pow_dvd_ofLoc_iff (n : ℕ) (a : r.Loc y) : r.uO y ^ n ∣ r.ofLoc y a ↔ algebraMap A _ r.u ^ n ∣ a :=
  PrincComp.dvd_iff _ n a

theorem approx_ofLoc (n : ℕ) (z : r.O y) : ∃ a, r.uO y ^ n ∣ z - r.ofLoc y a := PrincComp.approx _ n z

theorem isUnit_algebraMap {s : A} (hs : r.π s ∉ y.asIdeal) : IsUnit (algebraMap A (r.O y) s) :=
  (IsLocalization.map_units (M := (y.asIdeal.comap r.π).primeCompl) (r.Loc y) ⟨s, hs⟩).map (r.ofLoc y)

theorem approx (n : ℕ) (z : r.O y) :
    ∃ a s : A, r.π s ∉ y.asIdeal ∧ r.uO y ^ n ∣ z * algebraMap A _ s - algebraMap A _ a := by
  obtain ⟨b, hb⟩ := r.approx_ofLoc y n z
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (y.asIdeal.comap r.π).primeCompl b
  refine ⟨a, s, s.2, ?_⟩
  have := congrArg (r.ofLoc y) h
  simp only [map_mul, ofLoc_algebraMap] at this
  rw [← this, ← sub_mul]; exact hb.mul_right _

theorem pow_dvd_algebraMap_iff (n : ℕ) (a : A) :
    r.uO y ^ n ∣ algebraMap A _ a ↔ ∃ s, r.π s ∉ y.asIdeal ∧ r.u ^ n ∣ s * a := by
  rw [← ofLoc_algebraMap r y a, pow_dvd_ofLoc_iff]
  have := IsLocalization.algebraMap_mem_map_algebraMap_iff (y.asIdeal.comap r.π).primeCompl (r.Loc y) (Ideal.span {r.u ^ n}) a
  simpa [Ideal.map_span, Ideal.mem_span_singleton] using this

theorem eq_zero_of_pow_dvd {z : r.O y} (h : ∀ n, r.uO y ^ n ∣ z) : z = 0 :=
  IsHausdorff.haus' (I := Ideal.span {r.uO y}) z fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n

theorem eq_zero_of_uO_mul_eq_zero (z : r.O y) (h : r.uO y * z = 0) : z = 0 := by
  refine r.eq_zero_of_pow_dvd y fun n => ?_
  obtain ⟨a, s, hs, t, ht⟩ := r.approx y n z
  obtain ⟨s', hs', b, hb⟩ := (r.pow_dvd_algebraMap_iff y (n + 1) (r.u * a)).1
    ⟨-t, by rw [map_mul]; linear_combination algebraMap A _ s * h - r.uO y * ht⟩
  obtain ⟨c, hc⟩ := (r.pow_dvd_algebraMap_iff y n a).2 ⟨s', hs', b, sub_eq_zero.1 (r.reg _ (by linear_combination hb))⟩
  exact (r.isUnit_algebraMap y hs).dvd_mul_right.1 ⟨t + c, by linear_combination ht + hc⟩

theorem exists_lift {S : Type} [CommRing S] (I : Ideal S) [IsAdicComplete I S] (f : A →+* S) (h : f r.u ∈ I)
    (hf : ∀ s, r.π s ∉ y.asIdeal → IsUnit (f s)) : ∃ F : r.O y →+* S, ∀ a, F (algebraMap A _ a) = f a := by
  obtain ⟨F, hF⟩ := PrincComp.exists_lift (algebraMap A (r.Loc y) r.u) I
    (IsLocalization.lift (M := (y.asIdeal.comap r.π).primeCompl) (g := f) fun s => hf s s.2) (by simpa)
  exact ⟨F, fun a => (hF (algebraMap A _ a)).trans (by simp)⟩

theorem hom_ext {S : Type} [CommRing S] (I : Ideal S) [IsHausdorff I S] {F G : r.O y →+* S} (hu : F (r.uO y) ∈ I)
    (h : ∀ a, F (algebraMap A _ a) = G (algebraMap A _ a)) : F = G := by
  ext z
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  obtain ⟨a, s, hs, t, ht⟩ := r.approx y n z
  have h1 := congrArg F ht
  have h2 := congrArg G ht
  simp only [map_sub, map_mul, map_pow, ← h] at h1 h2
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.mul_unit_mem_iff_mem _ ((r.isUnit_algebraMap y hs).map F)]
  convert Ideal.mul_mem_right (F t - G t) _ (Ideal.pow_mem_pow hu n) using 1
  linear_combination h1 - h2

theorem exists_red : ∃ F : r.O y →+* Localization.AtPrime y.asIdeal, ∀ a, F (algebraMap A _ a) = algebraMap B _ (r.π a) :=
  r.exists_lift y ⊥ ((algebraMap B _).comp r.π) (by simp) fun _ hs => IsLocalization.map_units (M := y.asIdeal.primeCompl) _ ⟨_, hs⟩

def red : r.O y →+* Localization.AtPrime y.asIdeal := (r.exists_red y).choose

@[simp] theorem red_algebraMap (a : A) : r.red y (algebraMap A _ a) = algebraMap B _ (r.π a) := (r.exists_red y).choose_spec a

theorem red_surjective : Function.Surjective (r.red y) := by
  intro b
  obtain ⟨⟨a, s, hs⟩, h⟩ := IsLocalization.surj y.asIdeal.primeCompl b
  obtain ⟨a, rfl⟩ := r.surj a
  obtain ⟨s, rfl⟩ := r.surj s
  obtain ⟨t, ht⟩ := (r.isUnit_algebraMap y hs).exists_right_inv
  refine ⟨algebraMap A _ a * t, ?_⟩
  have := congrArg (r.red y) ht
  simp only [map_mul, red_algebraMap, map_one] at this h ⊢
  linear_combination b * this - r.red y t * h

theorem red_eq_zero_iff (z : r.O y) : r.red y z = 0 ↔ r.uO y ∣ z := by
  refine ⟨fun h => ?_, by rintro ⟨t, rfl⟩; simp⟩
  obtain ⟨a, s, hs, t, ht⟩ := r.approx y 1 z
  have h1 : algebraMap B (Localization.AtPrime y.asIdeal) (r.π a) = 0 := by simpa [h] using congrArg (r.red y) ht
  obtain ⟨⟨s', hs'⟩, h2⟩ := (IsLocalization.map_eq_zero_iff y.asIdeal.primeCompl _ _).1 h1
  obtain ⟨s', rfl⟩ := r.surj s'
  obtain ⟨c, hc⟩ := (r.pow_dvd_algebraMap_iff y 1 a).2 ⟨s', hs', by rw [pow_one, ← r.ker, map_mul]; exact h2⟩
  exact (r.isUnit_algebraMap y hs).dvd_mul_right.1 ⟨t + c, by linear_combination ht + hc⟩

@[simps] def atPoint : Reduction (r.O y) (Localization.AtPrime y.asIdeal) :=
  ⟨r.uO y, r.red y, r.red_surjective y, r.red_eq_zero_iff y, r.eq_zero_of_uO_mul_eq_zero y⟩

instance : IsLocalHom (r.red y) := ⟨fun z hz => by
  obtain ⟨t, ht⟩ := hz.exists_right_inv
  obtain ⟨t, rfl⟩ := r.red_surjective y t
  refine isUnit_of_mul_isUnit_left (Ideal.isUnit_of_sub_one_mem_jacobson_bot (z * t) ?_)
  apply IsAdicComplete.le_jacobson_bot (Ideal.span {r.uO y})
  rw [Ideal.mem_span_singleton, ← red_eq_zero_iff]; simp [ht]⟩

instance : IsLocalRing (r.O y) := (r.red y).domain_isLocalRing

theorem isUnit_algebraMap_iff (s : A) : IsUnit (algebraMap A (r.O y) s) ↔ r.π s ∉ y.asIdeal := by
  rw [← isUnit_map_iff (r.red y), red_algebraMap, IsLocalization.AtPrime.isUnit_to_map_iff _ y.asIdeal]; rfl

theorem uO_mem_maximalIdeal : r.uO y ∈ IsLocalRing.maximalIdeal (r.O y) := by simp [isUnit_algebraMap_iff]

theorem localCompletion_uO_ne_zero : r.uO y ≠ 0 := fun h => one_ne_zero (r.eq_zero_of_uO_mul_eq_zero y 1 (by simp [h]))

theorem prime_elementOverIntegers [IsDomain B] : Prime (r.uO y) :=
  ⟨r.localCompletion_uO_ne_zero y, r.uO_mem_maximalIdeal y, fun a b => by simp [← red_eq_zero_iff]⟩

theorem eq_zero_of_uO_pow_mul_eq_zero (n : ℕ) (z : r.O y) (h : r.uO y ^ n * z = 0) : z = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (r.eq_zero_of_uO_mul_eq_zero y _ (by linear_combination h))

theorem exists_eq_pow_mul {z : r.O y} (hz : z ≠ 0) : ∃ (n : ℕ) (t : r.O y), z = r.uO y ^ n * t ∧ r.red y t ≠ 0 := by
  have : FiniteMultiplicity (r.uO y) z := by
    by_contra h; exact hz (r.eq_zero_of_pow_dvd y (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨t, h1, h2⟩ := this.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, t, h1, by rwa [Ne, red_eq_zero_iff]⟩

instance [IsDomain B] : IsDomain (r.O y) := by
  have : NoZeroDivisors (r.O y) := ⟨fun {a b} h => by
    by_contra! hab
    obtain ⟨n, a, rfl, ha⟩ := r.exists_eq_pow_mul y hab.1
    obtain ⟨m, b, rfl, hb⟩ := r.exists_eq_pow_mul y hab.2
    have := r.eq_zero_of_uO_pow_mul_eq_zero y (n + m) (a * b) (by linear_combination h)
    exact mul_ne_zero ha hb (by rw [← map_mul, this, map_zero])⟩
  exact NoZeroDivisors.to_isDomain _

section map
variable (r' : Reduction A' B') (y' : PrimeSpectrum B') (f : A →+* A') (hu : r'.u ∣ f r.u)
  (hy : ∀ a, r'.π (f a) ∈ y'.asIdeal → r.π a ∈ y.asIdeal)
include hu hy in
theorem exists_map : ∃ F : r.O y →+* r'.O y', ∀ a, F (algebraMap A _ a) = algebraMap A' _ (f a) :=
  r.exists_lift y (Ideal.span {r'.uO y'}) ((algebraMap A' _).comp f) (Ideal.mem_span_singleton.2 (map_dvd _ hu))
    fun _ hs => r'.isUnit_algebraMap y' (mt (hy _) hs)

def map : r.O y →+* r'.O y' := (r.exists_map y r' y' f hu hy).choose

@[simp] theorem map_algebraMap (a : A) : r.map y r' y' f hu hy (algebraMap A _ a) = algebraMap A' _ (f a) :=
  (r.exists_map y r' y' f hu hy).choose_spec a

theorem red_map (g : Localization.AtPrime y.asIdeal →+* Localization.AtPrime y'.asIdeal)
    (hg : ∀ a, g (algebraMap B _ (r.π a)) = algebraMap B' _ (r'.π (f a))) (z : r.O y) :
    r'.red y' (r.map y r' y' f hu hy z) = g (r.red y z) :=
  (RingHom.congr_fun (r.hom_ext y ⊥ (F := g.comp (r.red y)) (G := (r'.red y').comp (r.map y r' y' f hu hy))
    (by simp) (by simp [hg])) z).symm
end map

variable {y} {x x' : PrimeSpectrum B}

def spec (h : x ≤ y) : r.O y →ₐ[A] r.O x :=
  { r.map y r x (.id A) dvd_rfl (fun _ ha => h ha) with commutes' := r.map_algebraMap y r x (.id A) _ _ }

instance : Subsingleton (r.O y →ₐ[A] r.O x) :=
  ⟨fun F G => AlgHom.coe_ringHom_injective (r.hom_ext y (Ideal.span {r.uO x}) (by simp) (by simp))⟩

@[simp] theorem spec_spec (h : x ≤ y) (h' : x' ≤ x) (z : r.O y) : r.spec h' (r.spec h z) = r.spec (h'.trans h) z :=
  AlgHom.congr_fun (Subsingleton.elim ((r.spec h').comp (r.spec h)) _) z

@[simp] theorem spec_self (z : r.O y) : r.spec le_rfl z = z :=
  AlgHom.congr_fun (Subsingleton.elim _ (AlgHom.id A _)) z

def specBar (h : x ≤ y) : Localization.AtPrime y.asIdeal →ₐ[B] Localization.AtPrime x.asIdeal :=
  IsLocalization.liftAlgHom (M := y.asIdeal.primeCompl) (f := Algebra.ofId B _)
    fun s => IsLocalization.map_units (M := x.asIdeal.primeCompl) _ ⟨s.1, fun hs => s.2 (h hs)⟩

theorem red_spec (h : x ≤ y) (z : r.O y) : r.red x (r.spec h z) = specBar h (r.red y z) :=
  r.red_map y r x (.id A) dvd_rfl (fun _ ha => h ha) (specBar h).toRingHom (fun _ => (specBar h).commutes _) z

variable [IsDomain B]

theorem specBar_injective (h : x ≤ y) : Function.Injective (specBar h) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq y.asIdeal.primeCompl (specBar h).toRingHom).2 fun a b => ?_
  simp

theorem pow_dvd_spec_iff (h : x ≤ y) (n : ℕ) (z : r.O y) : r.uO x ^ n ∣ r.spec h z ↔ r.uO y ^ n ∣ z := by
  refine ⟨fun hz => ?_, fun hz => by simpa using map_dvd (r.spec h) hz⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, rfl⟩ := ih ((pow_dvd_pow _ n.le_succ).trans hz)
    rw [map_mul, map_pow, AlgHom.commutes, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (r.localCompletion_uO_ne_zero x)),
      ← red_eq_zero_iff, red_spec, map_eq_zero_iff _ (specBar_injective h), red_eq_zero_iff] at hz
    rw [pow_succ]; exact mul_dvd_mul_left _ hz

theorem spec_injective (h : x ≤ y) : Function.Injective (r.spec h) :=
  (injective_iff_map_eq_zero _).2 fun z hz => r.eq_zero_of_pow_dvd y fun n => (r.pow_dvd_spec_iff h n z).1 (by simp [hz])

theorem pow_dvd_algebraMap_iff' (y : PrimeSpectrum B) (n : ℕ) (a : A) : r.uO y ^ n ∣ algebraMap A _ a ↔ r.u ^ n ∣ a := by
  refine ⟨fun hz => ?_, fun hz => by simpa using map_dvd (algebraMap A (r.O y)) hz⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, rfl⟩ := ih ((pow_dvd_pow _ n.le_succ).trans hz)
    rw [map_mul, map_pow, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (r.localCompletion_uO_ne_zero y)),
      ← red_eq_zero_iff, red_algebraMap, FaithfulSMul.algebraMap_eq_zero_iff, r.ker] at hz
    rw [pow_succ]; exact mul_dvd_mul_left _ hz

theorem isUnit_bot_iff (z : r.O ⊥) : IsUnit z ↔ r.red ⊥ z ≠ 0 := by
  rw [← isUnit_map_iff (r.red ⊥), ← IsLocalRing.notMem_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal]
  have : Ideal.map (algebraMap B (Localization.AtPrime (⊥ : PrimeSpectrum B).asIdeal)) (⊥ : PrimeSpectrum B).asIdeal = ⊥ := Ideal.map_bot
  rw [this, Ideal.mem_bot]

instance : IsDiscreteValuationRing (r.O ⊥) :=
  .ofHasUnitMulPowIrreducibleFactorization ⟨r.uO ⊥, (r.prime_elementOverIntegers ⊥).irreducible, fun {z} hz => by
    obtain ⟨n, t, rfl, ht⟩ := r.exists_eq_pow_mul ⊥ hz
    exact ⟨n, ((r.isUnit_bot_iff t).2 ht).unit, rfl⟩⟩
end Reduction
end ArtinSoluble
