import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartDivisorRadical
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartPolyRing
import Gln.AlgebraicGeometry.Resolution.ForMathlib.RegularLocalRing
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

namespace Hironaka

open TensorProduct in
private theorem algebraMap_mul_left_cancel_of_flat (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] (r : R)
    (hr : Function.Injective fun x : R => r * x) (u v : S)
    (h : algebraMap R S r * u = algebraMap R S r * v) : u = v := by
  have hlin : Function.Injective (LinearMap.mulLeft R r) := by
    intro x y hxy
    have hxy' : r * x = r * y := by simpa using hxy
    exact hr hxy'
  have hinj : Function.Injective ((LinearMap.mulLeft R r).rTensor S) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap
    exact hlin
  have key : ∀ w : S,
      (TensorProduct.lid R S) (((LinearMap.mulLeft R r).rTensor S) ((1 : R) ⊗ₜ[R] w)) = r • w := by
    intro w
    simp [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, TensorProduct.lid_tmul]
  have h' : (1 : R) ⊗ₜ[R] u = (1 : R) ⊗ₜ[R] v := by
    apply hinj
    apply (TensorProduct.lid R S).injective
    rw [key u, key v, Algebra.smul_def, Algebra.smul_def]
    exact h
  have h'' : (TensorProduct.lid R S) ((1 : R) ⊗ₜ[R] u)
      = (TensorProduct.lid R S) ((1 : R) ⊗ₜ[R] v) := by
    rw [h']
  simpa using h''

theorem etaleChartCoord_mul_left_cancel (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (EtaleChartPolyRing k m) S] [Algebra.Etale (EtaleChartPolyRing k m) S]
    (j : Fin m) (u v : S) (h : etaleChartCoord k m S j * u = etaleChartCoord k m S j * v) :
    u = v := by
  have : Module.Flat (EtaleChartPolyRing k m) S := inferInstance
  rw [etaleChartCoord_def] at h
  refine algebraMap_mul_left_cancel_of_flat (EtaleChartPolyRing k m) S _ ?_ u v h
  exact mul_right_injective₀ (MvPolynomial.X_ne_zero _)

private theorem pow_X_dvd_of_pow_X_dvd_mul.{v, w} {σ : Type v} {K : Type w} [Field K]
    (i t : σ) (hit : t ≠ i) (a b : ℕ) (r : MvPolynomial σ K)
    (h : (MvPolynomial.X i : MvPolynomial σ K) ^ a ∣
        (MvPolynomial.X t : MvPolynomial σ K) ^ b * r) :
    (MvPolynomial.X i : MvPolynomial σ K) ^ a ∣ r := by
  have hprime : Prime (MvPolynomial.X i : MvPolynomial σ K) := by
    apply MvPolynomial.X_prime
  have hnd : ¬ ((MvPolynomial.X i : MvPolynomial σ K) ∣
      (MvPolynomial.X t : MvPolynomial σ K) ^ b) :=
    fun hd => hit (MvPolynomial.X_dvd_X.mp (hprime.dvd_of_dvd_pow hd)).symm
  exact hprime.pow_dvd_of_dvd_mul_left a hnd h

open TensorProduct in
private theorem mem_span_singleton_of_flat_mul_mem {R : Type u} {S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] (u v : R)
    (hR : ∀ r : R, v * r ∈ Ideal.span ({u} : Set R) → r ∈ Ideal.span ({u} : Set R))
    (f : S) (hf : algebraMap R S v * f ∈ Ideal.span ({algebraMap R S u} : Set S)) :
    f ∈ Ideal.span ({algebraMap R S u} : Set S) := by
  classical
  have hsmul : ∀ a b : R,
      a • (Ideal.Quotient.mk (Ideal.span ({u} : Set R)) b)
        = Ideal.Quotient.mk (Ideal.span ({u} : Set R)) (a * b) := by
    intro a b
    rw [map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have hLinj : Function.Injective (LinearMap.lsmul R (R ⧸ Ideal.span ({u} : Set R)) v) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.lsmul_apply, hsmul] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hR p (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  have hTinj : Function.Injective
      (LinearMap.lTensor S (LinearMap.lsmul R (R ⧸ Ideal.span ({u} : Set R)) v)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hLinj
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hf
  have hu0 : (u • (1 : R ⧸ Ideal.span ({u} : Set R))) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span ({u} : Set R))), hsmul, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self u)
  have hvf : v • f = u • g := by
    rw [Algebra.smul_def, Algebra.smul_def]
    exact hg
  have hkey : (f ⊗ₜ[R] (1 : R ⧸ Ideal.span ({u} : Set R)) :
      S ⊗[R] (R ⧸ Ideal.span ({u} : Set R))) = 0 := by
    apply hTinj
    rw [map_zero, LinearMap.lTensor_tmul, LinearMap.lsmul_apply, ← TensorProduct.smul_tmul,
      hvf, TensorProduct.smul_tmul, hu0, TensorProduct.tmul_zero]
  have hQ : ∀ a ∈ Ideal.span ({u} : Set R),
      ((Ideal.Quotient.mkₐ R (Ideal.span ({algebraMap R S u} : Set S))).comp
          (Algebra.ofId R S)) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hfin := congrArg
    (⇑(Algebra.TensorProduct.lift
      (Ideal.Quotient.mkₐ R (Ideal.span ({algebraMap R S u} : Set S)))
      (Ideal.Quotient.liftₐ (Ideal.span ({u} : Set R))
        ((Ideal.Quotient.mkₐ R (Ideal.span ({algebraMap R S u} : Set S))).comp
          (Algebra.ofId R S)) hQ)
      (fun _ _ => Commute.all _ _))) hkey
  rw [map_zero, Algebra.TensorProduct.lift_tmul, map_one, mul_one] at hfin
  have hfin2 : Ideal.Quotient.mk (Ideal.span ({algebraMap R S u} : Set S)) f = 0 := hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin2

theorem mem_span_singleton_pow_of_mul_etaleChartCoord_pow (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (EtaleChartPolyRing k m) S]
    [Algebra.Etale (EtaleChartPolyRing k m) S] (j s : Fin m) (hjs : j ≠ s) (a b : ℕ) (f : S)
    (h : etaleChartCoord k m S s ^ b * f ∈
        Ideal.span ({etaleChartCoord k m S j ^ a} : Set S)) :
    f ∈ Ideal.span ({etaleChartCoord k m S j ^ a} : Set S) := by
  classical
  have : Module.Flat (EtaleChartPolyRing k m) S := inferInstance
  have hR : ∀ r : EtaleChartPolyRing k m,
      (MvPolynomial.X (ULift.up s) : EtaleChartPolyRing k m) ^ b * r ∈
          Ideal.span ({(MvPolynomial.X (ULift.up j) : EtaleChartPolyRing k m) ^ a} :
            Set (EtaleChartPolyRing k m)) →
        r ∈ Ideal.span ({(MvPolynomial.X (ULift.up j) : EtaleChartPolyRing k m) ^ a} :
            Set (EtaleChartPolyRing k m)) := by
    intro r hr
    rw [Ideal.mem_span_singleton] at hr ⊢
    refine pow_X_dvd_of_pow_X_dvd_mul (ULift.up j) (ULift.up s) ?_ a b r hr
    intro hc
    exact hjs (congrArg ULift.down hc).symm
  have hjeq : etaleChartCoord k m S j ^ a
      = algebraMap (EtaleChartPolyRing k m) S
        ((MvPolynomial.X (ULift.up j) : EtaleChartPolyRing k m) ^ a) := by
    rw [etaleChartCoord_def, map_pow]
  have hseq : etaleChartCoord k m S s ^ b
      = algebraMap (EtaleChartPolyRing k m) S
        ((MvPolynomial.X (ULift.up s) : EtaleChartPolyRing k m) ^ b) := by
    rw [etaleChartCoord_def, map_pow]
  rw [hjeq] at h ⊢
  rw [hseq] at h
  exact mem_span_singleton_of_flat_mul_mem _ _ hR f h

private theorem mem_span_singleton_pow_of_prod_mul_finset (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (EtaleChartPolyRing k m) S]
    [Algebra.Etale (EtaleChartPolyRing k m) S]
    (a : Fin m → ℕ) (j : Fin m) (c : ℕ) :
    ∀ (T : Finset (Fin m)), j ∉ T → ∀ g : S,
      (∏ s ∈ T, etaleChartCoord k m S s ^ a s) * g ∈
        Ideal.span ({etaleChartCoord k m S j ^ c} : Set S) →
      g ∈ Ideal.span ({etaleChartCoord k m S j ^ c} : Set S) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro _ g h
      simpa using h
  | insert s T' hs ih =>
      intro hj g h
      have hjs : j ≠ s := by
        rintro rfl
        exact hj (Finset.mem_insert_self _ _)
      have hjT' : j ∉ T' := fun hmem => hj (Finset.mem_insert_of_mem hmem)
      rw [Finset.prod_insert hs] at h
      have h' : etaleChartCoord k m S s ^ a s *
          ((∏ t ∈ T', etaleChartCoord k m S t ^ a t) * g) ∈
          Ideal.span ({etaleChartCoord k m S j ^ c} : Set S) := by
        rw [← mul_assoc]
        exact h
      have hrest := mem_span_singleton_pow_of_mul_etaleChartCoord_pow k m S j s hjs c (a s) _ h'
      exact ih hjT' g hrest

theorem mem_span_singleton_pow_of_prod_mul (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (EtaleChartPolyRing k m) S] [Algebra.Etale (EtaleChartPolyRing k m) S]
    (T : Finset (Fin m)) (a : Fin m → ℕ) (j : Fin m) (hj : j ∉ T) (c : ℕ) (g : S)
    (h : (∏ s ∈ T, etaleChartCoord k m S s ^ a s) * g ∈
        Ideal.span ({etaleChartCoord k m S j ^ c} : Set S)) :
    g ∈ Ideal.span ({etaleChartCoord k m S j ^ c} : Set S) :=
  mem_span_singleton_pow_of_prod_mul_finset k m S a j c T hj g h

theorem inf_span_singleton_etaleChartCoord_pow_prod (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (EtaleChartPolyRing k m) S] [Algebra.Etale (EtaleChartPolyRing k m) S]
    (T : Finset (Fin m)) (a : Fin m → ℕ) (t : Fin m) (ht : t ∉ T) :
    Ideal.span ({etaleChartCoord k m S t ^ a t} : Set S) ⊓
        Ideal.span ({∏ s ∈ T, etaleChartCoord k m S s ^ a s} : Set S) =
      Ideal.span
        ({etaleChartCoord k m S t ^ a t * ∏ s ∈ T, etaleChartCoord k m S s ^ a s} : Set S) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
    rw [Ideal.mem_span_singleton] at hf2
    obtain ⟨g, rfl⟩ := hf2
    have hg : g ∈ Ideal.span ({etaleChartCoord k m S t ^ a t} : Set S) :=
      mem_span_singleton_pow_of_prod_mul k m S T a t ht (a t) g hf1
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨h, rfl⟩ := hg
    rw [Ideal.mem_span_singleton]
    exact ⟨h, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_inf]
    constructor
    · exact Ideal.mem_span_singleton.2
        ⟨(∏ s ∈ T, etaleChartCoord k m S s ^ a s), rfl⟩
    · exact Ideal.mem_span_singleton.2
        ⟨etaleChartCoord k m S t ^ a t, mul_comm _ _⟩

theorem iInf_span_singleton_etaleChartCoord_pow (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (EtaleChartPolyRing k m) S] [Algebra.Etale (EtaleChartPolyRing k m) S]
    (T : Finset (Fin m)) (a : Fin m → ℕ) :
    (⨅ j ∈ T, Ideal.span ({etaleChartCoord k m S j ^ a j} : Set S)) =
      Ideal.span ({∏ j ∈ T, etaleChartCoord k m S j ^ a j} : Set S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T' ht ih =>
      rw [Finset.iInf_insert, ih, Finset.prod_insert ht]
      exact inf_span_singleton_etaleChartCoord_pow_prod k m S T' a t ht

theorem etaleChartCoord_localization_mul_left_cancel (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (EtaleChartPolyRing k m) S] [Algebra.Etale (EtaleChartPolyRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] (j : Fin m) (u v : A)
    (h : algebraMap S A (etaleChartCoord k m S j) * u
        = algebraMap S A (etaleChartCoord k m S j) * v) :
    u = v := by
  have hw : algebraMap S A (etaleChartCoord k m S j) * (u - v) = 0 := by
    rw [mul_sub, h, sub_self]
  have hsurj : ∃ y : S × q.primeCompl,
      (u - v) * algebraMap S A (y.2 : S) = algebraMap S A y.1 := by
    apply IsLocalization.surj
  obtain ⟨y, hy⟩ := hsurj
  have h0 : algebraMap S A (etaleChartCoord k m S j * y.1) = algebraMap S A 0 := by
    rw [map_mul, ← hy, ← mul_assoc, hw, zero_mul, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl A).mp h0
  have hc' : (c : S) * (etaleChartCoord k m S j * y.1) = 0 := by
    rw [hc, mul_zero]
  have hca : etaleChartCoord k m S j * ((c : S) * y.1)
      = etaleChartCoord k m S j * 0 := by
    linear_combination hc'
  have hca0 : (c : S) * y.1 = 0 :=
    etaleChartCoord_mul_left_cancel k m S j _ _ hca
  have ha : algebraMap S A y.1 = 0 := by
    have ha' : algebraMap S A y.1 = algebraMap S A 0 :=
      (IsLocalization.eq_iff_exists q.primeCompl A).mpr ⟨c, by rw [mul_zero, hca0]⟩
    rw [ha', map_zero]
  have hsu : (u - v) * algebraMap S A (y.2 : S) = 0 := by rw [hy, ha]
  obtain ⟨w, hwu⟩ := IsLocalization.map_units A y.2
  have h2 : ((u - v) * algebraMap S A (y.2 : S)) * (↑w⁻¹ : A) = 0 := by
    rw [hsu, zero_mul]
  rw [← hwu, mul_assoc, Units.mul_inv, mul_one] at h2
  have h3 := congrArg (fun t : A => t + v) h2
  simpa using h3

theorem isPrime_span_singleton_algebraMap_etaleChartCoord (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (EtaleChartPolyRing k m) S]
    [Algebra.Etale (EtaleChartPolyRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (j : Fin m)
    (hj : etaleChartCoord k m S j ∈ q) :
    (Ideal.span ({algebraMap S A (etaleChartCoord k m S j)} : Set A)).IsPrime := by
  have : IsRegularLocalRing A := isRegularLocalRing_of_isLocalization_etale k m S q A
  have hJ : ∀ i ∈ ({j} : Finset (Fin m)), etaleChartCoord k m S i ∈ q := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    exact hj
  have hJA : ∀ i ∈ ({j} : Finset (Fin m)),
      algebraMap S A (etaleChartCoord k m S i) ∈ IsLocalRing.maximalIdeal A := by
    intro i hi
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _).mpr (hJ i hi)
  have hli := linearIndependent_cotangent_etaleChartCoord k m S q A {j} hJ hJA
  exact IsRegularLocalRing.isPrime_span_singleton
    (fun i : { x : Fin m // x ∈ ({j} : Finset (Fin m)) } =>
      algebraMap S A (etaleChartCoord k m S (i : Fin m)))
    (fun i => hJA (i : Fin m) i.2) hli ⟨j, Finset.mem_singleton_self j⟩

theorem prime_algebraMap_etaleChartCoord (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (EtaleChartPolyRing k m) S] [Algebra.Etale (EtaleChartPolyRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (j : Fin m)
    (hj : etaleChartCoord k m S j ∈ q) :
    Prime (algebraMap S A (etaleChartCoord k m S j)) := by
  have hP : (Ideal.span ({algebraMap S A (etaleChartCoord k m S j)} : Set A)).IsPrime :=
    isPrime_span_singleton_algebraMap_etaleChartCoord k m S q A j hj
  have hne : algebraMap S A (etaleChartCoord k m S j) ≠ 0 := by
    intro h
    have h1 : algebraMap S A (etaleChartCoord k m S j) * (1 : A)
        = algebraMap S A (etaleChartCoord k m S j) * (0 : A) := by
      rw [h, zero_mul, zero_mul]
    have h2 : (1 : A) = 0 :=
      etaleChartCoord_localization_mul_left_cancel k m S q A j 1 0 h1
    exact one_ne_zero h2
  refine ⟨hne, ?_, ?_⟩
  · intro hu
    exact hP.ne_top (Ideal.span_singleton_eq_top.mpr hu)
  · intro a b hab
    have hmem : a * b ∈ Ideal.span ({algebraMap S A (etaleChartCoord k m S j)} : Set A) :=
      Ideal.mem_span_singleton.mpr hab
    rcases hP.mem_or_mem hmem with h | h
    · exact Or.inl (Ideal.mem_span_singleton.mp h)
    · exact Or.inr (Ideal.mem_span_singleton.mp h)

private theorem pow_dvd_of_dvd_mul_of_not_dvd {A : Type u} [CommRing A] {x : A}
    (hp : Prime x) (hcancel : ∀ u v : A, x * u = x * v → u = v) {s : A} (hs : ¬ x ∣ s) :
    ∀ (c : ℕ) (f : A), x ^ c ∣ s * f → x ^ c ∣ f := by
  intro c
  induction c with
  | zero =>
      intro f _
      rw [pow_zero]
      exact one_dvd f
  | succ n ih =>
      intro f hf
      have hxsf : x ∣ s * f := dvd_trans (dvd_pow_self x (Nat.succ_ne_zero n)) hf
      have hxf : x ∣ f := by
        rcases hp.2.2 s f hxsf with h | h
        · exact absurd h hs
        · exact h
      obtain ⟨g, rfl⟩ := hxf
      obtain ⟨t, ht⟩ := hf
      have h2 : x * (s * g) = x * (x ^ n * t) := by linear_combination ht
      have h3 : s * g = x ^ n * t := hcancel _ _ h2
      obtain ⟨u, hu⟩ := ih g ⟨t, h3⟩
      exact ⟨u, by rw [hu]; ring⟩

theorem mem_span_singleton_pow_algebraMap_etaleChartCoord_of_mul (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (EtaleChartPolyRing k m) S]
    [Algebra.Etale (EtaleChartPolyRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (j : Fin m)
    (hj : etaleChartCoord k m S j ∈ q) (c : ℕ) (f s : A)
    (hs : s ∉ Ideal.span ({algebraMap S A (etaleChartCoord k m S j)} : Set A))
    (h : s * f ∈ Ideal.span ({algebraMap S A (etaleChartCoord k m S j) ^ c} : Set A)) :
    f ∈ Ideal.span ({algebraMap S A (etaleChartCoord k m S j) ^ c} : Set A) := by
  have hprime : Prime (algebraMap S A (etaleChartCoord k m S j)) :=
    prime_algebraMap_etaleChartCoord k m S q A j hj
  have hcancel : ∀ u v : A,
      algebraMap S A (etaleChartCoord k m S j) * u
        = algebraMap S A (etaleChartCoord k m S j) * v → u = v :=
    fun u v huv => etaleChartCoord_localization_mul_left_cancel k m S q A j u v huv
  have hs' : ¬ algebraMap S A (etaleChartCoord k m S j) ∣ s := by
    intro hd
    exact hs (Ideal.mem_span_singleton.2 hd)
  rw [Ideal.mem_span_singleton] at h ⊢
  exact pow_dvd_of_dvd_mul_of_not_dvd hprime hcancel hs' c f h

theorem span_singleton_algebraMap_prod_etaleChartCoord_pow_eq_filter (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (EtaleChartPolyRing k m) S] (q : Ideal S) [q.IsPrime]
    (A : Type u) [CommRing A] [Algebra S A] [IsLocalization q.primeCompl A]
    [DecidablePred fun j : Fin m => etaleChartCoord k m S j ∈ q]
    (T : Finset (Fin m)) (a : Fin m → ℕ) :
    Ideal.span
        ({algebraMap S A (∏ j ∈ T, etaleChartCoord k m S j ^ a j)} : Set A) =
      Ideal.span
        ({algebraMap S A
            (∏ j ∈ T.filter (fun j => etaleChartCoord k m S j ∈ q),
              etaleChartCoord k m S j ^ a j)} : Set A) := by
  have hsplit : (∏ j ∈ T, etaleChartCoord k m S j ^ a j)
      = (∏ j ∈ T.filter (fun j => etaleChartCoord k m S j ∈ q),
          etaleChartCoord k m S j ^ a j)
        * (∏ j ∈ T.filter (fun j => ¬ (etaleChartCoord k m S j ∈ q)),
          etaleChartCoord k m S j ^ a j) :=
    (Finset.prod_filter_mul_prod_filter_not T _ _).symm
  have hunit : IsUnit (algebraMap S A
      (∏ j ∈ T.filter (fun j => ¬ (etaleChartCoord k m S j ∈ q)),
        etaleChartCoord k m S j ^ a j)) := by
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun x y hx hy => hx.mul hy) isUnit_one ?_
    intro j hj
    rw [Finset.mem_filter] at hj
    have hu : IsUnit (algebraMap S A (etaleChartCoord k m S j)) :=
      IsLocalization.map_units A (⟨etaleChartCoord k m S j, hj.2⟩ : q.primeCompl)
    rw [map_pow]
    exact hu.pow _
  rw [hsplit, map_mul]
  exact Ideal.span_singleton_mul_right_unit hunit _

end Hironaka
