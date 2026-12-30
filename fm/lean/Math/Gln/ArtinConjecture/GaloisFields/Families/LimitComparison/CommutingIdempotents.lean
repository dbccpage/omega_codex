import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.IdempotentLimits
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.IntegralEigenvalues
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.LimitComplexComparison
open ArtinGalois.Fam

theorem h_sub {R : Type} [CommRing R] {a b : ℕ → ℕ} {da : DifferentialFamily R a} {db : DifferentialFamily R b} {F G F' G' : MatrixFamily R a b}
    (e : ∀ i, F i - G i = F' i - G' i) (h : MatrixFamiliesHomotopic da db F' G') : MatrixFamiliesHomotopic da db F G := by
  obtain ⟨k, h0, hk⟩ := h
  exact ⟨k, (e 0).trans h0, fun i => (e (i + 1)).trans (hk i)⟩

section fit
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {u : M →ₗ[R] M} {n : ℕ}

theorem idem_pow {P : Module.End R M} (h : P * P = P) : ∀ k : ℕ, P ^ (k + 1) = P
  | 0 => pow_one P
  | k + 1 => by rw [pow_succ, idem_pow h k, h]

theorem fittingInvertiblePart_eq (hn : 0 < n) (h : u ^ n * u ^ n = u ^ n) : fittingInvertiblePart u = LinearMap.range (u ^ n) := by
  refine le_antisymm (iInf_le _ n) (le_iInf fun k => ?_)
  rintro _ ⟨w, rfl⟩
  refine ⟨(u ^ (n * (k + 1) - k)) w, ?_⟩
  have hk : k ≤ n * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hn)
  rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hk, pow_mul, idem_pow h k]

theorem fittingNilpotentPart_eq (hn : 0 < n) (h : u ^ n * u ^ n = u ^ n) : fittingNilpotentPart u = LinearMap.ker (u ^ n) := by
  refine le_antisymm (iSup_le fun k z hz => ?_) (le_iSup (fun k : ℕ => LinearMap.ker (u ^ k)) n)
  rw [LinearMap.mem_ker] at hz ⊢
  have hk : k ≤ n * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ hn)
  rw [← idem_pow h k, ← pow_mul, ← Nat.sub_add_cancel hk, pow_add, Module.End.mul_apply, hz, map_zero]

theorem range_compl {P : Module.End R M} (h : P * P = P) : LinearMap.range (1 - P) = LinearMap.ker P := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub, ← Module.End.mul_apply, h, sub_self]
  · intro z hz
    exact ⟨z, by rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.mem_ker.1 hz, sub_zero]⟩
end fit

variable {A : Type} [CommRing A] {I : ℕ → Ideal A} {a : ℕ → ℕ} {d : DifferentialFamily A a}

abbrev hh {S : Type} [CommRing S] (φ : A →+* S) {x : EndomorphismFamily A a} (hx : IsCM d d x) (i : ℕ) :
    Module.End S (MatrixComplexCohomology (dp φ d) i) := cohomologyMapOfChainMap (hx.map φ) i

theorem baseChangedCohomologyMap_mul {S : Type} [CommRing S] (φ : A →+* S) {x y : EndomorphismFamily A a} (hx : IsCM d d x) (hy : IsCM d d y) (i : ℕ) :
    hh φ (cm_mul hx hy) i = hh φ hx i * hh φ hy i := by
  show cohomologyMapOfChainMap _ i = cohomologyMapOfChainMap (hx.map φ) i * cohomologyMapOfChainMap (hy.map φ) i
  rw [← cohomologyMap_mul₃ (hx.map φ) (hy.map φ) (cm_mul (hx.map φ) (hy.map φ))]
  exact cohomologyMap_congr₄ (mp_mul φ x y) _ _ i

theorem hh_eq_of_homotopic {S : Type} [CommRing S] (φ : A →+* S) {x y : EndomorphismFamily A a} (hx : IsCM d d x) (hy : IsCM d d y)
    (h : MatrixFamiliesHomotopic d d x y) (i : ℕ) : hh φ hx i = hh φ hy i := hmapF_eq_of_homotopic _ _ (h_mp φ h) i

theorem baseChangedCohomologyMap_one {S : Type} [CommRing S] (φ : A →+* S) (i : ℕ) : hh φ (cm_unit (d := d)) i = 1 := by
  show cohomologyMapOfChainMap _ i = LinearMap.id
  exact (cohomologyMap_congr₄ (F' := fun _ => 1) (mp_one φ) _ cm_one i).trans (cohomologyMap_one₃ _ i)

theorem hh_cm_pow_eq_pow {S : Type} [CommRing S] (φ : A →+* S) {x : EndomorphismFamily A a} (hx : IsCM d d x) (i n : ℕ) :
    hh φ (cm_pow hx n) i = hh φ hx i ^ n := by
  show cohomologyMapOfChainMap _ i = cohomologyMapOfChainMap (hx.map φ) i ^ n
  rw [← cohomologyMap_pow (hx.map φ) i n]
  exact cohomologyMap_congr₄ (mp_pow φ x n) _ _ i

theorem baseChangedCohomologyMap_sub {S : Type} [CommRing S] (φ : A →+* S) {x y : EndomorphismFamily A a} (hx : IsCM d d x) (hy : IsCM d d y) (i : ℕ) :
    hh φ (cm_sub hx hy) i = hh φ hx i - hh φ hy i := by
  show cohomologyMapOfChainMap _ i = cohomologyMapOfChainMap (hx.map φ) i - cohomologyMapOfChainMap (hy.map φ) i
  rw [← cohomologyMap_sub (hx.map φ) (hy.map φ) (cm_sub (hx.map φ) (hy.map φ))]
  exact cohomologyMap_congr₄ (funext fun i => Matrix.map_sub _ (map_sub φ) (x i) (y i)) _ _ i

theorem exists_prod_commuting_idempotents {σ : Type} [Finite σ] (q : σ → EndomorphismFamily A a) (hq : ∀ s, IsCM d d (q s)) (hqq : ∀ s, q s * q s = q s)
    (hcq : ∀ s s', MatrixFamiliesHomotopic d d (q s * q s') (q s' * q s)) :
    ∃ (x : EndomorphismFamily A a) (hx : IsCM d d x), MatrixFamiliesHomotopic d d (x * x) x ∧
      (∀ y, IsCM d d y → (∀ s, MatrixFamiliesHomotopic d d (q s * y) (y * q s)) → MatrixFamiliesHomotopic d d (x * y) (y * x)) ∧
      ∀ (S : Type) [CommRing S] (φ : A →+* S) (i : ℕ),
        LinearMap.range (hh φ hx i) = ⨅ s, LinearMap.range (hh φ (hq s) i) := by
  classical
  have := Fintype.ofFinite σ
  have key : ∀ T : Finset σ, ∃ (x : EndomorphismFamily A a) (hx : IsCM d d x), MatrixFamiliesHomotopic d d (x * x) x ∧
      (∀ y, IsCM d d y → (∀ s, MatrixFamiliesHomotopic d d (q s * y) (y * q s)) → MatrixFamiliesHomotopic d d (x * y) (y * x)) ∧
      ∀ (S : Type) [CommRing S] (φ : A →+* S) (i : ℕ),
        LinearMap.range (hh φ hx i) = ⨅ s ∈ T, LinearMap.range (hh φ (hq s) i) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, cm_unit, by rw [one_mul]; exact h_refl _, fun y _ _ => by rw [one_mul, mul_one]; exact h_refl _,
        fun S _ φ i => ?_⟩
      rw [baseChangedCohomologyMap_one]; simp [Module.End.one_eq_id]
    | insert s T _ ih =>
      obtain ⟨x, hx, hxx, hxc, hxr⟩ := ih
      have hxs : MatrixFamiliesHomotopic d d (x * q s) (q s * x) := hxc (q s) (hq s) fun s' => hcq s' s
      have hidem : MatrixFamiliesHomotopic d d (q s * x * (q s * x)) (q s * x) := by
        have h1 : MatrixFamiliesHomotopic d d (q s * (x * q s) * x) (q s * (q s * x) * x) := h_right hx (h_left (hq s) hxs)
        have h2 : MatrixFamiliesHomotopic d d (q s * (x * x)) (q s * x) := h_left (hq s) hxx
        rw [show q s * (x * q s) * x = q s * x * (q s * x) by simp only [mul_assoc],
          show q s * (q s * x) * x = q s * (x * x) by rw [← mul_assoc, hqq s, mul_assoc]] at h1
        exact h_trans h1 h2
      refine ⟨q s * x, cm_mul (hq s) hx, hidem, fun y hy hyc => ?_, fun S _ φ i => ?_⟩
      · have h1 : MatrixFamiliesHomotopic d d (q s * (x * y)) (q s * (y * x)) := h_left (hq s) (hxc y hy hyc)
        have h2 : MatrixFamiliesHomotopic d d (q s * y * x) (y * q s * x) := h_right hx (hyc s)
        rw [← mul_assoc, ← mul_assoc] at h1
        rw [mul_assoc y] at h2
        exact h_trans h1 h2
      · rw [baseChangedCohomologyMap_mul φ (hq s) hx i, range_mul, hxr, Finset.iInf_insert]
        · rw [← baseChangedCohomologyMap_mul]; exact cohomologyMap_congr₄ (congrArg (mp φ) (hqq s)) _ _ i
        · rw [← baseChangedCohomologyMap_mul]; exact hh_eq_of_homotopic φ _ _ hxx i
        · rw [← baseChangedCohomologyMap_mul φ (hq s) hx, ← baseChangedCohomologyMap_mul φ hx (hq s)]; exact hh_eq_of_homotopic φ _ _ (h_symm hxs) i
  obtain ⟨x, hx, h1, h2, h3⟩ := key Finset.univ
  exact ⟨x, hx, h1, h2, fun S _ φ i => (h3 S φ i).trans (by simp)⟩

theorem proj_comm (hc : Cplt I) {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0) {x e y : EndomorphismFamily A a} (hx : IsCM d d x) (hy : IsCM d d y)
    (he : ∀ j, ∃ N, red I j e = red I j x ^ (N + 1)) (h : MatrixFamiliesHomotopic d d (x * y) (y * x)) : MatrixFamiliesHomotopic d d (e * y) (y * e) := by
  refine matrixFamiliesHomotopic_of_forall_quotient hc hb fun j => ?_
  obtain ⟨N, hN⟩ := he j
  have h' := h_mp (Ideal.Quotient.mk (I j)) h
  rw [mp_mul, mp_mul] at h'
  have hp := homotopy_pow_commute (hx.map _) (hy.map _) h' (N + 1)
  simp only [red] at hN ⊢
  rw [mp_mul, mp_mul, hN]
  exact hp

theorem limit_idempotent_homotopic (hc : Cplt I) {m0 : ℕ} (hb : ∀ i, m0 < i → a i = 0) {x e : EndomorphismFamily A a} (hx : IsCM d d x)
    (he : ∀ j, ∃ N, red I j e = red I j x ^ (N + 1)) (h : MatrixFamiliesHomotopic d d (x * x) x) : MatrixFamiliesHomotopic d d e x := by
  refine matrixFamiliesHomotopic_of_forall_quotient hc hb fun j => ?_
  obtain ⟨N, hN⟩ := he j
  have h' := h_mp (Ideal.Quotient.mk (I j)) h
  rw [mp_mul] at h'
  have hp := h_pow (hx.map _) h' N
  rw [hN]
  exact hp

theorem fitting_parts_eq_range_of_idempotent {x e : EndomorphismFamily A a} (hx : IsCM d d x) (hec : IsCM d d e) (hee : e * e = e)
    (he : ∀ j, ∃ N, red I j e = red I j x ^ (N + 1)) (j i : ℕ) :
    fittingInvertiblePart (hh (Ideal.Quotient.mk (I j)) hx i) = LinearMap.range (hh (Ideal.Quotient.mk (I j)) hec i) ∧
      fittingNilpotentPart (hh (Ideal.Quotient.mk (I j)) hx i) =
        LinearMap.range (hh (Ideal.Quotient.mk (I j)) (cm_sub (cm_unit (d := d)) hec) i) := by
  obtain ⟨N, hN⟩ := he j
  have e1 : hh (Ideal.Quotient.mk (I j)) hec i = hh (Ideal.Quotient.mk (I j)) hx i ^ (N + 1) := by
    rw [← hh_cm_pow_eq_pow]
    exact cohomologyMap_congr₄ (hN.trans (mp_pow _ _ _).symm) _ _ i
  have hid : hh (Ideal.Quotient.mk (I j)) hec i * hh (Ideal.Quotient.mk (I j)) hec i = hh (Ideal.Quotient.mk (I j)) hec i := by
    rw [← baseChangedCohomologyMap_mul]; exact cohomologyMap_congr₄ (congrArg (mp _) hee) _ _ i
  rw [baseChangedCohomologyMap_sub (Ideal.Quotient.mk (I j)) (cm_unit (d := d)) hec, baseChangedCohomologyMap_one, range_compl hid, e1]
  rw [e1] at hid
  exact ⟨fittingInvertiblePart_eq (Nat.succ_pos N) hid, fittingNilpotentPart_eq (Nat.succ_pos N) hid⟩
end ArtinGaloisProofs.LimitComplexComparison
