import Mathlib
section

namespace HilbertGaloisRepresentation
open Polynomial

variable {k : Type} [Field k] {n : ℕ}

theorem exists_idempotent_aeval_of_coprime {A : Type} [Ring A] [Algebra k A] (x : A) {p q : k[X]} (h : IsCoprime p q)
    (h0 : aeval x (p * q) = 0) : ∃ u : k[X], IsIdempotentElem (aeval x (p * u)) ∧
      aeval x q * aeval x (p * u) = 0 ∧ aeval x p * (1 - aeval x (p * u)) = 0 := by
  obtain ⟨u, v, huv⟩ := h
  have z : ∀ w, aeval x (p * q * w) = 0 := fun w => by rw [map_mul, h0, zero_mul]
  have e : 1 - aeval x (p * u) = aeval x (v * q) := by
    rw [← map_one (aeval (R := k) x), ← map_sub, ← huv]; congr 1; ring
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [IsIdempotentElem, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← mul_one_sub, e, ← map_mul,
      ← z (u * v)]
    congr 1; ring
  · rw [← map_mul, ← z u]; congr 1; ring
  · rw [e, ← map_mul, ← z v]; congr 1; ring

theorem idempotent_eq_zero_of_trace_eq_zero [CharZero k] {e : Matrix (Fin n) (Fin n) k} (h : IsIdempotentElem e)
    (t : e.trace = 0) : e = 0 := by
  have h' : IsIdempotentElem (Matrix.toLin' e) := h.map Matrix.toLinAlgEquiv'
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h' (by rwa [Matrix.trace_toLin'_eq])
  exact Matrix.toLin'.injective (by simpa using this)

theorem linear_mul_aeval_eq_zero {A : Type} [Ring A] [Algebra k A] (l : A →ₗ[k] k) (y x : A)
    (h : ∀ j : ℕ, l (y * x ^ j) = 0) (p : k[X]) : l (y * aeval x p) = 0 := by
  simp [aeval_eq_sum_range, Finset.mul_sum, h]

theorem isNilpotent_of_trace_pow_eq_zero₃ [CharZero k] {x : Matrix (Fin n) (Fin n) k}
    (h : ∀ j : ℕ, (x * x ^ j).trace = 0) : IsNilpotent x := by
  obtain ⟨q, hq, nd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd x.charpoly
    x.charpoly_monic.ne_zero 0
  generalize x.charpoly.rootMultiplicity 0 = a at hq
  simp only [map_zero, sub_zero] at hq nd
  have c : IsCoprime (X ^ (a + 1)) q :=
    (irreducible_X.coprime_iff_not_dvd.2 nd).pow_left
  obtain ⟨u, h1, -, h3⟩ := exists_idempotent_aeval_of_coprime x c (by
    rw [pow_succ', mul_assoc, ← hq, map_mul, Matrix.aeval_self_charpoly, mul_zero])
  have := idempotent_eq_zero_of_trace_eq_zero h1 (by
    have := linear_mul_aeval_eq_zero (Matrix.traceLinearMap _ k k) x x h (X ^ a * u)
    rw [pow_succ', mul_assoc, map_mul, aeval_X]; exact this)
  exact ⟨a + 1, by simpa [this] using h3⟩

noncomputable def rmT (k : Type) [Field k] (n : ℕ) : Matrix (Fin n) (Fin n) k →ₗ[k] k :=
  (2 / n : k) • Matrix.traceLinearMap _ k k

theorem normalisedTrace_apply (x : Matrix (Fin n) (Fin n) k) : rmT k n x = 2 / n * x.trace := rfl

theorem normalisedTrace_mul_comm (x y : Matrix (Fin n) (Fin n) k) : rmT k n (x * y) = rmT k n (y * x) := by
  rw [normalisedTrace_apply, normalisedTrace_apply, Matrix.trace_mul_comm]

theorem trace_eq_zero_of_normalisedTrace [CharZero k] (hn : 0 < n) {x : Matrix (Fin n) (Fin n) k} (h : rmT k n x = 0) :
    x.trace = 0 :=
  (mul_eq_zero.1 h).resolve_left (div_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn.ne'))

theorem normalisedTrace_one [CharZero k] (hn : 0 < n) : rmT k n 1 = 2 := by
  have : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [normalisedTrace_apply, this]

theorem normalisedTrace_of_isNilpotent {x : Matrix (Fin n) (Fin n) k} (h : IsNilpotent x) : rmT k n x = 0 := by
  rw [normalisedTrace_apply, (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero, mul_zero]

theorem normalisedTrace_pow_mul {x e : Matrix (Fin n) (Fin n) k} {a : k} {K : ℕ} (c : Commute x e)
    (h : (x - a • 1) ^ K * e = 0) (j : ℕ) : rmT k n (x ^ j * e) = a ^ j * rmT k n e := by
  induction j with
  | zero => simp
  | succ j ih =>
    have c1 : Commute (x - a • 1) e := c.sub_left ((Commute.one_left e).smul_left a)
    have c2 : Commute (x ^ j) ((x - a • 1) * e) :=
      (((Commute.refl x).sub_right ((Commute.one_right x).smul_right a)).mul_right c).pow_left j
    have n1 : IsNilpotent ((x - a • 1) * e) :=
      ⟨K + 1, by rw [c1.mul_pow, pow_succ', pow_succ' e, mul_assoc, ← mul_assoc _ e, h]; simp⟩
    have := normalisedTrace_of_isNilpotent (c2.isNilpotent_mul_left n1)
    simp only [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, map_sub, map_smul, ih,
      smul_eq_mul] at this
    rw [pow_succ, mul_assoc]
    linear_combination this

theorem exists_spectral_idempotent_normalisedTrace [CharZero k] (hn : 0 < n) {x : Matrix (Fin n) (Fin n) k} {a b : k}
    (h : x.charpoly ^ 2 = (X ^ 2 - C (a + b) * X + C (a * b)) ^ n) :
    (∀ j : ℕ, rmT k n (x ^ j) = a ^ j + b ^ j) ∧ (a ≠ b → ∃ e, IsIdempotentElem e ∧
      Commute x e ∧ (x - a • 1) ^ n * e = 0 ∧ (x - b • 1) ^ n * (1 - e) = 0 ∧ rmT k n e = 1) := by
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have f : (X ^ 2 - C (a + b) * X + C (a * b) : k[X]) = (X - C b) * (X - C a) := by
    simp only [map_add, map_mul]; ring
  rw [f] at h
  have t : rmT k n x = a + b := by
    have := congrArg nextCoeff h
    rw [x.charpoly_monic.nextCoeff_pow, ((monic_X_sub_C b).mul (monic_X_sub_C a)).nextCoeff_pow,
      (monic_X_sub_C b).nextCoeff_mul (monic_X_sub_C a)] at this
    simp only [nextCoeff_X_sub_C, nsmul_eq_mul, Nat.cast_ofNat] at this
    rw [normalisedTrace_apply, Matrix.trace_eq_neg_charpoly_nextCoeff]
    field_simp
    linear_combination -this
  have z : aeval x ((X - C b) ^ n * (X - C a) ^ n) = 0 := by
    rw [← mul_pow, ← h, map_pow, Matrix.aeval_self_charpoly]; simp
  have ev : ∀ c : k, aeval x ((X - C c) ^ n) = (x - c • 1) ^ n := fun c => by
    simp [Algebra.algebraMap_eq_smul_one]
  have key : a ≠ b → ∃ e, IsIdempotentElem e ∧
      Commute x e ∧ (x - a • 1) ^ n * e = 0 ∧ (x - b • 1) ^ n * (1 - e) = 0 ∧ rmT k n e = 1 := by
    intro hab
    obtain ⟨u, h1, h2, h3⟩ := exists_idempotent_aeval_of_coprime x
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab.symm).isUnit).pow z
    have c : Commute x (aeval x ((X - C b) ^ n * u)) := by
      simpa only [aeval_X] using (Commute.all X ((X - C b) ^ n * u)).map (aeval (R := k) x)
    rw [ev] at h2 h3
    refine ⟨_, h1, c, h2, h3, ?_⟩
    have p1 := normalisedTrace_pow_mul c h2 1
    have p2 := normalisedTrace_pow_mul ((Commute.one_right x).sub_right c) h3 1
    simp only [pow_one, mul_sub, mul_one, map_sub, normalisedTrace_one hn, t] at p1 p2
    apply mul_left_cancel₀ (sub_ne_zero.2 hab)
    linear_combination -p1 - p2
  refine ⟨fun j => ?_, key⟩
  by_cases hab : a = b
  · subst hab
    have := normalisedTrace_pow_mul (Commute.one_right x) (K := n + n) (a := a)
      (by rw [mul_one, pow_add, ← ev, ← map_mul, z]) j
    rw [mul_one, normalisedTrace_one hn] at this
    linear_combination this
  · obtain ⟨e, -, c, h2, h3, h4⟩ := key hab
    have p1 := normalisedTrace_pow_mul c h2 j
    have p2 := normalisedTrace_pow_mul ((Commute.one_right x).sub_right c) h3 j
    simp only [mul_sub, mul_one, map_sub, normalisedTrace_one hn, h4] at p1 p2
    linear_combination p1 + p2

theorem eq_zero_of_normalisedTrace_mul_eq_zero [CharZero k] (hn : 0 < n) {S : Set (Matrix (Fin n) (Fin n) k)}
    (h1 : 1 ∈ S) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (ss : ∀ p : Submodule k (Fin n → k), (∀ g ∈ S, ∀ x ∈ p, g.mulVec x ∈ p) →
      ∃ q : Submodule k (Fin n → k), (∀ g ∈ S, ∀ x ∈ q, g.mulVec x ∈ q) ∧ IsCompl p q)
    {a : Matrix (Fin n) (Fin n) k} (ha : a ∈ Submodule.span k S)
    (h : ∀ s ∈ S, rmT k n (a * s) = 0) : a = 0 := by
  have mul : ∀ x ∈ Submodule.span k S, ∀ y ∈ Submodule.span k S, x * y ∈ Submodule.span k S := by
    intro x hx y hy
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    exact Submodule.span_mono (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hS a ha b hb) this
  let I : Submodule k (Matrix (Fin n) (Fin n) k) := Submodule.span k S ⊓
    ⨅ s ∈ Submodule.span k S, LinearMap.ker (rmT k n ∘ₗ LinearMap.mulRight k s)
  have hI : ∀ x, x ∈ I ↔ x ∈ Submodule.span k S ∧ ∀ s ∈ Submodule.span k S,
      rmT k n (x * s) = 0 := fun x => by simp [I]
  have aI : a ∈ I := (hI a).2 ⟨ha, fun s hs =>
    (Submodule.span_le (p := LinearMap.ker (rmT k n ∘ₗ LinearMap.mulLeft k a))).2 h hs⟩
  have il : ∀ g ∈ Submodule.span k S, ∀ x ∈ I, g * x ∈ I := fun g hg x hx =>
    (hI _).2 ⟨mul _ hg _ ((hI _).1 hx).1, fun s hs => by
      rw [mul_assoc, normalisedTrace_mul_comm, mul_assoc]; exact ((hI _).1 hx).2 _ (mul _ hs _ hg)⟩
  have nil : ∀ x ∈ I, IsNilpotent x := fun x hx => isNilpotent_of_trace_pow_eq_zero₃ fun j =>
    trace_eq_zero_of_normalisedTrace hn (((hI _).1 hx).2 _ (by
      induction j with
      | zero => exact Submodule.subset_span h1
      | succ j ih => rw [pow_succ]; exact mul _ ih _ ((hI _).1 hx).1))
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  let ev : Matrix (Fin n) (Fin n) k →ₗ[k] (Fin n → k) := (Matrix.mulVecBilin k k).flip v
  obtain ⟨q, hq, cq⟩ := ss (I.map ev) (by
    rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨g * x, il g (Submodule.subset_span hg) x hx, (Matrix.mulVec_mulVec v g x).symm⟩)
  obtain ⟨_, ⟨b, hb, rfl⟩, z, hz, hv⟩ := Submodule.mem_sup.1 (cq.sup_eq_top.symm ▸
    (Submodule.mem_top : v ∈ (⊤ : Submodule k (Fin n → k))))
  have hz' : (1 - b).mulVec v = z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add']; exact hv.symm
  have kill : ∀ x ∈ I, x.mulVec z = 0 := fun x hx =>
    Submodule.disjoint_def.1 cq.disjoint _
      ⟨x - x * b, sub_mem hx (il x ((hI _).1 hx).1 b hb), by
        rw [← hz', Matrix.mulVec_mulVec, mul_one_sub]; rfl⟩
      ((Submodule.span_le (p := q.comap ((Matrix.mulVecBilin k k).flip z))).2
        (fun g hg => hq g hg z hz) ((hI _).1 hx).1)
  have : v = z := Matrix.mulVec_injective_iff_isUnit.2 (nil b hb).isUnit_one_sub (by
    rw [hz', Matrix.sub_mulVec, Matrix.one_mulVec, kill b hb, sub_zero])
  simp [this, kill a aI]

end HilbertGaloisRepresentation
end
section

namespace HilbertGaloisRepresentation
open Polynomial

def HasStableComplements {k : Type} [Field k] {G : Type} [Group G] {n : ℕ} (ρ : G →* GL (Fin n) k) : Prop :=
  ∀ p : Submodule k (Fin n → k), (∀ g, ∀ x ∈ p, (ρ g).val.mulVec x ∈ p) →
    ∃ q : Submodule k (Fin n → k), (∀ g, ∀ x ∈ q, (ρ g).val.mulVec x ∈ q) ∧ IsCompl p q

def SemisimpleMultipleOfTwoDimensional : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Type) [Group G] (n : ℕ)
    (ρ : G →* GL (Fin n) k) (t : G → k) (d : G →* kˣ), 0 < n → HasStableComplements ρ →
    (∀ g, (ρ g).val.charpoly ^ 2 = (X ^ 2 - C (t g) * X + C (d g : k)) ^ n) →
    (∃ g α β, t g = α + β ∧ (d g : k) = α * β ∧ ∀ j : ℕ, 0 < j → α ^ j ≠ β ^ j) →
    ∃ (m : ℕ) (r : G →* GL (Fin 2) k) (e : (Fin n → k) ≃ₗ[k] (Fin m → Fin 2 → k)),
      n = 2 * m ∧ HasStableComplements r ∧ (∀ g, (r g).val.trace = t g ∧ (r g).val.det = d g) ∧
      ∀ g x i, e ((ρ g).val.mulVec x) i = (r g).val.mulVec (e x i)

end HilbertGaloisRepresentation
end
section

namespace HilbertGaloisRepresentation
open Polynomial

def RM' : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (G : Type) [Group G] (n : ℕ)
    (ρ : G →* GL (Fin n) k) (t d : G → k), 0 < n → HasStableComplements ρ →
    (∀ g, (ρ g).val.charpoly ^ 2 = (X ^ 2 - C (t g) * X + C (d g)) ^ n) →
    (∃ g α β, t g = α + β ∧ d g = α * β ∧ ∀ j : ℕ, 0 < j → α ^ j ≠ β ^ j) →
    ∃ (m : ℕ) (r : G →* GL (Fin 2) k) (e : (Fin n → k) ≃ₗ[k] (Fin m → Fin 2 → k)),
      n = 2 * m ∧ HasStableComplements r ∧ (∀ g, (r g).val.trace = t g ∧ (r g).val.det = d g) ∧
      ∀ g x i, e ((ρ g).val.mulVec x) i = (r g).val.mulVec (e x i)

theorem of_rm' (h : RM') : SemisimpleMultipleOfTwoDimensional := fun k _ _ _ G _ n ρ t d => h k G n ρ t fun g => d g

end HilbertGaloisRepresentation
end
section

namespace HilbertGaloisRepresentation
open Polynomial

variable {k : Type} [Field k] {A : Type} [Ring A] [Algebra k A]

def rmL (k A : Type) [Field k] [Ring A] [Algebra k A] : Submodule k (A → k) :=
  LinearMap.range (LinearMap.ltoFun k A k k)

def homogeneousZariskiClosure (k : Type) [Field k] {A : Type} [Ring A] [Algebra k A] (S : Set A) : Set A :=
  {x | ∀ D : ℕ, ∀ φ ∈ rmL k A ^ D, (∀ s ∈ S, φ s = 0) → φ x = 0}

theorem linearMap_mem_linearForms (l : A →ₗ[k] k) : (fun x => l x) ∈ rmL k A := ⟨l, rfl⟩

theorem comp_mem_linearForms_pow (F : A →ₗ[k] A) {D : ℕ} {φ : A → k} (h : φ ∈ rmL k A ^ D) :
    (fun x => φ (F x)) ∈ rmL k A ^ D := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [pow_zero]; exact Submodule.algebraMap_mem r
  | add x y i hx hy a b => exact add_mem a b
  | mem_mul m hm i x hx a =>
    obtain ⟨l, rfl⟩ := hm
    rw [pow_succ']
    exact Submodule.mul_mem_mul (linearMap_mem_linearForms (l ∘ₗ F)) a

theorem apply_smul_of_mem_linearForms_pow {D : ℕ} {φ : A → k} (h : φ ∈ rmL k A ^ D) (c : k) (x : A) :
    φ (c • x) = c ^ D * φ x := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx hy a b => simp [a, b, mul_add]
  | mem_mul m hm i x hx a =>
    obtain ⟨l, rfl⟩ := hm
    simp [a, LinearMap.ltoFun]; ring

theorem homogeneousZariskiClosure_sub {S : Set A} {x : A} (h : x ∈ S) : x ∈ homogeneousZariskiClosure k S := fun _ _ _ H => H x h

theorem homogeneousZariskiClosure_smul {S : Set A} {x : A} (h : x ∈ homogeneousZariskiClosure k S) (c : k) : c • x ∈ homogeneousZariskiClosure k S :=
  fun D φ hφ H => by rw [apply_smul_of_mem_linearForms_pow hφ, h D φ hφ H, mul_zero]

theorem homogeneousZariskiClosure_mul {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {x y : A} (hx : x ∈ homogeneousZariskiClosure k S)
    (hy : y ∈ homogeneousZariskiClosure k S) : x * y ∈ homogeneousZariskiClosure k S := fun D φ hφ H =>
  hy D _ (comp_mem_linearForms_pow (LinearMap.mulLeft k x) hφ) fun s hs =>
    hx D _ (comp_mem_linearForms_pow (LinearMap.mulRight k s) hφ) fun a ha => H _ (hS a ha s hs)

theorem homogeneousZariskiClosure_span {S : Set A} {x : A} (h : x ∈ homogeneousZariskiClosure k S) : x ∈ Submodule.span k S := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  exact h 1 _ (by rw [pow_one]; exact linearMap_mem_linearForms l) fun s hs =>
    (Submodule.mem_dualAnnihilator l).1 hl s (Submodule.subset_span hs)

theorem linear_pow_mem_linearForms_pow [FiniteDimensional k A] (j : ℕ) (l : A →ₗ[k] k) :
    (fun x => l (x ^ j)) ∈ rmL k A ^ j := by
  induction j generalizing l with
  | zero => simp only [pow_zero]; exact Submodule.algebraMap_mem (A := A → k) (l 1)
  | succ j ih =>
    let b := Module.finBasis k A
    have : (fun x => l (x ^ (j + 1))) = ∑ i, (fun x => (l ∘ₗ LinearMap.mulRight k (b i)) (x ^ j)) *
        fun x => b.coord i x := by
      funext x
      have : x ^ (j + 1) = ∑ i, b.repr x i • (x ^ j * b i) := by
        simp only [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, pow_succ]
      simp [this, mul_comm]
    rw [this, pow_succ]
    exact sum_mem fun i _ => Submodule.mul_mem_mul (ih _) (linearMap_mem_linearForms _)

def rmS (k : Type) [Field k] : Module.End k (ℕ → k) := LinearMap.funLeft k k Nat.succ

theorem shift_sub_pow_mul_eq_zero (a b : k) (N : ℕ) : ∀ (i j : ℕ) (f g : ℕ → k), i + j = N →
    ((rmS k - a • 1) ^ i) f = 0 → ((rmS k - b • 1) ^ j) g = 0 →
    ((rmS k - (a * b) • 1) ^ N) (f * g) = 0 := by
  induction N with
  | zero =>
    intro i j f g h hf _
    obtain rfl : i = 0 := by omega
    obtain rfl : f = 0 := by simpa using hf
    simp
  | succ N ih =>
    intro i j f g h hf hg
    rcases i with _ | i
    · obtain rfl : f = 0 := by simpa using hf
      simp
    rcases j with _ | j
    · obtain rfl : g = 0 := by simpa using hg
      simp
    have e : (rmS k - (a * b) • 1) (f * g) =
        (rmS k - a • 1) f * (rmS k g) + a • (f * (rmS k - b • 1) g) := by
      funext m; simp [rmS, LinearMap.funLeft_apply]; ring
    have c : Commute ((rmS k - b • 1) ^ (j + 1)) (rmS k) :=
      (((Commute.refl _).sub_left ((Commute.one_left _).smul_left b))).pow_left _
    rw [pow_succ, Module.End.mul_apply, e, map_add, map_smul,
      ih i (j + 1) _ _ (by omega) (by rwa [pow_succ] at hf)
        (by rw [← Module.End.mul_apply, c.eq, Module.End.mul_apply, hg, map_zero]),
      ih (i + 1) j _ _ (by omega) hf (by rwa [pow_succ] at hg)]
    simp

theorem mul_mem_shift_maxGenEigenspace {a b : k} {f g : ℕ → k} (hf : f ∈ (rmS k).maxGenEigenspace a)
    (hg : g ∈ (rmS k).maxGenEigenspace b) : f * g ∈ (rmS k).maxGenEigenspace (a * b) := by
  rw [Module.End.mem_maxGenEigenspace] at *
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨_, shift_sub_pow_mul_eq_zero a b _ i j f g rfl hi hj⟩

theorem linear_pow_mul_mem_shift_maxGenEigenspace (l : A →ₗ[k] k) (g y : A) (a : k) (K : ℕ) (h : (g - a • 1) ^ K * y = 0) :
    (fun j => l (g ^ j * y)) ∈ (rmS k).maxGenEigenspace a := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨K, ?_⟩
  induction K generalizing y with
  | zero =>
    obtain rfl : y = 0 := by simpa using h
    funext j; simp
  | succ K ih =>
    rw [pow_succ, Module.End.mul_apply, ← ih ((g - a • 1) * y) (by rwa [← mul_assoc, ← pow_succ])]
    congr 1
    funext j
    simp [rmS, LinearMap.funLeft_apply, sub_mul, mul_sub, pow_succ, mul_assoc]

noncomputable def mixedWeightGenEigenspan (a b : k) (D : ℕ) : Submodule k (ℕ → k) :=
  ⨆ p : {p : ℕ × ℕ // p.1 + p.2 + 1 = D}, (rmS k).maxGenEigenspace (a ^ p.1.1 * b ^ (p.1.2 + 1))

theorem add_mul_mem_mixedWeightGenEigenspan {a b : k} {D : ℕ} {f1 f2 w : ℕ → k} (h1 : f1 ∈ (rmS k).maxGenEigenspace a)
    (h2 : f2 ∈ (rmS k).maxGenEigenspace b) (hw : w ∈ mixedWeightGenEigenspan a b D) :
    (f1 + f2) * w ∈ mixedWeightGenEigenspan a b (D + 1) := by
  refine Submodule.iSup_induction _ (motive := fun w => (f1 + f2) * w ∈ mixedWeightGenEigenspan a b (D + 1)) hw ?_
    (by simp) fun x y hx hy => by rw [mul_add]; exact add_mem hx hy
  rintro ⟨⟨i, j⟩, hp⟩ x hx
  rw [add_mul]
  refine add_mem (Submodule.mem_iSup_of_mem ⟨(i + 1, j), by simp at hp ⊢; omega⟩ ?_)
    (Submodule.mem_iSup_of_mem ⟨(i, j + 1), by simp at hp ⊢; omega⟩ ?_)
  · convert mul_mem_shift_maxGenEigenspace h1 hx using 2; ring
  · convert mul_mem_shift_maxGenEigenspace h2 hx using 2; ring

theorem homogeneous_pow_sub_mem_mixedWeightGenEigenspan {g e : A} {a b : k} {K : ℕ} (h1 : (g - a • 1) ^ K * e = 0)
    (h2 : (g - b • 1) ^ K * (1 - e) = 0) {D : ℕ} {φ : A → k} (h : φ ∈ rmL k A ^ D) :
    (fun j => φ (g ^ j * e)) ∈ (rmS k).maxGenEigenspace (a ^ D) ∧
      (fun j => φ (g ^ j)) - (fun j => φ (g ^ j * e)) ∈ mixedWeightGenEigenspan a b D := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    refine ⟨(Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩, ?_⟩
    · funext j; simp [rmS, LinearMap.funLeft_apply]
    · convert zero_mem (mixedWeightGenEigenspan a b 0); funext j; simp
  | add x y i hx hy p q =>
    refine ⟨add_mem p.1 q.1, ?_⟩
    convert add_mem p.2 q.2 using 1
    funext j; simp; ring
  | mem_mul m hm i x hx p =>
    obtain ⟨l, rfl⟩ := hm
    have a1 := linear_pow_mul_mem_shift_maxGenEigenspace l g e a K h1
    have a2 := linear_pow_mul_mem_shift_maxGenEigenspace l g (1 - e) b K h2
    refine ⟨by rw [Nat.succ_eq_add_one, pow_succ']; exact mul_mem_shift_maxGenEigenspace a1 p.1, ?_⟩
    have a3 : (fun j => l (g ^ j * (1 - e))) * (fun j => x (g ^ j * e)) ∈ mixedWeightGenEigenspan a b (i + 1) :=
      Submodule.mem_iSup_of_mem ⟨(i, 0), rfl⟩ (by convert mul_mem_shift_maxGenEigenspace a2 p.1 using 2; ring)
    convert add_mem (add_mul_mem_mixedWeightGenEigenspan a1 a2 p.2) a3 using 1
    funext j; simp [LinearMap.ltoFun, mul_sub]; ring

theorem homogeneousZariskiClosure_proj {S : Set A} {g e : A} {a b : k} {K : ℕ} (hg : ∀ j : ℕ, g ^ j ∈ S)
    (h1 : (g - a • 1) ^ K * e = 0) (h2 : (g - b • 1) ^ K * (1 - e) = 0) (ha : a ≠ 0)
    (hab : ∀ j : ℕ, 0 < j → a ^ j ≠ b ^ j) : e ∈ homogeneousZariskiClosure k S := by
  intro D φ hφ H
  obtain ⟨p, q⟩ := homogeneous_pow_sub_mem_mixedWeightGenEigenspan h1 h2 hφ
  have z : (fun j : ℕ => φ (g ^ j)) = 0 := funext fun j => H _ (hg j)
  rw [z, zero_sub, neg_mem_iff] at q
  have le : mixedWeightGenEigenspan a b D ≤ ⨆ (c : k) (_ : c ≠ a ^ D), (rmS k).maxGenEigenspace c := by
    refine iSup_le ?_
    rintro ⟨⟨i, j⟩, rfl⟩
    refine le_iSup₂_of_le (f := fun (c : k) (_ : c ≠ a ^ (i + j + 1)) =>
      (rmS k).maxGenEigenspace c) _ ?_ le_rfl
    intro h
    simp only at h
    rw [add_assoc, pow_add a i] at h
    exact hab (j + 1) j.succ_pos (mul_left_cancel₀ (pow_ne_zero i ha) h).symm
  have := Submodule.disjoint_def.1 ((rmS k).independent_maxGenEigenspace (a ^ D)) _ p (le q)
  simpa using congrFun this 0

theorem exists_polynomial_comp_curve {γ : k → A} (hγ : ∀ l : A →ₗ[k] k, ∃ p : k[X], ∀ s, l (γ s) = p.eval s)
    {D : ℕ} {φ : A → k} (h : φ ∈ rmL k A ^ D) : ∃ p : k[X], ∀ s, φ (γ s) = p.eval s := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨C r, by simp⟩
  | add x y i hx hy a b =>
    obtain ⟨p, hp⟩ := a
    obtain ⟨q, hq⟩ := b
    exact ⟨p + q, by simp [hp, hq]⟩
  | mem_mul m hm i x hx a =>
    obtain ⟨l, rfl⟩ := hm
    obtain ⟨p, hp⟩ := a
    obtain ⟨q, hq⟩ := hγ l
    exact ⟨q * p, by simp [hp, hq, LinearMap.ltoFun]⟩

theorem homogeneousZariskiClosure_curve [CharZero k] {S : Set A} {γ : k → A}
    (hγ : ∀ l : A →ₗ[k] k, ∃ p : k[X], ∀ s, l (γ s) = p.eval s)
    (h : ∀ j : ℕ, γ j ∈ homogeneousZariskiClosure k S) (s : k) : γ s ∈ homogeneousZariskiClosure k S := by
  intro D φ hφ H
  obtain ⟨p, hp⟩ := exists_polynomial_comp_curve hγ hφ
  have : p = 0 := p.eq_zero_of_infinite_isRoot
    ((Set.infinite_range_of_injective Nat.cast_injective).mono (by
      rintro _ ⟨j, rfl⟩
      exact (hp j).symm.trans (h j D φ hφ H)))
  simp [hp, this]

theorem exists_polynomial_curve_unipotent_pow [CharZero k] {N : A} (hN : IsNilpotent N) : ∃ c : k → A,
    (∀ j : ℕ, 1 + N * c j = (1 + N) ^ j) ∧ (∀ s, Commute N (c s)) ∧
    ∀ l : A →ₗ[k] k, ∃ p : k[X], ∀ s, l (c s) = p.eval s := by
  obtain ⟨K, hK⟩ := hN
  refine ⟨fun s => ∑ i ∈ Finset.range K,
    ((descPochhammer k (i + 1)).eval s / (i + 1).factorial) • N ^ i, fun j => ?_, fun s => ?_,
    fun l => ⟨∑ i ∈ Finset.range K,
      descPochhammer k (i + 1) * C (l (N ^ i) / (i + 1).factorial), fun s => ?_⟩⟩
  · simp only [← Nat.cast_choose_eq_descPochhammer_div]
    have key : ∀ M, K ≤ M → j ≤ M → (∑ i ∈ Finset.range (M + 1), (j.choose i : k) • N ^ i =
        ∑ i ∈ Finset.range (K + 1), (j.choose i : k) • N ^ i) ∧
        (∑ i ∈ Finset.range (M + 1), (j.choose i : k) • N ^ i =
        ∑ i ∈ Finset.range (j + 1), (j.choose i : k) • N ^ i) := fun M h1 h2 =>
      ⟨(Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => by
          rw [pow_eq_zero_of_le (by simp at hi; omega) hK, smul_zero]).symm,
        (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => by
          rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega)]; simp).symm⟩
    obtain ⟨k1, k2⟩ := key (K + j) (by omega) (by omega)
    have := k1.symm.trans k2
    rw [Finset.sum_range_succ'] at this
    rw [add_comm 1 N, (Commute.one_right N).add_pow, add_comm 1]
    convert this using 1
    · simp [Finset.mul_sum, pow_succ']
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Nat.cast_smul_eq_nsmul, (Nat.cast_commute _ _).eq]
  · exact Commute.sum_right _ _ _ fun i _ => (Commute.self_pow N i).smul_right _
  · simp only [map_sum, map_smul, eval_finsetSum, eval_mul, eval_C, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

end HilbertGaloisRepresentation
end
section

namespace HilbertGaloisRepresentation
open Polynomial

variable {k : Type} [Field k] {n : ℕ}

def HasTwoTermTraceRecurrence (x : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ j : ℕ, rmT k n (x ^ (j + 2)) - rmT k n x * rmT k n (x ^ (j + 1)) +
    (1 / 2 : k) * ((rmT k n x * rmT k n x - rmT k n (x ^ 2)) * rmT k n (x ^ j)) = 0

theorem hasTwoTermTraceRecurrence_of [CharZero k] {x : Matrix (Fin n) (Fin n) k} {a b : k}
    (h : ∀ j : ℕ, rmT k n (x ^ j) = a ^ j + b ^ j) : HasTwoTermTraceRecurrence x := fun j => by
  have := h 1
  simp only [pow_one] at this
  rw [h, h, h, h, this]; ring

theorem hasTwoTermTraceRecurrence_cl {S : Set (Matrix (Fin n) (Fin n) k)} (hS : ∀ s ∈ S, HasTwoTermTraceRecurrence s)
    {x : Matrix (Fin n) (Fin n) k} (hx : x ∈ homogeneousZariskiClosure k S) : HasTwoTermTraceRecurrence x := fun j => by
  have l := linearMap_mem_linearForms (rmT k n)
  have a1 := linear_pow_mem_linearForms_pow (j + 2) (rmT k n)
  have a2 := Submodule.mul_mem_mul l (linear_pow_mem_linearForms_pow (j + 1) (rmT k n))
  have a3 := Submodule.mul_mem_mul l l
  rw [← pow_succ'] at a2
  rw [← pow_two] at a3
  have a4 := Submodule.mul_mem_mul (sub_mem a3 (linear_pow_mem_linearForms_pow 2 (rmT k n))) (linear_pow_mem_linearForms_pow j (rmT k n))
  rw [← pow_add, add_comm] at a4
  exact hx (j + 2) _ (add_mem (sub_mem a1 a2) (Submodule.smul_mem _ (1 / 2 : k) a4))
    fun s hs => hS s hs j

theorem isNilpotent_sub_normalisedTrace_smul [CharZero k] (hn : 0 < n) {x e : Matrix (Fin n) (Fin n) k} (hx : HasTwoTermTraceRecurrence x)
    (he : IsIdempotentElem e) (te : rmT k n e = 1) (ex : e * x = x) (xe : x * e = x) :
    IsNilpotent (x - rmT k n x • e) := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ j : ℕ, rmT k n (x ^ (j + 2)) - rmT k n x * rmT k n (x ^ (j + 1)) +
      d * rmT k n (x ^ j) = 0 := ⟨_, fun j => by rw [← hx j, ← mul_assoc]⟩
  generalize ht : rmT k n x = t at hd
  have d0 : d = 0 := by
    by_contra d0
    have np : IsNilpotent (x ^ 2 - t • x + d • 1) := isNilpotent_of_trace_pow_eq_zero₃ fun j => trace_eq_zero_of_normalisedTrace hn (by
      have := linear_mul_aeval_eq_zero (rmT k n) (x ^ 2 - t • x + d • 1) x (fun j => by
        rw [← hd j]
        simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, map_add, map_sub, map_smul,
          smul_eq_mul, ← pow_add, ← pow_succ', add_comm 2 j]) ((X ^ 2 - C t * X + C d) ^ j)
      simpa [Algebra.algebraMap_eq_smul_one] using this)
    obtain ⟨K, hK⟩ := np
    have z : (1 - e) * x = 0 := by rw [sub_mul, ex, one_mul, sub_self]
    have : ∀ K : ℕ, (1 - e) * (x ^ 2 - t • x + d • 1) ^ K = d ^ K • (1 - e) := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_add, mul_sub, pow_two, ← mul_assoc,
          mul_smul_comm, z, pow_succ, mul_smul]
        simp
    have := congrArg (rmT k n) (this K)
    rw [hK, mul_zero, map_zero, map_smul, map_sub, normalisedTrace_one hn, te] at this
    norm_num at this
    exact pow_ne_zero K d0 this.symm
  subst d0
  have a1 : (x - t • e) * (x - t • 1) = (x - t • e) * (x - t • e) := by
    simp [mul_sub, sub_mul, xe, he.eq]
  have a2 : (x - t • 1) * (x - t • e) = (x - t • e) * (x - t • e) := by
    simp [mul_sub, sub_mul, ex, he.eq]
  have c : Commute (x - t • 1) (x - t • e) := a2.trans a1.symm
  refine isNilpotent_of_trace_pow_eq_zero₃ fun j => trace_eq_zero_of_normalisedTrace hn ?_
  have : (x - t • e) * (x - t • e) ^ j = (x - t • e) * (x - t • 1) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, (c.pow_left j).eq, ← mul_assoc, ← a1, mul_assoc,
        ← pow_succ']
  rw [this]
  have := linear_mul_aeval_eq_zero (rmT k n) (x - t • e) x (fun j => by
    rcases j with _ | j
    · simp [ht, te]
    · have := hd j
      rw [sub_mul, smul_mul_assoc, ← pow_succ', pow_succ' x j, ← mul_assoc, ex, ← pow_succ',
        map_sub, map_smul]
      simpa using this) ((X - C t) ^ j)
  simpa [Algebra.algebraMap_eq_smul_one] using this

theorem normalisedTrace_ne_zero_iff_isUnit [CharZero k] (hn : 0 < n) {x e : Matrix (Fin n) (Fin n) k} (hx : HasTwoTermTraceRecurrence x)
    (he : IsIdempotentElem e) (te : rmT k n e = 1) (ex : e * x = x) (xe : x * e = x) :
    rmT k n x ≠ 0 ↔ IsUnit (x + (1 - e)) := by
  have nil := isNilpotent_sub_normalisedTrace_smul hn hx he te ex xe
  generalize rmT k n x = t at nil
  constructor
  · intro h
    have u : IsUnit (t • e + (1 - e)) := IsUnit.of_mul_eq_one (t⁻¹ • e + (1 - e)) (by
      simp [mul_add, add_mul, mul_sub, sub_mul, he.eq, smul_smul, h])
    have := nil.isUnit_add_left_of_commute u (by
      simp [Commute, SemiconjBy, mul_add, add_mul, mul_sub, sub_mul, he.eq, ex, xe, smul_sub])
    convert this using 1; abel
  · rintro u rfl
    rw [zero_smul, sub_zero] at nil
    obtain ⟨K, hK⟩ := nil
    have : ∀ K : ℕ, (x + (1 - e)) ^ K * e = x ^ K * e := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
        have : (x + (1 - e)) * e = e * x := by simp [add_mul, sub_mul, he.eq, ex, xe]
        rw [pow_succ, mul_assoc, this, ← mul_assoc, ih, mul_assoc, ex, pow_succ, mul_assoc, xe]
    have := this K
    rw [hK, zero_mul, (u.pow K).mul_right_eq_zero] at this
    simp [this] at te

theorem normalisedTrace_mul_of_corner [CharZero k] [IsAlgClosed k] (hn : 0 < n) {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hr : ∀ s ∈ S, HasTwoTermTraceRecurrence s) {x y e : Matrix (Fin n) (Fin n) k}
    (he : IsIdempotentElem e) (te : rmT k n e = 1) (hx : x ∈ homogeneousZariskiClosure k S) (hy : y ∈ homogeneousZariskiClosure k S)
    (ex : e * x = x) (xe : x * e = x) (ey : e * y = y) (ye : y * e = y) :
    rmT k n (x * y) = rmT k n x * rmT k n y := by
  have ux := normalisedTrace_ne_zero_iff_isUnit hn (hasTwoTermTraceRecurrence_cl hr hx) he te ex xe
  have uy := normalisedTrace_ne_zero_iff_isUnit hn (hasTwoTermTraceRecurrence_cl hr hy) he te ey ye
  have uxy := normalisedTrace_ne_zero_iff_isUnit hn (hasTwoTermTraceRecurrence_cl hr (homogeneousZariskiClosure_mul hS hx hy)) he te (by rw [← mul_assoc, ex])
    (by rw [mul_assoc, ye])
  have pr : x * y + (1 - e) = (x + (1 - e)) * (y + (1 - e)) := by
    simp [mul_add, add_mul, mul_sub, sub_mul, he.eq, xe, ey]
  rw [pr, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det, ← ux, ← uy] at uxy
  by_cases tx : rmT k n x = 0
  · rw [tx, zero_mul]; by_contra h; exact (uxy.1 h).1 tx
  by_cases ty : rmT k n y = 0
  · rw [ty, mul_zero]; by_contra h; exact (uxy.1 h).2 ty
  have nil := (isNilpotent_sub_normalisedTrace_smul hn (hasTwoTermTraceRecurrence_cl hr hx) he te ex xe).smul (rmT k n x)⁻¹
  obtain ⟨N, hN⟩ : ∃ N, N = (rmT k n x)⁻¹ • (x - rmT k n x • e) := ⟨_, rfl⟩
  rw [← hN] at nil
  have eN : e * N = N := by simp [hN, mul_sub, ex, he.eq]
  have Ne : N * e = N := by simp [hN, sub_mul, xe, he.eq]
  have one : ∀ z, e * z = z → (1 + N) * z = (rmT k n x)⁻¹ • x * z := fun z hz => by
    simp [hN, add_mul, sub_mul, smul_sub, smul_smul, tx, hz]
  obtain ⟨c, c1, c2, c3⟩ := exists_polynomial_curve_unipotent_pow (k := k) nil
  have ec : ∀ s, e * ((1 + N * c s) * y) = (1 + N * c s) * y := fun s => by
    simp [add_mul, mul_add, ← mul_assoc, ey, eN]
  have pol : ∀ l : Matrix (Fin n) (Fin n) k →ₗ[k] k, ∃ p : k[X], ∀ s,
      l ((1 + N * c s) * y) = p.eval s := fun l => by
    obtain ⟨p, hp⟩ := c3 (l ∘ₗ LinearMap.mulRight k y ∘ₗ LinearMap.mulLeft k N)
    exact ⟨C (l y) + p, fun s => by simp [add_mul, ← hp]⟩
  have mem := homogeneousZariskiClosure_curve (S := S) pol fun j => by
    induction j with
    | zero => rw [c1]; simpa using hy
    | succ j ih =>
      rw [c1, pow_succ', mul_assoc, ← c1, one _ (ec _)]
      exact homogeneousZariskiClosure_mul hS (homogeneousZariskiClosure_smul hx _) ih
  obtain ⟨p, hp⟩ := pol (rmT k n)
  have ne : ∀ s, p.eval s ≠ 0 := fun s => by
    rw [← hp, normalisedTrace_ne_zero_iff_isUnit hn (hasTwoTermTraceRecurrence_cl hr (mem s)) he te (ec s) (by rw [mul_assoc, ye])]
    have : (1 + N * c s) * y + (1 - e) = (1 + N * c s) * (y + (1 - e)) := by
      rw [mul_add _ y, (c2 s).eq]; simp [add_mul, mul_sub, mul_assoc, Ne]
    rw [this]
    exact ((c2 s).isNilpotent_mul_right nil).isUnit_one_add.mul (uy.1 ty)
  have dg : p.degree = 0 := by
    by_contra h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p h
    exact ne s hs
  have p0 := hp (0 : ℕ)
  have p1 := hp (1 : ℕ)
  rw [c1, eq_C_of_degree_eq_zero dg, eval_C] at p0 p1
  rw [pow_one, one _ ey, ← p0, smul_mul_assoc, map_smul, pow_zero, one_mul, smul_eq_mul] at p1
  rw [← p1]; field_simp

theorem exists_corner_eq_smul [CharZero k] [IsAlgClosed k] (hn : 0 < n) {S : Set (Matrix (Fin n) (Fin n) k)}
    (h1 : 1 ∈ S) (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hr : ∀ s ∈ S, HasTwoTermTraceRecurrence s)
    (ss : ∀ p : Submodule k (Fin n → k), (∀ g ∈ S, ∀ x ∈ p, g.mulVec x ∈ p) →
      ∃ q : Submodule k (Fin n → k), (∀ g ∈ S, ∀ x ∈ q, g.mulVec x ∈ q) ∧ IsCompl p q)
    {e : Matrix (Fin n) (Fin n) k} (he : IsIdempotentElem e) (te : rmT k n e = 1)
    (ce : e ∈ homogeneousZariskiClosure k S) {a : Matrix (Fin n) (Fin n) k} (ha : a ∈ Submodule.span k S) :
    ∃ c : k, e * a * e = c • e := by
  induction ha using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨c, p⟩ := p
    obtain ⟨d, q⟩ := q
    exact ⟨c + d, by rw [mul_add, add_mul, p, q, add_smul]⟩
  | smul r x _ p =>
    obtain ⟨c, p⟩ := p
    exact ⟨r * c, by rw [mul_smul_comm, smul_mul_assoc, p, mul_smul]⟩
  | mem g hg =>
    have m : ∀ s ∈ S, e * s * e ∈ homogeneousZariskiClosure k S := fun s hs =>
      homogeneousZariskiClosure_mul hS (homogeneousZariskiClosure_mul hS ce (homogeneousZariskiClosure_sub hs)) ce
    have l : ∀ s, e * (e * s * e) = e * s * e := fun s => by rw [← mul_assoc, ← mul_assoc, he.eq]
    have r : ∀ s, e * s * e * e = e * s * e := fun s => by rw [mul_assoc, he.eq]
    refine ⟨rmT k n (e * g * e), sub_eq_zero.1 (eq_zero_of_normalisedTrace_mul_eq_zero hn h1 hS ss
      (sub_mem (homogeneousZariskiClosure_span (m g hg)) (Submodule.smul_mem _ _ (homogeneousZariskiClosure_span ce))) fun s hs => ?_)⟩
    have := normalisedTrace_mul_of_corner hn hS hr he te (m g hg) (m s hs) (l g) (r g) (l s) (r s)
    have q : ∀ z, e * z = z → z * e = z → rmT k n (z * (e * s * e)) = rmT k n (z * s) :=
      fun z a b => by rw [← mul_assoc, ← mul_assoc, b, normalisedTrace_mul_comm, ← mul_assoc, a]
    rw [q _ (l g) (r g), ← l s, q _ he.eq he.eq] at this
    rw [sub_mul, map_sub, this, smul_mul_assoc, map_smul, smul_eq_mul, sub_self]

end HilbertGaloisRepresentation
end
section

namespace HilbertGaloisRepresentation
open Polynomial

variable {k : Type} [Field k] {n : ℕ}

theorem exists_coordinates_idempotent_range [CharZero k] (hn : 0 < n) {e : Matrix (Fin n) (Fin n) k}
    (he : IsIdempotentElem e) (te : rmT k n e = 1) : ∃ m, n = 2 * m ∧
    ∃ p : (Fin n → k) →ₗ[k] (Fin m → k), (∀ x, p (e.mulVec x) = p x) ∧
      ∀ x, p x = 0 → e.mulVec x = 0 := by
  have h' : IsIdempotentElem (Matrix.toLin' e) := he.map Matrix.toLinAlgEquiv'
  have tr := (LinearMap.IsIdempotentElem.isProj_range _ h').trace
  rw [Matrix.trace_toLin'_eq] at tr
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨Module.finrank k (LinearMap.range (Matrix.toLin' e)), ?_,
    (Module.finBasis k _).equivFun.toLinearMap ∘ₗ (Matrix.toLin' e).rangeRestrict,
    fun x => ?_, fun x hx => ?_⟩
  · rw [normalisedTrace_apply, tr] at te
    field_simp at te
    exact_mod_cast te.symm
  · simp only [LinearMap.comp_apply]
    congr 1
    ext1
    simp [he.eq]
  · simpa using congrArg Subtype.val ((Module.finBasis k _).equivFun.map_eq_zero_iff.1 hx)

theorem exists_coordinates_second_idempotent [CharZero k] (hn : 0 < n) {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) {e f : Matrix (Fin n) (Fin n) k}
    (nd : ∀ a ∈ homogeneousZariskiClosure k S, (∀ s ∈ S, rmT k n (a * s) = 0) → a = 0)
    (he : IsIdempotentElem e) (te : rmT k n e = 1) (ce : e ∈ homogeneousZariskiClosure k S)
    (hf : IsIdempotentElem f) (tf : rmT k n f = 1) (cf : f ∈ homogeneousZariskiClosure k S)
    (ke : ∀ a ∈ homogeneousZariskiClosure k S, ∃ c : k, e * a * e = c • e)
    (kf : ∀ a ∈ homogeneousZariskiClosure k S, ∃ c : k, f * a * f = c • f) {m : ℕ} (hm : n = 2 * m)
    (p : (Fin n → k) →ₗ[k] (Fin m → k)) (p1 : ∀ x, p (e.mulVec x) = p x)
    (p2 : ∀ x, p x = 0 → e.mulVec x = 0) :
    ∃ q : (Fin n → k) →ₗ[k] (Fin m → k), (∀ x, q (f.mulVec x) = q x) ∧
      (∀ x, q x = 0 → f.mulVec x = 0) ∧ ∀ g ∈ S,
      (∃ b : k, ∀ x, p ((e * g * f).mulVec x) = b • q x) ∧
        ∃ c : k, ∀ x, q ((f * g * e).mulVec x) = c • p x := by
  have M := fun {x y} => homogeneousZariskiClosure_mul (k := k) (x := x) (y := y) hS
  by_cases H : ∀ g ∈ S, ∀ h ∈ S, rmT k n (e * g * f * h) = 0
  · obtain ⟨m', hm', q, q1, q2⟩ := exists_coordinates_idempotent_range hn hf tf
    obtain rfl : m' = m := by omega
    refine ⟨q, q1, q2, fun g hg => ⟨⟨0, fun x => ?_⟩, 0, fun x => ?_⟩⟩
    · simp [nd _ (M (M ce (homogeneousZariskiClosure_sub hg)) cf) (H g hg)]
    · rw [nd _ (M (M cf (homogeneousZariskiClosure_sub hg)) ce) fun s hs => by
        rw [← H s hs g hg, mul_assoc (f * g), normalisedTrace_mul_comm, ← mul_assoc]]
      simp
  push Not at H
  obtain ⟨g, hg, h, hh, H⟩ := H
  obtain ⟨u, hu⟩ : ∃ u, u = e * g * f := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (rmT k n (e * g * f * h))⁻¹ • (f * h * e) := ⟨_, rfl⟩
  have cu : u ∈ homogeneousZariskiClosure k S := hu ▸ M (M ce (homogeneousZariskiClosure_sub hg)) cf
  have cv : v ∈ homogeneousZariskiClosure k S := hv ▸ homogeneousZariskiClosure_smul (M (M cf (homogeneousZariskiClosure_sub hh)) ce) _
  have eu : e * u = u := by rw [hu, ← mul_assoc, ← mul_assoc, he.eq]
  have uf : u * f = u := by rw [hu, mul_assoc, hf.eq]
  have fv : f * v = v := by rw [hv, mul_smul_comm, ← mul_assoc, ← mul_assoc, hf.eq]
  have ve : v * e = v := by rw [hv, smul_mul_assoc, mul_assoc _ e, he.eq]
  have vu : v * u = f := by
    obtain ⟨c, hc⟩ := kf _ (M cv cu)
    rw [← mul_assoc, fv, mul_assoc, uf] at hc
    have : rmT k n (v * u) = 1 := by
      rw [hv, smul_mul_assoc, mul_assoc _ e, eu, map_smul, normalisedTrace_mul_comm (f * h), ← mul_assoc, uf, ← hu,
        smul_eq_mul, inv_mul_cancel₀ (hu ▸ H)]
    rw [hc, map_smul, tf, smul_eq_mul, mul_one] at this
    rw [hc, this, one_smul]
  refine ⟨p ∘ₗ Matrix.toLin' u, fun x => by simp [uf], fun x hx => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · have := p2 _ hx
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, eu] at this
    rw [← vu, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]
  · obtain ⟨b, hb⟩ := ke _ (M (homogeneousZariskiClosure_sub hs) cv)
    have : e * s * f = b • u := by
      rw [← vu, ← eu, ← smul_mul_assoc, ← hb, eu]; simp only [mul_assoc, eu]
    exact ⟨b, fun x => by simp [this, Matrix.smul_mulVec]⟩
  · obtain ⟨c, hc⟩ := ke _ (M cu (homogeneousZariskiClosure_sub hs))
    have : u * (f * s * e) = c • e := by
      rw [← hc]; simp only [← mul_assoc, eu, uf]
    exact ⟨c, fun x => by simp [this, Matrix.smul_mulVec, p1]⟩

theorem exists_rep_fin_two_hasStableComplements {G : Type} [Group G] {m : ℕ} (hm : 0 < m) (ρ : G →* GL (Fin n) k) (ss : HasStableComplements ρ)
    (e : (Fin n → k) ≃ₗ[k] (Fin m → Fin 2 → k)) (R : G → Matrix (Fin 2) (Fin 2) k)
    (h : ∀ g x i, e ((ρ g).val.mulVec x) i = (R g).mulVec (e x i)) :
    ∃ r : G →* GL (Fin 2) k, (∀ g, (r g).val = R g) ∧ HasStableComplements r := by
  have ext : ∀ P Q : Matrix (Fin 2) (Fin 2) k,
      (∀ x, P.mulVec (e x ⟨0, hm⟩) = Q.mulVec (e x ⟨0, hm⟩)) → P = Q := fun P Q H =>
    Matrix.toLin'.injective (LinearMap.ext fun y => by simpa using H (e.symm fun _ => y))
  let r : G →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := R
      map_one' := ext _ _ fun x => by rw [← h]; simp
      map_mul' := fun a b => ext _ _ fun x => by
        rw [← Matrix.mulVec_mulVec, ← h, ← h, ← h]; simp }
  refine ⟨r.toHomUnits, fun g => rfl, fun p hp => ?_⟩
  let p' : Submodule k (Fin n → k) := (Submodule.pi Set.univ fun _ => p).comap e.toLinearMap
  have mp : ∀ x, x ∈ p' ↔ ∀ i, e x i ∈ p := fun x => by simp [p']
  have sp : ∀ g, ∀ x ∈ p', (ρ g).val.mulVec x ∈ p' := fun g x hx =>
    (mp _).2 fun i => by rw [h]; exact hp g _ ((mp _).1 hx i)
  obtain ⟨q', sq, c⟩ := ss p' sp
  let ι : (Fin 2 → k) →ₗ[k] (Fin n → k) := e.symm.toLinearMap ∘ₗ LinearMap.pi fun _ => .id
  have hι : ∀ y i, e (ι y) i = y := fun y i => by simp [ι]
  let π : (Fin n → k) →ₗ[k] (Fin 2 → k) := LinearMap.proj ⟨0, hm⟩ ∘ₗ e.toLinearMap
  let q : Submodule k (Fin 2 → k) := ((LinearMap.ker π ⊓ p') ⊔ q').comap ι
  refine ⟨q, fun g y hy => ?_, Submodule.disjoint_def.2 fun y hy hq => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun y _ => ?_)⟩
  · obtain ⟨a, ⟨a1, a2⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hy
    refine Submodule.mem_sup.2 ⟨_, ⟨?_, sp g a a2⟩, _, sq g b hb, e.injective (funext fun i => ?_)⟩
    · have : e a ⟨0, hm⟩ = 0 := a1
      change e _ ⟨0, hm⟩ = 0
      rw [h, this, Matrix.mulVec_zero]
    · rw [← Matrix.mulVec_add, hab, h, hι, hι]; rfl
  · obtain ⟨a, ⟨a1, a2⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hq
    have : b = 0 := Submodule.disjoint_def.1 c.disjoint b (by
      rw [eq_sub_of_add_eq' hab]
      exact sub_mem ((mp _).2 fun i => by rwa [hι]) a2) hb
    rw [this, add_zero] at hab
    rw [← hι y ⟨0, hm⟩, ← hab]; exact a1
  · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (c.sup_eq_top.symm ▸
      (Submodule.mem_top : ι y ∈ (⊤ : Submodule k (Fin n → k))))
    have pa : π a ∈ p := (mp _).1 ha _
    refine Submodule.mem_sup.2 ⟨π a, pa, y - π a, Submodule.mem_sup.2 ⟨a - ι (π a),
      ⟨?_, sub_mem ha ((mp _).2 fun i => by rwa [hι])⟩, b, hb, ?_⟩, by abel⟩
    · change π _ = 0
      rw [map_sub, sub_eq_zero]; exact (hι _ _).symm
    · rw [map_sub, ← hab]; abel

theorem rm' : RM' := by
  intro k _ _ _ G _ n ρ t d hn ss hc ⟨g, α, β, ht, hd, hab⟩
  have pw : ∀ h, ∃ a b, t h = a + b ∧ d h = a * b ∧
      ∀ j : ℕ, rmT k n ((ρ h).val ^ j) = a ^ j + b ^ j := fun h => by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t h ^ 2 - 4 * d h) two_pos
    have e1 : t h = (t h + s) / 2 + (t h - s) / 2 := by ring
    have e2 : d h = (t h + s) / 2 * ((t h - s) / 2) := by linear_combination (1 / 4 : k) * hs
    exact ⟨_, _, e1, e2, (exists_spectral_idempotent_normalisedTrace hn (by rw [← e1, ← e2]; exact hc h)).1⟩
  let S : Set (Matrix (Fin n) (Fin n) k) := Set.range fun h => (ρ h).val
  have h1 : 1 ∈ S := ⟨1, by simp⟩
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
  have hr : ∀ s ∈ S, HasTwoTermTraceRecurrence s := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨a, b, -, -, h⟩ := pw a
    exact hasTwoTermTraceRecurrence_of h
  have ss' : ∀ p : Submodule k (Fin n → k), (∀ g ∈ S, ∀ x ∈ p, g.mulVec x ∈ p) →
      ∃ q : Submodule k (Fin n → k), (∀ g ∈ S, ∀ x ∈ q, g.mulVec x ∈ q) ∧ IsCompl p q :=
    fun p hp => (ss p fun g => hp _ ⟨g, rfl⟩).imp fun q hq =>
      ⟨by rintro _ ⟨a, rfl⟩; exact hq.1 a, hq.2⟩
  obtain ⟨e, he, -, k1, k2, te⟩ := (exists_spectral_idempotent_normalisedTrace hn (by rw [← ht, ← hd]; exact hc g)).2
    (by simpa using hab 1 one_pos)
  have tf : rmT k n (1 - e) = 1 := by rw [map_sub, normalisedTrace_one hn, te]; norm_num
  have nz : ∀ (a : k) f, ((ρ g).val - a • 1) ^ n * f = 0 → rmT k n f = 1 → a ≠ 0 := by
    rintro _ f h tf rfl
    rw [zero_smul, sub_zero, ((ρ g).isUnit.pow n).mul_right_eq_zero] at h
    simp [h] at tf
  have gp : ∀ j : ℕ, (ρ g).val ^ j ∈ S := fun j => ⟨g ^ j, by simp⟩
  have ce := homogeneousZariskiClosure_proj gp k1 k2 (nz _ _ k1 te) hab
  have cf := homogeneousZariskiClosure_proj gp k2 (by rwa [sub_sub_cancel]) (nz _ _ k2 tf) fun j hj => (hab j hj).symm
  have ke := fun a (ha : a ∈ homogeneousZariskiClosure k S) => exists_corner_eq_smul hn h1 hS hr ss' he te ce (homogeneousZariskiClosure_span ha)
  have kf := fun a (ha : a ∈ homogeneousZariskiClosure k S) =>
    exists_corner_eq_smul hn h1 hS hr ss' he.one_sub tf cf (homogeneousZariskiClosure_span ha)
  obtain ⟨m, hm, p, p1, p2⟩ := exists_coordinates_idempotent_range hn he te
  obtain ⟨q, q1, q2, hq⟩ := exists_coordinates_second_idempotent hn hS
    (fun a ha => eq_zero_of_normalisedTrace_mul_eq_zero hn h1 hS ss' (homogeneousZariskiClosure_span ha)) he te ce he.one_sub tf cf ke kf hm p p1 p2
  let E : (Fin n → k) →ₗ[k] (Fin m → Fin 2 → k) := LinearMap.pi fun i => LinearMap.pi
    ![LinearMap.proj i ∘ₗ p, LinearMap.proj i ∘ₗ q]
  have hE : ∀ x i, E x i = ![p x i, q x i] := fun x i => by
    funext j; fin_cases j <;> rfl
  have inj : Function.Injective E := (injective_iff_map_eq_zero E).2 fun x hx => by
    have a := p2 x (funext fun i => congrFun (congrFun hx i) 0)
    have b := q2 x (funext fun i => congrFun (congrFun hx i) 1)
    rwa [Matrix.sub_mulVec, a, sub_zero, Matrix.one_mulVec] at b
  have ex : ∀ h, ∃ R : Matrix (Fin 2) (Fin 2) k, R.trace = rmT k n (ρ h).val ∧
      ∀ x i, E ((ρ h).val.mulVec x) i = R.mulVec (E x i) := fun h => by
    obtain ⟨⟨b, hb⟩, c, hc⟩ := hq _ ⟨h, rfl⟩
    obtain ⟨a, ha⟩ := ke _ (homogeneousZariskiClosure_sub ⟨h, rfl⟩)
    obtain ⟨d, hd⟩ := kf _ (homogeneousZariskiClosure_sub ⟨h, rfl⟩)
    simp only at hb hc ha hd
    generalize (ρ h).val = y at *
    refine ⟨!![a, b; c, d], ?_, fun x i => ?_⟩
    · have a1 := congrArg (rmT k n) ha
      have a2 := congrArg (rmT k n) hd
      rw [normalisedTrace_mul_comm, ← mul_assoc, he.eq, map_smul, te] at a1
      rw [normalisedTrace_mul_comm, ← mul_assoc, he.one_sub.eq, map_smul, tf, sub_mul, one_mul, map_sub, a1] at a2
      simp only [smul_eq_mul] at a2
      rw [Matrix.trace_fin_two_of]
      linear_combination -a2
    · have a1 : p (y.mulVec x) = a • p x + b • q x := by
        rw [← p1, Matrix.mulVec_mulVec, ← hb, ← p1 x, ← map_smul, ← Matrix.smul_mulVec, ← ha,
          ← map_add, ← Matrix.add_mulVec, ← mul_add, add_sub_cancel, mul_one]
      have a2 : q (y.mulVec x) = c • p x + d • q x := by
        rw [← q1, Matrix.mulVec_mulVec, ← hc, ← q1 x, ← map_smul, ← Matrix.smul_mulVec, ← hd,
          ← map_add, ← Matrix.add_mulVec, ← mul_add, add_sub_cancel, mul_one]
      rw [hE, hE, a1, a2]
      funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct]
  choose R tr hR using ex
  let e' := E.linearEquivOfInjective inj (by simp [Module.finrank_pi_fintype, hm, mul_comm])
  obtain ⟨r, hr, sr⟩ := exists_rep_fin_two_hasStableComplements (by omega) ρ ss e' R hR
  refine ⟨m, r, e', hm, sr, fun h => ?_, fun h x i => by rw [hr]; exact hR h x i⟩
  obtain ⟨a, b, e1, e2, e3⟩ := pw h
  have t1 : (r h).val.trace = a + b := by simpa [hr, tr] using e3 1
  have t2 : ((r h).val * (r h).val).trace = a ^ 2 + b ^ 2 := by
    rw [← Units.val_mul, ← map_mul, hr, tr, ← e3 2, map_mul, Units.val_mul, pow_two]
  refine ⟨t1.trans e1.symm, ?_⟩
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at t1 t2
  rw [Matrix.det_fin_two, e2]
  linear_combination (1 / 2 : k) * ((r h).val 0 0 + (r h).val 1 1 + a + b) * t1 - (1 / 2 : k) * t2

theorem rm : SemisimpleMultipleOfTwoDimensional := of_rm' rm'

end HilbertGaloisRepresentation
end
