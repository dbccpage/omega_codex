import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section
open Matrix IsLocalRing Module
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems.IdempotentFactorisation

theorem split {A : Type} [CommRing A] [IsLocalRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι A) (hP : P * P = P) :
    ∃ (r : ℕ) (W : Matrix ι (Fin r) A) (L : Matrix (Fin r) ι A), L * W = 1 ∧ W * L = P := by
  set f := Matrix.toLin' P
  have hf : IsIdempotentElem f := by
    show f * f = f; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  have hp : LinearMap.IsProj (LinearMap.range f) f := LinearMap.IsIdempotentElem.isProj_range f hf
  let e := Submodule.prodEquivOfIsCompl _ _ hp.isCompl
  have : Module.Projective A (LinearMap.range f) := Module.Projective.of_split
    (e.toLinearMap ∘ₗ LinearMap.inl A _ _) (LinearMap.fst A _ _ ∘ₗ e.symm.toLinearMap) (by ext; simp)
  have : Module.Free A (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  set b0 := Module.Free.chooseBasis A (LinearMap.range f)
  set b := b0.reindex (Fintype.equivFin _)
  set s := f.rangeRestrict
  have hs : ∀ x : LinearMap.range f, s x = x := by
    rintro ⟨_, w, rfl⟩
    apply Subtype.ext
    show f (f w) = f w
    rw [← Module.End.mul_apply, hf.eq]
  let g : Fin (Fintype.card (Module.Free.ChooseBasisIndex A (LinearMap.range f))) → (ι → A) →ₗ[A] A :=
    fun l => b.coord l ∘ₗ s
  refine ⟨_, Matrix.of fun i l => ((b l : LinearMap.range f) : ι → A) i,
    Matrix.of fun l j => g l (fun j' => if j = j' then 1 else 0), ?_, ?_⟩
  · ext l m
    have h1 := LinearMap.pi_apply_eq_sum_univ (g l) ((b m : LinearMap.range f) : ι → A)
    simp only [g, LinearMap.comp_apply, hs, Basis.coord_apply, Basis.repr_self, smul_eq_mul] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply] at *
    simp only [Matrix.of_apply]
    rw [eq_comm] at h1
    convert h1 using 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · by_cases h : l = m <;> simp [h, eq_comm]
  · ext i j
    have h1 := congrArg (fun x : LinearMap.range f => (x : ι → A) i)
      (b.sum_repr (s (fun j' => if j = j' then 1 else 0)))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, g, LinearMap.comp_apply, Basis.coord_apply]
    rw [Finset.sum_congr rfl fun l _ => mul_comm _ _, h1]
    show (P *ᵥ fun j' => if j = j' then 1 else 0) i = P i j
    simp [Matrix.mulVec, dotProduct]
end TameTaylorWilesSystems.IdempotentFactorisation
end
end
section
open Matrix IsLocalRing
open scoped Classical
noncomputable section
namespace TameTaylorWilesSystems.IdempotentFactorisation
variable {A B : Type} [CommRing A] [Ring B] [Algebra A B]
lemma mulL {I : Ideal A} {x : B} (h : x ∈ I • (⊤ : Submodule A B)) (y : B) : y * x ∈ I • (⊤ : Submodule A B) :=
  Submodule.smul_induction_on h (fun r hr n _ => by rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr trivial)
    fun a b c d => by rw [mul_add]; exact add_mem c d
lemma mulR {I : Ideal A} {x : B} (h : x ∈ I • (⊤ : Submodule A B)) (y : B) : x * y ∈ I • (⊤ : Submodule A B) :=
  Submodule.smul_induction_on h (fun r hr n _ => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr trivial)
    fun a b c d => by rw [add_mul]; exact add_mem c d
lemma mulM {I J : Ideal A} {x y : B} (h : x ∈ I • (⊤ : Submodule A B)) (h' : y ∈ J • (⊤ : Submodule A B)) :
    x * y ∈ (I * J) • (⊤ : Submodule A B) :=
  Submodule.smul_induction_on h (fun r hr n _ => by
      rw [smul_mul_assoc, Submodule.mul_smul]; exact Submodule.smul_mem_smul hr (mulL h' n))
    fun a b c d => by rw [add_mul]; exact add_mem c d
lemma prec (I : Ideal A) [IsPrecomplete I A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsPrecomplete I M := by
  refine AdicCompletion.of_surjective_iff.1 fun y => ?_
  obtain ⟨z, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction z with
  | zero => exact ⟨0, by simp⟩
  | add a b c d =>
    obtain ⟨u, hu⟩ := c
    obtain ⟨v, hv⟩ := d
    exact ⟨u + v, by simp [hu, hv]⟩
  | tmul r x =>
    obtain ⟨s, rfl⟩ := AdicCompletion.of_surjective I A r
    refine ⟨s • x, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    exact (algebraMap_smul (AdicCompletion I A) s _).symm
lemma idem (I : Ideal A) [h1 : IsPrecomplete I B] [h2 : IsHausdorff I B] (x : B)
    (hx : x * x - x ∈ I • (⊤ : Submodule A B)) : ∃ e : B, e * e = e ∧ e - x ∈ I • (⊤ : Submodule A B) := by
  let f : B → B := fun x => 3 * (x * x) - 2 * (x * x * x)
  have mono : ∀ {m n : ℕ}, m ≤ n → I ^ n • (⊤ : Submodule A B) ≤ I ^ m • ⊤ := fun h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have a : ∀ n, f^[n] x * f^[n] x - f^[n] x ∈ I ^ (n + 1) • (⊤ : Submodule A B) := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize f^[n] x = y at *
      have : f y * f y - f y = (y * y - y) * (y * y - y) * (4 * (y * y) - 4 * y - 3) := by
        simp only [f]; noncomm_ring
      rw [this]
      have := mulM ih ih
      rw [← pow_add] at this
      exact mulR (mono (by omega) this) _
  have b : ∀ n, f^[n + 1] x - f^[n] x ∈ I ^ (n + 1) • (⊤ : Submodule A B) := fun n => by
    have := a n
    rw [Function.iterate_succ_apply']
    generalize f^[n] x = y at *
    rw [show f y - y = (y * y - y) * (1 - 2 * y) by simp only [f]; noncomm_ring]
    exact mulR this _
  obtain ⟨L, hL⟩ := h1.prec (f := fun n => f^[n] x) fun {m n} h => by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ih.trans (SModEq.sub_mem.2 (mono (by omega) (b n))).symm
  simp only [SModEq.sub_mem] at hL
  refine ⟨L, sub_eq_zero.1 (h2.haus _ fun n => SModEq.zero.2 ?_), ?_⟩
  · have := hL n
    have a := mono n.le_succ (a n)
    generalize f^[n] x = y at *
    rw [show L * L - L = (y * y - y) + (y - L) - (y - L) * L - y * (y - L) by noncomm_ring]
    exact sub_mem (sub_mem (add_mem a this) (mulR this _)) (mulL this _)
  · have := sub_mem (b 0) (hL 1)
    simpa using this

lemma vecMem {n : Type} [Fintype n] {I : Ideal A} (x : n → A) :
    x ∈ I • (⊤ : Submodule A (n → A)) ↔ ∀ i, x i ∈ I := by
  constructor
  · intro h
    refine Submodule.smul_induction_on (p := fun y => ∀ i, y i ∈ I) h (fun r hr m _ i => ?_)
      (fun a b ha hb i => ?_)
    · simpa using I.mul_mem_right (m i) hr
    · simpa using add_mem (ha i) (hb i)
  · intro h
    rw [pi_eq_sum_univ x]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (h i) trivial

def EntriesInIdeal {n : Type} (I : Ideal A) (M : Matrix n n A) : Prop := ∀ i j, M i j ∈ I

variable {n : Type} [Fintype n] [DecidableEq n]
lemma EntriesInIdeal.mul {I J : Ideal A} {M N : Matrix n n A} (h : EntriesInIdeal I M) (h' : EntriesInIdeal J N) : EntriesInIdeal (I * J) (M * N) :=
  fun i j => by rw [mul_apply]; exact sum_mem fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
lemma EntriesInIdeal.mulR {I : Ideal A} {M : Matrix n n A} (h : EntriesInIdeal I M) (N : Matrix n n A) : EntriesInIdeal I (M * N) :=
  fun i j => by rw [mul_apply]; exact sum_mem fun k _ => I.mul_mem_right _ (h i k)
lemma EntriesInIdeal.mulL {I : Ideal A} {M : Matrix n n A} (h : EntriesInIdeal I M) (N : Matrix n n A) : EntriesInIdeal I (N * M) :=
  fun i j => by rw [mul_apply]; exact sum_mem fun k _ => I.mul_mem_left _ (h k j)
lemma EntriesInIdeal.pow {I : Ideal A} {M : Matrix n n A} (h : EntriesInIdeal I M) (N : ℕ) : EntriesInIdeal (I ^ N) (M ^ N) := by
  induction N with
  | zero => intro i j; simp
  | succ N ih => rw [pow_succ, pow_succ]; exact ih.mul h
lemma EntriesInIdeal.map {A' : Type} [CommRing A'] (φ : A →+* A') {I : Ideal A} {M : Matrix n n A} (h : EntriesInIdeal I M) :
    EntriesInIdeal (I.map φ) (M.map φ) := fun i j => Ideal.mem_map_of_mem φ (h i j)
lemma EntriesInIdeal.mulVec {I : Ideal A} {M : Matrix n n A} (h : EntriesInIdeal I M) (v : n → A) : ∀ i, (M *ᵥ v) i ∈ I :=
  fun i => sum_mem fun k _ => I.mul_mem_right _ (h i k)
lemma mulVec_mem {I : Ideal A} (M : Matrix n n A) {v : n → A} (h : ∀ i, v i ∈ I) : ∀ i, (M *ᵥ v) i ∈ I :=
  fun i => sum_mem fun k _ => I.mul_mem_left _ (h k)
lemma entries_mem_ideal_of_mem_smul_top {B : Subalgebra A (Matrix n n A)} {I : Ideal A} {y : B}
    (h : y ∈ I • (⊤ : Submodule A B)) : EntriesInIdeal I (y : Matrix n n A) := by
  refine Submodule.smul_induction_on (p := fun y : B => EntriesInIdeal I (y : Matrix n n A)) h
    (fun r hr m _ i j => ?_) (fun a b ha hb i j => ?_)
  · simpa using I.mul_mem_right _ hr
  · simpa using add_mem (ha i j) (hb i j)
lemma mapMax [IsLocalRing A] {A' : Type} [CommRing A'] [IsLocalRing A'] (φ : A →+* A') [IsLocalHom φ] :
    (maximalIdeal A).map φ ≤ maximalIdeal A' :=
  Ideal.map_le_iff_le_comap.2 fun x hx => by
    simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun h => hx (isUnit_of_map_unit φ x h)
end TameTaylorWilesSystems.IdempotentFactorisation
end
end
section
open Matrix IsLocalRing Polynomial
open scoped Classical IsMulCommutative
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems.IdempotentFactorisation

lemma exists_fitting_idempotent_polynomial {k : Type} [Field k] (χ : k[X]) (hχ0 : χ ≠ 0) : ∃ (x w : k[X]) (r : ℕ),
    χ ∣ x * x - x ∧ χ ∣ X ^ r * x ∧ χ ∣ w * X * (1 - x) - (1 - x) := by
  obtain ⟨h, hχ, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ0 0
  simp only [map_zero, sub_zero] at hχ hnd
  set r := rootMultiplicity 0 χ
  have hcop : IsCoprime X h := (irreducible_X.coprime_iff_not_dvd).2 hnd
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨u, v, huv⟩ := (IsCoprime.pow_left (m := r) ⟨a, b, hab⟩ : IsCoprime (X ^ r) h)
  refine ⟨v * h, a, r, ⟨-(u * v), ?_⟩, ⟨v, ?_⟩, ⟨-(b * u), ?_⟩⟩
  · linear_combination (v * h) * huv + (u * v) * hχ
  · rw [hχ]; ring
  · linear_combination (-(a * X - 1)) * huv + (u * X ^ r) * hab + (b * u) * hχ

variable {A : Type} [CommRing A] [IsLocalRing A] {n : Type} [Fintype n] [DecidableEq n]

lemma polyMem {B : Type} [Ring B] [Algebra A B] (y : B) (p : A[X]) (hp : p.map (residue A) = 0) :
    aeval y p ∈ (maximalIdeal A) • (⊤ : Submodule A B) := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => Submodule.smul_mem_smul ?_ trivial
  rw [← residue_eq_zero_iff]
  simpa using congrArg (fun q => coeff q i) hp

lemma dvdMem (B : Subalgebra A (Matrix n n A)) (S : Matrix n n A) (hS : S ∈ B) (g : A[X])
    (hg : S.charpoly.map (residue A) ∣ g.map (residue A)) :
    aeval (⟨S, hS⟩ : B) g ∈ (maximalIdeal A) • (⊤ : Submodule A B) := by
  obtain ⟨q, hq⟩ := hg
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ (residue_surjective) q
  have hc : aeval (⟨S, hS⟩ : B) S.charpoly = 0 :=
    Subtype.ext (by rw [aeval_subalgebra_coe]; simpa using aeval_self_charpoly S)
  have h0 : (g - S.charpoly * q).map (residue A) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, hq, sub_self]
  have := polyMem (⟨S, hS⟩ : B) _ h0
  rwa [map_sub, map_mul, hc, zero_mul, sub_zero] at this

lemma module_finite_matrixSubalgebra [IsNoetherianRing A] (B : Subalgebra A (Matrix n n A)) : Module.Finite A B :=
  Module.Finite.of_injective (B.val.toLinearMap) Subtype.val_injective

theorem exists_fitting_idempotent [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    (B : Subalgebra A (Matrix n n A)) [IsMulCommutative B] (S : Matrix n n A) (hS : S ∈ B) :
    ∃ ε : B, ε * ε = ε ∧ (∃ m, EntriesInIdeal (maximalIdeal A) (S ^ m * (ε : Matrix n n A))) ∧
      ∀ k : ℕ, ∃ R : Matrix n n A, R * S ^ k = 1 - (ε : Matrix n n A) := by
  obtain ⟨x, w, r, h1, h2, h3⟩ := exists_fitting_idempotent_polynomial (S.charpoly.map (residue A)) ((S.charpoly_monic.map _).ne_zero)
  obtain ⟨x, rfl⟩ := Polynomial.map_surjective _ (residue_surjective) x
  obtain ⟨w, rfl⟩ := Polynomial.map_surjective _ (residue_surjective) w
  haveI := module_finite_matrixSubalgebra B
  haveI : IsPrecomplete (maximalIdeal A) B := prec _ B
  set Sb : B := ⟨S, hS⟩
  set x0 := aeval Sb x
  obtain ⟨ε, he, hex⟩ := idem (maximalIdeal A) x0 (by
    have := dvdMem B S hS (x * x - x) (by simpa [Polynomial.map_sub, Polynomial.map_mul] using h1)
    simpa [map_sub, map_mul] using this)
  refine ⟨ε, he, ⟨r, ?_⟩, fun k => ?_⟩
  · have h := dvdMem B S hS (X ^ r * x) (by simpa using h2)
    have := add_mem h (mulL hex (Sb ^ r))
    rw [map_mul, map_pow, aeval_X, ← mul_add, add_sub_cancel] at this
    have := entries_mem_ideal_of_mem_smul_top this
    rwa [Subalgebra.coe_mul, Subalgebra.coe_pow] at this
  · set W := aeval Sb w
    set Y : B := W * Sb * (1 - ε) + ε
    have hY : Y - 1 ∈ (maximalIdeal A) • (⊤ : Submodule A B) := by
      have h := dvdMem B S hS (w * X * (1 - x) - (1 - x)) (by simpa using h3)
      simp only [map_sub, map_mul, aeval_X, map_one] at h
      have h' := mulL (neg_mem hex) (W * Sb - 1)
      rw [show Y - 1 = (W * Sb * (1 - x0) - (1 - x0)) + (W * Sb - 1) * -(ε - x0) by
        simp only [Y]; ring]
      exact add_mem h h'
    have hYm : (residue A).mapMatrix (Y : Matrix n n A) = 1 := by
      rw [← sub_eq_zero, ← map_one (residue A).mapMatrix, ← map_sub]
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, residue_eq_zero_iff]
      simpa using entries_mem_ideal_of_mem_smul_top hY i j
    have hdet : IsUnit (Y : Matrix n n A).det := by
      by_contra hn
      have : (Y : Matrix n n A).det ∈ maximalIdeal A := (mem_maximalIdeal _).2 hn
      rw [← residue_eq_zero_iff, RingHom.map_det, hYm, det_one] at this
      exact one_ne_zero this
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
    have hid : Y ^ k * (1 - ε) = W ^ k * (1 - ε) * Sb ^ k := by
      have h1 : Y * (1 - ε) = W * Sb * (1 - ε) := by
        simp only [Y]; linear_combination (W * Sb - 1) * he
      rcases k with _ | k
      · simp
      have hi : IsIdempotentElem (1 - ε) := (IsIdempotentElem.one_sub he)
      have h2 := congrArg (· ^ (k + 1)) h1
      simp only [mul_pow, hi.pow_eq (Nat.succ_ne_zero k)] at h2
      rw [h2]; ring
    have hidm := congrArg Subtype.val hid
    push_cast at hidm
    refine ⟨((u⁻¹ ^ k : (Matrix n n A)ˣ) : Matrix n n A) * ((W : Matrix n n A) ^ k * (1 - ε)), ?_⟩
    rw [mul_assoc, ← hidm, ← hu, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      inv_mul_cancel, Units.val_one, one_mul]
end TameTaylorWilesSystems.IdempotentFactorisation
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing

namespace TameTaylorWilesSystems
noncomputable section
section abs
variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
def AlgebraicForms₃ (Δ U : Subgroup Γ) (τ : Γ → Matrix ι ι A) : Submodule A (Γ → ι → A) where
  carrier := {f | (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ U, ∀ x, τ u *ᵥ f (x * u) = f x}
  add_mem' := fun {f g} h h' => ⟨fun δ d x => by simp [h.1 δ d, h'.1 δ d], fun u d x => by
    simp [Matrix.mulVec_add, h.2 u d, h'.2 u d]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  smul_mem' := fun c f h => ⟨fun δ d x => by simp [h.1 δ d], fun u d x => by
    simp [Matrix.mulVec_smul, h.2 u d]⟩
def cap (U V : Subgroup Γ) (g : Γ) : Subgroup U := (V.map (MulAut.conj g).toMonoidHom).subgroupOf U
def sh (τ : Γ → Matrix ι ι A) (u g : Γ) : Module.End A (Γ → ι → A) where
  toFun f x := τ u *ᵥ f (x * u * g)
  map_add' f f' := by ext x; simp [Matrix.mulVec_add]
  map_smul' c f := by ext x; simp [Matrix.mulVec_smul]
def hk (U V : Subgroup Γ) (τ : Γ → Matrix ι ι A) (g : Γ) : Module.End A (Γ → ι → A) :=
  ∑ᶠ c : U ⧸ cap U V g, sh τ (c.out : U) g
def RepOn (U : Subgroup Γ) (τ : Γ → Matrix ι ι A) : Prop :=
  τ 1 = 1 ∧ ∀ a ∈ U, ∀ b ∈ U, τ (a * b) = τ a * τ b
def Ok (U V : Subgroup Γ) (τ : Γ → Matrix ι ι A) (g : Γ) : Prop :=
  Finite (U ⧸ cap U V g) ∧ ∀ u ∈ U, g⁻¹ * u * g ∈ V → τ (g⁻¹ * u * g) = τ u
def Small (A : Type) [CommRing A] (Δ U : Subgroup Γ) : Prop :=
  (∃ X : Finset Γ, ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ U, x = δ * y * u) ∧
  ∀ x, IsUnit ((Nat.card ↥(U ⊓ Δ.map (MulAut.conj x).toMonoidHom) : ℕ) : A) ∧
    Finite ↥(U ⊓ Δ.map (MulAut.conj x).toMonoidHom)
def Loc (𝔪 : Ideal A) {M : Type} [AddCommGroup M] [Module A M] {J : Type} (T : J → Module.End A M)
    (a : J → A) (S : Submodule A M) : Set M :=
  {f | f ∈ S ∧ ∀ j N, ∃ n : ℕ, ((T j - a j • 1) ^ n) f ∈ 𝔪 ^ N • S}
def pf {A' : Type} (φ : A → A') (f : Γ → ι → A) : Γ → ι → A' := fun x i => φ (f x i)
def IsCompleteNoetherianLocal₇ (A : Type) [CommRing A] [IsLocalRing A] : Prop :=
  IsNoetherianRing A ∧ IsAdicComplete (maximalIdeal A) A
end abs

namespace T
def HeckePreservesForms : Prop := ∀ (Γ A ι : Type) [Group Γ] [CommRing A] [Fintype ι] [DecidableEq ι]
  (Δ U V : Subgroup Γ) (τ : Γ → Matrix ι ι A) (g : Γ), RepOn U τ → RepOn V τ → Ok U V τ g →
  (∀ f ∈ AlgebraicForms₃ Δ V τ, hk U V τ g f ∈ AlgebraicForms₃ Δ U τ) ∧
  ∀ (X : Finset Γ), (∀ x ∈ X, x ∈ U) → (∀ u ∈ U, ∃! x, x ∈ X ∧ g⁻¹ * (x⁻¹ * u) * g ∈ V) →
    ∀ f ∈ AlgebraicForms₃ Δ V τ, hk U V τ g f = ∑ x ∈ X, sh τ x g f
def FormsFiniteFreeBaseChange : Prop := ∀ (Γ A ι : Type) [Group Γ] [CommRing A] [IsLocalRing A] [Fintype ι] [DecidableEq ι]
  (Δ U : Subgroup Γ) (τ : Γ → Matrix ι ι A), RepOn U τ → Small A Δ U →
  ∃ (d : ℕ) (b : Fin d → Γ → ι → A), ∀ (A' : Type) [CommRing A'] (φ : A →+* A'),
    LinearIndependent A' (fun i => pf φ (b i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (b i)) = AlgebraicForms₃ Δ U fun g => (τ g).map φ
def LocalisationIdempotentBaseChange : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (d : ℕ) (J : Type)
  (T : J → Matrix (Fin d) (Fin d) A) (a : J → A), IsCompleteNoetherianLocal₇ A → (∀ i j, T i * T j = T j * T i) →
  ∃ e ∈ Algebra.adjoin A (Set.range T), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : A →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j => Matrix.toLin' ((T j).map φ)) (fun j => φ (a j)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ))
end T

section loc
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {a s : ℕ}
abbrev Fv : Type := v.adicCompletion K
abbrev Gv (a : ℕ) : Type := GL (Fin a) (Fv v)
def Par (b : Fin a → ℕ) : Subgroup (Gv v a) := Subgroup.closure
  {g | (∀ i j, Valued.v (g.val i j) ≤ 1 ∧ Valued.v (g⁻¹.val i j) ≤ 1) ∧
    ∀ i j, b j < b i → Valued.v (g.val i j) < 1}
abbrev Kx (a : ℕ) : Subgroup (Gv v a) := Par v fun _ => 0
abbrev IwahoriSubgroup₃ (a : ℕ) : Subgroup (Gv v a) := Par v fun i => i.val
def blockDet (b : Fin a → ℕ) (j : ℕ) (g : Gv v a) : Fv v :=
  (g.val.submatrix (fun i : {i // b i = j} => i.1) fun i : {i // b i = j} => i.1).det
def IsTameChar {A : Type} [CommRing A] (χ : Fv v → A) : Prop := χ 1 = 1 ∧
  (∀ x y, Valued.v x = 1 → Valued.v y = 1 → χ (x * y) = χ x * χ y) ∧
  ∀ x, Valued.v (x - 1) < 1 → χ x = 1
def chB {A : Type} [CommRing A] (b : Fin a → ℕ) (χ : Fin s → Fv v → A) (g : Gv v a) : A :=
  ∏ j, χ j (blockDet v b j g)
variable {v}
def uniformiserDiagonal₂ (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) : Gv v a :=
  ⟨Matrix.diagonal fun i => (ϖ ^ n i : (Fv v)ˣ), Matrix.diagonal fun i => (ϖ ^ (-n i) : (Fv v)ˣ),
    by simp [Matrix.diagonal_mul_diagonal, zpow_ne_zero], by simp [Matrix.diagonal_mul_diagonal, zpow_ne_zero]⟩
def diagonalPowerOnSet (ϖ : (Fv v)ˣ) (S : Finset (Fin a)) : Gv v a := uniformiserDiagonal₂ ϖ fun i => if i ∈ S then 1 else 0
def Unif (ϖ : (Fv v)ˣ) : Prop := Valued.v (ϖ : Fv v) = WithZero.exp (-1 : ℤ)
def Mon (g : Gv v a) : Prop := ∃ π : Equiv.Perm (Fin a), ∀ i j, i ≠ π j → g.val i j = 0
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
def Iso (ρ : Representation A (Gv v a) M) (U : Subgroup (Gv v a)) (ψ : Gv v a → A) : Submodule A M :=
  ⨅ u ∈ U, LinearMap.ker (ρ u - ψ u • 1)
def hkR (ρ : Representation A (Gv v a) M) (U V : Subgroup (Gv v a)) (ψ : Gv v a → A) (g : Gv v a) :
    Module.End A M := ∑ᶠ c : U ⧸ cap U V g, ψ (c.out : U)⁻¹.val • ρ ((c.out : U) * g)
def b2 (a n : ℕ) : Fin a → ℕ := fun i => if i.val + n < a then 0 else 1
def lastIndices (a j : ℕ) : Finset (Fin a) := Finset.univ.filter fun i => a ≤ i.val + j
def firstS (a j : ℕ) : Finset (Fin a) := Finset.univ.filter fun i => i.val < j
end loc

namespace T
def FinIdx : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ)
  (b b' : Fin a → ℕ) (g : Gv v a), Finite (Par v b ⧸ cap (Par v b) (Par v b') g) ∧
  (∀ x, x ∈ Par v b ↔ (∀ i j, Valued.v (x.val i j) ≤ 1 ∧ Valued.v (x⁻¹.val i j) ≤ 1) ∧
    ∀ i j, b j < b i → Valued.v (x.val i j) < 1) ∧
  ∀ (A : Type) [CommRing A] (s : ℕ) (χ : Fin s → Fv v → A), (∀ j, IsTameChar v (χ j)) →
    chB v b χ 1 = 1 ∧ (∀ x ∈ Par v b, ∀ y ∈ Par v b, chB v b χ (x * y) = chB v b χ x * chB v b χ y) ∧
    ∀ (ϖ : (Fv v)ˣ) (n : Fin a → ℤ), ∀ u ∈ Par v b, (uniformiserDiagonal₂ ϖ n)⁻¹ * u * uniformiserDiagonal₂ ϖ n ∈ Par v b →
      chB v b χ ((uniformiserDiagonal₂ ϖ n)⁻¹ * u * uniformiserDiagonal₂ ϖ n) = chB v b χ u
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ)
  (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M),
  (Ideal.absNorm v.asIdeal : A) = 1 → ∀ g g', Mon g → Mon g' → ∀ m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1,
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 g (hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 g' m) = hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (g * g') m
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a n : ℕ)
  (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)
  (ϖ : (Fv v)ˣ), (Ideal.absNorm v.asIdeal : A) = 1 → n ≤ a → Unif ϖ →
  (∃ w : Finset (Fin a) → Gv v a, (∀ S, S.card = n → ∃ π : Equiv.Perm (Fin a),
      (w S).val = π.permMatrix (Fv v) ∧ S.map π.toEmbedding = lastIndices a n) ∧ w (lastIndices a n) = 1 ∧
    ∀ m ∈ Iso ρ (Par v (b2 a n)) 1, hkR ρ (Kx v a) (Par v (b2 a n)) 1 1 m =
      ∑ S ∈ Finset.univ.powersetCard n, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (w S) m) ∧
  ∀ j ≤ n, ∀ m ∈ Iso ρ (Par v (b2 a n)) 1,
    hkR ρ (Par v (b2 a n)) (Par v (b2 a n)) 1 (diagonalPowerOnSet ϖ (lastIndices a j)) m =
      ∑ S ∈ (lastIndices a n).powersetCard j, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) m
def TaylorWilesLevelResidual : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a n : ℕ)
  (k M : Type) [Field k] [AddCommGroup M] [Module k M] (ρ : Representation k (Gv v a) M)
  (ϖ : (Fv v)ˣ) (β : Multiset k) (α : k) (c : ℕ → k) (θ : Fin a → Module.End k M) (V : Module.End k M)
  (x : k), (Ideal.absNorm v.asIdeal : k) = 1 → Unif ϖ → β.card = a → β.count α = n →
  FiniteDimensional k (Iso ρ (IwahoriSubgroup₃ v a) 1) → (∀ i, θ i = hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ {i})) →
  (∀ j ≤ a, ∃ D : ℕ, ∀ m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1, ((∑ S ∈ Finset.univ.powersetCard j,
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) - β.esymm j • 1 : Module.End k M) ^ D) m = 0) →
  V = ∑ j ∈ Finset.range (n + 1),
    c j • hkR ρ (Par v (b2 a n)) (Par v (b2 a n)) 1 (diagonalPowerOnSet ϖ (lastIndices a j)) →
  x = ∑ j ∈ Finset.range (n + 1), c j * (Multiset.replicate n α).esymm j →
  (∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), c j * γ.esymm j = x → γ = Multiset.replicate n α) →
  ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → (∀ m ∈ Iso ρ (Kx v a) 1, (∃ y ∈ Iso ρ (Par v (b2 a n)) 1, m = ((V - x • 1) ^ D) y) → m = 0) ∧
    ∀ y ∈ Iso ρ (Par v (b2 a n)) 1, ((V - x • 1) ^ D) y = 0 →
      (∃ y' ∈ Iso ρ (Par v (b2 a n)) 1,
        hkR ρ (Kx v a) (Par v (b2 a n)) 1 1 y - y = ((V - x • 1) ^ D) y') ∧
      ∀ i ∈ lastIndices a n, ((θ i - α • 1) ^ D) y = 0
end T
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace IwahoriCharacters
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)

theorem mem_Iso {U : Subgroup (Gv v a)} {ψ : Gv v a → A} {m : M} :
    m ∈ Iso ρ U ψ ↔ ∀ u ∈ U, ρ u m = ψ u • m := by
  simp [Iso, Submodule.mem_iInf, sub_eq_zero]

theorem mem_cap {U V : Subgroup (Gv v a)} {g : Gv v a} {x : U} :
    x ∈ cap U V g ↔ g⁻¹ * x * g ∈ V := by
  simp only [cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [mul_assoc] using hy, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩

def ChI (I : Subgroup (Gv v a)) (ψ : Gv v a → A) : Prop :=
  ψ 1 = 1 ∧ ∀ x ∈ I, ∀ y ∈ I, ψ (x * y) = ψ x * ψ y
def ChT (I : Subgroup (Gv v a)) (ψ : Gv v a → A) (t : Gv v a) : Prop :=
  ∀ u ∈ I, t⁻¹ * u * t ∈ I → ψ (t⁻¹ * u * t) = ψ u
def Reps (I : Subgroup (Gv v a)) (t : Gv v a) (X : Finset (Gv v a)) : Prop :=
  (∀ x ∈ X, x ∈ I) ∧ ∀ u ∈ I, ∃! x, x ∈ X ∧ t⁻¹ * (x⁻¹ * u) * t ∈ I

variable {I : Subgroup (Gv v a)} {ψ : Gv v a → A}

theorem psi_inv (hψ : ChI I ψ) {x} (hx : x ∈ I) : ψ x⁻¹ * ψ x = 1 := by
  rw [← hψ.2 _ (I.inv_mem hx) _ hx, inv_mul_cancel, hψ.1]

theorem term_eq (hψ : ChI I ψ) {t} (ht : ChT I ψ t) {m} (hm : m ∈ Iso ρ I ψ)
    (y z : I) (h : y⁻¹ * z ∈ cap I I t) :
    ψ (z : Gv v a)⁻¹ • ρ (z * t) m = ψ (y : Gv v a)⁻¹ • ρ (y * t) m := by
  set k : I := y⁻¹ * z with hkdef
  have hz : z = y * k := by simp [k]
  have hk := (mem_cap).1 h
  have e1 : ρ (z * t) m = ψ (t⁻¹ * k * t) • ρ (y * t) m := by
    have : ((z : I) : Gv v a) * t = (y * t) * (t⁻¹ * k * t) := by rw [hz]; simp [mul_assoc]
    rw [this, map_mul, Module.End.mul_apply, (mem_Iso ρ).1 hm _ hk, map_smul]
  rw [e1, ht _ k.2 hk, smul_smul]
  congr 1
  rw [hz]; simp only [Subgroup.coe_mul, mul_inv_rev]
  rw [hψ.2 _ (I.inv_mem k.2) _ (I.inv_mem y.2)]
  linear_combination (ψ (y : Gv v a)⁻¹) * psi_inv hψ k.2

theorem fin_of_reps {t} {X : Finset (Gv v a)} (hX : Reps I t X) : Finite (I ⧸ cap I I t) := by
  refine Finite.of_surjective (fun x : X => (QuotientGroup.mk (⟨x, hX.1 x x.2⟩ : I) : I ⧸ cap I I t)) ?_
  intro c
  induction c using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 u u.2
  exact ⟨⟨x, hxX⟩, QuotientGroup.eq.2 (mem_cap.2 (by simpa using hx))⟩

theorem heckeOp_eq_sum_reps (hψ : ChI I ψ) {t} (ht : ChT I ψ t) {X : Finset (Gv v a)} (hX : Reps I t X) {m}
    (hm : m ∈ Iso ρ I ψ) : hkR ρ I I ψ t m = ∑ x ∈ X, ψ x⁻¹ • ρ (x * t) m := by
  have := fin_of_reps hX
  haveI := Fintype.ofFinite (I ⧸ cap I I t)
  rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  symm
  refine Finset.sum_bij (fun x hx => (QuotientGroup.mk (⟨x, hX.1 x hx⟩ : I) : I ⧸ cap I I t))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x1 h1 x2 h2 e
    have e' := mem_cap.1 (QuotientGroup.eq.1 e)
    obtain ⟨y, -, hy⟩ := hX.2 x2 (hX.1 x2 h2)
    have a1 := hy x1 ⟨h1, by simpa [mul_assoc] using e'⟩
    have a2 := hy x2 ⟨h2, by simp⟩
    rw [a1, a2]
  · intro c _
    induction c using QuotientGroup.induction_on with | H u => ?_
    obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 u u.2
    exact ⟨x, hxX, QuotientGroup.eq.2 (mem_cap.2 (by simpa using hx))⟩
  · intro x hx
    rw [LinearMap.smul_apply]
    have := term_eq ρ hψ ht hm ⟨x, hX.1 x hx⟩ (Quotient.out (QuotientGroup.mk (⟨x, hX.1 x hx⟩ : I) : I ⧸ cap I I t))
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)
    simpa using this.symm

theorem heckeOp_mem_isotypic (hψ : ChI I ψ) {t} (ht : ChT I ψ t) {X : Finset (Gv v a)} (hX : Reps I t X) {m}
    (hm : m ∈ Iso ρ I ψ) : hkR ρ I I ψ t m ∈ Iso ρ I ψ := by
  have := fin_of_reps hX
  haveI := Fintype.ofFinite (I ⧸ cap I I t)
  let F : I → M := fun y => ψ (y : Gv v a)⁻¹ • ρ (y * t) m
  have hF : ∀ y z : I, (QuotientGroup.mk y : I ⧸ cap I I t) = QuotientGroup.mk z → F z = F y :=
    fun y z e => term_eq ρ hψ ht hm y z (QuotientGroup.eq.1 e)
  have hS : hkR ρ I I ψ t m = ∑ c : I ⧸ cap I I t, F c.out := by
    rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by simp [F]
  rw [mem_Iso]; intro u hu
  rw [hS, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : I)) _ _ fun c => ?_
  have e1 : F ((MulAction.toPerm (⟨u, hu⟩ : I) c).out) = F (⟨u, hu⟩ * c.out) := by
    apply hF
    rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e1]
  have e3 : ρ u (ρ (c.out * t) m) = ρ (u * c.out * t) m := by
    rw [mul_assoc u, map_mul ρ u, Module.End.mul_apply]
  simp only [F, map_smul, smul_smul, Subgroup.coe_mul, mul_inv_rev, e3]
  congr 1
  rw [hψ.2 _ (I.inv_mem c.out.2) _ (I.inv_mem hu)]
  linear_combination (-ψ ((c.out : I) : Gv v a)⁻¹) * psi_inv hψ hu

theorem heckeOp_heckeOp_eq_heckeOp_mul (hψ : ChI I ψ) {N : Subgroup (Gv v a)} (hNI : N ≤ I) (hψN : ∀ n ∈ N, ψ n = 1)
    {t1 t2 : Gv v a} (ht1 : ChT I ψ t1) (ht2 : ChT I ψ t2) (ht12 : ChT I ψ (t1 * t2))
    (hc1 : ∀ n ∈ N, t1 * n * t1⁻¹ ∈ N) (hc2 : ∀ n ∈ N, t2 * n * t2⁻¹ ∈ N)
    (h3 : ∀ n ∈ N, (t1 * t2)⁻¹ * n * (t1 * t2) ∈ I → (t1 * t2)⁻¹ * n * (t1 * t2) ∈ N)
    {X1 X2 : Finset (Gv v a)} (hX1 : Reps I t1 X1) (hX2 : Reps I t2 X2)
    (hN1 : ∀ x ∈ X1, x ∈ N) (hN2 : ∀ x ∈ X2, x ∈ N) {m} (hm : m ∈ Iso ρ I ψ) :
    hkR ρ I I ψ t1 (hkR ρ I I ψ t2 m) = hkR ρ I I ψ (t1 * t2) m := by
  let f : Gv v a × Gv v a → Gv v a := fun p => p.1 * t1 * p.2 * t1⁻¹
  have fN : ∀ p ∈ X1 ×ˢ X2, f p ∈ N := fun p hp => by
    rw [Finset.mem_product] at hp
    have := N.mul_mem (hN1 _ hp.1) (hc1 _ (hN2 _ hp.2))
    simpa [f, mul_assoc] using this
  have uq : ∀ p ∈ X1 ×ˢ X2, ∀ p' ∈ X1 ×ˢ X2,
      (t1 * t2)⁻¹ * ((f p)⁻¹ * f p') * (t1 * t2) ∈ I → p = p' := by
    intro p hp p' hp' h
    have hp1 := Finset.mem_product.1 hp
    have hp2 := Finset.mem_product.1 hp'
    have hq := h3 _ (N.mul_mem (N.inv_mem (fN p hp)) (fN p' hp')) h
    have hw : t1⁻¹ * (p.1⁻¹ * p'.1) * t1 ∈ N := by
      have e : t1⁻¹ * (p.1⁻¹ * p'.1) * t1 =
          p.2 * (t2 * ((t1 * t2)⁻¹ * ((f p)⁻¹ * f p') * (t1 * t2)) * t2⁻¹) * p'.2⁻¹ := by
        simp only [f]; group
      rw [e]; exact N.mul_mem (N.mul_mem (hN2 _ hp1.2) (hc2 _ hq)) (N.inv_mem (hN2 _ hp2.2))
    obtain ⟨y, -, hy⟩ := hX1.2 p'.1 (hX1.1 _ hp2.1)
    have e1 : p.1 = p'.1 := (hy _ ⟨hp1.1, hNI hw⟩).trans (hy _ ⟨hp2.1, by simp⟩).symm
    have hw2 : t2⁻¹ * (p.2⁻¹ * p'.2) * t2 ∈ N := by
      have e : t2⁻¹ * (p.2⁻¹ * p'.2) * t2 = (t1 * t2)⁻¹ * ((f p)⁻¹ * f p') * (t1 * t2) := by
        simp only [f]; rw [e1]; group
      rw [e]; exact hq
    obtain ⟨y2, -, hy2⟩ := hX2.2 p'.2 (hX2.1 _ hp2.2)
    have e2 : p.2 = p'.2 := (hy2 _ ⟨hp1.2, hNI hw2⟩).trans (hy2 _ ⟨hp2.2, by simp⟩).symm
    exact Prod.ext e1 e2
  have hX : Reps I (t1 * t2) ((X1 ×ˢ X2).image f) := by
    refine ⟨fun z hz => ?_, fun u hu => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz; exact hNI (fN p hp)
    · obtain ⟨x, ⟨hx, hxu⟩, -⟩ := hX1.2 u hu
      obtain ⟨y, ⟨hy, hyu⟩, -⟩ := hX2.2 _ hxu
      have hxy : (x, y) ∈ X1 ×ˢ X2 := Finset.mem_product.2 ⟨hx, hy⟩
      have hxyu : (t1 * t2)⁻¹ * ((f (x, y))⁻¹ * u) * (t1 * t2) ∈ I := by
        have e : (t1 * t2)⁻¹ * ((f (x, y))⁻¹ * u) * (t1 * t2) =
            t2⁻¹ * (y⁻¹ * (t1⁻¹ * (x⁻¹ * u) * t1)) * t2 := by
          simp only [f]; group
        rw [e]; exact hyu
      refine ⟨f (x, y), ⟨Finset.mem_image_of_mem _ hxy, hxyu⟩, ?_⟩
      rintro z ⟨hz, hzu⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      refine congrArg f (uq p hp (x, y) hxy ?_)
      have e : (t1 * t2)⁻¹ * ((f p)⁻¹ * f (x, y)) * (t1 * t2) =
          ((t1 * t2)⁻¹ * ((f p)⁻¹ * u) * (t1 * t2)) *
            ((t1 * t2)⁻¹ * ((f (x, y))⁻¹ * u) * (t1 * t2))⁻¹ := by group
      rw [e]; exact I.mul_mem hzu (I.inv_mem hxyu)
  have hm2 := heckeOp_mem_isotypic ρ hψ ht2 hX2 hm
  rw [heckeOp_eq_sum_reps ρ hψ ht1 hX1 hm2, heckeOp_eq_sum_reps ρ hψ ht12 hX hm]
  rw [Finset.sum_image (by intro p hp p' hp' e; exact uq p hp p' hp' (by rw [e]; simp)),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [heckeOp_eq_sum_reps ρ hψ ht2 hX2 hm, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h1 : ψ x⁻¹ = 1 := hψN _ (N.inv_mem (hN1 x hx))
  have h2 : ψ y⁻¹ = 1 := hψN _ (N.inv_mem (hN2 y hy))
  have h4 : ψ (f (x, y))⁻¹ = 1 := hψN _ (N.inv_mem (fN (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)))
  simp only [h1, h2, h4, one_smul]
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2; simp only [f]; group
end IwahoriCharacters
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace IntegralUnitriangular₂
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

def IsIntegralUnitriangular (g : Matrix (Fin a) (Fin a) (Fv v)) : Prop :=
  (∀ i j, j < i → g i j = 0) ∧ (∀ i, g i i = 1) ∧ ∀ i j, Valued.v (g i j) ≤ 1

theorem isIntegralUnitriangular_one : IsIntegralUnitriangular (1 : Matrix (Fin a) (Fin a) (Fv v)) := by
  refine ⟨fun i j h => Matrix.one_apply_ne h.ne', fun i => Matrix.one_apply_eq i, fun i j => ?_⟩
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem isIntegralUnitriangular_mul {g h : Matrix (Fin a) (Fin a) (Fv v)} (hg : IsIntegralUnitriangular g) (hh : IsIntegralUnitriangular h) : IsIntegralUnitriangular (g * h) := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [hg.1 i k hk, zero_mul]
    · rw [hh.1 k j (lt_of_lt_of_le hij hk), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hg.2.1, hh.2.1, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hg.1 i k hk, zero_mul]
      · rw [hh.1 k i hk, mul_zero]
    · simp
  · rw [Matrix.mul_apply]; refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]; exact mul_le_one' (hg.2.2 i k) (hh.2.2 k j)

def IntegralUnitriangularGroup : Subgroup (Gv v a) where
  carrier := {g | IsIntegralUnitriangular g.val ∧ IsIntegralUnitriangular (g⁻¹).val}
  one_mem' := ⟨isIntegralUnitriangular_one, by simpa using isIntegralUnitriangular_one⟩
  mul_mem' := fun {g h} hg hh => ⟨by simpa using isIntegralUnitriangular_mul hg.1 hh.1,
    by simpa [mul_inv_rev] using isIntegralUnitriangular_mul hh.2 hg.2⟩
  inv_mem' := fun {g} hg => ⟨hg.2, by simpa using hg.1⟩

theorem mem_Nn {g : Gv v a} : g ∈ IntegralUnitriangularGroup ↔ IsIntegralUnitriangular g.val ∧ IsIntegralUnitriangular (g⁻¹).val := Iff.rfl

theorem conj_val (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) (g : Gv v a) (i j : Fin a) :
    ((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n).val i j = ((ϖ ^ (n j - n i) : (Fv v)ˣ) : Fv v) * g.val i j := by
  have h1 : ((uniformiserDiagonal₂ ϖ n)⁻¹).val = Matrix.diagonal fun i => ((ϖ ^ (-n i) : (Fv v)ˣ) : Fv v) := rfl
  have h2 : (uniformiserDiagonal₂ ϖ n).val = Matrix.diagonal fun i => ((ϖ ^ n i : (Fv v)ˣ) : Fv v) := rfl
  simp only [Units.val_mul, h1, h2, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [sub_eq_neg_add, zpow_add, Units.val_mul]; ring

theorem dia_neg_inv_eq_dia (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) : (uniformiserDiagonal₂ ϖ (-n))⁻¹ = uniformiserDiagonal₂ ϖ n :=
  Units.ext (by show Matrix.diagonal _ = Matrix.diagonal _; simp)

theorem dia_add_eq_mul (ϖ : (Fv v)ˣ) (n n' : Fin a → ℤ) : uniformiserDiagonal₂ ϖ (n + n') = uniformiserDiagonal₂ ϖ n * uniformiserDiagonal₂ ϖ n' :=
  Units.ext (by show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
                simp [Matrix.diagonal_mul_diagonal, zpow_add])

theorem v_zpow_le {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {k : ℤ} (hk : 0 ≤ k) :
    Valued.v ((ϖ ^ k : (Fv v)ˣ) : Fv v) ≤ 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  refine pow_le_one' ?_ _
  rw [hϖ, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)

def RowAdditionMatrix (j : Fin a) (c : Fin a → Fv v) : Matrix (Fin a) (Fin a) (Fv v) :=
  1 + Matrix.of fun r s => if s = j ∧ r < j then c r else 0

theorem columnElementary_mul_apply (j : Fin a) (c : Fin a → Fv v) (y : Matrix (Fin a) (Fin a) (Fv v)) (r s : Fin a) :
    (RowAdditionMatrix j c * y) r s = y r s + if r < j then c r * y j s else 0 := by
  rw [RowAdditionMatrix, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  rw [Finset.sum_eq_single j]
  · by_cases h : r < j <;> simp [h]
  · intro k _ hk; simp [hk]
  · simp

theorem Ec_mul_Ec_neg (j : Fin a) (c : Fin a → Fv v) : RowAdditionMatrix j c * RowAdditionMatrix j (-c) = 1 := by
  ext r s; rw [columnElementary_mul_apply]
  by_cases hr : r < j <;> by_cases hs : s = j
  · subst hs; simp [RowAdditionMatrix, hr, Matrix.one_apply, hr.ne]
  · simp [RowAdditionMatrix, hr, hs, Matrix.one_apply, Ne.symm hs]
  · subst hs; simp [RowAdditionMatrix, hr, Matrix.one_apply]
  · simp [RowAdditionMatrix, hr, hs, Matrix.one_apply]

theorem UT_Ec_of_valued_le_one (j : Fin a) {c : Fin a → Fv v} (hc : ∀ r, Valued.v (c r) ≤ 1) : IsIntegralUnitriangular (RowAdditionMatrix j c) := by
  refine ⟨fun i k h => ?_, fun i => ?_, fun i k => ?_⟩
  · simp only [RowAdditionMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_ne h.ne', zero_add]
    rw [if_neg]; rintro ⟨hk, hi⟩; exact lt_asymm h (hk ▸ hi)
  · simp only [RowAdditionMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [if_neg, add_zero]; rintro ⟨hk, hi⟩; exact lt_irrefl _ (hk ▸ hi)
  · simp only [RowAdditionMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1 ▸ h2.2) (lt_irrefl _ ∘ fun h => h2.1 ▸ h)
    · simp
    · simpa using hc i
    · simp

def ElementaryUnit (j : Fin a) (c : Fin a → Fv v) : Gv v a :=
  ⟨RowAdditionMatrix j c, RowAdditionMatrix j (-c), Ec_mul_Ec_neg j c, by simpa using Ec_mul_Ec_neg j (-c)⟩

theorem Eg_mem_Nn_of_valued_le_one (j : Fin a) {c : Fin a → Fv v} (hc : ∀ r, Valued.v (c r) ≤ 1) : ElementaryUnit j c ∈ IntegralUnitriangularGroup :=
  ⟨UT_Ec_of_valued_le_one j hc, UT_Ec_of_valued_le_one j fun r => by simpa using hc r⟩

theorem val_Eg_eq_Ec (j : Fin a) (c : Fin a → Fv v) : (ElementaryUnit j c).val = RowAdditionMatrix j c := rfl
end IntegralUnitriangular₂
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace DoubleCosetRepresentatives₅
open IwahoriCharacters IntegralUnitriangular₂
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem reps_exist {I N : Subgroup (Gv v a)} (hNI : N ≤ I) {t : Gv v a} (hfin : Finite (I ⧸ cap I I t))
    (hfac : ∀ u ∈ I, ∃ x ∈ N, t⁻¹ * (x⁻¹ * u) * t ∈ I) :
    ∃ X : Finset (Gv v a), Reps I t X ∧ ∀ x ∈ X, x ∈ N := by
  haveI := Fintype.ofFinite (I ⧸ cap I I t)
  choose nf hnN hnI using fun c : I ⧸ cap I I t => hfac _ c.out.2
  have hout : ∀ (c : I ⧸ cap I I t) (u : Gv v a) (hu : u ∈ I), c = QuotientGroup.mk ⟨u, hu⟩ →
      t⁻¹ * ((c.out : Gv v a)⁻¹ * u) * t ∈ I := by
    intro c u hu hc
    have h := QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans hc)
    have := mem_cap.1 h
    simpa [mul_assoc] using this
  refine ⟨Finset.univ.image nf, ⟨fun x hx => ?_, fun u hu => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hNI (hnN c)
  · obtain ⟨c, hc⟩ : ∃ c : I ⧸ cap I I t, c = QuotientGroup.mk ⟨u, hu⟩ := ⟨_, rfl⟩
    refine ⟨nf c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
    · have e : t⁻¹ * ((nf c)⁻¹ * u) * t =
          (t⁻¹ * ((nf c)⁻¹ * c.out) * t) * (t⁻¹ * ((c.out : Gv v a)⁻¹ * u) * t) := by group
      rw [e]; exact I.mul_mem (hnI c) (hout c u hu hc)
    · rintro x ⟨hx, hxu⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hx
      have : c' = c := by
        rw [hc, ← QuotientGroup.out_eq' c']
        refine QuotientGroup.eq.2 (mem_cap.2 ?_)
        have e : t⁻¹ * ((c'.out : Gv v a)⁻¹ * u) * t =
            (t⁻¹ * ((nf c')⁻¹ * c'.out) * t)⁻¹ * (t⁻¹ * ((nf c')⁻¹ * u) * t) := by group
        have h := I.mul_mem (I.inv_mem (hnI c')) hxu
        rw [← e] at h
        simpa [mul_assoc] using h
      rw [this]
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hnN c

theorem conj_le {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (n : Fin a → ℤ) (g : Gv v a) (i j : Fin a)
    (hij : n i ≤ n j) (hg : Valued.v (g.val i j) ≤ 1) :
    Valued.v (((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n).val i j) ≤ 1 := by
  rw [conj_val, map_mul]; exact mul_le_one' (v_zpow_le hϖ (by omega)) hg

theorem conj_lt {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (n : Fin a → ℤ) (g : Gv v a) (i j : Fin a)
    (hij : n i ≤ n j) (hg : Valued.v (g.val i j) < 1) :
    Valued.v (((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n).val i j) < 1 := by
  rw [conj_val, map_mul]
  exact (mul_le_mul_left (v_zpow_le hϖ (by omega)) _).trans_lt (by rwa [one_mul])

theorem unitriangular_conj_uniformiserDiagonal (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) {g : Gv v a} (hg : IsIntegralUnitriangular g.val)
    (hv : ∀ i j, Valued.v (((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n).val i j) ≤ 1) :
    IsIntegralUnitriangular ((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n).val :=
  ⟨fun i j hij => by rw [conj_val, hg.1 i j hij, mul_zero],
   fun i => by rw [conj_val, hg.2.1 i, sub_self, zpow_zero, Units.val_one, one_mul], hv⟩

theorem conj_mem_unitriangular_of_antitone {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {n : Fin a → ℤ} (hn : Antitone n) {g : Gv v a}
    (hg : g ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a))) : uniformiserDiagonal₂ ϖ n * g * (uniformiserDiagonal₂ ϖ n)⁻¹ ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) := by
  have e0 := dia_neg_inv_eq_dia ϖ (-n)
  rw [neg_neg] at e0
  rw [e0, ← dia_neg_inv_eq_dia ϖ n]
  have ut : ∀ g' : Gv v a, IsIntegralUnitriangular g'.val → IsIntegralUnitriangular ((uniformiserDiagonal₂ ϖ (-n))⁻¹ * g' * uniformiserDiagonal₂ ϖ (-n)).val := fun g' hg' =>
    unitriangular_conj_uniformiserDiagonal ϖ (-n) hg' fun i j => by
      rcases lt_or_ge j i with h | h
      · rw [conj_val, hg'.1 i j h, mul_zero, map_zero]; exact zero_le
      · exact conj_le hϖ _ g' i j (by simp only [Pi.neg_apply, neg_le_neg_iff]; exact hn h) (hg'.2.2 i j)
  have e : ((uniformiserDiagonal₂ ϖ (-n))⁻¹ * g * uniformiserDiagonal₂ ϖ (-n))⁻¹ = (uniformiserDiagonal₂ ϖ (-n))⁻¹ * g⁻¹ * uniformiserDiagonal₂ ϖ (-n) := by group
  exact ⟨ut g hg.1, by rw [e]; exact ut g⁻¹ hg.2⟩

theorem det_sub_one {ι : Type} [Fintype ι] [DecidableEq ι] (hs : ∀ p q : ι, p = q) (f : ι → Fin a)
    {g : Matrix (Fin a) (Fin a) (Fv v)} (hg : ∀ i, g i i = 1) : (g.submatrix f f).det = 1 := by
  rw [show g.submatrix f f = 1 from Matrix.ext fun p q => by obtain rfl := hs p q; simp [hg]]
  exact Matrix.det_one

theorem blockChar_eq_one_of_unitriangular {A : Type} [CommRing A] {χ : Fin a → Fv v → A} (hχ : ∀ j, IsTameChar v (χ j))
    {g : Gv v a} (hg : IsIntegralUnitriangular g.val) : chB v (fun i => i.val) χ g = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  rw [blockDet, det_sub_one (fun p q => Subtype.ext (Fin.ext (p.2.trans q.2.symm))) _ hg.2.1]
  exact (hχ j).1

section
variable (hF : T.FinIdx)
include hF

theorem memIw {x : Gv v a} : x ∈ IwahoriSubgroup₃ v a ↔ (∀ i j, Valued.v (x.val i j) ≤ 1 ∧
    Valued.v ((x⁻¹).val i j) ≤ 1) ∧ ∀ i j : Fin a, j < i → Valued.v (x.val i j) < 1 := by
  rw [(hF K v a (fun i => i.val) (fun i => i.val) 1).2.1 x]
  simp only [Fin.val_fin_lt]

theorem Nn_le : (IntegralUnitriangularGroup : Subgroup (Gv v a)) ≤ IwahoriSubgroup₃ v a := fun g hg => by
  rw [memIw hF]
  refine ⟨fun i j => ⟨hg.1.2.2 i j, hg.2.2.2 i j⟩, fun i j h => ?_⟩
  rw [hg.1.1 i j h, map_zero]; exact zero_lt_one

theorem diag_unit {y : Gv v a} (hy : y ∈ IwahoriSubgroup₃ v a) (j : Fin a) : Valued.v (y.val j j) = 1 := by
  have hy' := (memIw hF).1 hy
  have hyi := (memIw hF).1 ((IwahoriSubgroup₃ v a).inv_mem hy)
  have h1 : ((y⁻¹).val * y.val) j j = 1 := by simp
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1
  have hs : Valued.v (∑ k ∈ Finset.univ.erase j, (y⁻¹).val j k * y.val k j) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    have hk' := Finset.ne_of_mem_erase hk
    rw [map_mul]
    rcases lt_or_gt_of_ne hk' with h | h
    · exact (mul_le_mul_right (hy'.1 k j).1 _).trans_lt (by rw [mul_one]; exact hyi.2 j k h)
    · exact (mul_le_mul_left (hy'.1 j k).2 _).trans_lt (by rw [one_mul]; exact hy'.2 k j h)
  have h2 : (y⁻¹).val j j * y.val j j = 1 - ∑ k ∈ Finset.univ.erase j, (y⁻¹).val j k * y.val k j := by
    rw [← h1]; ring
  have h3 := Valuation.map_one_sub_of_lt _ hs
  rw [← h2, map_mul] at h3
  refine le_antisymm (hy'.1 j j).1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h3.symm
    _ ≤ 1 * Valued.v (y.val j j) := mul_le_mul_left (hyi.1 j j).1 _
    _ = _ := one_mul _

theorem ul {u : Gv v a} (hu : u ∈ IwahoriSubgroup₃ v a) :
    ∃ x ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)), ∀ i j, i < j → (x⁻¹ * u).val i j = 0 := by
  have key : ∀ k : ℕ, ∃ x ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)),
      ∀ i j : Fin a, i < j → a ≤ j.val + k → (x⁻¹ * u).val i j = 0 := by
    intro k
    induction k with
    | zero => exact ⟨1, Subgroup.one_mem _, fun i j _ h => absurd h (by omega)⟩
    | succ k ih =>
      obtain ⟨x, hx, hk⟩ := ih
      by_cases hka : a ≤ k
      · exact ⟨x, hx, fun i j hij _ => hk i j hij (by omega)⟩
      · let j0 : Fin a := ⟨a - 1 - k, by omega⟩
        have hy : x⁻¹ * u ∈ IwahoriSubgroup₃ v a := (IwahoriSubgroup₃ v a).mul_mem ((IwahoriSubgroup₃ v a).inv_mem (Nn_le hF hx)) hu
        have hd := diag_unit hF hy j0
        have hd0 : (x⁻¹ * u).val j0 j0 ≠ 0 := fun h => by
          rw [h, map_zero] at hd; exact zero_ne_one hd
        let c : Fin a → Fv v := fun r => -((x⁻¹ * u).val r j0 / (x⁻¹ * u).val j0 j0)
        have hc : ∀ r, Valued.v (c r) ≤ 1 := fun r => by
          simp only [c, Valuation.map_neg, map_div₀, hd, div_one]
          exact (((memIw hF).1 hy).1 r j0).1
        refine ⟨x * (ElementaryUnit j0 c)⁻¹, Subgroup.mul_mem _ hx (Subgroup.inv_mem _ (Eg_mem_Nn_of_valued_le_one j0 hc)),
          fun i j hij hj => ?_⟩
        have e : (x * (ElementaryUnit j0 c)⁻¹)⁻¹ * u = ElementaryUnit j0 c * (x⁻¹ * u) := by group
        rw [e, Units.val_mul, val_Eg_eq_Ec, columnElementary_mul_apply]
        rcases eq_or_ne j j0 with rfl | hne
        · rw [if_pos hij]; simp only [c]; rw [neg_mul, div_mul_cancel₀ _ hd0, add_neg_cancel]
        · have hv : j.val ≠ a - 1 - k := fun h => hne (Fin.ext h)
          have hjj : j0 < j := by rw [Fin.lt_def]; show a - 1 - k < j.val; omega
          rw [hk i j hij (by omega)]
          split_ifs
          · rw [hk j0 j hjj (by omega), mul_zero, add_zero]
          · rw [add_zero]
  obtain ⟨x, hx, h⟩ := key a
  exact ⟨x, hx, fun i j hij => h i j hij (by omega)⟩

theorem lower_conj {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {n : Fin a → ℤ} (hn : Antitone n) {y : Gv v a}
    (hy : y ∈ IwahoriSubgroup₃ v a) (hl : ∀ i j, i < j → y.val i j = 0) : (uniformiserDiagonal₂ ϖ n)⁻¹ * y * uniformiserDiagonal₂ ϖ n ∈ IwahoriSubgroup₃ v a := by
  have hl' : ∀ i j, i < j → (y⁻¹).val i j = 0 := by
    have hb : Matrix.BlockTriangular y.val OrderDual.toDual := fun i j h => hl i j h
    have := Matrix.blockTriangular_inv_of_blockTriangular hb
    intro i j h; rw [Matrix.coe_units_inv]; exact this h
  have hy' := (memIw hF).1 hy
  have hyi := (memIw hF).1 ((IwahoriSubgroup₃ v a).inv_mem hy)
  have gen : ∀ g : Gv v a, (∀ i j, i < j → g.val i j = 0) → (∀ i j, Valued.v (g.val i j) ≤ 1) →
      ∀ i j, Valued.v (((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n).val i j) ≤ 1 := by
    intro g hg hg1 i j
    rcases lt_or_ge i j with h | h
    · rw [conj_val, hg i j h, mul_zero, map_zero]; exact zero_le
    · exact conj_le hϖ n g i j (hn h) (hg1 i j)
  rw [memIw hF]
  refine ⟨fun i j => ⟨gen y hl (fun i j => (hy'.1 i j).1) i j, ?_⟩, fun i j h => ?_⟩
  · have e : ((uniformiserDiagonal₂ ϖ n)⁻¹ * y * uniformiserDiagonal₂ ϖ n)⁻¹ = (uniformiserDiagonal₂ ϖ n)⁻¹ * y⁻¹ * uniformiserDiagonal₂ ϖ n := by group
    rw [e]; exact gen y⁻¹ hl' (fun i j => (hyi.1 i j).1) i j
  · exact conj_lt hϖ n y i j (hn h.le) (hy'.2 i j h)

theorem conj_Nn (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) {g : Gv v a} (hg : g ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)))
    (h : (uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n ∈ IwahoriSubgroup₃ v a) :
    (uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) := by
  have hh := (memIw hF).1 h
  have e : ((uniformiserDiagonal₂ ϖ n)⁻¹ * g * uniformiserDiagonal₂ ϖ n)⁻¹ = (uniformiserDiagonal₂ ϖ n)⁻¹ * g⁻¹ * uniformiserDiagonal₂ ϖ n := by group
  refine ⟨unitriangular_conj_uniformiserDiagonal ϖ n hg.1 fun i j => (hh.1 i j).1, ?_⟩
  rw [e]; exact unitriangular_conj_uniformiserDiagonal ϖ n hg.2 fun i j => by rw [← e]; exact (hh.1 i j).2

theorem reps_N {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {n : Fin a → ℤ} (hn : Antitone n) :
    ∃ X : Finset (Gv v a), Reps (IwahoriSubgroup₃ v a) (uniformiserDiagonal₂ ϖ n) X ∧ ∀ x ∈ X, x ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) :=
  reps_exist (Nn_le hF) (hF K v a (fun i => i.val) (fun i => i.val) (uniformiserDiagonal₂ ϖ n)).1 fun u hu => by
    obtain ⟨x, hx, hl⟩ := ul hF hu
    exact ⟨x, hx, lower_conj hF hϖ hn ((IwahoriSubgroup₃ v a).mul_mem ((IwahoriSubgroup₃ v a).inv_mem (Nn_le hF hx)) hu) hl⟩
end
end DoubleCosetRepresentatives₅
end
end TameTaylorWilesSystems
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems.IdempotentFactorisation
variable {Γ : Type} [Group Γ] {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def InDoubleCoset (Δ U : Subgroup Γ) (y x : Γ) : Prop := ∃ p : Γ × Γ, p.1 ∈ Δ ∧ p.2 ∈ U ∧ x = p.1 * y * p.2
def uu (Δ U : Subgroup Γ) (y x : Γ) : Γ := if h : InDoubleCoset Δ U y x then (Classical.choose h).2 else 1
def Fv (Δ U : Subgroup Γ) (σ : Γ → Matrix ι ι R) (y : Γ) (v : ι → R) : Γ → ι → R :=
  fun x => if InDoubleCoset Δ U y x then σ (uu Δ U y x)⁻¹ *ᵥ v else 0
def Inv (Δ U : Subgroup Γ) (σ : Γ → Matrix ι ι R) (y : Γ) (v : ι → R) : Prop :=
  ∀ s ∈ U, y * s * y⁻¹ ∈ Δ → σ s *ᵥ v = v

variable {Δ U : Subgroup Γ} {σ : Γ → Matrix ι ι R}

lemma InDoubleCoset.mk {y δ u : Γ} (hδ : δ ∈ Δ) (hu : u ∈ U) : InDoubleCoset Δ U y (δ * y * u) := ⟨(δ, u), hδ, hu, rfl⟩

lemma InDoubleCoset.left {y x δ : Γ} (hδ : δ ∈ Δ) : InDoubleCoset Δ U y (δ * x) ↔ InDoubleCoset Δ U y x := by
  constructor
  · rintro ⟨⟨δ', u⟩, h1, h2, e⟩
    exact ⟨(δ⁻¹ * δ', u), Δ.mul_mem (Δ.inv_mem hδ) h1, h2, by simp only; rw [mul_assoc, mul_assoc, ← mul_assoc δ', ← e]; group⟩
  · rintro ⟨⟨δ', u⟩, h1, h2, rfl⟩
    exact ⟨(δ * δ', u), Δ.mul_mem hδ h1, h2, by simp only; group⟩

lemma InDoubleCoset.right {y x u : Γ} (hu : u ∈ U) : InDoubleCoset Δ U y (x * u) ↔ InDoubleCoset Δ U y x := by
  constructor
  · rintro ⟨⟨δ, u'⟩, h1, h2, e⟩
    exact ⟨(δ, u' * u⁻¹), h1, U.mul_mem h2 (U.inv_mem hu), by simp only; rw [← mul_assoc, ← e]; group⟩
  · rintro ⟨⟨δ, u'⟩, h1, h2, rfl⟩
    exact ⟨(δ, u' * u), h1, U.mul_mem h2 hu, by simp only; group⟩

lemma doubleCosetForm_apply_mul (hσ : RepOn U σ) {y : Γ} {v : ι → R} (hv : Inv Δ U σ y v) {δ u : Γ} (hδ : δ ∈ Δ)
    (hu : u ∈ U) : Fv Δ U σ y v (δ * y * u) = σ u⁻¹ *ᵥ v := by
  have h : InDoubleCoset Δ U y (δ * y * u) := InDoubleCoset.mk hδ hu
  simp only [Fv, if_pos h, uu, dif_pos h]
  obtain ⟨h1, h2, e⟩ := Classical.choose_spec h
  set δ' := (Classical.choose h).1
  set u' := (Classical.choose h).2
  have e2 : δ' = δ * y * u * u'⁻¹ * y⁻¹ := by rw [e]; group
  have hs : y * (u * u'⁻¹) * y⁻¹ ∈ Δ := by
    rw [show y * (u * u'⁻¹) * y⁻¹ = δ⁻¹ * δ' by rw [e2]; group]
    exact Δ.mul_mem (Δ.inv_mem hδ) h1
  have hsU : u * u'⁻¹ ∈ U := U.mul_mem hu (U.inv_mem h2)
  rw [show u'⁻¹ = u⁻¹ * (u * u'⁻¹) by group, hσ.2 _ (U.inv_mem hu) _ hsU, ← Matrix.mulVec_mulVec,
    hv _ hsU hs]

lemma Fv_eq_zero_of_not_Dc {y x : Γ} {v : ι → R} (h : ¬ InDoubleCoset Δ U y x) : Fv Δ U σ y v x = 0 := by
  simp [Fv, h]

lemma Fv_apply_self_of_inv (hσ : RepOn U σ) {y : Γ} {v : ι → R} (hv : Inv Δ U σ y v) : Fv Δ U σ y v y = v := by
  have := doubleCosetForm_apply_mul hσ hv Δ.one_mem U.one_mem (y := y)
  rwa [one_mul, mul_one, inv_one, hσ.1, Matrix.one_mulVec] at this

lemma Fv_mem_Fm_of_inv (hσ : RepOn U σ) {y : Γ} {v : ι → R} (hv : Inv Δ U σ y v) : Fv Δ U σ y v ∈ AlgebraicForms₃ Δ U σ := by
  refine ⟨fun δ₀ hδ₀ x => ?_, fun u₀ hu₀ x => ?_⟩
  · by_cases h : InDoubleCoset Δ U y x
    · obtain ⟨⟨δ, u⟩, hδ, hu, rfl⟩ := h
      simp only
      rw [show δ₀ * (δ * y * u) = (δ₀ * δ) * y * u by group, doubleCosetForm_apply_mul hσ hv (Δ.mul_mem hδ₀ hδ) hu,
        doubleCosetForm_apply_mul hσ hv hδ hu]
    · rw [Fv_eq_zero_of_not_Dc h, Fv_eq_zero_of_not_Dc (mt (InDoubleCoset.left hδ₀).1 h)]
  · by_cases h : InDoubleCoset Δ U y x
    · obtain ⟨⟨δ, u⟩, hδ, hu, rfl⟩ := h
      simp only
      rw [show δ * y * u * u₀ = δ * y * (u * u₀) by group, doubleCosetForm_apply_mul hσ hv hδ (U.mul_mem hu hu₀),
        doubleCosetForm_apply_mul hσ hv hδ hu, Matrix.mulVec_mulVec, ← hσ.2 _ hu₀ _ (U.inv_mem (U.mul_mem hu hu₀))]
      congr 2; group
    · rw [Fv_eq_zero_of_not_Dc h, Fv_eq_zero_of_not_Dc (mt (InDoubleCoset.right hu₀).1 h), Matrix.mulVec_zero]

lemma doubleCosetForm_add {y : Γ} (v w : ι → R) : Fv Δ U σ y (v + w) = Fv Δ U σ y v + Fv Δ U σ y w := by
  funext x; by_cases h : InDoubleCoset Δ U y x <;> simp [Fv, h, Matrix.mulVec_add]

lemma Fv_smul_eq_smul_Fv {y : Γ} (c : R) (v : ι → R) : Fv Δ U σ y (c • v) = c • Fv Δ U σ y v := by
  funext x; by_cases h : InDoubleCoset Δ U y x <;> simp [Fv, h, Matrix.mulVec_smul]

lemma doubleCosetForm_sum_smul {y : Γ} {κ : Type} (s : Finset κ) (c : κ → R) (w : κ → ι → R) :
    Fv Δ U σ y (∑ l ∈ s, c l • w l) = ∑ l ∈ s, c l • Fv Δ U σ y (w l) := by
  induction s using Finset.induction_on with
  | empty => funext x; by_cases h : InDoubleCoset Δ U y x <;> simp [Fv, h]
  | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, doubleCosetForm_add, Fv_smul_eq_smul_Fv, ih]

lemma doubleCosetForm_pushforward {A' : Type} [CommRing A'] (φ : R →+* A') {y : Γ} (v : ι → R) :
    pf φ (Fv Δ U σ y v) = Fv Δ U (fun g => (σ g).map φ) y (φ ∘ v) := by
  funext x i
  by_cases h : InDoubleCoset Δ U y x
  · simp only [pf, Fv, if_pos h]; exact RingHom.map_mulVec φ _ _ i
  · simp [pf, Fv, h]
end TameTaylorWilesSystems.IdempotentFactorisation
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems.IdempotentFactorisation
variable {Γ : Type} [Group Γ] {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Δ U : Subgroup Γ} {σ : Γ → Matrix ι ι R}

def Reps (Δ U : Subgroup Γ) (Y : Finset Γ) : Prop :=
  (∀ x, ∃ δ ∈ Δ, ∃ y ∈ Y, ∃ u ∈ U, x = δ * y * u) ∧ ∀ y ∈ Y, ∀ y' ∈ Y, InDoubleCoset Δ U y y' → y = y'

lemma val_inv {f : Γ → ι → R} (hf : f ∈ AlgebraicForms₃ Δ U σ) (y : Γ) : Inv Δ U σ y (f y) := by
  intro s hs hd
  have := hf.2 s hs y
  rwa [show y * s = (y * s * y⁻¹) * y by group, hf.1 _ hd] at this

lemma val_eq (hσ : RepOn U σ) {f : Γ → ι → R} (hf : f ∈ AlgebraicForms₃ Δ U σ) {y δ u : Γ} (hδ : δ ∈ Δ)
    (hu : u ∈ U) : f (δ * y * u) = σ u⁻¹ *ᵥ f y := by
  rw [mul_assoc, hf.1 δ hδ, ← hf.2 u hu y, Matrix.mulVec_mulVec, ← hσ.2 _ (U.inv_mem hu) _ hu,
    inv_mul_cancel, hσ.1, Matrix.one_mulVec]

lemma recon (hσ : RepOn U σ) {Y : Finset Γ} (hY : Reps Δ U Y) {f : Γ → ι → R} (hf : f ∈ AlgebraicForms₃ Δ U σ) :
    f = ∑ y ∈ Y, Fv Δ U σ y (f y) := by
  funext x
  obtain ⟨δ, hδ, y₀, hy0, u, hu, rfl⟩ := hY.1 x
  rw [Finset.sum_apply, Finset.sum_eq_single y₀ (fun y hy hne => Fv_eq_zero_of_not_Dc fun h =>
    hne (hY.2 y hy y₀ hy0 ((InDoubleCoset.left hδ).1 ((InDoubleCoset.right hu).1 h)))) (fun h => absurd hy0 h),
    doubleCosetForm_apply_mul hσ (val_inv hf y₀) hδ hu, val_eq hσ hf hδ hu]

theorem gen (hσ : RepOn U σ) {Y : Finset Γ} (hY : Reps Δ U Y) (r : Γ → ℕ)
    (W : ∀ y, Matrix ι (Fin (r y)) R) (L : ∀ y, Matrix (Fin (r y)) ι R) (hLW : ∀ y, L y * W y = 1)
    (hW : ∀ y, ∀ s ∈ U, y * s * y⁻¹ ∈ Δ → σ s * W y = W y)
    (hP : ∀ y v, Inv Δ U σ y v → W y *ᵥ (L y *ᵥ v) = v) :
    LinearIndependent R (fun p : (Σ y : Y, Fin (r y)) => Fv Δ U σ p.1 (fun i => W p.1 i p.2)) ∧
      Submodule.span R (Set.range fun p : (Σ y : Y, Fin (r y)) => Fv Δ U σ p.1 (fun i => W p.1 i p.2))
        = AlgebraicForms₃ Δ U σ := by
  have hcol : ∀ y l, Inv Δ U σ y (fun i => W y i l) := by
    intro y l s hs hd; funext i
    have := congrFun (congrFun (hW y s hs hd) i) l
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hexp : ∀ y (c : Fin (r y) → R), W y *ᵥ c = ∑ l, c l • (fun i => W y i l) := by
    intro y c; funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    rintro g hg ⟨⟨y₀, hy0⟩, l₀⟩
    have h1 := congrFun hg y₀
    rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single (⟨y₀, hy0⟩ : Y)] at h1
    · simp only [Pi.smul_apply, Fv_apply_self_of_inv hσ (hcol _ _)] at h1
      have h2 : W y₀ *ᵥ (fun l => g ⟨⟨y₀, hy0⟩, l⟩) = 0 := by
        rw [hexp]; funext i; simpa [Finset.sum_apply] using congrFun h1 i
      have h3 := congrArg (fun v => L y₀ *ᵥ v) h2
      simp only [Matrix.mulVec_mulVec, hLW, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
      exact congrFun h3 l₀
    · intro y _ hne
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Pi.smul_apply, Fv_eq_zero_of_not_Dc, smul_zero]
      exact fun h => hne (Subtype.ext (hY.2 _ y.2 _ hy0 h))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Fv_mem_Fm_of_inv hσ (hcol _ _)
  · intro f hf
    rw [recon hσ hY hf, ← Finset.sum_attach]
    refine Submodule.sum_mem _ fun y _ => ?_
    rw [← hP y (f y) (val_inv hf y), hexp, doubleCosetForm_sum_smul]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, l⟩, rfl⟩)
end TameTaylorWilesSystems.IdempotentFactorisation
end
end
section

open scoped Matrix Classical
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section
variable {G : Type} [Group G] {H S : Subgroup G}

theorem fin_reindex [Finite (H ⧸ S.subgroupOf H)] {X : Type} [AddCommMonoid X] (F : G → X)
    (hF : ∀ x ∈ H, ∀ s ∈ S, F (x * s) = F x) (h : G) (hh : h ∈ H) :
    ∑ᶠ c : H ⧸ S.subgroupOf H, F (h * ((Quotient.out c : H) : G)) =
      ∑ᶠ c : H ⧸ S.subgroupOf H, F ((Quotient.out c : H) : G) := by
  conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm (⟨h, hh⟩ : H) : H ⧸ S.subgroupOf H ≃ _)]
  refine finsum_congr fun c => ?_
  have e : (QuotientGroup.mk ((⟨h, hh⟩ : H) * Quotient.out c) : H ⧸ S.subgroupOf H) =
      MulAction.toPerm (⟨h, hh⟩ : H) c := by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : S.subgroupOf H, Quotient.out (MulAction.toPerm (⟨h, hh⟩ : H) c : H ⧸ S.subgroupOf H) * s =
      (⟨h, hh⟩ : H) * Quotient.out c := by
    have := QuotientGroup.eq.1 ((QuotientGroup.out_eq' _).trans e.symm)
    exact ⟨⟨_, this⟩, by simp⟩
  have := congrArg (fun x : H => (x : G)) hs
  simp only [Subgroup.coe_mul] at this
  rw [← this]
  exact hF _ (Subtype.property _) ((s : H) : G) (Subgroup.mem_subgroupOf.1 s.2)

variable {k : Type} [Field k] {Y M : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup M] [Module k M]

def avC (ρ : Representation ℂ G Y) (H S : Subgroup G) (ψ : G → ℂ) (y : Y) : Y :=
  ((Nat.card (H ⧸ S.subgroupOf H) : ℂ)⁻¹) •
    ∑ᶠ c : H ⧸ S.subgroupOf H, (ψ ((Quotient.out c : H) : G))⁻¹ • ρ ((Quotient.out c : H) : G) y

theorem cosetAverage_eigenvector [Finite (H ⧸ S.subgroupOf H)] (ρ : Representation ℂ G Y) {ψ : G → ℂ}
    (hS : S ≤ H) (h1 : ψ 1 = 1) (hm : ∀ x ∈ H, ∀ y ∈ H, ψ (x * y) = ψ x * ψ y) (hψS : ∀ s ∈ S, ψ s = 1)
    {y : Y} (hy : ∀ s ∈ S, ρ s y = y) (h : G) (hh : h ∈ H) :
    ρ h (avC ρ H S ψ y) = ψ h • avC ρ H S ψ y := by
  have hne : ∀ x ∈ H, ψ x ≠ 0 := fun x hx e => by
    have := hm x hx x⁻¹ (inv_mem hx); rw [mul_inv_cancel, h1, e, zero_mul] at this; exact one_ne_zero this
  have fin : ∀ F : H ⧸ S.subgroupOf H → Y, (Function.support F).Finite := fun F => Set.toFinite _
  simp only [avC, map_smul, smul_comm (ψ h)]
  congr 1
  rw [map_finsum _ (fin _), ← fin_reindex (S := S) (fun x => (ψ x)⁻¹ • ρ x y) (fun x hx s hs => by
    rw [hm x hx s (hS hs), hψS s hs, mul_one, map_mul, Module.End.mul_apply, hy s hs]) h hh,
    smul_finsum' _ (fin _)]
  refine finsum_congr fun c => ?_
  have hc := (Quotient.out c : H).2
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, smul_smul, hm h hh _ hc, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (hne h hh), one_mul]

end
end S1
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace S1
noncomputable section
variable {G : Type} [Group G] {H S : Subgroup G}
variable {k : Type} [Field k] [CharZero k] {Y M : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup M] [Module k M]

def vectorStabilizer₆ (ρ : Representation ℂ G Y) (y : Y) : Subgroup G where
  carrier := {g | ρ g y = y}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *; rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem finsum_quotient_eq_sum_toFinset [Finite (H ⧸ S.subgroupOf H)] {X : Type} [AddCommMonoid X] (F : H ⧸ S.subgroupOf H → X) :
    ∑ᶠ c, F c = ∑ c ∈ (Set.toFinite (Set.univ : Set (H ⧸ S.subgroupOf H))).toFinset, F c := by
  rw [finsum_eq_sum_of_support_subset F (s := (Set.toFinite (Set.univ : Set (H ⧸ S.subgroupOf H))).toFinset)]
  intro x _; simp

theorem cosetAverage_eq_self [Finite (H ⧸ S.subgroupOf H)] (τ : Representation k G M) {ψ : G → k}
    (hne : ∀ x ∈ H, ψ x ≠ 0) {f : M} (hf : ∀ h ∈ H, τ h f = ψ h • f) :
    ((Nat.card (H ⧸ S.subgroupOf H) : k)⁻¹) •
      ∑ᶠ c : H ⧸ S.subgroupOf H, (ψ ((Quotient.out c : H) : G))⁻¹ • τ ((Quotient.out c : H) : G) f = f := by
  have : ∀ c : H ⧸ S.subgroupOf H, (ψ ((Quotient.out c : H) : G))⁻¹ • τ ((Quotient.out c : H) : G) f = f :=
    fun c => by rw [hf _ (Quotient.out c : H).2, smul_smul, inv_mul_cancel₀ (hne _ (Quotient.out c : H).2), one_smul]
  simp only [this]
  haveI := Fintype.ofFinite (H ⧸ S.subgroupOf H)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_smul]

theorem map_cosetAverage [Finite (H ⧸ S.subgroupOf H)] (ι : k ≃+* ℂ) (ρ : Representation ℂ G Y)
    (τ : Representation k G M) (φ : Y →ₛₗ[ι.symm.toRingHom] M) (hφ : ∀ g y, φ (ρ g y) = τ g (φ y))
    (ψ : G → k) (y : Y) :
    φ (avC ρ H S (fun g => ι (ψ g)) y) = ((Nat.card (H ⧸ S.subgroupOf H) : k)⁻¹) •
      ∑ᶠ c : H ⧸ S.subgroupOf H, (ψ ((Quotient.out c : H) : G))⁻¹ • τ ((Quotient.out c : H) : G) (φ y) := by
  simp only [avC, map_smulₛₗ, map_finsum _ (Set.toFinite _), hφ]
  congr 1
  · simp
  · refine finsum_congr fun c => ?_
    congr 1; simp

theorem proj [TopologicalSpace G] (ι : k ≃+* ℂ) (ρ : Representation ℂ G Y) (τ : Representation k G M)
    (hsm : ∀ y, IsOpen {g | ρ g y = y}) (N : Subgroup G) (hNo : IsOpen (N : Set G)) (hNH : N ≤ H)
    (hfin : ∀ S : Subgroup G, IsOpen (S : Set G) → S ≤ H → Finite (H ⧸ S.subgroupOf H))
    (ψ : G → k) (h1 : ψ 1 = 1) (hm : ∀ x ∈ H, ∀ y ∈ H, ψ (x * y) = ψ x * ψ y) (hψN : ∀ s ∈ N, ψ s = 1)
    (W : Submodule k M) (hW : W ≤ Submodule.span k {f | ∃ φ : Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ (ρ h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    {f : M} (hf : f ∈ W) (hfI : ∀ h ∈ H, τ h f = ψ h • f) :
    ∃ (n : ℕ) (φ : Fin n → (Y →ₛₗ[ι.symm.toRingHom] M)) (y : Fin n → Y),
      (∀ i, (∀ y, φ i y ∈ W) ∧ ∀ h y, φ i (ρ h y) = τ h (φ i y)) ∧
      (∀ i, ∀ h ∈ H, ρ h (y i) = ι (ψ h) • y i) ∧ f = ∑ i, φ i (y i) := by
  have hne : ∀ x ∈ H, ψ x ≠ 0 := fun x hx e => by
    have := hm x hx x⁻¹ (inv_mem hx); rw [mul_inv_cancel, h1, e, zero_mul] at this; exact one_ne_zero this
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 (hW hf)
  choose φ hφW hφ y0 hy0 using fun i => (g i).2
  let y1 : Fin n → Y := fun i => ι (c i) • y0 i
  have hs1 : f = ∑ i, φ i (y1 i) := by
    rw [← hsum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y1, map_smulₛₗ, hy0]; simp
  let S : Subgroup G := N ⊓ ⨅ i, vectorStabilizer₆ ρ (y1 i)
  have hSo : IsOpen (S : Set G) := by
    simp only [S, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hNo.inter (isOpen_iInter_of_finite fun i => hsm (y1 i))
  have hSH : S ≤ H := le_trans inf_le_left hNH
  haveI := hfin S hSo hSH
  refine ⟨n, φ, fun i => avC ρ H S (fun g => ι (ψ g)) (y1 i), fun i => ⟨hφW i, hφ i⟩, fun i h hh => ?_, ?_⟩
  · refine cosetAverage_eigenvector ρ hSH (by simp [h1]) (fun x hx y hy => by simp [hm x hx y hy]) (fun s hs => ?_) (fun s hs => ?_) h hh
    · simp [hψN s (Subgroup.mem_inf.1 hs).1]
    · exact (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hs).2 i : _)
  · simp only [map_cosetAverage ι ρ τ _ (hφ _)]
    conv_lhs => rw [← cosetAverage_eq_self (S := S) τ hne hfI, hs1]
    simp only [map_sum, Finset.smul_sum]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [finsum_quotient_eq_sum_toFinset]
    exact Finset.sum_comm

end
end S1
end TameTaylorWilesSystems
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems
namespace IdempotentFactorisation
variable {Γ : Type} [Group Γ]

lemma memStab {Δ U : Subgroup Γ} (y s : Γ) :
    s ∈ U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom ↔ s ∈ U ∧ y * s * y⁻¹ ∈ Δ := by
  simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, by group⟩⟩
  rintro ⟨δ, hδ, rfl⟩; simpa [mul_assoc] using hδ

lemma reps {Δ U : Subgroup Γ} {X : Finset Γ} (hX : ∀ x, ∃ δ ∈ Δ, ∃ y ∈ X, ∃ u ∈ U, x = δ * y * u) :
    ∃ Y : Finset Γ, Reps Δ U Y := by
  have hex : ∃ n, ∃ Y : Finset Γ, Y.card = n ∧ ∀ x, ∃ δ ∈ Δ, ∃ y ∈ Y, ∃ u ∈ U, x = δ * y * u :=
    ⟨_, X, rfl, hX⟩
  obtain ⟨Y, hYc, hcov⟩ := Nat.find_spec hex
  refine ⟨Y, hcov, fun y hy y' hy' hd => by_contra fun hne => ?_⟩
  have hcov' : ∀ x, ∃ δ ∈ Δ, ∃ z ∈ Y.erase y', ∃ u ∈ U, x = δ * z * u := by
    intro x
    obtain ⟨δ, hδ, z, hz, u, hu, rfl⟩ := hcov x
    by_cases hzy : z = y'
    · obtain ⟨⟨δ', u'⟩, h1, h2, e⟩ := hd
      exact ⟨δ * δ', Δ.mul_mem hδ h1, y, Finset.mem_erase.2 ⟨hne, hy⟩, u' * u, U.mul_mem h2 hu,
        by rw [hzy, e]; group⟩
    · exact ⟨δ, hδ, z, Finset.mem_erase.2 ⟨hzy, hz⟩, u, hu, rfl⟩
  have hlt : (Y.erase y').card < Nat.find hex := by
    rw [Finset.card_erase_of_mem hy', hYc]
    have := Finset.card_pos.2 ⟨y', hy'⟩
    omega
  exact Nat.find_min hex hlt ⟨_, rfl, hcov'⟩

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sumMulVec {κ : Type} (s : Finset κ) (M : κ → Matrix ι ι A) (v : ι → A) :
    (∑ k ∈ s, M k) *ᵥ v = ∑ k ∈ s, M k *ᵥ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Matrix.add_mulVec, ih]

def StabiliserAveraging₂ (Δ U : Subgroup Γ) (τ : Γ → Matrix ι ι A) (y : Γ)
    [Fintype ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom)] (c : A) : Matrix ι ι A :=
  c • ∑ s : ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom), τ s

variable {Δ U : Subgroup Γ} {τ : Γ → Matrix ι ι A}

lemma mul_Pr_eq_Pr_of_mem (hU : RepOn U τ) (y : Γ) [Fintype ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom)] (c : A)
    (s : Γ) (hs : s ∈ U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom) : τ s * StabiliserAveraging₂ Δ U τ y c = StabiliserAveraging₂ Δ U τ y c := by
  simp only [StabiliserAveraging₂, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨s, hs⟩ : ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom))) _ _
    fun t => ?_
  rw [Equiv.coe_mulLeft, Subgroup.coe_mul, hU.2 s (Subgroup.mem_inf.1 hs).1 t (Subgroup.mem_inf.1 t.2).1]

lemma Pr_mul_self_of_mul_card_eq_one (hU : RepOn U τ) (y : Γ) [Fintype ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom)] (c : A)
    (hc : c * (Fintype.card ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom) : A) = 1) :
    StabiliserAveraging₂ Δ U τ y c * StabiliserAveraging₂ Δ U τ y c = StabiliserAveraging₂ Δ U τ y c := by
  have e : StabiliserAveraging₂ Δ U τ y c * StabiliserAveraging₂ Δ U τ y c =
      c • ∑ s : ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom), τ s * StabiliserAveraging₂ Δ U τ y c := by
    rw [← Finset.sum_mul, ← Matrix.smul_mul]; rfl
  rw [e, Finset.sum_congr rfl (fun (s : ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom)) _ => mul_Pr_eq_Pr_of_mem hU y c s s.2), Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul A, smul_smul, hc, one_smul]

lemma stabiliserAveraging_map_mulVec_eq_self {A' : Type} [CommRing A'] (φ : A →+* A') (y : Γ)
    [Fintype ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom)] (c : A)
    (hc : c * (Fintype.card ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom) : A) = 1) (v : ι → A')
    (hv : Inv Δ U (fun g => (τ g).map φ) y v) : (StabiliserAveraging₂ Δ U τ y c).map φ *ᵥ v = v := by
  have e : (StabiliserAveraging₂ Δ U τ y c).map φ =
      φ c • ∑ s : ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom), (τ s).map φ := by
    ext i j; simp [StabiliserAveraging₂, Matrix.sum_apply, map_sum]
  rw [e, Matrix.smul_mulVec, sumMulVec]
  rw [Finset.sum_congr rfl fun (s : ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom)) _ => hv s ((memStab y s).1 s.2).1 ((memStab y s).1 s.2).2,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul A', smul_smul, ← map_natCast φ,
    ← map_mul, hc, map_one, one_smul]
end IdempotentFactorisation
end TameTaylorWilesSystems
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems

theorem T.formsFreeBaseChange_holds : T.FormsFiniteFreeBaseChange := by
  intro Γ A ι _ _ _ _ _ Δ U τ hU hSm
  obtain ⟨⟨X, hX⟩, hst⟩ := hSm
  obtain ⟨Y, hY⟩ := IdempotentFactorisation.reps hX
  haveI inst : ∀ y : Γ, Fintype ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom) :=
    fun y => @Fintype.ofFinite _ (hst y⁻¹).2
  have hcu : ∀ y : Γ,
      IsUnit ((Fintype.card ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom) : ℕ) : A) := fun y => by
    have := (hst y⁻¹).1; rwa [Nat.card_eq_fintype_card] at this
  choose c hc using fun y => (⟨_, (hcu y).val_inv_mul⟩ : ∃ c : A,
    c * ((Fintype.card ↥(U ⊓ Δ.map (MulAut.conj y⁻¹).toMonoidHom) : ℕ) : A) = 1)
  choose r W L hLW hWL using fun y => IdempotentFactorisation.split (IdempotentFactorisation.StabiliserAveraging₂ Δ U τ y (c y)) (IdempotentFactorisation.Pr_mul_self_of_mul_card_eq_one hU y (c y) (hc y))
  have hW : ∀ y, ∀ s ∈ U, y * s * y⁻¹ ∈ Δ → τ s * W y = W y := by
    intro y s hs hd
    have hs' := (IdempotentFactorisation.memStab y s).2 ⟨hs, hd⟩
    calc τ s * W y = τ s * (W y * L y) * W y := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hLW, Matrix.mul_one]
      _ = W y := by rw [hWL, IdempotentFactorisation.mul_Pr_eq_Pr_of_mem hU y _ s hs', ← hWL, Matrix.mul_assoc, hLW, Matrix.mul_one]
  let e := Fintype.equivFin (Σ y : Y, Fin (r y))
  refine ⟨Fintype.card (Σ y : Y, Fin (r y)),
    fun i => IdempotentFactorisation.Fv Δ U τ (e.symm i).1 (fun j => W (e.symm i).1 j (e.symm i).2), ?_⟩
  intro A' _ φ
  have hU' : RepOn U (fun g => (τ g).map φ) :=
    ⟨by show (τ 1).map φ = 1; rw [hU.1]; exact Matrix.map_one _ φ.map_zero φ.map_one,
      fun a ha b hb => by show (τ (a * b)).map φ = (τ a).map φ * (τ b).map φ; rw [hU.2 a ha b hb]; exact Matrix.map_mul⟩
  obtain ⟨h1, h2⟩ := IdempotentFactorisation.gen hU' hY r (fun y => (W y).map φ) (fun y => (L y).map φ)
    (fun y => by rw [← Matrix.map_mul, hLW y, Matrix.map_one _ φ.map_zero φ.map_one])
    (fun y s hs hd => by rw [← Matrix.map_mul, hW y s hs hd])
    (fun y v hv => by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hWL y]; exact IdempotentFactorisation.stabiliserAveraging_map_mulVec_eq_self φ y (c y) (hc y) v hv)
  have hpf : (fun i => pf φ (IdempotentFactorisation.Fv Δ U τ (e.symm i).1 (fun j => W (e.symm i).1 j (e.symm i).2))) =
      (fun p : (Σ y : Y, Fin (r y)) =>
        IdempotentFactorisation.Fv Δ U (fun g => (τ g).map φ) p.1 (fun i => (W p.1).map φ i p.2)) ∘ e.symm :=
    funext fun i => IdempotentFactorisation.doubleCosetForm_pushforward φ _
  refine ⟨?_, ?_⟩
  · rw [hpf]; exact h1.comp _ e.symm.injective
  · rw [hpf, e.symm.surjective.range_comp]; exact h2
end TameTaylorWilesSystems
end
end
section
open Matrix IsLocalRing
open scoped Classical IsMulCommutative
set_option linter.unusedSectionVars false
noncomputable section
namespace TameTaylorWilesSystems
namespace IdempotentFactorisation

lemma toLinPow {A : Type} [CommRing A] {d : ℕ} (M : Matrix (Fin d) (Fin d) A) (k : ℕ) (f : Fin d → A) :
    (Matrix.toLin' M ^ k) f = (M ^ k) *ᵥ f := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ']

lemma mapShift {A A' : Type} [CommRing A] [CommRing A'] {d : ℕ} (φ : A →+* A')
    (T : Matrix (Fin d) (Fin d) A) (c : A) :
    Matrix.toLin' (T.map φ) - φ c • (1 : Module.End A' (Fin d → A')) = Matrix.toLin' ((T - c • 1).map φ) := by
  have : (T - c • 1).map φ = T.map φ - φ c • 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [this, map_sub, map_smul, Matrix.toLin'_one]; rfl

lemma prodIdem {A : Type} [CommRing A] {J : Type} (ε : J → A) (h : ∀ j, ε j * ε j = ε j) (F : Finset J) :
    (∏ j ∈ F, ε j) * (∏ j ∈ F, ε j) = ∏ j ∈ F, ε j := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.prod_insert hj]
    linear_combination (ε j * ε j) * ih + (∏ i ∈ F, ε i) * h j
end IdempotentFactorisation

theorem T.localisationIdempotentBaseChange₂ : T.LocalisationIdempotentBaseChange := by
  intro A _ _ d J T a hA hcomm
  obtain ⟨hN, hC⟩ := hA
  haveI := hN; haveI := hC
  set B := Algebra.adjoin A (Set.range T)
  haveI : IsMulCommutative B := Algebra.isMulCommutative_adjoin A (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j)
  set S : J → Matrix (Fin d) (Fin d) A := fun j => T j - a j • 1
  have hS : ∀ j, S j ∈ B := fun j =>
    sub_mem (Algebra.subset_adjoin ⟨j, rfl⟩) (B.smul_mem B.one_mem _)
  choose ε hε hnil hR using fun j => IdempotentFactorisation.exists_fitting_idempotent B (S j) (hS j)
  let eF : Finset J → B := fun F => ∏ j ∈ F, ε j
  have he : ∀ F, eF F * eF F = eF F := IdempotentFactorisation.prodIdem ε hε
  haveI := IdempotentFactorisation.module_finite_matrixSubalgebra B
  haveI : IsNoetherianRing B := isNoetherian_of_tower A (inferInstance : IsNoetherian A B)
  obtain ⟨_, ⟨F, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian B B)
    (Set.range fun F : Finset J => Ideal.span {1 - eF F}) ⟨_, ⟨∅, rfl⟩⟩
  have hkey : ∀ j, eF F * ε j = eF F := by
    intro j
    by_cases hj : j ∈ F
    · show (∏ i ∈ F, ε i) * ε j = ∏ i ∈ F, ε i
      rw [← Finset.mul_prod_erase F ε hj]
      linear_combination (∏ i ∈ F.erase j, ε i) * hε j
    · have hins : eF (insert j F) = ε j * eF F := Finset.prod_insert hj
      have hle : Ideal.span {1 - eF F} ≤ Ideal.span {1 - eF (insert j F)} := by
        rw [Ideal.span_singleton_le_span_singleton, hins]
        exact ⟨1 - eF F, by linear_combination (-(ε j)) * he F⟩
      have heq := eq_of_le_of_not_lt hle (hmax _ ⟨insert j F, rfl⟩)
      have hmem : 1 - eF (insert j F) ∈ Ideal.span {1 - eF F} :=
        heq ▸ Ideal.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmem
      rw [hins] at hc
      linear_combination (-eF F) * hc + (c - ε j) * he F
  refine ⟨(eF F : Matrix (Fin d) (Fin d) A), (eF F).2, congrArg Subtype.val (he F), ?_⟩
  intro A' _ _ φ hA' hφ
  have hm : ∀ M : Matrix (Fin d) (Fin d) A, M.map φ = φ.mapMatrix M := fun _ => rfl
  ext f
  simp only [Loc, Submodule.mem_top, true_and, Set.mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_range,
    IdempotentFactorisation.mapShift, IdempotentFactorisation.toLinPow, Matrix.toLin'_apply]
  constructor
  · intro hf
    refine ⟨f, ?_⟩
    have h1 : ∀ j ∈ F, ((ε j : Matrix (Fin d) (Fin d) A).map φ) *ᵥ f = f := by
      intro j _
      have hz : ∀ i, (((1 - (ε j : Matrix (Fin d) (Fin d) A)).map φ) *ᵥ f) i = 0 := by
        intro i
        refine IsHausdorff.haus hA'.2.toIsHausdorff _ fun N => SModEq.zero.2 ?_
        obtain ⟨k, hk⟩ := hf j N
        obtain ⟨R, hRk⟩ := hR j k
        have : ((1 - (ε j : Matrix (Fin d) (Fin d) A)).map φ) *ᵥ f = R.map φ *ᵥ ((S j).map φ ^ k *ᵥ f) := by
          rw [← hRk, Matrix.mulVec_mulVec, hm, hm, hm, map_mul, map_pow]
        rw [this, smul_eq_mul, Ideal.mul_top]
        exact IdempotentFactorisation.mulVec_mem _ ((IdempotentFactorisation.vecMem _).1 hk) i
      have : ((1 - (ε j : Matrix (Fin d) (Fin d) A)).map φ) *ᵥ f = 0 := funext hz
      rwa [hm, map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm, ← hm] at this
    have h2 : ∀ G : Finset J, G ⊆ F → ((eF G : Matrix (Fin d) (Fin d) A).map φ) *ᵥ f = f := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        intro _
        show (((1 : B) : Matrix (Fin d) (Fin d) A).map φ) *ᵥ f = f
        rw [hm, Subalgebra.coe_one, map_one, Matrix.one_mulVec]
      | insert j G hj ih =>
        intro hG
        rw [show eF (insert j G) = ε j * eF G from Finset.prod_insert hj, Subalgebra.coe_mul, hm,
          map_mul, ← Matrix.mulVec_mulVec, ← hm, ← hm, ih ((Finset.subset_insert j G).trans hG),
          h1 j (hG (Finset.mem_insert_self j G))]
    exact h2 F subset_rfl
  · rintro ⟨y, rfl⟩ j N
    obtain ⟨m, hm'⟩ := hnil j
    refine ⟨m * N, ?_⟩
    have hp : ∀ N : ℕ, ε j ^ N * eF F = eF F := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [pow_succ, mul_assoc, mul_comm (ε j), hkey, ih]
    have hB : (⟨S j, hS j⟩ : B) ^ (m * N) * eF F = ((⟨S j, hS j⟩ : B) ^ m * ε j) ^ N * eF F := by
      rw [mul_pow, mul_assoc, hp, pow_mul]
    have hB' := congrArg Subtype.val hB
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow] at hB'
    have hle : (maximalIdeal A ^ N).map φ ≤ maximalIdeal A' ^ N := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono (IdempotentFactorisation.mapMax φ) N
    rw [IdempotentFactorisation.vecMem]
    intro i
    have := IdempotentFactorisation.EntriesInIdeal.mulVec (IdempotentFactorisation.EntriesInIdeal.map φ (hB' ▸ (hm'.pow N).mulR _)) y i
    rw [hm, map_mul, map_pow, ← hm, ← hm, ← Matrix.mulVec_mulVec] at this
    exact hle this
end TameTaylorWilesSystems
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

def upperRightBlock₅ (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : Matrix (Fin a) (Fin a) (Fv v) :=
  fun i k => if i.val < j ∧ j ≤ k.val then c i k else 0

theorem upperRightBlock_mul_eq_zero (j : ℕ) (c c' : Matrix (Fin a) (Fin a) (Fv v)) : upperRightBlock₅ j c * upperRightBlock₅ j c' = 0 := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  simp only [upperRightBlock₅]
  split_ifs with h1 h2
  · omega
  all_goals simp

theorem upperRightBlock_add (j : ℕ) (c c' : Matrix (Fin a) (Fin a) (Fv v)) : upperRightBlock₅ j (c + c') = upperRightBlock₅ j c + upperRightBlock₅ j c' := by
  refine Matrix.ext fun i k => ?_; simp only [upperRightBlock₅, Matrix.add_apply]; split_ifs <;> simp

theorem upperRightBlock_neg (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : upperRightBlock₅ j (-c) = - upperRightBlock₅ j c := by
  refine Matrix.ext fun i k => ?_; simp only [upperRightBlock₅, Matrix.neg_apply]; split_ifs <;> simp

def mm (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : Gv v a :=
  ⟨1 + upperRightBlock₅ j c, 1 + upperRightBlock₅ j (-c), by
    rw [upperRightBlock_neg]; simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul, upperRightBlock_mul_eq_zero]; simp, by
    rw [upperRightBlock_neg]; simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul, upperRightBlock_mul_eq_zero]; simp⟩

theorem blockUnipotent_val₃ (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : (mm j c).val = 1 + upperRightBlock₅ j c := rfl
theorem blockUnipotent_inv₃ (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) : (mm j c)⁻¹ = mm j (-c) := Units.ext (by
  show (1 + upperRightBlock₅ j (-c) : Matrix _ _ _) = _; rfl)
theorem blockUnipotent_mul₂ (j : ℕ) (c c' : Matrix (Fin a) (Fin a) (Fv v)) : mm j c * mm j c' = mm j (c + c') :=
  Units.ext (by
    rw [Units.val_mul, blockUnipotent_val₃, blockUnipotent_val₃, blockUnipotent_val₃, upperRightBlock_add, mul_add, add_mul, add_mul, upperRightBlock_mul_eq_zero]; simp [add_assoc])
theorem blockUnipotent_zero₄ (j : ℕ) : mm j (0 : Matrix (Fin a) (Fin a) (Fv v)) = 1 := Units.ext (by
  rw [blockUnipotent_val₃]; refine Matrix.ext fun i k => ?_; simp [upperRightBlock₅])

theorem v_add_le {x y : Fv v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : Valued.v (x + y) ≤ 1 :=
  Valuation.map_add_le _ hx hy

def IsIntegralMatrix₄ (c : Matrix (Fin a) (Fin a) (Fv v)) : Prop := ∀ i k, Valued.v (c i k) ≤ 1

def IntegralBlockRadical (j : ℕ) : Subgroup (Gv v a) where
  carrier := {g | ∃ c, IsIntegralMatrix₄ c ∧ g = mm j c}
  one_mem' := ⟨0, fun _ _ => by simp, (blockUnipotent_zero₄ j).symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun i k => v_add_le (hc i k) (hc' i k), blockUnipotent_mul₂ j c c'⟩
  inv_mem' := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨-c, fun i k => by simpa using hc i k, blockUnipotent_inv₃ j c⟩

theorem UT_mm_of_intC (j : ℕ) {c : Matrix (Fin a) (Fin a) (Fv v)} (hc : IsIntegralMatrix₄ c) : IsIntegralUnitriangular (mm j c).val := by
  refine ⟨fun i k h => ?_, fun i => ?_, fun i k => ?_⟩
  · have : i ≠ k := fun e => by simp [e] at h
    have h' : k.val < i.val := h
    simp only [blockUnipotent_val₃, Matrix.add_apply, Matrix.one_apply_ne this, upperRightBlock₅, zero_add]
    rw [if_neg (by omega)]
  · simp only [blockUnipotent_val₃, Matrix.add_apply, Matrix.one_apply_eq, upperRightBlock₅]
    rw [if_neg (by omega)]; simp
  · simp only [blockUnipotent_val₃, Matrix.add_apply, upperRightBlock₅]
    refine v_add_le ?_ ?_
    · by_cases e : i = k
      · rw [e, Matrix.one_apply_eq, map_one]
      · rw [Matrix.one_apply_ne e, map_zero]; exact zero_le
    · split_ifs
      · exact hc i k
      · rw [map_zero]; exact zero_le

theorem Mj_le_Nn (j : ℕ) : (IntegralBlockRadical j : Subgroup (Gv v a)) ≤ IntegralUnitriangularGroup := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨UT_mm_of_intC j hc, ?_⟩
  rw [blockUnipotent_inv₃]
  exact UT_mm_of_intC j fun i k => by simpa using hc i k

theorem firstS_mem {j : ℕ} (i : Fin a) : i ∈ firstS a j ↔ i.val < j := by simp [firstS]

def nj (a j : ℕ) : Fin a → ℤ := fun i => if i ∈ firstS a j then 1 else 0
theorem diagonalPowerOnSet_eq_uniformiserDiagonal (ϖ : (Fv v)ˣ) (j : ℕ) : diagonalPowerOnSet ϖ (firstS a j) = uniformiserDiagonal₂ ϖ (nj a j) := rfl
theorem nj_antitone (a j : ℕ) : Antitone (nj a j) := fun i k h => by
  have h' : i.val ≤ k.val := h
  simp only [nj, firstS_mem]
  split_ifs <;> omega

theorem conj_uniformiserDiagonal_blockUnipotent (ϖ : (Fv v)ˣ) (j : ℕ) (c : Matrix (Fin a) (Fin a) (Fv v)) :
    (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * mm j c * uniformiserDiagonal₂ ϖ (nj a j) = mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • c) := Units.ext (by
  refine Matrix.ext fun i k => ?_
  rw [conj_val, blockUnipotent_val₃, blockUnipotent_val₃]
  simp only [Matrix.add_apply, upperRightBlock₅, nj, firstS_mem, Matrix.smul_apply, smul_eq_mul]
  by_cases e : i = k
  · subst e
    have : ¬ (i.val < j ∧ j ≤ i.val) := by omega
    simp [this]
  · rw [Matrix.one_apply_ne e, zero_add, zero_add]
    by_cases h : i.val < j ∧ j ≤ k.val
    · rw [if_pos h, if_pos h, if_pos h.1, if_neg (by omega)]
      simp
    · rw [if_neg h, if_neg h, mul_zero])

section fac
variable (hF : T.FinIdx)
include hF

theorem nn_split {ϖ : (Fv v)ˣ} (j : ℕ) {x : Gv v a} (hx : x ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a))) :
    ∃ m ∈ (IntegralBlockRadical j : Subgroup (Gv v a)), (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * (m⁻¹ * x) * uniformiserDiagonal₂ ϖ (nj a j) ∈ IwahoriSubgroup₃ v a := by
  set C : Matrix (Fin a) (Fin a) (Fv v) := fun i k =>
    ∑ l, if j ≤ l.val then x.val i l * (x⁻¹).val l k else 0 with hC
  have hCi : IsIntegralMatrix₄ C := fun i k => by
    refine Valuation.map_sum_le _ fun l _ => ?_
    split_ifs
    · rw [map_mul]; exact mul_le_one' (hx.1.2.2 i l) (hx.2.2.2 l k)
    · rw [map_zero]; exact zero_le
  have hm : mm j C ∈ (IntegralBlockRadical j : Subgroup (Gv v a)) := ⟨C, hCi, rfl⟩
  refine ⟨_, hm, ?_⟩
  set y := (mm j C)⁻¹ * x with hy
  have yN : y ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a)) := mul_mem (inv_mem (Mj_le_Nn j hm)) hx
  have hinv : ∀ l k, ∑ m, (x⁻¹).val l m * x.val m k = (1 : Matrix (Fin a) (Fin a) (Fv v)) l k := fun l k => by
    have : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul]; simp
    rw [← this, Matrix.mul_apply]
  have ys : ∀ i k : Fin a, i.val < j → j ≤ k.val → y.val i k = 0 := fun i k hi hk => by
    have e1 : y.val = (1 + upperRightBlock₅ j (-C)) * x.val := by rw [hy, Units.val_mul, blockUnipotent_inv₃, blockUnipotent_val₃]
    have e2 : ∑ m, upperRightBlock₅ j (-C) i m * x.val m k = - x.val i k := by
      have e3 : ∀ m, upperRightBlock₅ j (-C) i m * x.val m k = - ∑ l, (if j ≤ l.val then x.val i l *
          (if j ≤ m.val then (x⁻¹).val l m * x.val m k else 0) else 0) := fun m => by
        simp only [upperRightBlock₅, hi, true_and, Matrix.neg_apply]
        by_cases hmj : j ≤ m.val
        · simp only [hmj, if_true, hC, neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> simp [mul_assoc]
        · simp [hmj]
      simp only [e3, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      congr 1
      have e4 : ∀ l, ∑ m, (if j ≤ l.val then x.val i l *
          (if j ≤ m.val then (x⁻¹).val l m * x.val m k else 0) else 0) =
          if j ≤ l.val then x.val i l * (1 : Matrix (Fin a) (Fin a) (Fv v)) l k else 0 := fun l => by
        split_ifs with hl
        · rw [← Finset.mul_sum, ← hinv l k]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hmj
          · rfl
          · rw [hx.2.1 l m (by show m.val < l.val; omega), zero_mul]
        · simp
      simp only [e4]
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro b _ hb
        rw [Matrix.one_apply_ne hb]; simp
      · simp
    rw [e1, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, e2]; simp
  have : (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * y * uniformiserDiagonal₂ ϖ (nj a j) = y := Units.ext (by
    refine Matrix.ext fun i k => ?_
    rw [conj_val]
    by_cases h : nj a j k - nj a j i = 0
    · rw [h]; simp
    · have : y.val i k = 0 := by
        simp only [nj, firstS_mem] at h
        by_cases hi : i.val < j
        · by_cases hk : k.val < j
          · simp [hi, hk] at h
          · exact ys i k hi (by omega)
        · by_cases hk : k.val < j
          · exact yN.1.1 i k (by show k.val < i.val; omega)
          · simp [hi, hk] at h
      rw [this, mul_zero])
  rw [this]
  exact Nn_le hF yN

theorem hfac {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (j : ℕ) {u : Gv v a} (hu : u ∈ IwahoriSubgroup₃ v a) :
    ∃ m ∈ (IntegralBlockRadical j : Subgroup (Gv v a)), (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * (m⁻¹ * u) * uniformiserDiagonal₂ ϖ (nj a j) ∈ IwahoriSubgroup₃ v a := by
  obtain ⟨x, hx, hl⟩ := ul hF hu
  obtain ⟨m, hm, h⟩ := nn_split hF (ϖ := ϖ) j hx
  refine ⟨m, hm, ?_⟩
  have h2 := lower_conj hF hϖ (nj_antitone a j) ((IwahoriSubgroup₃ v a).mul_mem ((IwahoriSubgroup₃ v a).inv_mem (Nn_le hF hx)) hu) hl
  have := (IwahoriSubgroup₃ v a).mul_mem h h2
  convert this using 1
  group
end fac
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

def rs (c : Fv v) : ResidueField (v.adicCompletionIntegers K) :=
  if h : Valued.v c ≤ 1 then residue _ (⟨c, h⟩ : v.adicCompletionIntegers K) else 0

theorem residueMap_coe_integers₂ (r : v.adicCompletionIntegers K) : rs (r : Fv v) = residue _ r := by
  rw [rs, dif_pos (show Valued.v (r : Fv v) ≤ 1 from r.2)]

theorem residueMap_eq_iff_valuation_sub_lt_one {c d : Fv v} (hc : Valued.v c ≤ 1) (hd : Valued.v d ≤ 1) : rs c = rs d ↔ Valued.v (c - d) < 1 := by
  rw [rs, rs, dif_pos hc, dif_pos hd, ← sub_eq_zero, ← map_sub, AutomorphyLiftingStatement.nonunit_iff]; rfl

theorem lt_of_unif {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {d : Fv v} (h : Valued.v (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) * d) ≤ 1) :
    Valued.v d < 1 := by
  have e : d = (ϖ : Fv v) * (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) * d) := by simp
  rw [e, map_mul, hϖ]
  refine (mul_le_mul_right h _).trans_lt ?_
  rw [mul_one, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.2 (by omega)

theorem le_of_unif {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {d : Fv v} (h : Valued.v d < 1) :
    Valued.v (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) * d) ≤ 1 := by
  have e1 : Valued.v (((ϖ⁻¹ : (Fv v)ˣ) : Fv v)) = WithZero.exp (1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hϖ, ← WithZero.exp_neg]; simp
  rw [map_mul, e1]
  by_cases h0 : Valued.v d = 0
  · rw [h0, mul_zero]; exact zero_le
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v d = WithZero.exp n := ⟨WithZero.log (Valued.v d), (WithZero.exp_log h0).symm⟩
    rw [hn, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
    rw [hn, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    omega

theorem blockUnipotent_mem_integralBlockRadical {j : ℕ} {c : Matrix (Fin a) (Fin a) (Fv v)} (h : ∀ i k : Fin a, i.val < j → j ≤ k.val → Valued.v (c i k) ≤ 1) :
    mm j c ∈ (IntegralBlockRadical j : Subgroup (Gv v a)) := by
  refine ⟨upperRightBlock₅ j c, fun i k => ?_, Units.ext ?_⟩
  · simp only [upperRightBlock₅]
    split_ifs with e
    · exact h i k e.1 e.2
    · rw [map_zero]; exact zero_le
  · rw [blockUnipotent_val₃, blockUnipotent_val₃]
    congr 1
    refine Matrix.ext fun i k => ?_
    simp only [upperRightBlock₅]
    split_ifs <;> rfl

theorem blockUnipotent_apply {j : ℕ} (c : Matrix (Fin a) (Fin a) (Fv v)) {i k : Fin a} (hi : i.val < j) (hk : j ≤ k.val) :
    (mm j c).val i k = c i k := by
  have : i ≠ k := fun e => by subst e; omega
  rw [blockUnipotent_val₃, Matrix.add_apply, Matrix.one_apply_ne this, zero_add, upperRightBlock₅, if_pos ⟨hi, hk⟩]

theorem firstS_card {j : ℕ} (h : j ≤ a) : (firstS a j).card = j := by
  have : (firstS a j).map Fin.valEmbedding = Finset.range j := by
    ext x
    simp only [firstS, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

section
variable (hF : T.FinIdx)
include hF

theorem reps_first {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {j : ℕ} (hj : j ≤ a) :
    ∃ X : Finset (Gv v a), Reps (IwahoriSubgroup₃ v a) (diagonalPowerOnSet ϖ (firstS a j)) X ∧ (∀ x ∈ X, x ∈ (IntegralUnitriangularGroup : Subgroup (Gv v a))) ∧
      X.card = Ideal.absNorm v.asIdeal ^ (j * (a - j)) := by
  obtain ⟨X, hX, hM⟩ := reps_exist (I := IwahoriSubgroup₃ v a) (N := IntegralBlockRadical j) (t := diagonalPowerOnSet ϖ (firstS a j))
    (fun x hx => Nn_le hF (Mj_le_Nn j hx)) (hF K v a (fun i => i.val) (fun i => i.val) _).1
    fun u hu => hfac hF hϖ j hu
  refine ⟨X, hX, fun x hx => Mj_le_Nn j (hM x hx), ?_⟩
  let S := ↥(firstS a j ×ˢ (firstS a j)ᶜ)
  have memS : ∀ p : Fin a × Fin a, p ∈ firstS a j ×ˢ (firstS a j)ᶜ ↔ p.1.val < j ∧ j ≤ p.2.val := fun p => by
    simp [firstS_mem]
  let k := ResidueField (v.adicCompletionIntegers K)
  let Θ : X → (S → k) := fun x p => rs (x.1.val p.1.1 p.1.2)
  have hΘ : Function.Bijective Θ := by
    constructor
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩ e
      obtain ⟨c, hc, rfl⟩ := hM x hx
      obtain ⟨c', hc', rfl⟩ := hM x' hx'
      have hI : mm j c' ∈ IwahoriSubgroup₃ v a := Nn_le hF (Mj_le_Nn j (hM _ hx'))
      have d : ∀ i k : Fin a, i.val < j → j ≤ k.val → Valued.v (c i k - c' i k) < 1 := fun i k hi hk => by
        have := congrFun e ⟨(i, k), (memS _).2 ⟨hi, hk⟩⟩
        simp only [Θ, blockUnipotent_apply _ hi hk] at this
        exact (residueMap_eq_iff_valuation_sub_lt_one (hc i k) (hc' i k)).1 this
      have e1 : (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * ((mm j c)⁻¹ * mm j c') * uniformiserDiagonal₂ ϖ (nj a j) ∈ IwahoriSubgroup₃ v a := by
        rw [blockUnipotent_inv₃, blockUnipotent_mul₂, conj_uniformiserDiagonal_blockUnipotent]
        refine Nn_le hF (Mj_le_Nn j (blockUnipotent_mem_integralBlockRadical fun i k hi hk => ?_))
        have := le_of_unif hϖ (d i k hi hk)
        rw [← Valuation.map_neg] at this
        simpa [neg_sub, sub_eq_neg_add, mul_add, mul_neg] using this
      have e2 : (uniformiserDiagonal₂ ϖ (nj a j))⁻¹ * ((mm j c')⁻¹ * mm j c') * uniformiserDiagonal₂ ϖ (nj a j) ∈ IwahoriSubgroup₃ v a := by
        simp
      exact Subtype.ext ((hX.2 _ hI).unique ⟨hx, e1⟩ ⟨hx', e2⟩)
    · intro f
      have hl : ∀ p, ∃ r : v.adicCompletionIntegers K, residue _ r = f p := fun p => residue_surjective (f p)
      choose r hr using hl
      let c : Matrix (Fin a) (Fin a) (Fv v) := fun i k =>
        if h : (i, k) ∈ firstS a j ×ˢ (firstS a j)ᶜ then (r ⟨(i, k), h⟩ : Fv v) else 0
      have hc : IsIntegralMatrix₄ c := fun i k => by
        simp only [c]
        split_ifs with h
        · exact (r ⟨(i, k), h⟩).2
        · rw [map_zero]; exact zero_le
      have hu : mm j c ∈ IwahoriSubgroup₃ v a := Nn_le hF (Mj_le_Nn j ⟨c, hc, rfl⟩)
      obtain ⟨x, ⟨hx, hx2⟩, -⟩ := hX.2 _ hu
      obtain ⟨c', hc', rfl⟩ := hM x hx
      refine ⟨⟨_, hx⟩, funext fun p => ?_⟩
      obtain ⟨⟨i, k⟩, hp⟩ := p
      obtain ⟨hi, hk⟩ := (memS _).1 hp
      have h2 : mm j (((ϖ⁻¹ : (Fv v)ˣ) : Fv v) • (-c' + c)) ∈ IwahoriSubgroup₃ v a := by
        rw [← conj_uniformiserDiagonal_blockUnipotent, ← blockUnipotent_mul₂, ← blockUnipotent_inv₃]; exact hx2
      have h3 := (((memIw hF).1 h2).1 i k).1
      rw [blockUnipotent_apply _ hi hk] at h3
      have h4 : Valued.v (c i k - c' i k) < 1 := lt_of_unif hϖ (by
        simpa [sub_eq_neg_add] using h3)
      have h5 := (residueMap_eq_iff_valuation_sub_lt_one (hc i k) (hc' i k)).2 h4
      simp only [Θ, blockUnipotent_apply _ hi hk]
      rw [← h5, ← hr]
      simp only [c]
      rw [dif_pos hp, residueMap_coe_integers₂]
  have hfin : Finite k := Nat.finite_of_card_ne_zero (by
    rw [AutomorphyLiftingStatement.card_res]; exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have e := Nat.card_congr (Equiv.ofBijective Θ hΘ)
  rw [Nat.card_fun, AutomorphyLiftingStatement.card_res] at e
  have e1 : Nat.card X = X.card := by simp
  have e2 : Nat.card S = j * (a - j) := by
    simp only [S, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_product, Finset.card_compl,
      Fintype.card_fin, firstS_card hj]
  rw [← e1, e, e2]
end
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
