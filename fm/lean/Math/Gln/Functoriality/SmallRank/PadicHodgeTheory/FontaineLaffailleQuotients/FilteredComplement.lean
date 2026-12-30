import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.WachModules
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Mathlib.Algebra.DualNumber
section

open TameTaylorWilesSystems
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.FilteredComplement

section field
variable {K : Type} [Field K] {m k n : ℕ}

def vectorsSupportedOn (K : Type) [Field K] (S : Finset (Fin m)) : Submodule K (Fin m → K) where
  carrier := {y | ∀ a, a ∉ S → y a = 0}
  add_mem' := fun {x y} hx hy a ha => by simp [hx a ha, hy a ha]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx a ha => by simp [hx a ha]

theorem finrank_vectorsSupportedOn_le (S : Finset (Fin m)) : Module.finrank K (vectorsSupportedOn K S) ≤ S.card := by
  let L : vectorsSupportedOn K S →ₗ[K] (S → K) := (LinearMap.funLeft K K (Subtype.val : S → Fin m)) ∘ₗ (vectorsSupportedOn K S).subtype
  have hL : Function.Injective L := by
    intro x y e
    ext a
    by_cases ha : a ∈ S
    · exact congrFun e ⟨a, ha⟩
    · rw [x.2 a ha, y.2 a ha]
  have := LinearMap.finrank_le_finrank_of_injective hL
  simpa using this

theorem mem_of (D : Submodule K (Fin m → K)) (w : Fin m → K)
    (H : ∀ a, w a ≠ 0 → (Pi.single a 1 : Fin m → K) ∈ D) : w ∈ D := by
  have e : w = ∑ a, w a • (Pi.single a 1 : Fin m → K) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine D.sum_mem fun a _ => ?_
  by_cases h : w a = 0
  · simp [h]
  · exact D.smul_mem _ (H a h)

def strictOn (μ : Fin m → ℕ) (μ' : Fin k → ℕ) (U : Matrix (Fin m) (Fin k) K) (S : Finset (Fin m)) : Prop :=
  ∀ (i : ℕ) (x : Fin k → K) (y : Fin m → K), (∀ a, a ∉ S → y a = 0) →
    (∀ a, μ a < i → (U *ᵥ x + y) a = 0) → (∀ b, μ' b < i → x b = 0) ∧ ∀ s, μ s < i → y s = 0

theorem step {μ : Fin m → ℕ} {μ' : Fin k → ℕ} {U : Matrix (Fin m) (Fin k) K} {S : Finset (Fin m)}
    (hS : strictOn μ μ' U S) (hc : k + S.card < m) : ∃ a, a ∉ S ∧ strictOn μ μ' U (insert a S) := by
  set D : Submodule K (Fin m → K) := LinearMap.range U.mulVecLin ⊔ vectorsSupportedOn K S with hD
  have hUD : ∀ x, U *ᵥ x ∈ D := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hTD : ∀ y ∈ vectorsSupportedOn K S, y ∈ D := fun y hy => Submodule.mem_sup_right hy
  have hne : ∃ a, (Pi.single a 1 : Fin m → K) ∉ D := by
    by_contra hall
    push Not at hall
    have htop : D = ⊤ := eq_top_iff.2 fun w _ => mem_of D w fun a _ => hall a
    have h1 : Module.finrank K D ≤ k + S.card := by
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ?_ (finrank_vectorsSupportedOn_le S))
      simpa using LinearMap.finrank_range_le U.mulVecLin
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨a₀, h₀⟩ := hne
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun a => (Pi.single a 1 : Fin m → K) ∉ D) μ ⟨a₀, by simp [h₀]⟩
  have haD : (Pi.single a 1 : Fin m → K) ∉ D := by simpa using ha
  have haS : a ∉ S := fun h => haD (hTD _ fun b hb => by
    have : b ≠ a := fun e => hb (e ▸ h)
    simp [this])
  refine ⟨a, haS, fun i x y hy hz => ?_⟩
  set y' : Fin m → K := Function.update y a 0 with hy'
  have y'S : y' ∈ vectorsSupportedOn K S := fun b hb => by
    by_cases e : b = a
    · simp [hy', e]
    · simpa [hy', e] using hy b (by simp [e, hb])
  by_cases hi : i ≤ μ a
  · obtain ⟨h1, h2⟩ := hS i x y' y'S fun b hb => by
      have e : b ≠ a := fun e => by subst e; omega
      simpa [hy', e] using hz b hb
    refine ⟨h1, fun s hs => ?_⟩
    have e : s ≠ a := fun e => by subst e; omega
    simpa [hy', e] using h2 s hs
  · push Not at hi
    have t0 : y a = 0 := by
      by_contra ht
      have hw : U *ᵥ x + y ∈ D := mem_of D _ fun b hb => by
        by_contra hbD
        have := hmax b (by simp [hbD])
        exact hb (hz b (by omega))
      refine haD ?_
      have e : (Pi.single a 1 : Fin m → K) = (y a)⁻¹ • ((U *ᵥ x + y) - (U *ᵥ x + y')) := by
        ext b
        by_cases e : b = a
        · subst e; simp [hy', ht]
        · simp [hy', e]
      rw [e]
      exact D.smul_mem _ (D.sub_mem hw (D.add_mem (hUD x) (hTD _ y'S)))
    exact hS i x y (fun b hb => by
      by_cases e : b = a
      · rw [e, t0]
      · exact hy b (by simp [e, hb])) hz

theorem exS {μ : Fin m → ℕ} {μ' : Fin k → ℕ} {U : Matrix (Fin m) (Fin k) K}
    (h0 : strictOn μ μ' U ∅) (r : ℕ) (hr : k + r ≤ m) : ∃ S : Finset (Fin m), S.card = r ∧ strictOn μ μ' U S := by
  induction r with
  | zero => exact ⟨∅, rfl, h0⟩
  | succ r ih =>
    obtain ⟨S, hc, hS⟩ := ih (by omega)
    obtain ⟨a, ha, h⟩ := step hS (by omega)
    exact ⟨_, by rw [Finset.card_insert_of_notMem ha, hc], h⟩

theorem compl {μ : Fin m → ℕ} {μ' : Fin k → ℕ} {U : Matrix (Fin m) (Fin k) K}
    (hst : ∀ (i : ℕ) (v : Fin k → K), (∀ a, μ a < i → (U *ᵥ v) a = 0) → ∀ b, μ' b < i → v b = 0)
    (hk : k + n = m) :
    ∃ (μ'' : Fin n → ℕ) (Q : Matrix (Fin n) (Fin m) K) (R : Matrix (Fin m) (Fin n) K)
      (P : Matrix (Fin k) (Fin m) K), (∀ j, ∃ a, μ'' j = μ a) ∧ Fil μ'' μ Q ∧ Fil μ μ'' R ∧ Fil μ' μ P ∧
      Q * U = 0 ∧ Q * R = 1 ∧ U * P + R * Q = 1 := by
  have h0 : strictOn μ μ' U ∅ := fun i x y hy hz => by
    have y0 : y = 0 := funext fun a => hy a (by simp)
    subst y0
    exact ⟨hst i x fun a ha => by simpa using hz a ha, fun _ _ => rfl⟩
  obtain ⟨S, hc, hS⟩ := exS h0 n (by omega)
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq hc).symm
  let s : Fin n → Fin m := fun j => (e j).1
  have sinj : Function.Injective s := fun a b h => e.injective (Subtype.ext h)
  let R : Matrix (Fin m) (Fin n) K := Matrix.of fun a j => if a = s j then 1 else 0
  have Rs : ∀ (z : Fin n → K) j, (R *ᵥ z) (s j) = z j := fun z j => by
    simp [R, Matrix.mulVec, dotProduct, sinj.eq_iff]
  have RS : ∀ (z : Fin n → K) a, a ∉ S → (R *ᵥ z) a = 0 := fun z a ha => by
    have : ∀ j, a ≠ s j := fun j e' => ha (e' ▸ (e j).2)
    simp [R, Matrix.mulVec, dotProduct, this]
  let ν : Fin k ⊕ Fin n → ℕ := Sum.elim μ' (μ ∘ s)
  let B : Matrix (Fin m) (Fin k ⊕ Fin n) K := Matrix.fromCols U R
  have A : ∀ (i : ℕ) (v : Fin k ⊕ Fin n → K), (∀ a, μ a < i → (B *ᵥ v) a = 0) → ∀ b, ν b < i → v b = 0 := by
    intro i v H b hb
    have eB : B *ᵥ v = U *ᵥ (v ∘ Sum.inl) + R *ᵥ (v ∘ Sum.inr) := by
      exact Matrix.fromCols_mulVec U R v
    obtain ⟨h1, h2⟩ := hS i (v ∘ Sum.inl) (R *ᵥ (v ∘ Sum.inr)) (RS _) fun a ha => by
      rw [← eB]; exact H a ha
    rcases b with b | b
    · exact h1 b hb
    · have := h2 (s b) hb
      rwa [Rs] at this
  have e2 : Fin m ≃ Fin k ⊕ Fin n := Fintype.equivOfCardEq (by simp [hk])
  let B' : Matrix (Fin m) (Fin m) K := B.submatrix id e2
  have Bu : IsUnit B' := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy => ?_
    have hz : B *ᵥ ((x - y) ∘ e2.symm) = 0 := by
      have h1 : B' *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      rw [Matrix.submatrix_mulVec_equiv] at h1
      simpa using h1
    have hb : ∀ b, ((x - y) ∘ e2.symm) b = 0 := fun b =>
      A (ν b + 1) _ (fun a _ => by rw [hz]; rfl) b (Nat.lt_succ_self _)
    refine sub_eq_zero.1 (funext fun a => ?_)
    simpa using hb (e2 a)
  let C : Matrix (Fin k ⊕ Fin n) (Fin m) K := (B'⁻¹).submatrix e2.symm id
  have hd : IsUnit B'.det := (Matrix.isUnit_iff_isUnit_det _).1 Bu
  have hBB : B = B'.submatrix id e2.symm := by ext a b; simp [B']
  have BC : B * C = 1 := by
    rw [hBB, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hd]
    exact Matrix.submatrix_one_equiv (Equiv.refl _)
  have CB : C * B = 1 := by
    rw [hBB]
    refine (Matrix.submatrix_mul _ _ _ id _ Function.bijective_id).symm.trans ?_
    rw [Matrix.nonsing_inv_mul _ hd]
    exact Matrix.submatrix_one_equiv e2.symm
  have fC : ∀ b a, ν b < μ a → C b a = 0 := fun b a hb =>
    A (μ a) (fun b => C b a) (fun a' ha' => by
      have e : a' ≠ a := fun e => by subst e; omega
      change (B * C) a' a = 0
      rw [BC, Matrix.one_apply_ne e]) b hb
  let Q : Matrix (Fin n) (Fin m) K := Matrix.of fun j a => C (Sum.inr j) a
  let P : Matrix (Fin k) (Fin m) K := Matrix.of fun j a => C (Sum.inl j) a
  refine ⟨μ ∘ s, Q, R, P, fun j => ⟨s j, rfl⟩, fun j a h => fC (Sum.inr j) a h, fun a j h => ?_,
    fun b a h => fC (Sum.inl b) a h, ?_, ?_, ?_⟩
  · have e : a ≠ s j := fun e => by subst e; exact lt_irrefl _ h
    simp [R, e]
  · ext i j
    have := congrFun (congrFun CB (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.mul_apply, B, Q] using this
  · ext i j
    have := congrFun (congrFun CB (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.mul_apply, B, Q, Matrix.one_apply] using this
  · ext a a'
    have := congrFun (congrFun BC a) a'
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at this
    simpa [Matrix.add_apply, Matrix.mul_apply, B, P, Q] using this
end field

section ring
variable {A : Type} [CommRing A] {a b c : ℕ}

theorem phi_mul (p : ℕ) {μ₁ : Fin a → ℕ} {μ₂ : Fin b → ℕ} {μ₃ : Fin c → ℕ} {M : Matrix (Fin a) (Fin b) A}
    {N : Matrix (Fin b) (Fin c) A} (f1 : Fil μ₁ μ₂ M) (f2 : Fil μ₂ μ₃ N) :
    weightScaledMatrix p μ₁ μ₃ (M * N) = weightScaledMatrix p μ₁ μ₂ M * weightScaledMatrix p μ₂ μ₃ N := by
  ext i j
  simp only [weightScaledMatrix, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : μ₁ i < μ₂ l
  · simp [f1 i l h1]
  by_cases h2 : μ₂ l < μ₃ j
  · simp [f2 l j h2]
  rw [show μ₁ i - μ₃ j = (μ₁ i - μ₂ l) + (μ₂ l - μ₃ j) by omega, pow_add]
  ring

theorem phi_add (p : ℕ) {μ₁ : Fin a → ℕ} {μ₂ : Fin b → ℕ} (M N : Matrix (Fin a) (Fin b) A) :
    weightScaledMatrix p μ₁ μ₂ (M + N) = weightScaledMatrix p μ₁ μ₂ M + weightScaledMatrix p μ₁ μ₂ N := by
  ext i j
  simp [weightScaledMatrix, mul_add]

theorem phi_one (p : ℕ) (μ : Fin a → ℕ) : weightScaledMatrix p μ μ (1 : Matrix (Fin a) (Fin a) A) = 1 := by
  ext i j
  by_cases e : i = j
  · subst e; simp [weightScaledMatrix]
  · simp [weightScaledMatrix, Matrix.one_apply_ne e]

theorem exists_frobeniusMatrix_quotient (p : ℕ) {m k n : ℕ} (X : GL (Fin m) A) (X' : GL (Fin k) A) {μ : Fin m → ℕ} {μ' : Fin k → ℕ}
    {μ'' : Fin n → ℕ} {U : Matrix (Fin m) (Fin k) A} {Q : Matrix (Fin n) (Fin m) A}
    {R : Matrix (Fin m) (Fin n) A} {P : Matrix (Fin k) (Fin m) A}
    (fU : Fil μ μ' U) (fQ : Fil μ'' μ Q) (fR : Fil μ μ'' R) (fP : Fil μ' μ P)
    (hU : U * X'.val = X.val * weightScaledMatrix p μ μ' U) (QU : Q * U = 0) (QR : Q * R = 1) (one : U * P + R * Q = 1) :
    ∃ X'' : GL (Fin n) A, Q * X.val = X''.val * weightScaledMatrix p μ'' μ Q := by
  have key : weightScaledMatrix p μ μ' U * weightScaledMatrix p μ' μ P + weightScaledMatrix p μ μ'' R * weightScaledMatrix p μ'' μ Q = 1 := by
    rw [← phi_mul p fU fP, ← phi_mul p fR fQ, ← phi_add, one, phi_one]
  have e1 : Q * X.val * weightScaledMatrix p μ μ'' R * weightScaledMatrix p μ'' μ Q = Q * X.val := by
    have h1 := congrArg (Q * X.val * ·) key
    simp only [Matrix.mul_add, Matrix.mul_one] at h1
    have h2 : Q * X.val * (weightScaledMatrix p μ μ' U * weightScaledMatrix p μ' μ P) = 0 := by
      rw [Matrix.mul_assoc Q, ← Matrix.mul_assoc X.val, ← hU, Matrix.mul_assoc U, ← Matrix.mul_assoc Q, QU,
        Matrix.zero_mul]
    rw [h2, zero_add] at h1
    rw [Matrix.mul_assoc (Q * X.val), h1]
  have e2 : Q * X.val * weightScaledMatrix p μ μ'' R * (weightScaledMatrix p μ'' μ Q * (X⁻¹).val * R) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc Q, Units.mul_inv, Matrix.mul_one, QR]
  exact ⟨⟨_, _, e2, mul_eq_one_comm.1 e2⟩, e1.symm⟩
end ring
end LocalGlobalTorsion.T.FilteredComplement
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
variable {p : ℕ} [Fact p.Prime]
def IsFontaineLaffailleRep (h : ℕ) {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (ρ : Γ p → GL (Fin n) A) : Prop :=
  ∃ X μ Y, IsFontaineLaffaille (p := p) h X μ ρ Y
def IsFontaineLaffailleSubquotient (h : ℕ) (E : PadicCoeffField p) (M : Type) [AddCommGroup M] [Module (OE E) M] (a : Γ p → M → M) : Prop :=
  ∃ (m : ℕ) (σ : Γ p → GL (Fin m) (OE E)) (L : Submodule (OE E) (Fin m → OE E)) (π : L →ₗ[OE E] M),
    IsFontaineLaffailleRep h σ ∧ Function.Surjective π ∧ ∀ g (v : L), ∃ hv : (σ g).val *ᵥ v.1 ∈ L, π ⟨_, hv⟩ = a g (π v)
def IsFontaineLaffailleQuotient (h : ℕ) (E : PadicCoeffField p) (M : Type) [AddCommGroup M] [Module (OE E) M] (a : Γ p → M → M) : Prop :=
  ∃ (m : ℕ) (σ : Γ p → GL (Fin m) (OE E)) (π : (Fin m → OE E) →ₗ[OE E] M),
    IsFontaineLaffailleRep h σ ∧ Function.Surjective π ∧ ∀ g v, π ((σ g).val *ᵥ v) = a g (π v)
abbrev colAct {n : ℕ} {A : Type} [CommRing A] (ρ : Γ p → GL (Fin n) A) : Γ p → (Fin n → A) → Fin n → A :=
  fun g v => (ρ g).val *ᵥ v
def IsFiniteLocalResidueAlgebra (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra (OE E) B] : Prop :=
  Finite B ∧ IsLocalRing B ∧ ∀ b : B, ∃ o : OE E, ¬ IsUnit (b - algebraMap _ B o)
variable (p)
def SubquotientClosure : Prop := ∀ (h : ℕ) (E : PadicCoeffField p),
  (∀ (m : ℕ) (σ : Γ p → GL (Fin m) (OE E)), IsFontaineLaffailleRep h σ → IsFontaineLaffailleSubquotient h E (Fin m → OE E) (colAct σ)) ∧
  (∀ (M N : Type) [AddCommGroup M] [Module (OE E) M] [AddCommGroup N] [Module (OE E) N] (a : Γ p → M → M)
    (b : Γ p → N → N) (f : N →ₗ[OE E] M), (∀ g v, f (b g v) = a g (f v)) →
    (Function.Injective f → IsFontaineLaffailleSubquotient h E M a → IsFontaineLaffailleSubquotient h E N b) ∧ (Function.Surjective f → IsFontaineLaffailleSubquotient h E N b → IsFontaineLaffailleSubquotient h E M a)) ∧
  ∀ (ι : Type) [Finite ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module (OE E) (M i)]
    (a : ∀ i, Γ p → M i → M i), (∀ i, IsFontaineLaffailleSubquotient h E (M i) (a i)) → IsFontaineLaffailleSubquotient h E (∀ i, M i) fun g v i => a i g (v i)
def FiniteSubquotientIsQuotient : Prop := ∀ (h : ℕ) (E : PadicCoeffField p) (M : Type) [AddCommGroup M] [Module (OE E) M] (a : Γ p → M → M),
  FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p → Finite M → IsFontaineLaffailleSubquotient h E M a → IsFontaineLaffailleQuotient h E M a
def FontaineLaffailleFiniteFieldQuotient : Prop := ∀ (h m n : ℕ) (K : Type) [Field K] [Algebra ℤ_[p] K] (σ : Γ p → GL (Fin m) K)
  (ρ : Γ p → GL (Fin n) K) (c : Matrix (Fin n) (Fin m) K), Finite K → 4 * h + 7 ≤ p → IsFontaineLaffailleRep h σ →
  Function.Surjective c.mulVecLin → (∀ g, (ρ g).val * c = c * (σ g).val) → IsFontaineLaffailleRep h ρ
def FontaineLaffailleDualNumbers : Prop := ∀ (h m n : ℕ) (K : Type) [Field K] [Algebra ℤ_[p] K] (σ : Γ p → GL (Fin m) K)
  (ρ : Γ p → GL (Fin n) (DualNumber K)) (e : (Fin m → K) ≃ₗ[K] (Fin n → DualNumber K)), Finite K → 4 * h + 7 ≤ p →
  IsFontaineLaffailleRep h σ → (∀ g v, e ((σ g).val *ᵥ v) = (ρ g).val *ᵥ e v) → IsFontaineLaffailleRep h ρ
def Rebase : Prop := ∀ (h n : ℕ) (A K : Type) [CommRing A] [Algebra ℤ_[p] A] [Field K] [Algebra ℤ_[p] K]
  (f : A →ₐ[ℤ_[p]] K) (ρ : Γ p → GL (Fin n) A) (X₀ : GL (Fin n) K) μ Y₀, IsFiniteLocalPadicAlgebra p A → Finite K → 4 * h + 7 ≤ p →
  Function.Surjective f → IsFontaineLaffailleRep h ρ → IsFontaineLaffaille (p := p) h X₀ μ (BreuilKisin.psh f.toRingHom ρ) Y₀ →
  ∃ X Y, IsFontaineLaffaille (p := p) h X μ ρ Y ∧ Matrix.GeneralLinearGroup.map f.toRingHom X = X₀ ∧ Y.map (mx f).R = Y₀
def Grid : Prop := ∀ (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra (OE E) B], FiniteDimensional ℚ_[p] E → IsFiniteLocalResidueAlgebra E B →
  ∃ (S : Type) (_ : Finite S) (C : Subalgebra (OE E) (S → OE E)) (f : C →ₐ[OE E] B), Nonempty S ∧
    Function.Surjective f ∧ IsLocalRing C ∧ ∀ c : C, ∃ o : OE E, ∀ s, ‖((c.1 s : OE E) : Qp p) - o‖ < 1
def FiniteFontaineLaffailleIsSubquotient : Prop := ∀ (h n : ℕ) (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra (OE E) B]
  [IsScalarTower ℤ_[p] (OE E) B] (ρ : Γ p → GL (Fin n) B), FiniteDimensional ℚ_[p] E → h + 2 ≤ p → IsFiniteLocalResidueAlgebra E B →
  IsFontaineLaffailleRep h ρ → IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ)
def SubquotientIsFontaineLaffaille : Prop := ∀ (h n : ℕ) (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra (OE E) B]
  [IsScalarTower ℤ_[p] (OE E) B] (ρ : Γ p → GL (Fin n) B), FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p → IsFiniteLocalResidueAlgebra E B →
  IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ) → IsFontaineLaffailleRep h ρ
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
variable {p : ℕ} [Fact p.Prime]

section blk
variable {a b : ℕ} {R S : Type} [CommRing R] [CommRing S]

def finBlockSumMatrix (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

theorem blk_mul (M M' : Matrix (Fin a) (Fin a) R) (N N' : Matrix (Fin b) (Fin b) R) :
    finBlockSumMatrix M N * finBlockSumMatrix M' N' = finBlockSumMatrix (M * M') (N * N') := by
  simp only [finBlockSumMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem blk_one : finBlockSumMatrix (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp only [finBlockSumMatrix, Matrix.reindex_apply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem blk_map (f : R → S) (h0 : f 0 = 0) (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    (finBlockSumMatrix M N).map f = finBlockSumMatrix (M.map f) (N.map f) := by
  simp only [finBlockSumMatrix, Matrix.reindex_apply]
  rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ h0, Matrix.map_zero _ h0]

theorem blk_smul (c : R) (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    c • finBlockSumMatrix M N = finBlockSumMatrix (c • M) (c • N) := by
  ext i j
  simp only [finBlockSumMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rw [← Matrix.smul_apply, Matrix.fromBlocks_smul, smul_zero, smul_zero]

theorem blk_add (M M' : Matrix (Fin a) (Fin a) R) (N N' : Matrix (Fin b) (Fin b) R) :
    finBlockSumMatrix M N + finBlockSumMatrix M' N' = finBlockSumMatrix (M + M') (N + N') := by
  ext i j
  simp only [finBlockSumMatrix, Matrix.reindex_apply]
  rw [Matrix.add_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
    ← Matrix.add_apply, Matrix.fromBlocks_add]
  simp only [add_zero]

theorem blk_diag (d : Fin a → R) (d' : Fin b → R) :
    finBlockSumMatrix (Matrix.diagonal d) (Matrix.diagonal d') =
      Matrix.diagonal (Sum.elim d d' ∘ finSumFinEquiv.symm) := by
  simp only [finBlockSumMatrix, Matrix.reindex_apply, Matrix.fromBlocks_diagonal]
  rw [Matrix.submatrix_diagonal_equiv]

def finBlockSumGL (X : GL (Fin a) R) (X' : GL (Fin b) R) : GL (Fin (a + b)) R where
  val := finBlockSumMatrix X.val X'.val
  inv := finBlockSumMatrix X⁻¹.val X'⁻¹.val
  val_inv := by rw [blk_mul]; simp [blk_one]
  inv_val := by rw [blk_mul]; simp [blk_one]

theorem blk_left (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (v : Fin (a + b) → R) :
    (fun i => (finBlockSumMatrix A B *ᵥ v) (Fin.castAdd b i)) = A *ᵥ fun i => v (Fin.castAdd b i) := by
  funext i
  simp only [finBlockSumMatrix, Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]

theorem blk_right (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (v : Fin (a + b) → R) :
    (fun i => (finBlockSumMatrix A B *ᵥ v) (Fin.natAdd a i)) = B *ᵥ fun i => v (Fin.natAdd a i) := by
  funext i
  simp only [finBlockSumMatrix, Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec]
  simp [Function.comp_def]
end blk

variable {a b h : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]

def blockSumWeights (μ : Fin a → ℕ) (μ' : Fin b → ℕ) : Fin (a + b) → ℕ := Sum.elim μ μ' ∘ finSumFinEquiv.symm

theorem Pm_block_matrix (X : GL (Fin a) A) (X' : GL (Fin b) A) (μ : Fin a → ℕ) (μ' : Fin b → ℕ) :
    WachFrobeniusMatrix (p := p) (finBlockSumGL X X') (blockSumWeights μ μ') = finBlockSumMatrix (WachFrobeniusMatrix (p := p) X μ) (WachFrobeniusMatrix (p := p) X' μ') := by
  simp only [WachFrobeniusMatrix]
  rw [← blk_mul, blk_diag, ← blk_map _ (map_zero _)]
  congr 2
  funext j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
  cases s <;> simp [blockSumWeights]

theorem isFontaineLaffaille_sum {X : GL (Fin a) A} {X' : GL (Fin b) A} {μ : Fin a → ℕ} {μ' : Fin b → ℕ}
    {ρ : Γ p → GL (Fin a) A} {ρ' : Γ p → GL (Fin b) A} {Y : Matrix (Fin a) (Fin a) (AinfWithCoefficients p A)}
    {Y' : Matrix (Fin b) (Fin b) (AinfWithCoefficients p A)} (H : IsFontaineLaffaille (p := p) h X μ ρ Y) (H' : IsFontaineLaffaille (p := p) h X' μ' ρ' Y') :
    IsFontaineLaffaille (p := p) h (finBlockSumGL X X') (blockSumWeights μ μ') (fun g => finBlockSumGL (ρ g) (ρ' g)) (finBlockSumMatrix Y Y') where
  le := fun j => by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    cases s <;> simp [blockSumWeights, H.le, H'.le]
  phi := by
    rw [blk_map _ (map_zero _), H.phi, H'.phi, Pm_block_matrix, blk_mul]
  inv := by
    obtain ⟨Q, hQ⟩ := H.inv
    obtain ⟨Q', hQ'⟩ := H'.inv
    exact ⟨finBlockSumMatrix Q Q', by rw [blk_mul, hQ, hQ', ← blk_smul, blk_one]⟩
  gal := fun g => by
    obtain ⟨W, hW⟩ := H.gal g
    obtain ⟨W', hW'⟩ := H'.gal g
    refine ⟨finBlockSumMatrix W W', ?_⟩
    change (finBlockSumMatrix (ρ g).val (ρ' g).val).map _ * _ = _
    rw [blk_map _ (map_zero _), blk_map _ (map_zero _), blk_mul, hW, hW', ← blk_one, blk_smul, blk_add, blk_mul]

theorem isFontaineLaffailleRep_sum {ρ : Γ p → GL (Fin a) A} {ρ' : Γ p → GL (Fin b) A} (H : IsFontaineLaffailleRep h ρ) (H' : IsFontaineLaffailleRep h ρ') :
    IsFontaineLaffailleRep h fun g => finBlockSumGL (ρ g) (ρ' g) := by
  obtain ⟨X, μ, Y, f⟩ := H
  obtain ⟨X', μ', Y', f'⟩ := H'
  exact ⟨_, _, _, isFontaineLaffaille_sum f f'⟩

theorem isFontaineLaffailleRep_zero (ρ : Γ p → GL (Fin 0) A) : IsFontaineLaffailleRep h ρ :=
  ⟨1, fun _ => 0, 0,
    { le := fun j => j.elim0
      phi := Matrix.ext fun i => i.elim0
      inv := ⟨0, Matrix.ext fun i => i.elim0⟩
      gal := fun _ => ⟨0, Matrix.ext fun i => i.elim0⟩ }⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {E : PadicCoeffField p}

theorem sq_self {m : ℕ} {σ : Γ p → GL (Fin m) (OE E)} (H : IsFontaineLaffailleRep h σ) :
    IsFontaineLaffailleSubquotient h E (Fin m → OE E) (colAct σ) :=
  ⟨m, σ, ⊤, Submodule.subtype ⊤, H, fun x => ⟨⟨x, trivial⟩, rfl⟩, fun _ _ => ⟨trivial, rfl⟩⟩

section two
variable {M N : Type} [AddCommGroup M] [Module (OE E) M] [AddCommGroup N] [Module (OE E) N]
  {a : Γ p → M → M} {b : Γ p → N → N}

theorem sq_quot (f : N →ₗ[OE E] M) (cm : ∀ g v, f (b g v) = a g (f v)) (hf : Function.Surjective f)
    (H : IsFontaineLaffailleSubquotient h E N b) : IsFontaineLaffailleSubquotient h E M a := by
  obtain ⟨m, σ, L, π, F, hs, hc⟩ := H
  refine ⟨m, σ, L, f ∘ₗ π, F, hf.comp hs, fun g v => ?_⟩
  obtain ⟨hv, e⟩ := hc g v
  exact ⟨hv, by simp [e, cm]⟩

theorem sq_sub (f : N →ₗ[OE E] M) (cm : ∀ g v, f (b g v) = a g (f v)) (hf : Function.Injective f)
    (H : IsFontaineLaffailleSubquotient h E M a) : IsFontaineLaffailleSubquotient h E N b := by
  obtain ⟨m, σ, L, π, F, hs, hc⟩ := H
  let L' : Submodule (OE E) (Fin m → OE E) := ((LinearMap.range f).comap π).map L.subtype
  have hle : L' ≤ L := Submodule.map_subtype_le _ _
  let inc' : L' →ₗ[OE E] L := Submodule.inclusion hle
  have hr : ∀ v : L', π (inc' v) ∈ LinearMap.range f := fun v => by
    obtain ⟨w, hw, e⟩ := v.2
    have : inc' v = w := Subtype.ext e.symm
    rw [this]
    exact hw
  let e := LinearEquiv.ofInjective f hf
  let π' : L' →ₗ[OE E] N := e.symm.toLinearMap ∘ₗ (π ∘ₗ inc').codRestrict _ hr
  have key : ∀ v, f (π' v) = π (inc' v) := fun v => by
    have := congrArg Subtype.val (e.apply_symm_apply ⟨π (inc' v), hr v⟩)
    exact this
  refine ⟨m, σ, L', π', F, fun y => ?_, fun g v => ?_⟩
  · obtain ⟨w, hw⟩ := hs (f y)
    have mem : w.1 ∈ L' := ⟨w, ⟨y, hw.symm⟩, rfl⟩
    refine ⟨⟨w.1, mem⟩, hf ?_⟩
    rw [key, ← hw]
    rfl
  · obtain ⟨hv, e2⟩ := hc g (inc' v)
    have e3 : π ⟨_, hv⟩ = f (b g (π' v)) := by rw [e2, cm, key]
    have mem : (σ g).val *ᵥ v.1 ∈ L' := ⟨⟨_, hv⟩, ⟨_, e3.symm⟩, rfl⟩
    refine ⟨mem, hf ?_⟩
    rw [key, cm, key, ← e2]
    rfl

theorem sq_prod (H : IsFontaineLaffailleSubquotient h E M a) (H' : IsFontaineLaffailleSubquotient h E N b) :
    IsFontaineLaffailleSubquotient h E (M × N) fun g v => (a g v.1, b g v.2) := by
  obtain ⟨m, σ, L, π, F, hs, hc⟩ := H
  obtain ⟨m', σ', L', π', F', hs', hc'⟩ := H'
  let p1 : (Fin (m + m') → OE E) →ₗ[OE E] (Fin m → OE E) := LinearMap.funLeft _ _ (Fin.castAdd m')
  let p2 : (Fin (m + m') → OE E) →ₗ[OE E] (Fin m' → OE E) := LinearMap.funLeft _ _ (Fin.natAdd m)
  let K : Submodule (OE E) (Fin (m + m') → OE E) := L.comap p1 ⊓ L'.comap p2
  let r1 : K →ₗ[OE E] L := (p1 ∘ₗ K.subtype).codRestrict L fun v => v.2.1
  let r2 : K →ₗ[OE E] L' := (p2 ∘ₗ K.subtype).codRestrict L' fun v => v.2.2
  refine ⟨m + m', fun g => finBlockSumGL (σ g) (σ' g), K, (π ∘ₗ r1).prod (π' ∘ₗ r2), isFontaineLaffailleRep_sum F F',
    fun y => ?_, fun g v => ?_⟩
  · obtain ⟨v1, e1⟩ := hs y.1
    obtain ⟨v2, e2⟩ := hs' y.2
    have q1 : p1 (Fin.append v1.1 v2.1) = v1.1 := funext fun i => by
      simp [p1, LinearMap.funLeft_apply]
    have q2 : p2 (Fin.append v1.1 v2.1) = v2.1 := funext fun i => by
      simp [p2, LinearMap.funLeft_apply]
    have mem : Fin.append v1.1 v2.1 ∈ K :=
      ⟨by simp only [Submodule.mem_comap, SetLike.mem_coe, q1, v1.2], by simp only [Submodule.mem_comap, SetLike.mem_coe, q2, v2.2]⟩
    refine ⟨⟨_, mem⟩, Prod.ext ?_ ?_⟩
    · change π (r1 ⟨_, mem⟩) = _
      rw [← e1]
      exact congrArg π (Subtype.ext q1)
    · change π' (r2 ⟨_, mem⟩) = _
      rw [← e2]
      exact congrArg π' (Subtype.ext q2)
  · obtain ⟨hv1, e1⟩ := hc g (r1 v)
    obtain ⟨hv2, e2⟩ := hc' g (r2 v)
    have q1 : p1 ((finBlockSumGL (σ g) (σ' g)).val *ᵥ v.1) = (σ g).val *ᵥ (r1 v).1 := blk_left _ _ _
    have q2 : p2 ((finBlockSumGL (σ g) (σ' g)).val *ᵥ v.1) = (σ' g).val *ᵥ (r2 v).1 := blk_right _ _ _
    have mem : (finBlockSumGL (σ g) (σ' g)).val *ᵥ v.1 ∈ K :=
      ⟨by simp only [Submodule.mem_comap, SetLike.mem_coe, q1, hv1], by simp only [Submodule.mem_comap, SetLike.mem_coe, q2, hv2]⟩
    refine ⟨mem, Prod.ext ?_ ?_⟩
    · change π (r1 ⟨_, mem⟩) = a g (π (r1 v))
      rw [← e1]
      exact congrArg π (Subtype.ext q1)
    · change π' (r2 ⟨_, mem⟩) = b g (π' (r2 v))
      rw [← e2]
      exact congrArg π' (Subtype.ext q2)
end two

theorem sq_pi (ι : Type) [Finite ι] : ∀ (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module (OE E) (M i)]
    (a : ∀ i, Γ p → M i → M i), (∀ i, IsFontaineLaffailleSubquotient h E (M i) (a i)) → IsFontaineLaffailleSubquotient h E (∀ i, M i) fun g v i => a i g (v i) := by
  refine Finite.induction_empty_option (P := fun ι => ∀ (M : ι → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module (OE E) (M i)] (a : ∀ i, Γ p → M i → M i), (∀ i, IsFontaineLaffailleSubquotient h E (M i) (a i)) →
    IsFontaineLaffailleSubquotient h E (∀ i, M i) fun g v i => a i g (v i)) ?_ ?_ ?_ ι
  · intro α β e ih M _ _ a H
    refine sq_quot (LinearEquiv.piCongrLeft (OE E) M e).toLinearMap (fun g v => ?_)
      (LinearEquiv.piCongrLeft (OE E) M e).surjective (ih (fun i => M (e i)) (fun i => a (e i)) fun i => H (e i))
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    have key : ∀ (w : ∀ i, M (e i)) j, (LinearEquiv.piCongrLeft (OE E) M e) w (e j) = w j :=
      fun w j => Equiv.piCongrLeft_apply_apply M e w j
    change (LinearEquiv.piCongrLeft (OE E) M e) _ (e j) = a (e j) g ((LinearEquiv.piCongrLeft (OE E) M e) v (e j))
    rw [key, key]
  · intro M _ _ a _
    exact ⟨0, fun _ => 1, ⊤, 0, isFontaineLaffailleRep_zero _, fun _ => ⟨0, Subsingleton.elim _ _⟩,
      fun _ _ => ⟨trivial, Subsingleton.elim _ _⟩⟩
  · intro α _ ih M _ _ a H
    let f : (M none × ∀ i : α, M (some i)) →ₗ[OE E] ∀ o, M o :=
      { toFun := fun x o => match o with
          | none => x.1
          | some i => x.2 i
        map_add' := fun x y => by funext o; cases o <;> rfl
        map_smul' := fun c x => by funext o; cases o <;> rfl }
    refine sq_quot f (fun g v => ?_) (fun v => ⟨(v none, fun i => v (some i)), ?_⟩)
      (sq_prod (H none) (ih (fun i => M (some i)) (fun i => a (some i)) fun i => H (some i)))
    · funext o; cases o <;> rfl
    · funext o; cases o <;> rfl
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleSubquotient
end
end
