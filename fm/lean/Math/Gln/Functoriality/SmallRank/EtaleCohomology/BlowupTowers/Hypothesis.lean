import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.MixedExtensions
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietoris
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
def IsIntegralOverIdealPow {R : Type} [CommRing R] (I : Ideal R) (M : ℕ) (a : R) : Prop :=
  IsIntegral (reesAlgebra I) (Polynomial.monomial M a)
def EtP (l : ℕ) {S S' : SmallScheme₂} (g : S' ⟶ S) (U : Set S) : Prop :=
  IsFinite g ∧ ∀ W : S.Opens, (W : Set S) = U → Etale (g ∣_ W) ∧
    ∀ y : GPt S, y.pt ∈ W → ¬ l ∣ Nat.card {z : Sp y.Ω ⟶ S' // z ≫ g = y.x}
def StrictLocalisationHypothesis (l : ℕ) {κ : Type} [Field κ] {X : SmallScheme₂} (Z Y : Set X) (x : Sp κ ⟶ X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (g : Sp A ⟶ X) (_ : Etale g) (I : Ideal A) (h : A)
    (R : Type) (_ : CommRing R) (_ : SH R) (s : A →+* R) (φ : R →+* R) (r : IsLocalRing.ResidueField R →+* κ),
    g ⁻¹' Z = PrimeSpectrum.zeroLocus I ∧ g ⁻¹' Y = PrimeSpectrum.zeroLocus {h} ∧
    IsProEt (specMapOfRingHom₂ s) ∧ specMapOfRingHom₂ ((r.comp (IsLocalRing.residue R)).comp s) ≫ g = x ∧
    (∀ a ∈ I, IsIntegralOverIdealPow (I.map s) 2 (φ (s a))) ∧ I.map s ≤ ((I.map s).map φ).radical ∧ Associated (φ (s h)) (s h) ∧
    EtP l (specMapOfRingHom₂ φ) (PrimeSpectrum.zeroLocus (I.map s))ᶜ
def CorrespondenceFixedPointHypothesis (l : ℕ) {κ : Type} [Field κ] {X : SmallScheme₂} (Z Y : Set X) (x : Sp κ ⟶ X) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (g : Sp A ⟶ X) (_ : Etale g) (I : Ideal A) (h a₁ a₂ : A)
    (B : Type) (_ : CommRing B) (p₂ : A →+* B) (b : B) (p₁ : A →+* Localization.Away b) (z : Localization.Away b →+* κ)
    (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (C : SmallScheme₂) (q : C ⟶ Sp B) (σ : Γ → (C ⟶ C)),
    g ⁻¹' Z = PrimeSpectrum.zeroLocus I ∧ g ⁻¹' Y = PrimeSpectrum.zeroLocus {h} ∧
    a₁ ∈ I ∧ a₂ ∈ I ∧ IsSMulRegular A a₁ ∧ IsSMulRegular (A ⧸ Ideal.span {a₁}) a₂ ∧
    p₂.Finite ∧ p₁.Etale ∧ z.comp p₁ = (z.comp (algebraMap B _)).comp p₂ ∧ specMapOfRingHom₂ (z.comp p₁) ≫ g = x ∧
    (∀ a ∈ I, IsIntegralOverIdealPow (I.map p₁) 2 (algebraMap B _ (p₂ a))) ∧
    I.map p₁ ≤ (I.map ((algebraMap B (Localization.Away b)).comp p₂)).radical ∧
    Associated (algebraMap B _ (p₂ h)) (p₁ h) ∧ ¬ l ∣ Nat.card Γ ∧
    Set.range q = (PrimeSpectrum.zeroLocus (I.map p₂))ᶜ ∧ (∀ γ, σ γ ≫ q ≫ specMapOfRingHom₂ p₂ = q ≫ specMapOfRingHom₂ p₂) ∧
    σ 1 = 𝟙 C ∧ (∀ γ γ', σ (γ * γ') = σ γ' ≫ σ γ) ∧
    (∀ (y : GPt C) (y' : Sp y.Ω ⟶ C), y' ≫ q ≫ specMapOfRingHom₂ p₂ = y.x ≫ q ≫ specMapOfRingHom₂ p₂ → ∃! γ, y.x ≫ σ γ = y') ∧
    ∀ W : (Sp A).Opens, (W : Set (Sp A)) = (PrimeSpectrum.zeroLocus I)ᶜ →
      Etale (specMapOfRingHom₂ p₂ ∣_ W) ∧ Etale ((q ≫ specMapOfRingHom₂ p₂) ∣_ W) ∧ IsFinite ((q ≫ specMapOfRingHom₂ p₂) ∣_ W)
variable (Λ : Type) [Field Λ] (l : ℕ)
def KBc {X : SmallScheme₂} (Z Y : Set X) : Prop :=
  ∀ ⦃V : SmallScheme₂⦄ (k : V ⟶ X) [IsOpenImmersion k], Set.range k = Yᶜ →
  ∀ ⦃J : D Λ X⦄ (ι : DerivedArrowOver (𝟙 X) 0 (done Λ X) J), IsSub Z ι → ∀ ⦃J' : D Λ V⦄ (χ : DerivedArrowOver k 0 J' J), χ.IsCartesianOfDegree →
  ∀ ⦃K : D Λ X⦄ (φ : DerivedArrowOver k 0 J' K), φ.IsPush → VanOn K Z
def StrictLocalShriekVanishing : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ)
  [LocallyOfFiniteType f] (Z Y : Set X), IsClosed Z → ∀ (U : X.Opens), (U : Set X) = (Z ∪ Y)ᶜ →
  ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)],
  (∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∈ Z ∩ Y → StrictLocalisationHypothesis l Z Y x) →
  KBc Λ Z Y
def CorrespondenceToStrictLocalisation : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
  (Z Y : Set X) (x : Sp κ ⟶ X), x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∈ Z → CorrespondenceFixedPointHypothesis l Z Y x →
  StrictLocalisationHypothesis l Z Y x
def ProjectivePairStatement : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (Z Y : Set X) (U V : X.Opens), (U : Set X) = (Z ∪ Y)ᶜ → (V : Set X) = Yᶜ → IsAffineOpen V →
  ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)], TrLe f V n → KBc Λ Z Y →
  ∀ ⦃X₀ : SmallScheme₂⦄ (j : X₀ ⟶ X) [IsOpenImmersion j], Set.range j = Zᶜ →
  ∀ ⦃J : D Λ X₀⦄ (ι : DerivedArrowOver (𝟙 X₀) 0 (done Λ X₀) J), IsSub (j ⁻¹' Y) ι → ∀ b : ℤ, b < n → Subsingleton (EtaleHypercohomology J b)
def ProjectiveCorrespondenceStatement : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ), IsProj f →
  ∀ (Z Y : Set X) (U V : X.Opens), (U : Set X) = (Z ∪ Y)ᶜ → (V : Set X) = Yᶜ → IsAffineOpen V →
  ∀ (n : ℕ) [SmoothOfRelativeDimension n (U.ι ≫ f)], TrLe f V n →
  (∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → x (IsLocalRing.closedPoint κ) ∈ Z ∩ Y → CorrespondenceFixedPointHypothesis l Z Y x) →
  ∀ ⦃X₀ : SmallScheme₂⦄ (j : X₀ ⟶ X) [IsOpenImmersion j], Set.range j = Zᶜ →
  ∀ ⦃J : D Λ X₀⦄ (ι : DerivedArrowOver (𝟙 X₀) 0 (done Λ X₀) J), IsSub (j ⁻¹' Y) ι → ∀ b : ℤ, b < n → Subsingleton (EtaleHypercohomology J b)
end EtaleDuality
end
end
section
open Polynomial Finset
noncomputable section
namespace EtaleDuality.IntegralClosureOfIdeal
variable {R : Type} [CommRing R]

theorem exists_eqn {I : Ideal R} {M : ℕ} {a : R} (h : IsIntegralOverIdealPow I M a) :
    ∃ (n : ℕ) (c : ℕ → R), (∀ i, i < n → c i ∈ I ^ ((n - i) * M)) ∧
      a ^ n + ∑ i ∈ range n, c i * a ^ i = 0 := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.natDegree, fun i => ((P.coeff i : reesAlgebra I) : R[X]).coeff ((P.natDegree - i) * M),
    fun i _ => (P.coeff i).2 _, ?_⟩
  have h1 := congrArg (fun q => q.coeff (P.natDegree * M)) h0
  simp only [eval₂_eq_sum_range, sum_range_succ, coeff_add, finsetSum_coeff, coeff_zero] at h1
  have key : ∀ i, i ≤ P.natDegree →
      ((algebraMap (reesAlgebra I) R[X]) (P.coeff i) * monomial M a ^ i).coeff (P.natDegree * M)
        = ((P.coeff i : reesAlgebra I) : R[X]).coeff ((P.natDegree - i) * M) * a ^ i := by
    intro i hi
    have e : P.natDegree * M = (P.natDegree - i) * M + M * i := by
      rw [mul_comm M i, ← add_mul, Nat.sub_add_cancel hi]
    rw [monomial_pow, e]
    exact coeff_mul_monomial _ _ _ _
  rw [key _ le_rfl, sum_congr rfl fun i hi => key i (mem_range.1 hi).le] at h1
  have hl : P.coeff P.natDegree = 1 := hP
  rw [hl] at h1
  simp only [Nat.sub_self, zero_mul, OneMemClass.coe_one, coeff_one_zero, one_mul] at h1
  rw [add_comm]
  exact h1

theorem monic_aux {A : Type} [CommRing A] (n : ℕ) (d : ℕ → A) :
    (X ^ n + ∑ i ∈ range n, C (d i) * X ^ i : A[X]).Monic := by
  refine monic_X_pow_add ?_
  refine (degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun i hi => ?_
  exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 hi))

theorem of_eqn {I : Ideal R} {M : ℕ} {a : R} (n : ℕ) (c : ℕ → R)
    (hc : ∀ i, i < n → c i ∈ I ^ ((n - i) * M))
    (h : a ^ n + ∑ i ∈ range n, c i * a ^ i = 0) : IsIntegralOverIdealPow I M a := by
  classical
  let d : ℕ → reesAlgebra I := fun i => if hi : i < n then
    ⟨monomial ((n - i) * M) (c i), reesAlgebra.monomial_mem.2 (hc i hi)⟩ else 0
  refine ⟨X ^ n + ∑ i ∈ range n, C (d i) * X ^ i, monic_aux n d, ?_⟩
  have key : ∀ i ∈ range n, (algebraMap (reesAlgebra I) R[X]) (d i) * monomial M a ^ i
      = monomial (M * n) (c i * a ^ i) := by
    intro i hi
    have hi' := mem_range.1 hi
    have e : (n - i) * M + M * i = M * n := by
      rw [mul_comm M i, ← add_mul, Nat.sub_add_cancel hi'.le, mul_comm]
    simp only [d, dif_pos hi']
    rw [monomial_pow]
    change monomial _ _ * _ = _
    rw [monomial_mul_monomial, e]
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C]
  rw [sum_congr rfl key, monomial_pow, ← map_sum, ← map_add, h, map_zero]

theorem map_int {R' : Type} [CommRing R'] (ψ : R →+* R') (I : Ideal R) (I' : Ideal R') (M : ℕ) (a : R)
    (hI : I.map ψ ≤ I') (h : IsIntegralOverIdealPow I M a) : IsIntegralOverIdealPow I' M (ψ a) := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  refine of_eqn n (fun i => ψ (c i)) (fun i hi => ?_) ?_
  · refine Ideal.pow_right_mono hI _ ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hc i hi)
  · have := congrArg ψ e
    simpa [map_sum] using this

theorem anti (I : Ideal R) (M M' : ℕ) (a : R) (hM : M' ≤ M) (h : IsIntegralOverIdealPow I M a) : IsIntegralOverIdealPow I M' a := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  exact of_eqn n c (fun i hi => Ideal.pow_le_pow_right (Nat.mul_le_mul_left _ hM) (hc i hi)) e

theorem of_mem {I : Ideal R} {M : ℕ} {a : R} (h : a ∈ I ^ M) : IsIntegralOverIdealPow I M a :=
  isIntegral_algebraMap (R := reesAlgebra I) (x := ⟨monomial M a, reesAlgebra.monomial_mem.2 h⟩)

theorem add_int {I : Ideal R} {M : ℕ} {a b : R} (ha : IsIntegralOverIdealPow I M a) (hb : IsIntegralOverIdealPow I M b) : IsIntegralOverIdealPow I M (a + b) := by
  unfold IsIntegralOverIdealPow at *
  rw [map_add]
  exact ha.add hb

theorem mul_int {I : Ideal R} {M N : ℕ} {a b : R} (ha : IsIntegralOverIdealPow I M a) (hb : IsIntegralOverIdealPow I N b) :
    IsIntegralOverIdealPow I (M + N) (a * b) := by
  unfold IsIntegralOverIdealPow at *
  rw [← monomial_mul_monomial]
  exact ha.mul hb

theorem span (I : Ideal R) (M : ℕ) (s : Set R) (h : ∀ a ∈ s, IsIntegralOverIdealPow I M a) :
    ∀ a ∈ Ideal.span s, IsIntegralOverIdealPow I M a := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact of_mem (Ideal.zero_mem _) |> fun h => by simpa using h
  | add x y _ _ hx hy => exact add_int hx hy
  | smul r x _ hx =>
    have := mul_int (of_mem (I := I) (M := 0) (a := r) (by simp)) hx
    simpa using this

end EtaleDuality.IntegralClosureOfIdeal
end
end
section
open Polynomial Finset
noncomputable section
namespace EtaleDuality.IntegralDependenceIteration
open EtaleDuality.IntegralClosureOfIdeal
variable {R : Type} [CommRing R]

theorem rad_int (I : Ideal R) (M : ℕ) (a : R) (hM : 0 < M) (h : IsIntegralOverIdealPow I M a) : a ∈ I.radical := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  refine ⟨n, ?_⟩
  rw [eq_neg_of_add_eq_zero_left e]
  refine I.neg_mem (I.sum_mem fun i hi => I.mul_mem_right _ ?_)
  have hi' := mem_range.1 hi
  exact Ideal.pow_le_self (Nat.mul_ne_zero (by omega) hM.ne') (hc i hi')

theorem div_int (s : R) (M : ℕ) (a : R) (w : Localization.Away s) (h : IsIntegralOverIdealPow (Ideal.span {s}) M a)
    (hw : w * algebraMap R _ s ^ M = algebraMap R _ a) : IsIntegral R w := by
  obtain ⟨n, c, hc, e⟩ := exists_eqn h
  have hd : ∀ i, ∃ d : R, i < n → c i = d * s ^ ((n - i) * M) := by
    intro i
    by_cases hi : i < n
    · have := hc i hi
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
      obtain ⟨d, hd⟩ := this
      exact ⟨d, fun _ => hd.symm⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose d hd using hd
  refine ⟨X ^ n + ∑ i ∈ range n, C (d i) * X ^ i, monic_aux n d, ?_⟩
  set u := algebraMap R (Localization.Away s) s with hu
  have hunit : IsUnit (u ^ (n * M)) := (IsLocalization.Away.algebraMap_isUnit s).pow _
  refine hunit.mul_left_cancel ?_
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, mul_zero]
  have e2 := congrArg (algebraMap R (Localization.Away s)) e
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, ← hw] at e2
  rw [← e2, mul_add, mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm]
    rw [mul_comm M n]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    have e3 : n * M = (n - i) * M + M * i := by
      rw [mul_comm M i, ← add_mul, Nat.sub_add_cancel hi'.le]
    rw [hd i hi', map_mul, map_pow, e3, pow_add, mul_pow, ← hu, ← pow_mul]
    ring

theorem pow_int {I J : Ideal R} (h : ∀ x ∈ J, IsIntegralOverIdealPow I 2 x) (i : ℕ) :
    ∀ x ∈ J ^ i, IsIntegralOverIdealPow I (i * 2) x := by
  induction i with
  | zero => intro x _; exact of_mem (by simp)
  | succ i ih =>
    intro x hx
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have := mul_int (ih a ha) (h b hb)
      rwa [← add_one_mul] at this
    | add x _ y _ hx hy => exact add_int hx hy

theorem expand_int {I J : Ideal R} (h : ∀ x ∈ J, IsIntegralOverIdealPow I 2 x) (f : R[X]) (hf : f ∈ reesAlgebra J) :
    IsIntegral (reesAlgebra I) (expand R 2 f) := by
  rw [f.as_sum_support, map_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [expand_monomial]
  exact pow_int h i _ (hf i)

theorem trans {I J : Ideal R} (h : ∀ x ∈ J, IsIntegralOverIdealPow I 2 x) (N : ℕ) (b : R) (hb : IsIntegralOverIdealPow J N b) :
    IsIntegralOverIdealPow I (N * 2) b := by
  let E : reesAlgebra J →+* integralClosure (reesAlgebra I) R[X] :=
    RingHom.codRestrict ((expand R 2 : R[X] →ₐ[R] R[X]).toRingHom.comp (reesAlgebra J).val.toRingHom)
      (integralClosure (reesAlgebra I) R[X]) fun f => expand_int h f.1 f.2
  have h1 : IsIntegral (integralClosure (reesAlgebra I) R[X]) (expand R 2 (monomial N b)) :=
    IsIntegral.map_of_comp_eq E (expand R 2 : R[X] →ₐ[R] R[X]).toRingHom rfl hb
  rw [expand_monomial] at h1
  exact isIntegral_trans (A := integralClosure (reesAlgebra I) R[X]) _ h1

theorem iter (I : Ideal R) (φ : R →+* R) (h : ∀ a ∈ I, IsIntegralOverIdealPow I 2 (φ a)) (m : ℕ) :
    ∀ a ∈ I, IsIntegralOverIdealPow I (2 ^ m) ((φ ^ m) a) := by
  have hJ : ∀ x ∈ I.map φ, IsIntegralOverIdealPow I 2 x := by
    refine span I 2 _ ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  induction m with
  | zero => intro a ha; exact of_mem (by simpa using ha)
  | succ m ih =>
    intro a ha
    have e : (φ ^ (m + 1)) a = φ ((φ ^ m) a) := by rw [pow_succ']; rfl
    rw [e, pow_succ]
    exact trans hJ _ _ (map_int φ I _ _ _ le_rfl (ih a ha))

end EtaleDuality.IntegralDependenceIteration
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructibleComplexes
open ConstructibleTriangles
variable {Λ : Type} [Field Λ] {X Y : SmallScheme₂}

theorem consD_single_iff (hB : StBasic Λ) (F : Sh Λ X) : IsConstructibleComplex ((singleTerm₂ Λ X).obj F) ↔ Cons F := by
  refine ⟨fun h => cons_iso hB (cohomologySheafSingleIso F) (h.2 0), fun h => ⟨⟨0, 0, inferInstance, inferInstance⟩, fun n => ?_⟩⟩
  by_cases hn : n = 0
  · subst hn; exact cons_iso hB (cohomologySheafSingleIso F).symm h
  · exact cons_of_isZero (cohomologySheafSingleIso_zero F n hn)

theorem constructible_constant_complex (hB : StBasic Λ) (X : SmallScheme₂) [CompactSpace X] : IsConstructibleComplex (done Λ X) :=
  (consD_single_iff hB _).2 (hB.2.2.2.1 X (ModuleCat.of Λ Λ))

theorem constructible_of_isZero (K : D Λ X) (h : IsZero K) : IsConstructibleComplex K := by
  have hz : ∀ n, IsZero (hs K n) := fun n => (DerivedCategory.homologyFunctor (Sh Λ X) n).map_isZero h
  exact ⟨(bd_iff K).2 ⟨0, 0, fun n _ => hz n, fun n _ => hz n⟩, fun n => cons_of_isZero (hz n)⟩

theorem consD_of_isCartesianOfDegree (hB : StBasic Λ) {f : X ⟶ Y} [QuasiCompact f] {n : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f n K L)
    (h : φ.IsCartesianOfDegree) (hL : IsConstructibleComplex L) : IsConstructibleComplex K := by
  have e : ∀ k, hs K k ≅ (pb Λ f).obj (hs L (k - n)) := fun k => cohomologySheafCartesianIso φ h (k - n) k (by omega)
  obtain ⟨a, b, l, u⟩ := (bd_iff L).1 hL.1
  refine ⟨(bd_iff K).2 ⟨a + n, b + n, fun k hk => ?_, fun k hk => ?_⟩, fun k => ?_⟩
  · exact (e k).isZero_iff.2 ((pb Λ f).map_isZero (l _ (by omega)))
  · exact (e k).isZero_iff.2 ((pb Λ f).map_isZero (u _ (by omega)))
  · exact cons_iso hB (e k).symm (hB.2.2.1 f _ (hL.2 _))

theorem constructible_iff_of_isCartesianOfDegree (hB : StBasic Λ) {n : ℤ} {K L : D Λ X} (φ : DerivedArrowOver (𝟙 X) n K L) (h : φ.IsCartesianOfDegree) : IsConstructibleComplex K ↔ IsConstructibleComplex L := by
  refine ⟨fun hK => ?_, consD_of_isCartesianOfDegree hB φ h⟩
  have e : ∀ m, hs L m ≅ hs K (n + m) := fun m => ((etalePullbackIdIso Λ X).app _).symm ≪≫ (cohomologySheafCartesianIso φ h m (n + m) rfl).symm
  obtain ⟨a, b, l, u⟩ := (bd_iff K).1 hK.1
  refine ⟨(bd_iff L).2 ⟨a - n, b - n, fun k hk => ?_, fun k hk => ?_⟩, fun k => ?_⟩
  · exact (e k).isZero_iff.2 (l _ (by omega))
  · exact (e k).isZero_iff.2 (u _ (by omega))
  · exact cons_iso hB (e k).symm (hK.2 _)

variable {K₁ K₂ K₃ : D Λ X}

theorem constructible_two_out_of_three [IsQuasiCompactSeparated X] [IsNoetherian X] (hN : ConstructibleIffNoetherian Λ) (hL : NoetherianObjectLocal Λ) (T : Tri K₁ K₂ K₃) :
    (IsConstructibleComplex K₂ → IsConstructibleComplex K₃ → IsConstructibleComplex K₁) ∧ (IsConstructibleComplex K₁ → IsConstructibleComplex K₃ → IsConstructibleComplex K₂) ∧ (IsConstructibleComplex K₁ → IsConstructibleComplex K₂ → IsConstructibleComplex K₃) := by
  have E := tri_exact T IsNoetherianObject (fun S h a b => hL.2.2.1 S h a b)
  refine ⟨fun h₂ h₃ => ⟨(tri_bd T).1 h₂.1 h₃.1, fun n => ?_⟩, fun h₁ h₃ => ⟨(tri_bd T).2.1 h₁.1 h₃.1, fun n => ?_⟩,
    fun h₁ h₂ => ⟨(tri_bd T).2.2 h₁.1 h₂.1, fun n => ?_⟩⟩
  · have := (E (n - 1)).2.2
    rw [sub_add_cancel] at this
    exact (hN _).2 (this ((hN _).1 (h₃.2 _)) ((hN _).1 (h₂.2 _)))
  · exact (hN _).2 ((E n).1 ((hN _).1 (h₁.2 _)) ((hN _).1 (h₃.2 _)))
  · exact (hN _).2 ((E n).2.1 ((hN _).1 (h₂.2 _)) ((hN _).1 (h₁.2 _)))

theorem iso₁ (T : Tri K₁ K₂ K₃) (m : ℤ) (h : IsZero (hs K₃ (m - 1))) (h' : IsZero (hs K₃ m)) :
    Nonempty (hs K₁ m ≅ hs K₂ m) := by
  obtain ⟨a, b, c, hT, -, -, -⟩ := T.dist
  have e₁ := DerivedCategory.HomologySequence.exact₁ _ hT (m - 1) m (by omega)
  have e₂ := DerivedCategory.HomologySequence.exact₂ _ hT m
  have m₁ : Mono ((DerivedCategory.homologyFunctor (Sh Λ X) m).map a) := e₁.mono_g (h.eq_of_src _ _)
  have m₂ : Epi ((DerivedCategory.homologyFunctor (Sh Λ X) m).map a) := e₂.epi_f (h'.eq_of_tgt _ _)
  have m₃ : IsIso ((DerivedCategory.homologyFunctor (Sh Λ X) m).map a) := isIso_of_mono_of_epi _
  exact ⟨asIso ((DerivedCategory.homologyFunctor (Sh Λ X) m).map a)⟩

theorem iso₃ (T : Tri K₁ K₂ K₃) (m : ℤ) (h : IsZero (hs K₁ m)) (h' : IsZero (hs K₁ (m + 1))) :
    Nonempty (hs K₂ m ≅ hs K₃ m) := by
  obtain ⟨a, b, c, hT, -, -, -⟩ := T.dist
  have e₂ := DerivedCategory.HomologySequence.exact₂ _ hT m
  have e₃ := DerivedCategory.HomologySequence.exact₃ _ hT m (m + 1) rfl
  have m₁ : Mono ((DerivedCategory.homologyFunctor (Sh Λ X) m).map b) := e₂.mono_g (h.eq_of_src _ _)
  have m₂ : Epi ((DerivedCategory.homologyFunctor (Sh Λ X) m).map b) := e₃.epi_f (h'.eq_of_tgt _ _)
  have m₃ : IsIso ((DerivedCategory.homologyFunctor (Sh Λ X) m).map b) := isIso_of_mono_of_epi _
  exact ⟨asIso ((DerivedCategory.homologyFunctor (Sh Λ X) m).map b)⟩

theorem constructible_iff_truncations (hB : StBasic Λ) {K₁ K K₃ : D Λ X} (n : ℤ) (T : Tri K₁ K K₃) (h₁ : K₁.IsLE n) (h₃ : K₃.IsGE (n + 1)) :
    IsConstructibleComplex K ↔ IsConstructibleComplex K₁ ∧ IsConstructibleComplex K₃ := by
  have z₁ : ∀ m, n < m → IsZero (hs K₁ m) := fun m hm => DerivedCategory.isZero_of_isLE _ n m hm
  have z₃ : ∀ m, m ≤ n → IsZero (hs K₃ m) := fun m hm => DerivedCategory.isZero_of_isGE _ (n + 1) m (by omega)
  have i₁ : ∀ m, m ≤ n → Nonempty (hs K₁ m ≅ hs K m) := fun m hm => iso₁ T m (z₃ _ (by omega)) (z₃ _ hm)
  have i₃ : ∀ m, n < m → Nonempty (hs K m ≅ hs K₃ m) := fun m hm => iso₃ T m (z₁ _ hm) (z₁ _ (by omega))
  constructor
  · intro hK
    obtain ⟨a, b, l, u⟩ := (bd_iff K).1 hK.1
    refine ⟨⟨(bd_iff _).2 ⟨a, n, fun m hm => ?_, z₁⟩, fun m => ?_⟩, ⟨(bd_iff _).2 ⟨n + 1, b, fun m hm => z₃ m (by omega), fun m hm => ?_⟩, fun m => ?_⟩⟩
    · rcases le_or_gt m n with h | h
      · obtain ⟨e⟩ := i₁ m h; exact e.isZero_iff.2 (l m hm)
      · exact z₁ m h
    · rcases le_or_gt m n with h | h
      · obtain ⟨e⟩ := i₁ m h; exact cons_iso hB e.symm (hK.2 m)
      · exact cons_of_isZero (z₁ m h)
    · rcases le_or_gt m n with h | h
      · exact z₃ m h
      · obtain ⟨e⟩ := i₃ m h; exact e.symm.isZero_iff.2 (u m hm)
    · rcases le_or_gt m n with h | h
      · exact cons_of_isZero (z₃ m h)
      · obtain ⟨e⟩ := i₃ m h; exact cons_iso hB e (hK.2 m)
  · rintro ⟨c₁, c₃⟩
    refine ⟨(tri_bd T).2.1 c₁.1 c₃.1, fun m => ?_⟩
    rcases le_or_gt m n with h | h
    · obtain ⟨e⟩ := i₁ m h; exact cons_iso hB e (c₁.2 m)
    · obtain ⟨e⟩ := i₃ m h; exact cons_iso hB e.symm (c₃.2 m)

theorem constructible_devissage_on_amplitude (hB : StBasic Λ) (P : D Λ X → Prop) (iso : ∀ ⦃K L : D Λ X⦄ (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L), a.IsCartesianOfDegree → (P K ↔ P L))
    (ext : ∀ ⦃K₁ K₂ K₃ : D Λ X⦄, Tri K₁ K₂ K₃ → IsConstructibleComplex K₁ → IsConstructibleComplex K₃ → P K₁ → P K₃ → P K₂)
    (sh : ∀ F, Cons F → P ((EtaleCohomologyTheory.singleTerm₂ Λ X).obj F)) :
    ∀ (d : ℕ) (K : D Λ X) (a b : ℤ), K.IsGE a → K.IsLE b → b - a ≤ d → IsConstructibleComplex K → P K := by
  have base : ∀ (K : D Λ X) (a b : ℤ), K.IsGE a → K.IsLE b → b ≤ a → IsConstructibleComplex K → P K := by
    intro K a b h₁ h₂ hab hK
    have h₃ : K.IsLE a := DerivedCategory.TStructure.t.isLE_of_le K b a hab
    obtain ⟨F, c, hc⟩ := exists_single_isCartesianOfDegree K a
    have e : hs K a ≅ F := cohomologySheafCartesianIso c hc 0 a (by omega) ≪≫ (etalePullbackIdIso Λ X).app _ ≪≫ cohomologySheafSingleIso F
    exact (iso a c hc).2 (sh F (cons_iso hB e (hK.2 a)))
  intro d
  induction d with
  | zero => intro K a b h₁ h₂ h₃ h₄; exact base K a b h₁ h₂ (by simpa using h₃) h₄
  | succ d ih =>
    intro K a b h₁ h₂ h₃ h₄
    rcases le_or_gt b a with hab | hab
    · exact base K a b h₁ h₂ hab h₄
    obtain ⟨K₁, K₃, T, l₁, g₃, gg, ll⟩ := exists_trunc K (b - 1)
    obtain ⟨c₁, c₃⟩ := (constructible_iff_truncations hB (b - 1) T l₁ g₃).1 h₄
    rw [sub_add_cancel] at g₃
    exact ext T c₁ c₃ (ih K₁ a (b - 1) (gg a h₁) l₁ (by push_cast at h₃; omega) c₁)
      (base K₃ b b g₃ (ll b h₂) le_rfl c₃)

theorem consD_induction (hB : StBasic Λ) (P : D Λ X → Prop) (iso : ∀ ⦃K L : D Λ X⦄ (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L), a.IsCartesianOfDegree → (P K ↔ P L))
    (ext : ∀ ⦃K₁ K₂ K₃ : D Λ X⦄, Tri K₁ K₂ K₃ → IsConstructibleComplex K₁ → IsConstructibleComplex K₃ → P K₁ → P K₃ → P K₂)
    (sh : ∀ F, Cons F → P ((EtaleCohomologyTheory.singleTerm₂ Λ X).obj F)) (K : D Λ X) (hK : IsConstructibleComplex K) : P K := by
  obtain ⟨a, b, ha, hb⟩ := hK.1
  exact constructible_devissage_on_amplitude hB P iso ext sh (b - a).toNat K a b ha hb (by omega) hK

theorem vanOn_hs {K : D Λ X} {T : Set X} (h : VanOn K T) (n : ℤ) : VanOn ((singleTerm₂ Λ X).obj (hs K n)) T := by
  intro x hx
  have h₁ := (isZero_map_iff_3a (pb Λ x.x) K).1 (h x hx) n
  exact (((pb Λ x.x).mapDerivedCategorySingleFunctor 0).app (hs K n)).isZero_iff.2 ((singleTerm₂ Λ _).map_isZero h₁)

theorem lift_etale {V : SmallScheme₂} (g : V ⟶ X) [Etale g] (x : GPt X) (hx : x.pt ∈ Set.range g) : ∃ y : Sp x.Ω ⟶ V, y ≫ g = x.x := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := x.x) v (IsLocalRing.closedPoint x.Ω) hv
  obtain ⟨σ, hσ⟩ := exists_sec_pt (pullback.snd g x.x) z hz
  refine ⟨σ ≫ pullback.fst g x.x, ?_⟩
  rw [Category.assoc, pullback.condition, reassoc_of% hσ]

theorem constructible_extensionByZero (hB : StBasic Λ) {U : SmallScheme₂} (j : U ⟶ X) [IsOpenImmersion j] {K : D Λ U} {L : D Λ X} (φ : DerivedArrowOver j 0 K L)
    (h : φ.IsExt0) (hK : IsConstructibleComplex K) : IsConstructibleComplex L := by
  obtain ⟨a, b, ha, hb⟩ := hK.1
  refine ⟨⟨a, b, isGE_of_isExt0 h a, isLE_of_isExt0 h b⟩, fun n => ?_⟩
  refine hB.2.2.2.2 (hs L n) Unit (fun _ => U) (fun _ => j)
    (fun _ => cons_iso hB (cohomologySheafCartesianIso φ h.1 n n (zero_add n)) (hK.2 n)) ?_
  simp only [Set.iUnion_const]
  exact vanOn_hs h.2 n

theorem constructible_of_etale_family (hB : StBasic Λ) (K : D Λ X) (ι : Type) [Finite ι] (V : ι → SmallScheme₂) (g : ∀ i, V i ⟶ X) [∀ i, Etale (g i)]
    (hc : ∀ i, IsConstructibleComplex ((derivedEtalePullback Λ (g i)).obj K)) (hv : VanOn K (⋃ i, Set.range (g i))ᶜ) : IsConstructibleComplex K := by
  choose a b ha hb using fun i => (hc i).1
  obtain ⟨A, hA⟩ := (Set.finite_range a).bddBelow
  obtain ⟨B, hB'⟩ := (Set.finite_range b).bddAbove
  have key : ∀ (x : GPt X), (IsZero ((derivedEtalePullback Λ x.x).obj K)) ∨ ∃ i, ∃ y : Sp x.Ω ⟶ V i, y ≫ g i = x.x := by
    intro x
    by_cases hx : x.pt ∈ ⋃ i, Set.range (g i)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact Or.inr ⟨i, lift_etale (g i) x hi⟩
    · exact Or.inl (hv x hx)
  refine ⟨⟨A, B, isGE_of_small K A fun x _ => ?_, isLE_of_small K B fun x _ => ?_⟩, fun n => ?_⟩
  · rcases key x with h | ⟨i, y, hy⟩
    · exact (DerivedCategory.isGE_iff _ _).2 fun m _ => (DerivedCategory.homologyFunctor _ m).map_isZero h
    · have : ((derivedEtalePullback Λ (g i)).obj K).IsGE A :=
        DerivedCategory.TStructure.t.isGE_of_ge _ A (a i) (hA ⟨i, rfl⟩)
      exact EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.tr_isCartesianOfDegree K y (g i) x.x hy) A A (add_zero A)
  · rcases key x with h | ⟨i, y, hy⟩
    · exact (DerivedCategory.isLE_iff _ _).2 fun m _ => (DerivedCategory.homologyFunctor _ m).map_isZero h
    · have : ((derivedEtalePullback Λ (g i)).obj K).IsLE B :=
        DerivedCategory.TStructure.t.isLE_of_le _ (b i) B (hB' ⟨i, rfl⟩)
      exact EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.tr_isCartesianOfDegree K y (g i) x.x hy) B B (add_zero B)
  · exact hB.2.2.2.2 (hs K n) ι V g
      (fun i => cons_iso hB (dHomIso_3a (pb Λ (g i)) K n) ((hc i).2 n)) (vanOn_hs hv n)

end ConstructibleComplexes
end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructibleRestriction
open ConstructibleTriangles ConstructibleComplexes
variable {Λ : Type} [Field Λ] {X Y : SmallScheme₂}

theorem constructible_of_isSub [IsQuasiCompactSeparated X] [IsNoetherian X] (hB : StBasic Λ) (T : Set X) (hT : IsClosed T) {K J : D Λ X} (hK : IsConstructibleComplex K)
    (ι : DerivedArrowOver (𝟙 X) 0 K J) (hι : IsSub T ι) : IsConstructibleComplex J := by
  let U : X.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
  have hU : Set.range U.ι = Tᶜ := by simp [U]
  have : QuasiCompact U.ι := inferInstance
  have h' : IsSub (Set.range U.ι)ᶜ ι := by rw [hU, compl_compl]; exact hι
  exact constructible_extensionByZero hB U.ι _ (h'.isExt0 U.ι (DerivedArrowOver.cart_isCartesianOfDegree _ K)) (consD_of_isCartesianOfDegree hB _ (DerivedArrowOver.cart_isCartesianOfDegree U.ι K) hK)

theorem constructible_of_isRes [IsQuasiCompactSeparated X] [IsNoetherian X] (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) (hL : NoetherianObjectLocal Λ) (T : Set X) (hT : IsClosed T)
    {K P : D Λ X} (hK : IsConstructibleComplex K) (ρ : DerivedArrowOver (𝟙 X) 0 P K) (hρ : IsRes T ρ) : IsConstructibleComplex P := by
  obtain ⟨J, P₀, R, hs, hr, -, -⟩ := exists_res_tri hT K
  have hP₀ : IsConstructibleComplex P₀ := (constructible_two_out_of_three hN hL R).2.2 (constructible_of_isSub hB T hT hK _ hs) hK
  obtain ⟨ψ, hψ, -⟩ := IsRes.lift (DerivedArrowOver.id K) hρ hr hT (fun _ h => h)
  exact (constructible_iff_of_isCartesianOfDegree hB ψ (IsRes.lift_isCartesianOfDegree (DerivedArrowOver.id K) hρ hr (DerivedArrowOver.id_isCartesianOfDegree K) hψ)).2 hP₀

end ConstructibleRestriction
open ConstructibleTriangles ConstructibleComplexes ConstructibleRestriction
variable {Λ : Type} [Field Λ]

theorem constructibleComplexCalculus_of_noetherian (hB : StBasic Λ) (hN : ConstructibleIffNoetherian Λ) (hL : NoetherianObjectLocal Λ) : ConstructibleComplexCalculus Λ where
  singleTerm₂ _ F := consD_single_iff hB F
  done X _ := constructible_constant_complex hB X
  zero _ K h := constructible_of_isZero K h
  cart _ _ f _ _ _ _ φ h hL' := consD_of_isCartesianOfDegree hB φ h hL'
  iso _ _ _ _ φ h := constructible_iff_of_isCartesianOfDegree hB φ h
  tri _ _ _ _ _ _ T := constructible_two_out_of_three hN hL T
  trunc _ _ _ _ n T h₁ h₃ := constructible_iff_truncations hB n T h₁ h₃
  loc _ K ι _ V g _ hc hv := constructible_of_etale_family hB K ι V g hc hv
  ext0 _ _ j _ _ _ φ h hK := constructible_extensionByZero hB j φ h hK
  res _ _ _ T hT _ hK := ⟨fun _ ρ hρ => constructible_of_isRes hB hN hL T hT hK ρ hρ, fun _ ι hι => constructible_of_isSub hB T hT hK ι hι⟩
  dev _ P iso ext sh K hK := consD_induction hB P iso ext sh K hK

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace FinitePushforwardVanishing
open ConstructibleTriangles ConstructibleComplexes
variable {Λ : Type} [Field Λ] {X Y T W : SmallScheme₂}

theorem sub_clopen (j : W ⟶ T) [IsOpenImmersion j] (hc : IsClosed (Set.range j)) (K : D Λ X) (t : T ⟶ X) (s : W ⟶ X)
    (hs : j ≫ t = s) (n : ℤ) (h : Subsingleton (PullbackHypercohomologyAlong K t n)) : Subsingleton (PullbackHypercohomologyAlong K s n) := by
  have hcl : IsClosed (Set.range j)ᶜ := (j.isOpenEmbedding.isOpen_range).isClosed_compl
  obtain ⟨J, P, R, hsub, hres, -, -⟩ := exists_res_tri hcl (done Λ T)
  have he : ((DerivedArrowOver.u j).comp R.a j 0).IsExt0 := hsub.isExt0 j (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hcz : R.c = 0 := by
    refine DerivedArrowOver.eq_zero_of_van (T := Set.range j) R.c hc hsub.1 ?_ (fun _ h => h)
    have := hres.1
    rwa [compl_compl] at this
  have hz : ∀ x : DerivedArrowOver (𝟙 T) n ((derivedEtalePullback Λ t).obj K) J, x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := R.hom_pullback_exact_one (𝟙 T) n (n + 1) rfl _ x (by rw [hcz, DerivedArrowOver.comp_zero])
    rw [← hy, Subsingleton.elim (α := PullbackHypercohomologyAlong K t n) y 0, DerivedArrowOver.zero_comp]
  refine ⟨fun a b => (theta3e he K t s hs n).injective ?_⟩
  rw [hz (theta3e he K t s hs n a), hz (theta3e he K t s hs n b)]

theorem discrete_of_finite {Ω : Type} [Field Ω] (p : T ⟶ Sp Ω) [IsFinite p] : DiscreteTopology T := by
  have : IsAffine T := isAffine_of_isAffineHom p
  obtain ⟨B, _, _, e, he⟩ := exists_spec_model4h p
  have hs : specMapOfRingHom₂ (algebraMap Ω B) = e.inv ≫ p := by rw [he, Iso.inv_hom_id_assoc]
  have hI : IsFinite (specMapOfRingHom₂ (algebraMap Ω B)) := hs ▸ inferInstance
  have hf : (algebraMap Ω B).Finite := by
    have := (IsFinite.SpecMap_iff _).1 hI
    simpa using this
  have : Module.Finite Ω B := by
    rw [← RingHom.finite_algebraMap] ; exact hf
  have : IsArtinianRing B := isArtinian_of_tower Ω inferInstance
  have : DiscreteTopology (Sp B) := inferInstanceAs (DiscreteTopology (PrimeSpectrum B))
  exact e.hom.homeomorph.isEmbedding.discreteTopology

theorem subsingleton_cohomology_of_isZero₆ {K : D Λ X} (h : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) :=
  (sub_iff_3a K n).2 fun _ => ((shiftFunctor (D Λ X) n).map_isZero h).eq_of_tgt _ _

theorem isZero_of_push (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X) (h : IsZero ((push Λ ν).obj F)) : IsZero F := by
  have key : IsZero ((singleTerm₂ Λ X).obj F) := by
    refine isZero_of_small _ fun x _ => ?_
    have sq := IsPullback.of_hasPullback ν (x.x ≫ ν)
    obtain ⟨φ', hBC⟩ := exists_isBC_cart sq (DerivedArrowOver.ofSh ((etalePullbackPushAdj Λ ν).counit.app F))
    have hφ' : φ'.IsPush := baseChangeAlong_integral ν (x.x ≫ ν) φ' _ _ _ hBC (bounded_single₂ F) (counit_isPush_of_isIntegralHom ν F)
    have hL : IsZero ((derivedEtalePullback Λ (x.x ≫ ν)).obj ((singleTerm₂ Λ Y).obj ((push Λ ν).obj F))) :=
      (derivedEtalePullback Λ (x.x ≫ ν)).map_isZero ((singleTerm₂ Λ Y).map_isZero h)
    have hHH : ∀ n, Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (pullback.fst ν (x.x ≫ ν)) n) := fun n =>
      haveI := subsingleton_cohomology_of_isZero₆ hL n
      (hφ'.acyc n n (zero_add n)).2.subsingleton
    have hdisc := discrete_of_finite (pullback.snd ν (x.x ≫ ν))
    let σ : Sp x.Ω ⟶ pullback ν (x.x ≫ ν) := pullback.lift x.x (𝟙 _) (by simp)
    let O : (pullback ν (x.x ≫ ν)).Opens := ⟨{σ (IsLocalRing.closedPoint x.Ω)}, isOpen_discrete _⟩
    have hr : Set.range O.ι = {σ (IsLocalRing.closedPoint x.Ω)} := by simp [O]
    obtain ⟨y, hy⟩ := lift3e O.ι σ (by rw [hr]; rfl)
    have hsec : y ≫ O.ι ≫ pullback.snd ν (x.x ≫ ν) = 𝟙 _ := by
      rw [reassoc_of% hy]; exact pullback.lift_snd _ _ _
    have hsub : Subsingleton O := inferInstanceAs (Subsingleton ({σ (IsLocalRing.closedPoint x.Ω)} : Set _))
    obtain ⟨i₁, i₂, i₃⟩ := section_universalHomeomorph_of_subsingleton y (O.ι ≫ pullback.snd ν (x.x ≫ ν)) hsec hsub
    have hc := fun n => sub_clopen O.ι (by rw [hr]; exact isClosed_discrete _) ((singleTerm₂ Λ X).obj F)
      (pullback.fst ν (x.x ≫ ν)) (O.ι ≫ pullback.fst ν (x.x ≫ ν)) rfl n (hHH n)
    have ac := acycMap_of_universalHomeomorph (Λ := Λ) y ((derivedEtalePullback Λ (O.ι ≫ pullback.fst ν (x.x ≫ ν))).obj ((singleTerm₂ Λ X).obj F))
      ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd (bounded_single₂ F))
    have z₁ : IsZero ((derivedEtalePullback Λ y).obj ((derivedEtalePullback Λ (O.ι ≫ pullback.fst ν (x.x ≫ ν))).obj ((singleTerm₂ Λ X).obj F))) :=
      (isZero_iff_hypercohomology _).2 fun n => haveI := hc n; (ac n n (zero_add n)).2.subsingleton
    exact ((derivedPullbackCompIso Λ y (O.ι ≫ pullback.fst ν (x.x ≫ ν)) x.x (by rw [reassoc_of% hy]; exact pullback.lift_fst _ _ _)).app _).isZero_iff.1 z₁
  exact (cohomologySheafSingleIso F).isZero_iff.1 ((DerivedCategory.homologyFunctor _ 0).map_isZero key)

theorem hs_push (ν : X ⟶ Y) [IsFinite ν] {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver ν 0 K L) (h : φ.IsPush) (n : ℤ) :
    Nonempty (hs L n ≅ (push Λ ν).obj (hs K n)) := by
  have h₀ := DerivedArrowOver.dCounit_isPush (f := ν) K
  obtain ⟨θ, hθ⟩ := (h₀ 0 0 rfl L).2 φ
  dsimp only at hθ
  have c : θ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).1 (DerivedArrowOver.IsPush.of_comp (Category.comp_id ν) (by omega) (hθ ▸ h) h₀)
  exact ⟨((etalePullbackIdIso Λ Y).app _).symm ≪≫ (cohomologySheafCartesianIso θ c n n (zero_add n)).symm ≪≫ dHomIso_3a (push Λ ν) K n⟩

theorem cons_iso' (hC : ConstructibleComplexCalculus Λ) {F G : Sh Λ X} (e : F ≅ G) (h : Cons F) : Cons G :=
  (hC.singleTerm₂ G).1 ((hC.iso (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map e.inv)) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)).1 ((hC.singleTerm₂ F).2 h))

end FinitePushforwardVanishing
open ConstructibleTriangles FinitePushforwardVanishing
variable {Λ : Type} [Field Λ]

theorem pushFin_of (hC : ConstructibleComplexCalculus Λ) (h : ∀ ⦃X Y : SmallScheme₂⦄ [IsQuasiCompactSeparated Y] [IsNoetherian Y] (ν : X ⟶ Y) [IsFinite ν] (F : Sh Λ X),
    Cons F ↔ Cons ((push Λ ν).obj F)) : StPushFin Λ := by
  intro X Y _ _ ν _
  refine ⟨h ν, fun K L φ hφ => ?_⟩
  have e := hs_push ν φ hφ
  constructor
  · intro hK
    obtain ⟨a, b, l, u⟩ := (bd_iff K).1 hK.1
    refine ⟨(bd_iff L).2 ⟨a, b, fun n hn => ?_, fun n hn => ?_⟩, fun n => ?_⟩
    · obtain ⟨e⟩ := e n; exact e.isZero_iff.2 ((push Λ ν).map_isZero (l n hn))
    · obtain ⟨e⟩ := e n; exact e.isZero_iff.2 ((push Λ ν).map_isZero (u n hn))
    · obtain ⟨e⟩ := e n; exact cons_iso' hC e.symm ((h ν _).1 (hK.2 n))
  · intro hL
    obtain ⟨a, b, l, u⟩ := (bd_iff L).1 hL.1
    refine ⟨(bd_iff K).2 ⟨a, b, fun n hn => ?_, fun n hn => ?_⟩, fun n => ?_⟩
    · obtain ⟨e⟩ := e n; exact isZero_of_push ν _ (e.isZero_iff.1 (l n hn))
    · obtain ⟨e⟩ := e n; exact isZero_of_push ν _ (e.isZero_iff.1 (u n hn))
    · obtain ⟨e⟩ := e n; exact (h ν _).2 (cons_iso' hC e (hL.2 n))

end EtaleDuality
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace ConstructibleFiniteness
open ConstructibleTriangles ConstructibleComplexes
variable {Λ : Type} [Field Λ] {X : SmallScheme₂}

theorem fin_of_cons [(cst Λ X).Faithful] (M : ModuleCat.{0} Λ) (h : Cons ((cst Λ X).obj M)) : Module.Finite Λ M := by
  obtain ⟨U, cU, s, hs⟩ := h
  let η := toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M)
  have hS : Presheaf.imageSieve η s ∈ X.smallEtaleTopology U :=
    Presheaf.imageSieve_mem X.smallEtaleTopology η (U := op U) s
  obtain ⟨ι, _, V, c, -, mem, cov⟩ := FiniteEtaleCoverSections.exists_fin U hS
  have mem' : ∀ i, ∃ m : M, (η.app (op (V i))) m = ((cst Λ X).obj M).obj.map (c i).op s := mem
  choose m hm using mem'
  let q : M ⟶ ModuleCat.of Λ (M ⧸ Submodule.span Λ (Set.range m)) := ModuleCat.ofHom (Submodule.mkQ _)
  let a := (cst Λ X).map q
  have nat : ∀ (W : X.Etale) (t : M), a.hom.app (op W) (η.app (op W) t) =
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (ModuleCat.of Λ (M ⧸ Submodule.span Λ (Set.range m))))).app (op W) (q t) := by
    intro W t
    have := congrArg (fun z => z.app (op W)) (toSheafify_naturality X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).map q))
    exact (ConcreteCategory.congr_hom this t).symm
  have ha : a.hom.app (op U) s = 0 := by
    refine FiniteEtaleCoverSections.ext_cov _ c cov fun i => ?_
    rw [← FiniteEtaleCoverSections.nat_app, ← hm i, nat, map_zero]
    have : q (m i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
    rw [this, map_zero]
    rfl
  have := (cstAdj Λ X).isLeftAdjoint
  have : (cst Λ X).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have hq : q = 0 := (cst Λ X).map_injective ((hs _ a ha).trans (Functor.map_zero _ _ _).symm)
  have htop : Submodule.span Λ (Set.range m) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have := ConcreteCategory.congr_hom hq x
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  exact ⟨htop ▸ Submodule.fg_span (Set.finite_range m)⟩

variable {K₁ K₂ K₃ : D Λ X}

theorem bij_a (T : Tri K₁ K₂ K₃) (n : ℤ) (h : Subsingleton (EtaleHypercohomology K₃ n)) (h' : Subsingleton (EtaleHypercohomology K₃ (n - 1))) :
    Function.Bijective fun x : EtaleHypercohomology K₁ n => T.a.comp x (𝟙 X) n := by
  refine ⟨fun x x' e => ?_, fun z => ?_⟩
  · have e' : T.a.comp (x - x') (𝟙 X) n = 0 := by
      have : x = x' + (x - x') := by abel
      dsimp only at e
      rw [this, DerivedArrowOver.comp_add] at e
      exact add_eq_left.1 e
    obtain ⟨y, hy⟩ := T.ex₁ (n - 1) n (by omega) _ _ e'
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero] at hy
    exact (sub_eq_zero.1 hy.symm)
  · obtain ⟨y, hy⟩ := T.ex₂ n _ z (Subsingleton.elim _ _)
    exact ⟨y, hy⟩

theorem bij_b (T : Tri K₁ K₂ K₃) (n : ℤ) (h : Subsingleton (EtaleHypercohomology K₁ n)) (h' : Subsingleton (EtaleHypercohomology K₁ (n + 1))) :
    Function.Bijective fun x : EtaleHypercohomology K₂ n => T.b.comp x (𝟙 X) n := by
  refine ⟨fun x x' e => ?_, fun z => ?_⟩
  · have e' : T.b.comp (x - x') (𝟙 X) n = 0 := by
      have : x = x' + (x - x') := by abel
      dsimp only at e
      rw [this, DerivedArrowOver.comp_add] at e
      exact add_eq_left.1 e
    obtain ⟨y, hy⟩ := T.ex₂ n _ _ e'
    rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero] at hy
    exact (sub_eq_zero.1 hy.symm)
  · obtain ⟨y, hy⟩ := T.ex₃ n (n + 1) (by omega) _ z (Subsingleton.elim (α := EtaleHypercohomology K₁ (n + 1)) _ _)
    exact ⟨y, hy⟩

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

theorem finite_cohomology_iff_finite_sections (K : D Λ (Sp Ω)) (n : ℤ) : Finite (EtaleHypercohomology K n) ↔ Finite ((Γ' Λ (Sp Ω)).obj (hs K n)) := by
  obtain ⟨K₁, K₃, T, l₁, g₃, -, -⟩ := exists_trunc K n
  obtain ⟨K₀, K₂, T', l₀, g₂, -, ll⟩ := exists_trunc K₁ (n - 1)
  rw [sub_add_cancel] at g₂
  have l₂ : K₂.IsLE n := ll n l₁
  obtain ⟨F, c, hc⟩ := exists_single_isCartesianOfDegree K₂ n
  have s₃ := (isGE_iff_hypercohomology K₃ (n + 1)).1 g₃
  have s₀ := (isLE_iff_hypercohomology K₀ (n - 1)).1 l₀
  have e₁ := Equiv.ofBijective _ (bij_a T n (s₃ n (by omega)) (s₃ _ (by omega)))
  have e₂ := Equiv.ofBijective _ (bij_b T' n (s₀ n (by omega)) (s₀ _ (by omega)))
  have e₃ := Equiv.ofBijective _ ((DerivedArrowOver.IsCartesianOfDegree.isPush hc).acyc 0 n (by omega))
  have z₃ : ∀ m, m ≤ n → IsZero (hs K₃ m) := fun m hm => DerivedCategory.isZero_of_isGE _ (n + 1) m (by omega)
  have z₀ : ∀ m, n - 1 < m → IsZero (hs K₀ m) := fun m hm => DerivedCategory.isZero_of_isLE _ (n - 1) m hm
  obtain ⟨i₁⟩ := iso₁ T n (z₃ _ (by omega)) (z₃ n le_rfl)
  obtain ⟨i₂⟩ := iso₃ T' n (z₀ _ (by omega)) (z₀ _ (by omega))
  have i₃ : hs K n ≅ F := i₁.symm ≪≫ i₂ ≪≫ cohomologySheafCartesianIso c hc 0 n (by omega) ≪≫ (etalePullbackIdIso Λ _).app _ ≪≫ cohomologySheafSingleIso F
  have e₄ := (h0Equiv F).toEquiv
  have e₅ := ((Γ' Λ (Sp Ω)).mapIso i₃).toLinearEquiv.toEquiv
  exact (e₁.symm.trans (e₂.trans (e₃.symm.trans (e₄.trans e₅.symm)))).finite_iff

theorem cons_iff_fin (hB : StBasic Λ) [Finite Λ] (G : Sh Λ (Sp Ω)) : Cons G ↔ Finite ((Γ' Λ (Sp Ω)).obj G) := by
  have := cst_counit_isIso_3a (Λ := Λ) (Ω := Ω) G
  have := cst_isEquivalence_3a Λ (Ω := Ω)
  have e : (cst Λ (Sp Ω)).obj ((Γ' Λ (Sp Ω)).obj G) ≅ G := asIso ((cstAdj Λ (Sp Ω)).counit.app G)
  constructor
  · intro h
    have := fin_of_cons _ (cons_iso hB e.symm h)
    exact Module.finite_of_finite Λ
  · intro h
    have : Module.Finite Λ ((Γ' Λ (Sp Ω)).obj G) := Module.Finite.of_finite
    exact cons_iso hB e (hB.2.2.2.1 _ _)

end ConstructibleFiniteness
open ConstructibleFiniteness
variable {Λ : Type} [Field Λ]

theorem pt_of (hB : StBasic Λ) (_hC : ConstructibleComplexCalculus Λ) : StPt Λ := by
  intro hΛ Ω _ _ K
  exact ⟨fun h => ⟨h.1, fun n => (finite_cohomology_iff_finite_sections K n).2 ((cons_iff_fin hB _).1 (h.2 n))⟩,
    fun h => ⟨h.1, fun n => (cons_iff_fin hB _).2 ((finite_cohomology_iff_finite_sections K n).1 (h.2 n))⟩⟩

end EtaleDuality
end
end
