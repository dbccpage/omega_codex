import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

namespace PolarisedDeformation
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev Pt (A : CompleteNoetherianLocalAlgebra E) : Type := A.R →ₐ[OE E] Ql l
def lam (A : CompleteNoetherianLocalAlgebra E) : Ideal A.R :=
  Ideal.span {r | ∃ o : OE E, ‖(o : Ql l)‖ < 1 ∧ r = algebraMap _ A.R o}
def V (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) : Set (Pt A) := {x | I ≤ RingHom.ker x}
noncomputable def van (A : CompleteNoetherianLocalAlgebra E) (Z : Set (Pt A)) : Ideal A.R := ⨅ x ∈ Z, RingHom.ker x
def IsGeometricallyIrreducibleSet (A : CompleteNoetherianLocalAlgebra E) (Z : Set (Pt A)) : Prop := Z.Nonempty ∧ ∀ c d : Ql l ⊗[OE E] A.R,
  (∀ x ∈ Z, bar x c * bar x d = 0) → (∀ x ∈ Z, bar x c = 0) ∨ ∀ x ∈ Z, bar x d = 0
def Comp (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (y : Pt A) : Set (Pt A) :=
  {y' | ∃ Z ⊆ V A I, IsGeometricallyIrreducibleSet A Z ∧ y ∈ Z ∧ y' ∈ Z}
noncomputable def quotientKrullDim (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) : WithBot ℕ∞ := ringKrullDim (A.R ⧸ I)
def QuotientEllTorsionFree (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) : Prop := ∀ r : A.R, (l : A.R) * r ∈ I → r ∈ I
def Box (A : CompleteNoetherianLocalAlgebra E) (J I : Ideal A.R) (d : ℕ) : Prop := ∀ P : Ideal A.R, P.IsPrime → J ≤ P →
  (l : A.R) ∉ P → I ≤ P ∨ quotientKrullDim A (P ⊔ lam A) < d
def Tan (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (y : Pt A) : Submodule (Ql l) (A.R →ₗ[OE E] Ql l) where
  carrier := {D | (∀ a b, D (a * b) = y a * D b + y b * D a) ∧ ∀ a ∈ I, D a = 0}
  add_mem' := fun {D D'} h h' => ⟨fun a b => by simp only [LinearMap.add_apply, h.1, h'.1]; ring,
    fun a ha => by simp [h.2 a ha, h'.2 a ha]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  smul_mem' := fun c D h => ⟨fun a b => by simp only [LinearMap.smul_apply, h.1, smul_eq_mul]; ring,
    fun a ha => by simp [h.2 a ha]⟩

structure IsCop {ι : Type} (Rv : ι → CompleteNoetherianLocalAlgebra E) (g : ℕ) (R : CompleteNoetherianLocalAlgebra E)
    (f : ∀ v, (Rv v).R →ₐ[OE E] R.R) (x : Fin g → R.R) : Prop where
  mem : ∀ i, x i ∈ maximalIdeal R.R
  up : ∀ (A : CompleteNoetherianLocalAlgebra E) (fA : ∀ v, (Rv v).R →ₐ[OE E] A.R) (a : Fin g → A.R),
    (∀ i, a i ∈ maximalIdeal A.R) →
    ∃! φ : R.R →ₐ[OE E] A.R, (∀ v, φ.comp (f v) = fA v) ∧ ∀ i, φ (x i) = a i
noncomputable def loI {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {R : CompleteNoetherianLocalAlgebra E} (f : ∀ v, (Rv v).R →ₐ[OE E] R.R)
    (I : ∀ v, Ideal (Rv v).R) : Ideal R.R := ⨆ v, (I v).map (f v)
abbrev PS (E : Cf l) (h : ℕ) : Type := MvPowerSeries (Fin h) (OE E)
structure Mod (R : CompleteNoetherianLocalAlgebra E) (h d : ℕ) (φ : PS E h →ₐ[OE E] R.R)
    (ψ : R.R →+* Matrix (Fin d) (Fin d) (PS E h)) : Prop where
  pos : 0 < d
  sc : ∀ s, ψ (φ s) = Matrix.scalar (Fin d) s
def IharaAvoidanceHypotheses (A : CompleteNoetherianLocalAlgebra E) (I₁ Ix : Ideal A.R) (d : ℕ) (y : Pt A) : Prop :=
  ∃ D : Ideal A.R, D.IsPrime ∧ I₁ ≤ D ∧ y ∈ V A D ∧ IsGeometricallyIrreducibleSet A (V A D) ∧ (d + 1 : ℕ) ≤ quotientKrullDim A D ∧
    ∀ 𝔮 : Ideal A.R, 𝔮.IsPrime → D ⊔ lam A ≤ 𝔮 → (d : ℕ) ≤ quotientKrullDim A 𝔮 → Ix ≤ 𝔮 ∧
      ∀ D' : Ideal A.R, D'.IsPrime → I₁ ≤ D' → D' ≤ 𝔮 → (d + 1 : ℕ) ≤ quotientKrullDim A D' → D' = D

namespace C
def Cop : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Finite ι] (Rv : ι → CompleteNoetherianLocalAlgebra E) (g : ℕ),
  FiniteDimensional ℚ_[l] E → (∃ R f x, IsCop Rv g R f x) ∧ ∀ R f x, IsCop Rv g R f x →
    maximalIdeal R.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam R ∧
    ∀ (y : ∀ v, Pt (Rv v)) (a : Fin g → Ql l), (∀ i, ‖a i‖ < 1) →
      ∃! z : Pt R, (∀ v, z.comp (f v) = y v) ∧ ∀ i, z (x i) = a i
def CopDim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (I : ∀ v, Ideal (Rv v).R) (d : ι → ℕ), FiniteDimensional ℚ_[l] E →
  IsCop Rv g R f x → (∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ d v) →
  quotientKrullDim R (loI f I ⊔ lam R) ≤ (g + ∑ v, d v : ℕ) ∧ quotientKrullDim R (loI f I) ≤ (g + ∑ v, d v + 1 : ℕ)
def CopIrr : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (Z : ∀ v, Set (Pt (Rv v))), FiniteDimensional ℚ_[l] E → IsCop Rv g R f x →
  (∀ v, IsGeometricallyIrreducibleSet (Rv v) (Z v)) → IsGeometricallyIrreducibleSet R {z | ∀ v, z.comp (f v) ∈ Z v} ∧
    ∀ d : ι → ℕ, (∀ v, (d v + 1 : ℕ) ≤ quotientKrullDim (Rv v) (van _ (Z v))) →
      (g + ∑ v, d v + 1 : ℕ) ≤ quotientKrullDim R (van R {z | ∀ v, z.comp (f v) ∈ Z v})
def CopFlat : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Finite ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (I : ∀ v, Ideal (Rv v).R), FiniteDimensional ℚ_[l] E → IsCop Rv g R f x →
  (∀ v, QuotientEllTorsionFree (Rv v) (I v)) → QuotientEllTorsionFree R (loI f I)
def Norm : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (P : Ideal A.R),
  FiniteDimensional ℚ_[l] E → P.IsPrime → (l : A.R) ∉ P → ∃ (e : ℕ) (φ : PS E e →ₐ[OE E] A.R ⧸ P),
    Function.Injective φ ∧ (φ : PS E e →+* A.R ⧸ P).Finite ∧ quotientKrullDim A P = (e + 1 : ℕ) ∧
    quotientKrullDim A (P ⊔ lam A) = e
def TanDim : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (I : Ideal A.R) (y : Pt A) (e : ℕ),
  FiniteDimensional ℚ_[l] E → y ∈ V A I → Module.Finite (Ql l) (Tan A I y) ∧
  (Module.finrank (Ql l) (Tan A I y) ≤ e → ∀ P : Ideal A.R, P.IsPrime → I ≤ P → y ∈ V A P →
    quotientKrullDim A P ≤ (e + 1 : ℕ) ∧ quotientKrullDim A (P ⊔ lam A) ≤ e) ∧
  ((∀ a, y a ∈ E) → FSmooth E (A.R ⧸ I) → e ≤ Module.finrank (Ql l) (Tan A I y) →
    ∀ P ∈ I.minimalPrimes, y ∈ V A P → (e + 1 : ℕ) ≤ quotientKrullDim A P) ∧
  (QuotientEllTorsionFree A I → (∀ P ∈ I.minimalPrimes, quotientKrullDim A (P ⊔ lam A) ≤ e) → quotientKrullDim A (I ⊔ lam A) ≤ e)
def PtEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : CompleteNoetherianLocalAlgebra E) (D : Ideal A.R) (r : ℕ)
  (a : Fin r → A.R), FiniteDimensional ℚ_[l] E → (∀ i, a i ∈ maximalIdeal A.R) →
  (r + 1 : ℕ) ≤ quotientKrullDim A D → Module.Finite (OE E) (A.R ⧸ (D ⊔ Ideal.span (Set.range a))) →
  (V A (D ⊔ Ideal.span (Set.range a))).Nonempty
def Supp : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (h d : ℕ) φ ψ,
  FiniteDimensional ℚ_[l] E → Mod R h d φ ψ →
  RingHom.ker ψ ≠ ⊤ ∧ (∀ p ∈ (RingHom.ker ψ).minimalPrimes, quotientKrullDim R p = (h + 1 : ℕ) ∧ (l : R.R) ∉ p) ∧
  (∀ (𝔞 : Ideal (PS E h)) (𝔮 : Ideal R.R), 𝔮.IsPrime → RingHom.ker ψ ≤ 𝔮 → 𝔞.map φ ≤ 𝔮 →
    ∀ r, (∀ i j, ψ r i j ∈ 𝔞) → r ∈ 𝔮) ∧
  ∀ I : Ideal R.R, RingHom.ker ψ ≤ I.radical → Module.Finite (OE E)
    (R.R ⧸ (I ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))))
def SuppL1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (h d : ℕ) φ ψ (J I : ∀ v, Ideal (Rv v).R) (e : ι → ℕ), FiniteDimensional ℚ_[l] E →
  IsCop Rv g R f x → Mod R h d φ ψ → g + ∑ v, e v ≤ h → loI f J ≤ RingHom.ker ψ →
  (∀ v, Box (Rv v) (J v) (I v) (e v)) → (∀ v, quotientKrullDim (Rv v) (I v ⊔ lam _) ≤ e v) →
  ∀ y ∈ V R (RingHom.ker ψ), (∀ v, y.comp (f v) ∈ V _ (I v)) ∧
    ∀ y' : Pt R, (∀ v, IsGeometricallyIrreducibleSet _ (Comp _ (I v) (y.comp (f v))) ∧
      y'.comp (f v) ∈ Comp _ (I v) (y.comp (f v))) → y' ∈ V R (RingHom.ker ψ)
def SuppL2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (h d : ℕ) φ ψx (Jx Ix : ∀ v, Ideal (Rv v).R) (e : ι → ℕ),
  FiniteDimensional ℚ_[l] E → IsCop Rv g R f x → Mod R h d φ ψx → g + ∑ v, e v ≤ h →
  loI f Jx ≤ RingHom.ker ψx → (∀ v, Box (Rv v) (Jx v) (Ix v) (e v)) →
  (∀ v, quotientKrullDim (Rv v) (Ix v ⊔ lam _) ≤ e v ∧ QuotientEllTorsionFree _ (Ix v) ∧ IsGeometricallyIrreducibleSet _ (V _ (Ix v))) →
  RingHom.ker ψx ≤ (loI f Ix).radical ∧
  ∀ ψ₁ (J₁ I₁ : ∀ v, Ideal (Rv v).R), Mod R h d φ ψ₁ → loI f J₁ ≤ RingHom.ker ψ₁ →
    (∀ v, Box (Rv v) (J₁ v) (I₁ v) (e v)) → (∀ v, quotientKrullDim (Rv v) (I₁ v ⊔ lam _) ≤ e v) →
    (∀ r i j, ψ₁ r i j - ψx r i j ∈ Ideal.span
      {s | ∃ o : OE E, ‖(o : Ql l)‖ < 1 ∧ s = algebraMap _ (PS E h) o}) →
    ∀ y : Pt R, (∀ v, IharaAvoidanceHypotheses (Rv v) (I₁ v) (Ix v) (e v) (y.comp (f v))) → y ∈ V R (RingHom.ker ψ₁)
def Patch : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R R₀ : CompleteNoetherianLocalAlgebra E) (h d : ℕ) (κ : Type) [Finite κ]
  [IsLocalRing (PS E h)] (𝔞 : Ideal (PS E h))
  (ψ₀ : κ → R₀.R →+* Matrix (Fin d) (Fin d) (PS E h ⧸ 𝔞))
  (π : ℕ → R.R →ₐ[OE E] R₀.R) (φ : ℕ → PS E h →ₐ[OE E] R.R)
  (ψ : ∀ N : ℕ, κ → R.R →+* Matrix (Fin d) (Fin d) (PS E h ⧸ maximalIdeal (PS E h) ^ N)),
  FiniteDimensional ℚ_[l] E → (∀ N, Function.Surjective (π N)) →
  (∀ N i s, ψ N i (φ N s) = Matrix.scalar (Fin d) (Ideal.Quotient.mk _ s)) →
  (∀ N i, ∃ u : GL (Fin d) (PS E h ⧸ (𝔞 ⊔ maximalIdeal (PS E h) ^ N)), ∀ r,
    (ψ N i r).map (Ideal.Quotient.factor le_sup_right) * u.val =
      u.val * (ψ₀ i (π N r)).map (Ideal.Quotient.factor le_sup_left)) →
  ∃ (π' : R.R →ₐ[OE E] R₀.R) (φ' : PS E h →ₐ[OE E] R.R)
    (ψ' : κ → R.R →+* Matrix (Fin d) (Fin d) (PS E h)), Function.Surjective π' ∧
    (∀ i s, ψ' i (φ' s) = Matrix.scalar (Fin d) s) ∧
    (∀ i, ∃ u : GL (Fin d) (PS E h ⧸ 𝔞), ∀ r,
      (ψ' i r).map (Ideal.Quotient.mk 𝔞) * u.val = u.val * ψ₀ i (π' r)) ∧
    ∀ (n : ℕ) (s : Finset R.R) (t : Finset (PS E h)), ∃ (N : ℕ) (hN : n ≤ N),
      (∀ r ∈ s, π' r - π N r ∈ maximalIdeal R₀.R ^ n ∧ ∀ i,
        (ψ' i r).map (Ideal.Quotient.mk (maximalIdeal (PS E h) ^ n)) =
          (ψ N i r).map (Ideal.Quotient.factor (Ideal.pow_le_pow_right hN))) ∧
      ∀ a ∈ t, φ' a - φ N a ∈ maximalIdeal R.R ^ n
end C
end PolarisedDeformation
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.ca1
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} {I J P : Ideal A.R}

theorem dim_int {S B : Type} [CommRing S] [CommRing B] [Algebra S B] [Algebra.IsIntegral S B] :
    ringKrullDim B ≤ ringKrullDim S :=
  Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S B)) fun _ _ h =>
    Ideal.IsIntegral.comap_lt_comap (R := S) h

theorem maximalIdeal_le_of_isIntegral_quotient {S B : Type} [CommRing S] [CommRing B] [Algebra S B] [IsLocalRing S] [IsLocalRing B]
    {q : Ideal B} (hq : q.IsPrime) [Algebra.IsIntegral S (B ⧸ q)]
    (h : ∀ s ∈ maximalIdeal S, algebraMap S B s ∈ q) : maximalIdeal B ≤ q := by
  have h1 : (⊥ : Ideal (B ⧸ q)).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := S) _ (by
      convert maximalIdeal.isMaximal S
      exact ((maximalIdeal.isMaximal _).eq_of_le Ideal.IsPrime.ne_top' fun o ho =>
        Ideal.Quotient.eq_zero_iff_mem.2 (h o ho)).symm)
  exact (eq_maximalIdeal ((Ideal.Quotient.maximal_ideal_iff_isField_quotient q).2
    (Ring.isField_iff_maximal_bot.2 h1))).ge

theorem quotientKrullDim_antitone (h : I ≤ J) : quotientKrullDim A J ≤ quotientKrullDim A I :=
  ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective h)
theorem kd_add_one_le_of_prime_lt (hP : P.IsPrime) (h : P < J) : quotientKrullDim A J + 1 ≤ quotientKrullDim A P := by
  obtain ⟨r, h1, h2⟩ := SetLike.exists_of_lt h
  exact ringKrullDim_succ_le_of_surjective _ (Ideal.Quotient.factor_surjective h.le)
    (r := Ideal.Quotient.mk P r)
    (mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]))
    (by simpa [Ideal.Quotient.eq_zero_iff_mem] using h1)
theorem kd_top_eq_bot : quotientKrullDim A ⊤ = ⊥ := ringKrullDim_eq_bot_of_subsingleton
theorem exists_nat_eq_kd_of_ne_top (h : I ≠ ⊤) : ∃ n : ℕ, quotientKrullDim A I = n := by
  let B := quotientCompleteLocal A I (le_maximalIdeal h)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := B.R))
  have h3 : a ≠ ⊤ := by
    rintro rfl
    exact ringKrullDim_ne_top (R := B.R) ha.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp h3
  exact ⟨n, ha.symm⟩
theorem eq_of_le_of_quotientKrullDim (hP : P.IsPrime) (h : P ≤ J) {n : ℕ} (h1 : quotientKrullDim A P ≤ n) (h2 : n ≤ quotientKrullDim A J) :
    P = J := by
  by_contra hne
  have h3 : (n : WithBot ℕ∞) + 1 ≤ n :=
    le_trans (by gcongr) ((kd_add_one_le_of_prime_lt hP (lt_of_le_of_ne h hne)).trans h1)
  norm_cast at h3
  omega
theorem ex_prime {n : ℕ} (h : n ≤ quotientKrullDim A I) : ∃ P : Ideal A.R, P.IsPrime ∧ I ≤ P ∧ n ≤ quotientKrullDim A P := by
  rw [quotientKrullDim, ringKrullDim_quotient, Order.le_krullDim_iff] at h
  obtain ⟨s, rfl⟩ := h
  refine ⟨s.head.1.asIdeal, s.head.1.2, s.head.2, ?_⟩
  rw [quotientKrullDim, ringKrullDim_quotient, Order.le_krullDim_iff]
  exact ⟨LTSeries.mk s.length (fun i => ⟨(s i).1, s.head_le i⟩) fun _ _ h => s.strictMono h, rfl⟩
theorem quotientKrullDim_le_zero (h : ∀ P : Ideal A.R, P.IsPrime → I ≤ P → maximalIdeal A.R ≤ P) : quotientKrullDim A I ≤ 0 := by
  by_contra h1
  rcases eq_or_ne I ⊤ with rfl | h0
  · simp [kd_top_eq_bot] at h1
  obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top h0
  obtain ⟨P, hP, h2, h3⟩ := ex_prime hn.ge
  obtain rfl : maximalIdeal A.R = P := (maximalIdeal.isMaximal _).eq_of_le hP.ne_top (h P hP h2)
  exact h1 (hn.trans_le (h3.trans_eq (ringKrullDim_eq_zero_of_field (ResidueField A.R))))
theorem kd_le_kd_sup_span_add_card {κ : Type} [Fintype κ] (s : κ → A.R) (hs : ∀ i, s i ∈ maximalIdeal A.R) :
    quotientKrullDim A I ≤ quotientKrullDim A (I ⊔ Ideal.span (Set.range s)) + (Fintype.card κ : ℕ) := by
  classical
  rcases eq_or_ne I ⊤ with rfl | h0
  · simp [kd_top_eq_bot]
  let B := quotientCompleteLocal A I (le_maximalIdeal h0)
  let π : A.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) I
  have h := ringKrullDim_le_ringKrullDim_quotient_add_card (R := B.R) (Finset.univ.image (π ∘ s))
    (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; simpa [Set.range_subset_iff] using fun i => map_max π (hs i))
  refine h.trans (add_le_add (le_of_eq ?_) (by exact_mod_cast Finset.card_image_le))
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp, ← Ideal.map_span]
  exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I _)
theorem sop {d : ℕ} (h : quotientKrullDim A I ≤ d) : ∃ e ≤ d, ∃ s : Fin e → A.R, (∀ i, s i ∈ maximalIdeal A.R) ∧
    maximalIdeal A.R ≤ (I ⊔ Ideal.span (Set.range s)).radical := by
  rcases eq_or_ne I ⊤ with rfl | h0
  · exact ⟨0, d.zero_le, 0, by simp, le_top.trans (le_sup_left.trans Ideal.le_radical)⟩
  let B := quotientCompleteLocal A I (le_maximalIdeal h0)
  let π : A.R →+* B.R := Ideal.Quotient.mk I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨t, ht, hc⟩ := (maximalIdeal B.R).exists_finset_card_eq_height_of_isNoetherianRing
  have h1 : ((t.card : ℕ∞) : WithBot ℕ∞) ≤ d := by
    rw [hc, maximalIdeal_height_eq_ringKrullDim]; exact h
  choose s hs using fun i : Fin t.card => hπ (t.equivFin.symm i)
  refine ⟨t.card, by exact_mod_cast h1, s, fun i hu => ?_, ?_⟩
  · exact ht.le (Ideal.subset_span (t.equivFin.symm i).2) (hs i ▸ hu.map π)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨h2, hp⟩ => ?_
  have hq : (p.map π).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime (le_sup_left.trans h2)
  have h3 := ht.2 ⟨hq, Ideal.span_le.2 fun b hb => by
    have := Ideal.mem_map_of_mem π (h2 (Ideal.mem_sup_right (Ideal.subset_span
      ⟨t.equivFin ⟨b, hb⟩, rfl⟩)))
    rwa [hs, Equiv.symm_apply_apply] at this⟩ (le_maximalIdeal hq.ne_top)
  intro r hr
  exact (Ideal.comap_map_mk (le_sup_left.trans h2)).le
    (h3 (map_max (A := B) (Ideal.Quotient.mkₐ (OE E) I) hr))

theorem lam_le : lam A ≤ maximalIdeal A.R := Ideal.span_le.2 fun _ ⟨o, h, e⟩ => e ▸ A.lam o h
theorem mem_lam' {o : OE E} (h : ‖(o : Ql l)‖ < 1) : algebraMap _ A.R o ∈ lam A :=
  Ideal.subset_span ⟨o, h, rfl⟩
theorem l_lam : (l : A.R) ∈ lam A := by simpa using mem_lam' (A := A) norm_natCast_coefficientRing_lt_one
theorem lam_eq : lam A = (maximalIdeal (OE E)).map (algebraMap _ _) :=
  le_antisymm (Ideal.span_le.2 fun _ ⟨_, h, e⟩ => e ▸ Ideal.mem_map_of_mem _ (mem_lam.2 h))
    (Ideal.map_le_iff_le_comap.2 fun _ h => mem_lam' (mem_lam.1 h))
theorem lam_le_of (hP : P.IsPrime) (h : (l : A.R) ∈ P) : lam A ≤ P :=
  Ideal.span_le.2 fun _ ⟨o, ho, e⟩ => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (l_ne (l := l))) ho
    obtain ⟨c, hc⟩ := dvd_of_norm (a := (l : OE E)) (b := o ^ N) (by simpa using l_ne)
      (by simpa using hN.le)
    refine hP.mem_of_pow_mem N ?_
    rw [e, ← map_pow, hc, map_mul, map_natCast]
    exact P.mul_mem_right _ h
theorem lam_map {B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) : (lam A).map f = lam B := by
  rw [lam_eq, lam_eq, ← f.comp_algebraMap, ← Ideal.map_map]; rfl
theorem kd_le_kd_sup_lam_add_one (fd : FiniteDimensional ℚ_[l] E) : quotientKrullDim A I ≤ quotientKrullDim A (I ⊔ lam A) + 1 := by
  obtain ⟨ϖ, -, h1, h2⟩ := unif fd
  refine (kd_le_kd_sup_span_add_card (fun _ : Unit => algebraMap _ A.R ϖ) fun _ => A.lam _ h1).trans
    (add_le_add (quotientKrullDim_antitone (sup_le_sup_left (Ideal.span_le.2 ?_) _)) (by simp))
  rintro _ ⟨o, h, rfl⟩
  rw [Set.range_const]
  exact Ideal.mem_span_singleton.2 (map_dvd _ (h2 o h))
theorem kd_sup_lam_add_one_le (hP : P.IsPrime) (h : (l : A.R) ∉ P) : quotientKrullDim A (P ⊔ lam A) + 1 ≤ quotientKrullDim A P :=
  kd_add_one_le_of_prime_lt hP (left_lt_sup.2 fun e => h (e l_lam))

theorem fin_hom {B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R)
    (h : ∀ q : Ideal B.R, q.IsPrime → (maximalIdeal A.R).map f ≤ q → maximalIdeal B.R ≤ q) :
    (f : A.R →+* B.R).Finite := by
  let := (f : A.R →+* B.R).toAlgebra
  have : IsScalarTower (OE E) A.R B.R := .of_algebraMap_eq fun o => (f.commutes o).symm
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B.R)
    (J := (maximalIdeal A.R).map (algebraMap A.R B.R)) (by
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun p ⟨h1, hp⟩ => h p hp h1) (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨_, ⟨s, rfl⟩, h6⟩ := fg_pow B k
  let T := Submodule.span A.R (s : Set B.R)
  have := A.complete
  have : IsHausdorff (maximalIdeal A.R) B.R := IsHausdorff.map_algebraMap_iff.1
    (.of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (Ideal.map_le_iff_le_comap.2 fun _ => map_max f)))
  have : Module.Finite A.R T := Module.Finite.iff_fg.2 ⟨s, rfl⟩
  have := prec_fin (M := T) (maximalIdeal A.R)
  refine Module.Finite.of_surjective T.subtype
    (surjective_of_mkQ_comp_surjective (I := maximalIdeal A.R) fun b => ?_)
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  obtain ⟨t, ht, h1⟩ := h6 b
  refine ⟨⟨t, Submodule.span_le_restrictScalars (OE E) _ _ ht⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
  rw [Ideal.smul_top_eq_map]
  exact hk h1
theorem fin_quot (fd : FiniteDimensional ℚ_[l] E)
    (h : ∀ q : Ideal A.R, q.IsPrime → I ⊔ lam A ≤ q → maximalIdeal A.R ≤ q) :
    Module.Finite (OE E) (A.R ⧸ I) := by
  rcases eq_or_ne I ⊤ with rfl | h0
  · infer_instance
  let B := quotientCompleteLocal A I (le_maximalIdeal h0)
  let π : A.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) I
  refine RingHom.finite_algebraMap.1
    (fin_hom (A := integersCompleteLocal E fd) (B := B) (Algebra.ofId _ _) fun q hq h1 => ?_)
  refine (quot_max A I _).le.trans (Ideal.map_le_iff_le_comap.2
    (h (q.comap π) (hq.comap π) (sup_le (fun a ha => ?_) ?_)))
  · rw [Ideal.mem_comap, show π a = 0 from Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact q.zero_mem
  · rw [← Ideal.map_le_iff_le_comap, lam_map, lam_eq]; exact h1
theorem surj_hom {B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R)
    (h : maximalIdeal B.R ≤ (maximalIdeal A.R).map f) : Function.Surjective f := by
  have := A.complete
  have : IsHausdorff ((maximalIdeal A.R).map (f : A.R →+* B.R)) B.R :=
    .of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (Ideal.map_le_iff_le_comap.2 fun _ => map_max f))
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal A.R) (f := (f : A.R →+* B.R))
    fun b => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨o, ho⟩ := B.res b
  exact ⟨algebraMap _ _ o, (Ideal.Quotient.eq.2 (by rw [AlgHom.coe_toRingHom, f.commutes]; exact h ho)).symm⟩

end PolarisedDeformation.ca1
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing

namespace PolarisedDeformation.ca1
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pres (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) : ∃ (n : ℕ) (S : CompleteNoetherianLocalAlgebra E) (z : Fin n → S.R)
    (π : S.R →ₐ[OE E] A.R), Function.Surjective π ∧ (∀ i, z i ∈ maximalIdeal S.R) ∧ ∀ B : CompleteNoetherianLocalAlgebra E,
      (∀ f f' : S.R →ₐ[OE E] B.R, (∀ i, f (z i) = f' (z i)) → f = f') ∧
      ∀ a : Fin n → B.R, (∀ i, a i ∈ maximalIdeal B.R) →
        ∃ f : S.R →ₐ[OE E] B.R, ∀ i, f (z i) = a i := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (maximalIdeal A.R).fg_of_isNoetherianRing
  obtain ⟨S, z, hz, h⟩ := ps_UP fd (Fin n)
  obtain ⟨π, hπ⟩ := (h A).2 s fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  refine ⟨n, S, z, π, surj_hom π (hs ▸ Submodule.span_le.2 ?_), hz, h⟩
  rintro _ ⟨i, rfl⟩
  exact hπ i ▸ Ideal.mem_map_of_mem _ (hz i)

theorem cop_ex (fd : FiniteDimensional ℚ_[l] E) {ι : Type} [Finite ι] (Rv : ι → CompleteNoetherianLocalAlgebra E) (g : ℕ) :
    ∃ R f x, IsCop Rv g R f x := by
  choose n Sv z π hπ hz hS using fun v => pres fd (Rv v)
  obtain ⟨S, w, hw, h⟩ := ps_UP fd ((Σ v, Fin (n v)) ⊕ Fin g)
  choose j hj using fun v => (hS v S).2 (fun i => w (.inl ⟨v, i⟩)) fun _ => hw _
  let J : Ideal S.R := ⨆ v, (RingHom.ker (π v)).map (j v)
  have hJ : J ≤ maximalIdeal S.R := iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun r hr =>
    map_max (j v) (le_maximalIdeal (RingHom.ker_ne_top _) hr)
  let R := quotientCompleteLocal S J hJ
  let p : S.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) J
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  let f : ∀ v, (Rv v).R →ₐ[OE E] R.R := fun v => AlgHom.liftOfSurjective (π v) (hπ v) (p.comp (j v))
    fun r hr => Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_iSup_of_mem v (Ideal.mem_map_of_mem _ hr))
  have hf : ∀ v r, f v (π v r) = p (j v r) := fun v r => AlgHom.liftOfSurjective_apply ..
  refine ⟨R, f, fun i => p (w (.inr i)), fun i => map_max p (hw _), fun A fA a ha => ?_⟩
  obtain ⟨φ, hφ⟩ := (h A).2 (Sum.elim (fun q => fA q.1 (π q.1 (z q.1 q.2))) a) (by
    rintro (q | i)
    exacts [map_max _ (map_max _ (hz _ _)), ha i])
  have h1 : ∀ v r, φ (j v r) = fA v (π v r) := fun v => AlgHom.congr_fun
    ((hS v A).1 (φ.comp (j v)) ((fA v).comp (π v)) fun i => by simp [hj, hφ])
  let φ' : R.R →ₐ[OE E] A.R := AlgHom.liftOfSurjective p hp φ fun r hr =>
    (iSup_le fun v => Ideal.map_le_iff_le_comap.2 fun r hr => by
      simp [h1, RingHom.mem_ker.1 hr] : J ≤ RingHom.ker φ) (Ideal.Quotient.eq_zero_iff_mem.1 hr)
  have h2 : ∀ r, φ' (p r) = φ r := fun r => AlgHom.liftOfSurjective_apply ..
  refine ⟨φ', ⟨fun v => AlgHom.ext fun r => ?_, fun i => (h2 _).trans (hφ _)⟩,
    fun ψ ⟨h3, h4⟩ => AlgHom.ext fun r => ?_⟩
  · obtain ⟨r, rfl⟩ := hπ v r
    rw [AlgHom.comp_apply, hf, h2, h1]
  · obtain ⟨r, rfl⟩ := hp r
    rw [h2]
    refine AlgHom.congr_fun ((h A).1 (ψ.comp p) φ ?_) r
    rintro (⟨v, i⟩ | i)
    · rw [AlgHom.comp_apply, ← hj, ← hf, h1, ← h3]; rfl
    · exact (h4 i).trans (hφ (.inr i)).symm

theorem kill_ext (A : CompleteNoetherianLocalAlgebra E) {B : Type} [CommRing B] [Algebra (OE E) B] {f f' : A.R →ₐ[OE E] B}
    (h : ∀ r ∈ maximalIdeal A.R, f r = 0) (h' : ∀ r ∈ maximalIdeal A.R, f' r = 0) : f = f' :=
  AlgHom.ext fun r => by
    obtain ⟨o, ho⟩ := A.res r
    have a := h _ ho
    have b := h' _ ho
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at a b
    exact a.trans b.symm
theorem kill_ex (A : CompleteNoetherianLocalAlgebra E) {B : Type} [CommRing B] [Algebra (OE E) B]
    (hB : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o = 0) :
    ∃ f : A.R →ₐ[OE E] B, ∀ r ∈ maximalIdeal A.R, f r = 0 := by
  have h : Function.Surjective (Algebra.ofId (OE E) (A.R ⧸ maximalIdeal A.R)) := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨o, ho⟩ := A.res a
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  exact ⟨(AlgHom.liftOfSurjective _ h (Algebra.ofId _ B) fun o ho =>
    hB o ((alg_mem A).1 (Ideal.Quotient.eq_zero_iff_mem.1 ho))).comp (Ideal.Quotient.mkₐ _ _),
    fun r hr => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hr]⟩

theorem cop_max {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {g : ℕ} {R f x} (h : IsCop Rv g R f x) :
    maximalIdeal R.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam R := by
  set N := loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam R
  have hN : N ≤ maximalIdeal R.R := sup_le (sup_le (iSup_le fun v =>
    Ideal.map_le_iff_le_comap.2 fun _ => map_max _)
    (Ideal.span_le.2 (Set.range_subset_iff.2 h.mem))) lam_le
  let B := quotientCompleteLocal R N hN
  let p : R.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) N
  have hp : ∀ r, p r = 0 ↔ r ∈ N := fun r => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨ε, hε⟩ := kill_ex R (B := B.R) fun o ho =>
    (p.commutes o).symm.trans ((hp _).2 (Ideal.mem_sup_right (mem_lam' ho)))
  have e : ε = p := (h.up B (fun v => ε.comp (f v)) 0 fun _ => zero_mem _).unique
    ⟨fun _ => rfl, fun i => hε _ (h.mem i)⟩
    ⟨fun v => kill_ext _ (fun r hr => (hp _).2 (Ideal.mem_sup_left (Ideal.mem_sup_left
      (Ideal.mem_iSup_of_mem v (Ideal.mem_map_of_mem _ hr))))) fun r hr => hε _ (map_max _ hr),
    fun i => (hp _).2 (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))⟩
  exact le_antisymm (fun r hr => (hp r).1 (e ▸ hε r hr)) hN

theorem fin_pt (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (y : Pt A) :
    Module.Finite (OE E) y.range := by
  let e := (Ideal.quotientKerAlgEquivOfSurjective y.rangeRestrict_surjective)
  have : Algebra.IsIntegral (OE E) y.range := ⟨fun ⟨_, r, rfl⟩ =>
    (isIntegral_algHom_iff y.range.val Subtype.val_injective).1 (integral_of_norm (pt_le A y r))⟩
  have : Module.Finite (OE E) (A.R ⧸ RingHom.ker y.rangeRestrict) := fin_quot fd fun q hq h => by
    have : Algebra.IsIntegral (OE E) (A.R ⧸ RingHom.ker y.rangeRestrict) := .of_surjective e.symm.toAlgHom e.symm.surjective
    have : Algebra.IsIntegral (OE E) (A.R ⧸ q) := .of_surjective
      (Ideal.Quotient.factorₐ _ (le_sup_left.trans h)) (Ideal.Quotient.factor_surjective (le_sup_left.trans h))
    exact maximalIdeal_le_of_isIntegral_quotient hq fun o ho => h (Ideal.mem_sup_right (mem_lam' (mem_lam.1 ho)))
  exact .equiv e.toLinearEquiv

theorem unit_sub (B : Subalgebra (OE E) (Ql l)) (h : ∀ c ∈ B, ‖c‖ ≤ 1) (b : B)
    (h1 : ¬ ‖(b : Ql l)‖ < 1) : IsUnit b := by
  have hle : B ≤ integralClosure (OE E) (Ql l) := fun c hc => integral_of_norm (h c hc)
  let j := Subalgebra.inclusion hle
  have h0 : (b : Ql l) ≠ 0 := fun e => h1 (by simp [e])
  have h2 : (j : B →+* integralClosure (OE E) (Ql l)).IsIntegral :=
    .tower_top (algebraMap (OE E) B) _ (by
      rw [j.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral)
  have h3 : IsIntegral (OE E) (b : Ql l)⁻¹ := integral_of_norm (by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 h1))
  exact (h2.isLocalHom (Subalgebra.inclusion_injective hle)).map_nonunit b
    (.of_mul_eq_one ⟨_, h3⟩ (Subtype.ext (mul_inv_cancel₀ h0)))

theorem exists_injective_point_cnl (fd : FiniteDimensional ℚ_[l] E) {ι κ : Type} [Finite ι] [Finite κ] (Rv : ι → CompleteNoetherianLocalAlgebra E)
    (y : ∀ v, Pt (Rv v)) (a : κ → Ql l) (ha : ∀ i, ‖a i‖ < 1) : ∃ (B : CompleteNoetherianLocalAlgebra E) (j : Pt B),
    Function.Injective j ∧ (∀ v, ∃ y₀ : (Rv v).R →ₐ[OE E] B.R, j.comp y₀ = y v) ∧
      ∀ i, ∃ b ∈ maximalIdeal B.R, j b = a i := by
  choose T hT using fun v => (Module.Finite.iff_fg (N := (y v).range.toSubmodule)).1
    (fin_pt fd _ (y v))
  let s : Set (Ql l) := (⋃ v, T v) ∪ Set.range a
  have hs : ∀ c ∈ s, ∃ o : OE E, ‖c - o‖ < 1 := by
    rintro c (h | ⟨i, rfl⟩)
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.1 h
      obtain ⟨r, rfl⟩ : c ∈ (y v).range.toSubmodule := hT v ▸ Submodule.subset_span hv
      obtain ⟨o, ho⟩ := (Rv v).res r
      exact ⟨o, by have := pt_lt (y v) ho; rwa [map_sub, AlgHom.commutes] at this⟩
    · exact ⟨0, by simpa using ha i⟩
  have le1 : ∀ c : Ql l, (∃ o : OE E, ‖c - o‖ < 1) → ‖c‖ ≤ 1 := fun c ⟨o, ho⟩ => by
    simpa using (IsUltrametricDist.norm_add_le_max (c - o) o).trans (max_le ho.le (nle o))
  let B := Algebra.adjoin (OE E) s
  have : Module.Finite (OE E) B := Algebra.finite_adjoin_of_finite_of_isIntegral
    ((Set.finite_iUnion fun v => (T v).finite_toSet).union (Set.finite_range a))
    fun c hc => integral_of_norm (le1 c (hs c hc))
  have res : ∀ c ∈ B, ∃ o : OE E, ‖c - o‖ < 1 := fun c hc => by
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap o => exact ⟨o, (congrArg norm (sub_self _)).trans_lt (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [Subring.coe_add, add_sub_add_comm]; exact norm_add_lt_of_lt_of_lt₂ ha hb⟩
    | mul x y _ _ hx hy =>
      have h0 := le1 y hy
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a * b, ?_⟩
      rw [Subring.coe_mul, show x * y - a * b = (x - a) * y + a * (y - b) by ring]
      exact norm_add_lt_of_lt_of_lt₂
        (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha h0)
        (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (nle a) (norm_nonneg _) hb)
  have hu : ∀ b : B, b ∈ nonunits B ↔ ‖(b : Ql l)‖ < 1 := fun b => by
    refine ⟨fun h => by_contra fun h1 => h (unit_sub B (fun c hc => le1 c (res c hc)) b h1),
      fun h hu => ?_⟩
    · obtain ⟨c, hc⟩ := hu.exists_right_inv
      have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (le1 _ (res _ c.2))
      rw [← norm_mul, ← Subalgebra.coe_mul, hc] at this
      simp at this
  have : IsLocalRing B := .of_nonunits_add fun a b ha hb => by
    rw [hu] at *
    exact norm_add_lt_of_lt_of_lt₂ ha hb
  have := noethO fd
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (OE E) B
  have := complO' fd
  let J := (maximalIdeal (OE E)).map (algebraMap (OE E) B)
  have : IsPrecomplete J B := IsPrecomplete.map_algebraMap_iff.2 (prec_fin _)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal B) (J := J) (by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun p ⟨h1, hp⟩ => maximalIdeal_le_of_isIntegral_quotient (S := OE E) hp fun o ho =>
      h1 (Ideal.mem_map_of_mem _ ho)) (Ideal.fg_of_isNoetherianRing _)
  have : IsPrecomplete (maximalIdeal B) B := prec_cof k ((Ideal.pow_le_pow_right k.le_succ).trans hk)
    (Ideal.map_le_iff_le_comap.2 fun o ho => (hu _).2 (mem_lam.1 ho))
  refine ⟨{ R := B, complete := ⟨⟩, lam := fun o ho => (hu _).2 ho, res := fun r =>
    (res _ r.2).imp fun o ho => (hu _).2 ho }, B.val, Subtype.val_injective,
    fun v => ⟨(y v).codRestrict B fun r => ?_, rfl⟩, fun i =>
      ⟨⟨a i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩, (hu _).2 (ha i), rfl⟩⟩
  exact ((hT v).ge.trans ((Submodule.span_le (p := B.toSubmodule)).2 fun c hc =>
    Algebra.subset_adjoin (Or.inl (Set.mem_iUnion.2 ⟨v, hc⟩)))) (⟨r, rfl⟩ : y v r ∈ (y v).range)

theorem _root_.PolarisedDeformation.C.cop : C.Cop := fun l _ E ι _ Rv g fd => by
  refine ⟨cop_ex fd Rv g, fun R f x h => ⟨cop_max h, fun y a ha => existsUnique_of_exists_of_unique ?_
    fun z z' ⟨h1, h2⟩ ⟨h3, h4⟩ => ?_⟩⟩
  · obtain ⟨B, j, -, h1, h2⟩ := exists_injective_point_cnl fd Rv y a ha
    choose y₀ h1 using h1
    choose b hb h2 using h2
    obtain ⟨φ, ⟨h3, h4⟩, -⟩ := h.up B y₀ b hb
    exact ⟨j.comp φ, fun v => by rw [AlgHom.comp_assoc, h3, h1], fun i => by simp [h4, h2]⟩
  · obtain ⟨B, j, hj, h5, -⟩ := exists_injective_point_cnl fd (fun _ : Bool => R) (fun b => cond b z z') a ha
    obtain ⟨u, rfl⟩ : ∃ u, j.comp u = z := h5 true
    obtain ⟨u', rfl⟩ : ∃ u, j.comp u = z' := h5 false
    rw [(h.up B (fun v => u.comp (f v)) (fun i => u (x i)) fun i => map_max u (h.mem i)).unique
      ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun v => AlgHom.ext fun r => hj (AlgHom.congr_fun
        ((h3 v).trans (h1 v).symm) r), fun i => hj ((h4 i).trans (h2 i).symm)⟩]

theorem _root_.PolarisedDeformation.C.copDim : C.CopDim := fun l _ E ι _ Rv g R f x I d fd h hd => by
  have key : quotientKrullDim R (loI f I ⊔ lam R) ≤ (g + ∑ v, d v : ℕ) := by
    choose e he s hs h1 using fun v => sop (hd v)
    refine (kd_le_kd_sup_span_add_card (Sum.elim x fun q : Σ v, Fin (e v) => f q.1 (s q.1 q.2)) (by
      rintro (i | q)
      exacts [h.mem i, map_max _ (hs _ _)])).trans ?_
    refine (add_le_add (quotientKrullDim_le_zero fun P hP h2 => ?_) le_rfl).trans (by
      simpa using (by exact_mod_cast Nat.add_le_add_left (Finset.sum_le_sum fun v _ => he v) g))
    simp only [sup_le_iff, Ideal.span_le, Set.range_subset_iff, Sum.forall, loI, iSup_le_iff,
      Ideal.map_le_iff_le_comap] at h2
    rw [cop_max h]
    refine sup_le (sup_le (iSup_le fun v => Ideal.map_le_iff_le_comap.2 ((h1 v).trans ?_))
      (Ideal.span_le.2 (Set.range_subset_iff.2 h2.2.1))) h2.1.2
    refine (hP.comap (f v)).radical_le_iff.2 (sup_le (sup_le (h2.1.1 v) ?_)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => h2.2.2 ⟨v, i⟩)))
    rw [← Ideal.map_le_iff_le_comap, lam_map]; exact h2.1.2
  exact ⟨key, (kd_le_kd_sup_lam_add_one fd).trans (by rw [Nat.cast_succ]; gcongr)⟩

end PolarisedDeformation.ca1
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Filter

namespace PolarisedDeformation.ca2
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem fin_pow (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (n : ℕ) :
    Finite (A.R ⧸ maximalIdeal A.R ^ n) := by
  obtain ⟨T, hT⟩ := net fd one_pos
  have : Finite (A.R ⧸ maximalIdeal A.R) := .of_surjective
    (fun t : T => Ideal.Quotient.mk (maximalIdeal A.R) (algebraMap (OE E) _ t)) fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨o, ho⟩ := A.res a
      obtain ⟨t, ht, h⟩ := hT o
      exact ⟨⟨t, ht⟩, (Ideal.Quotient.eq.2 (by simpa using add_mem ho (A.lam _ h))).symm⟩
  exact Ideal.finite_quotient_pow (Ideal.fg_of_isNoetherianRing _) n
theorem ulim (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (a : ℕ → A.R) :
    ∃ L, ∀ n, ∀ᶠ N in hyperfilter ℕ, L - a N ∈ maximalIdeal A.R ^ n := by
  have h : ∀ n, ∃ b, ∀ᶠ N in hyperfilter ℕ, b - a N ∈ maximalIdeal A.R ^ n := fun n => by
    have := fin_pow fd A n
    obtain ⟨c, hc⟩ := ((hyperfilter ℕ).map fun N =>
      Ideal.Quotient.mk (maximalIdeal A.R ^ n) (a N)).eq_pure_of_finite
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : {Ideal.Quotient.mk (maximalIdeal A.R ^ n) b} ∈ (hyperfilter ℕ).map fun N =>
      Ideal.Quotient.mk (maximalIdeal A.R ^ n) (a N) := by rw [hc]; simp
    exact ⟨b, Filter.mem_of_superset (Ultrafilter.mem_map.1 h1) fun N hN =>
      Ideal.Quotient.eq.1 (Eq.symm hN)⟩
  choose b hb using h
  have := A.complete
  obtain ⟨L, hL⟩ := prec_ex (I := maximalIdeal A.R) b fun m n h => by
    obtain ⟨N, h1, h2⟩ := ((hb m).and (hb n)).exists
    simpa using sub_mem h1 (Ideal.pow_le_pow_right h h2)
  exact ⟨L, fun n => (hb n).mono fun N h => by simpa using sub_mem h (hL n)⟩
theorem limHom {R T : Type} [Ring R] [Ring T] {Q : ℕ → Type} [∀ n, Ring (Q n)]
    (p : ∀ n, T →+* Q n) (hp : ∀ x y, (∀ n, p n x = p n y) → x = y) (F : R → T)
    (g : ∀ n, ℕ → R →+* Q n) (h : ∀ r n, ∀ᶠ N in hyperfilter ℕ, p n (F r) = g n N r) :
    ∃ F' : R →+* T, ∀ r, F' r = F r := by
  refine ⟨⟨⟨⟨F, hp _ _ fun n => ?_⟩, fun x y => hp _ _ fun n => ?_⟩, hp _ _ fun n => ?_,
    fun x y => hp _ _ fun n => ?_⟩, fun _ => rfl⟩
  · obtain ⟨N, h1⟩ := (h 1 n).exists
    rw [h1, map_one, map_one]
  · obtain ⟨N, h1, h2, h3⟩ := ((h x n).and ((h y n).and (h (x * y) n))).exists
    simp only [map_mul, h1, h2, h3]
  · obtain ⟨N, h1⟩ := (h 0 n).exists
    simp only [h1, map_zero]
  · obtain ⟨N, h1, h2, h3⟩ := ((h x n).and ((h y n).and (h (x + y) n))).exists
    simp only [map_add, h1, h2, h3]
theorem limAlg (fd : FiniteDimensional ℚ_[l] E) {B : Type} [CommRing B] [Algebra (OE E) B]
    (A : CompleteNoetherianLocalAlgebra E) (f : ℕ → B →ₐ[OE E] A.R) : ∃ F : B →ₐ[OE E] A.R,
      ∀ b n, ∀ᶠ N in hyperfilter ℕ, F b - f N b ∈ maximalIdeal A.R ^ n := by
  choose F hF using fun b => ulim fd A fun N => f N b
  have := A.complete
  obtain ⟨F', h⟩ := limHom (fun n => Ideal.Quotient.mk (maximalIdeal A.R ^ n))
    (fun x y h => haus_eq fun n => Ideal.Quotient.eq.1 (h n)) F
    (fun n N => (Ideal.Quotient.mk _).comp (f N)) fun r n => (hF r n).mono fun N h =>
      Ideal.Quotient.eq.2 h
  refine ⟨⟨F', fun o => haus_eq (I := maximalIdeal A.R) fun n => ?_⟩, fun b n => by
    simpa [h] using hF b n⟩
  obtain ⟨N, h1⟩ := (hF (algebraMap _ _ o) n).exists
  simpa [h] using h1
theorem pow_ker {R T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Ring T] [Finite T]
    (g : R →+* T) {r s : R} (h : r - s ∈ maximalIdeal R ^ Nat.card T) : g r = g s := by
  have key : ∀ k, maximalIdeal R ^ k ≤ RingHom.ker g ∨
      (g '' (maximalIdeal R ^ k : Ideal R)).ncard + k ≤ Nat.card T := fun k => by
    induction k with
    | zero => exact .inr (Set.ncard_le_card _)
    | succ k ih =>
      rcases ih with ih | ih
      · exact .inl ((Ideal.pow_le_pow_right k.le_succ).trans ih)
      by_cases e : g '' (maximalIdeal R ^ k : Ideal R) ⊆ g '' (maximalIdeal R ^ (k + 1) : Ideal R)
      · refine .inl ((Ideal.pow_le_pow_right k.le_succ).trans
          (Submodule.le_of_le_smul_of_le_jacobson_bot (Ideal.fg_of_isNoetherianRing _)
            (maximalIdeal_le_jacobson _) fun x hx => ?_))
        obtain ⟨y, hy, h1⟩ := e ⟨x, hx, rfl⟩
        exact Submodule.mem_sup.2 ⟨x - y, by simp [h1], y, by simpa [pow_succ'] using hy, by simp⟩
      · have := Set.ncard_lt_ncard (ssubset_of_subset_not_subset
          (Set.image_mono (Ideal.pow_le_pow_right (k.le_add_right 1))) e)
        exact .inr (by omega)
  rcases key (Nat.card T) with h1 | h1
  · simpa [sub_eq_zero] using h1 h
  · have := (Set.ncard_pos (s := g '' (maximalIdeal R ^ Nat.card T : Ideal R))).2 ⟨_, _, h, rfl⟩
    omega
theorem mem_of_sup {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {x : R}
    (h : ∀ n, x ∈ I ⊔ maximalIdeal R ^ n) : x ∈ I := by
  have h1 := (maximalIdeal R).iInf_pow_smul_eq_bot_of_le_jacobson (M := R ⧸ I)
    (maximalIdeal_le_jacobson _)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← h1, Submodule.mem_iInf]
  intro n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h n)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Ideal.smul_top_eq_map]
  exact Ideal.mem_map_of_mem _ hb
theorem map_pow_max {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {r : R.R} {n : ℕ}
    (h : r ∈ maximalIdeal R.R ^ n) : f r ∈ maximalIdeal A.R ^ n :=
  Ideal.le_comap_pow f n (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f)
    (fun _ => map_max f) n h)
theorem patch' (fd : FiniteDimensional ℚ_[l] E) (R R₀ S : CompleteNoetherianLocalAlgebra E) (d : ℕ) (κ : Type) [Finite κ]
    (𝔞 : Ideal S.R) (ψ₀ : κ → R₀.R →+* Matrix (Fin d) (Fin d) (S.R ⧸ 𝔞))
    (π : ℕ → R.R →ₐ[OE E] R₀.R) (φ : ℕ → S.R →ₐ[OE E] R.R)
    (ψ : ∀ N : ℕ, κ → R.R →+* Matrix (Fin d) (Fin d) (S.R ⧸ maximalIdeal S.R ^ N))
    (hπ : ∀ N, Function.Surjective (π N))
    (hφ : ∀ N i s, ψ N i (φ N s) = Matrix.scalar (Fin d) (Ideal.Quotient.mk _ s))
    (hu : ∀ N i, ∃ u : GL (Fin d) (S.R ⧸ (𝔞 ⊔ maximalIdeal S.R ^ N)), ∀ r,
      (ψ N i r).map (Ideal.Quotient.factor le_sup_right) * u.val =
        u.val * (ψ₀ i (π N r)).map (Ideal.Quotient.factor le_sup_left)) :
    ∃ (π' : R.R →ₐ[OE E] R₀.R) (φ' : S.R →ₐ[OE E] R.R)
    (ψ' : κ → R.R →+* Matrix (Fin d) (Fin d) S.R), Function.Surjective π' ∧
    (∀ i s, ψ' i (φ' s) = Matrix.scalar (Fin d) s) ∧
    (∀ i, ∃ u : GL (Fin d) (S.R ⧸ 𝔞), ∀ r,
      (ψ' i r).map (Ideal.Quotient.mk 𝔞) * u.val = u.val * ψ₀ i (π' r)) ∧
    ∀ (n : ℕ) (s : Finset R.R) (t : Finset S.R), ∃ (N : ℕ) (hN : n ≤ N),
      (∀ r ∈ s, π' r - π N r ∈ maximalIdeal R₀.R ^ n ∧ ∀ i,
        (ψ' i r).map (Ideal.Quotient.mk (maximalIdeal S.R ^ n)) =
          (ψ N i r).map (Ideal.Quotient.factor (Ideal.pow_le_pow_right hN))) ∧
      ∀ a ∈ t, φ' a - φ N a ∈ maximalIdeal R.R ^ n := by
  let 𝔪 := maximalIdeal S.R
  have fS : ∀ n, Finite (S.R ⧸ 𝔪 ^ n) := fin_pow fd S
  have ge : ∀ n, ∀ᶠ N in hyperfilter ℕ, n ≤ N := fun n =>
    (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
  have uM : ∀ (I : ℕ → Ideal S.R)
      (m : ∀ N, Matrix (Fin d) (Fin d) (S.R ⧸ I N)), ∃ L : Matrix (Fin d) (Fin d) S.R,
      ∀ n, ∀ᶠ N in hyperfilter ℕ, ∀ (J : Ideal S.R) (h : I N ≤ J), 𝔪 ^ n ≤ J →
        L.map (Ideal.Quotient.mk J) = (m N).map (Ideal.Quotient.factor h) := fun I m => by
    choose a ha using fun N i j => Ideal.Quotient.mk_surjective (m N i j)
    choose L hL using fun i j => ulim fd S fun N => a N i j
    refine ⟨Matrix.of L, fun n => (eventually_all.2 fun i => eventually_all.2 fun j =>
      hL i j n).mono fun N hN J h1 h2 => ?_⟩
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, ← ha]
    exact Ideal.Quotient.eq.2 (h2 (hN i j))
  obtain ⟨π', hπ'⟩ := limAlg fd R₀ π
  obtain ⟨φ', hφ'⟩ := limAlg fd R φ
  choose F hF using fun i r => uM _ fun N => ψ N i r
  have := S.complete
  have sep : ∀ x y : Matrix (Fin d) (Fin d) S.R, (∀ n,
      (Ideal.Quotient.mk (𝔪 ^ n)).mapMatrix x = (Ideal.Quotient.mk (𝔪 ^ n)).mapMatrix y) → x = y :=
    fun x y h => by
      refine Matrix.ext fun i j => haus_eq (I := 𝔪) fun n => Ideal.Quotient.eq.1 ?_
      exact congrFun (congrFun (h n) i) j
  choose ψ' hψ' using fun i => limHom _ sep (F i) (fun n N => if h : n ≤ N then
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right h)).mapMatrix.comp (ψ N i) else ψ n i)
    fun r n => ((hF i r n).and (ge n)).mono fun N h => by
      rw [dif_pos h.2]; exact h.1 _ (Ideal.pow_le_pow_right h.2) le_rfl
  simp only [← hψ'] at hF
  have := R₀.complete
  refine ⟨π', φ', ψ', fun y => ?_, fun i s => sep _ _ fun n => ?_, fun i => ?_, fun n s t => ?_⟩
  · choose r hr using fun N => hπ N y
    obtain ⟨L, hL⟩ := ulim fd R r
    refine ⟨L, haus_eq (I := maximalIdeal R₀.R) fun n => ?_⟩
    obtain ⟨N, h1, h2⟩ := ((hL n).and (hπ' L n)).exists
    simpa [hr] using add_mem h2 (map_pow_max (π N) h1)
  · obtain ⟨N, h1, h2, h3⟩ := ((hF i (φ' s) n).and ((ge n).and (hφ' s _))).exists
    have h4 := pow_ker ((Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := 𝔪) h2)).mapMatrix.comp
      (ψ N i)) h3
    refine (h1 _ (Ideal.pow_le_pow_right h2) le_rfl).trans (h4.trans ?_)
    rw [RingHom.comp_apply, hφ]
    ext a b
    by_cases e : a = b <;> simp [e, 𝔪]
  · choose u hu using fun N => hu N i
    obtain ⟨a, ha⟩ := uM _ fun N => (u N).val
    obtain ⟨b, hb⟩ := uM _ fun N => (u N)⁻¹.val
    let q := fun n => (Ideal.Quotient.factor (le_sup_left : 𝔞 ≤ 𝔞 ⊔ 𝔪 ^ n)).mapMatrix (m := Fin d)
    have sq : ∀ x y, (∀ n, q n x = q n y) → x = y := fun x y h => by
      ext i j
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x i j)
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (y i j)
      rw [← hs, ← ht]
      refine Ideal.Quotient.eq.2 (mem_of_sup fun n => Ideal.Quotient.eq.1 ?_)
      have : Ideal.Quotient.factor le_sup_left (x i j) = Ideal.Quotient.factor le_sup_left (y i j) :=
        congrFun (congrFun (h n) i) j
      rw [← hs, ← ht] at this
      exact this
    have le : ∀ {n N}, n ≤ N → 𝔞 ⊔ 𝔪 ^ N ≤ 𝔞 ⊔ 𝔪 ^ n := fun h =>
      sup_le_sup_left (Ideal.pow_le_pow_right h) _
    have hq : ∀ n (x : Matrix _ _ _), q n (x.map (Ideal.Quotient.mk 𝔞)) =
      x.map (Ideal.Quotient.mk _) := fun n x => rfl
    have hab : ∀ n, ∀ᶠ N in hyperfilter ℕ, ∃ h : n ≤ N,
        q n (a.map (Ideal.Quotient.mk 𝔞)) = (Ideal.Quotient.factor (le h)).mapMatrix (u N).val ∧
        q n (b.map (Ideal.Quotient.mk 𝔞)) = (Ideal.Quotient.factor (le h)).mapMatrix (u N)⁻¹.val :=
      fun n => ((ge n).and ((ha n).and (hb n))).mono fun N h =>
        ⟨h.1, h.2.1 _ (le h.1) le_sup_right, h.2.2 _ (le h.1) le_sup_right⟩
    refine ⟨⟨a.map (Ideal.Quotient.mk 𝔞), b.map (Ideal.Quotient.mk 𝔞), sq _ _ fun n => ?_,
      sq _ _ fun n => ?_⟩, fun r => sq _ _ fun n => ?_⟩
    · obtain ⟨N, h, h1, h2⟩ := (hab n).exists
      rw [map_mul, h1, h2, ← map_mul, Units.mul_inv, map_one, map_one]
    · obtain ⟨N, h, h1, h2⟩ := (hab n).exists
      rw [map_mul, h1, h2, ← map_mul, Units.inv_mul, map_one, map_one]
    · have : Finite (S.R ⧸ (𝔞 ⊔ 𝔪 ^ n)) :=
        .of_surjective _ (Ideal.Quotient.factor_surjective le_sup_right)
      obtain ⟨N, ⟨h, h1, -⟩, h2, h3⟩ := ((hab n).and ((hF i r n).and (hπ' r _))).exists
      have h4 : q n (ψ₀ i (π' r)) = q n (ψ₀ i (π N r)) := pow_ker ((q n).comp (ψ₀ i)) h3
      have h5 := congrArg (Ideal.Quotient.factor (le h)).mapMatrix (hu N r)
      have h6 := h2 _ ((Ideal.pow_le_pow_right h).trans (le_sup_right (a := 𝔞))) le_sup_right
      rw [map_mul, map_mul] at h5 ⊢
      rw [h1, h4, hq, h6]
      refine Eq.trans (congrArg (· * _) ?_) (h5.trans (congrArg (_ * ·) ?_)) <;> ext a b
      exacts [(Ideal.Quotient.factor_comp_apply le_sup_right (le h) _).symm,
        Ideal.Quotient.factor_comp_apply le_sup_left (le h) _]
  · obtain ⟨N, h1, h2, h3⟩ := ((ge n).and (((eventually_all_finset s).2 fun r _ =>
      (hπ' r n).and (eventually_all.2 fun i => hF i r n)).and
      ((eventually_all_finset t).2 fun a _ => hφ' a n))).exists
    exact ⟨N, h1, fun r hr => ⟨(h2 r hr).1, fun i => (h2 r hr).2 i _ _ le_rfl⟩, h3⟩
end PolarisedDeformation.ca2

theorem PolarisedDeformation.C.patch : PolarisedDeformation.C.Patch := fun _ _ _ R R₀ h d κ _ _ 𝔞 ψ₀ π φ ψ fd =>
  PolarisedDeformation.ca2.patch' fd R R₀ (mvPowerSeriesCompleteLocal fd (Fin h)) d κ 𝔞 ψ₀ π φ ψ
end
