import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.ReducedHypotheses
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def Lifts (H : Subgroup G) (ρb : Rep n (kl l)) : Set (Rep n (Ol l)) :=
  {σ | IsRep H σ ∧ ∀ g ∈ H, red σ g = ρb g}
def Reg (H : Subgroup G) (ρb : Rep n (kl l)) (f : Rep n (Ol l) → Ql l) : Prop :=
  ∃ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ ∧ ∀ E : Cf l, E₀ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUniv E H ρb R ρ → ∃ (a : ℕ) (r : R.R),
      ∀ (x : R.R →ₐ[OE E] Ql l) σ, IsPt H ρ (x : R.R →+* Ql l) σ → (l : Ql l) ^ a * f σ = x r
def Irred (H : Subgroup G) (ρb : Rep n (kl l)) (Z : Set (Rep n (Ol l))) : Prop :=
  ∀ f g, Reg H ρb f → Reg H ρb g → (∀ σ ∈ Z, f σ * g σ = 0) →
    (∀ σ ∈ Z, f σ = 0) ∨ ∀ σ ∈ Z, g σ = 0
def Conn (H : Subgroup G) (S : Rep n (Ol l) → Prop) (ρ₁ ρ₂ : Rep n (Ol l)) : Prop :=
  ∃ Z : Set (Rep n (Ol l)), Z ⊆ Lifts H (red ρ₁) ∧ (∀ σ ∈ Z, S σ) ∧ Irred H (red ρ₁) Z ∧
    ρ₁ ∈ Z ∧ ρ₂ ∈ Z

def dual {A : Type} [CommRing A] (ρ : Rep n A) : Rep n A := fun g =>
  ⟨((ρ g)⁻¹).val.transpose, (ρ g).val.transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
def Sm (H : Subgroup G) {Q : Type} [One Q] (f : G → Q) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → f g = 1
def Good (l : ℕ) (H : Subgroup G) : Prop := IsClosed (H : Set G) ∧
  ∀ N : Fld, FiniteDimensional ℚ N → ∃ Γ : Finset G, (∀ γ ∈ Γ, γ ∈ H) ∧
    ∀ (Q : Type) [Group Q] (f : G → Q), IsHom H f → Sm H f →
      (∀ g ∈ H, g ∈ Gal N → ∃ a : ℕ, f g ^ l ^ a = 1) →
      ∀ g ∈ H, f g ∈ Subgroup.closure (f '' Γ)
def Over (E : Cf l) (H : Subgroup G) (ρb : Rep n (kl l)) : Prop :=
  IsHom H ρb ∧ Sm H ρb ∧ ∀ g ∈ H, ∀ i j, (ρb g).val i j ∈ (rs E).range

def IsUniformLimitOfPolynomials (f : Ol l → ℂ_[l]) : Prop :=
  ∀ ε > 0, ∃ p : Polynomial (Ql l), ∀ y : Ol l, ‖f y - ((p.eval (y : Ql l) : Ql l) : ℂ_[l])‖ ≤ ε
def Closed {X : Type} (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) : Prop :=
  ∀ f : X → ℂ_[l], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜
structure Fam (H : Subgroup G) (ρb : Rep n (kl l)) {X : Type} (ρ : X → Rep n (Ol l)) : Prop where
  mem : ∀ x, ρ x ∈ Lifts H ρb
  near : ∃ c < (1 : ℝ), ∀ x x', ∀ g ∈ H, ∀ i j, ‖((gen (ρ x) g).val - (gen (ρ x') g).val) i j‖ ≤ c
  equi : ∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ∀ x i j, ‖((gen (ρ x) g).val - 1) i j‖ ≤ ε

namespace T
def OEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), FiniteDimensional ℚ_[l] E →
  Finite (rs E).range ∧ (∃ ϖ : OE E, ‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) ∧
  IsNoetherianRing (OE E) ∧ IsAdicComplete (Ideal.span {(l : OE E)}) (OE E) ∧
  ∃ _ : IsLocalRing (OE E), IsAdicComplete (maximalIdeal (OE E)) (OE E) ∧
    ∀ o : OE E, o ∈ maximalIdeal (OE E) ↔ ‖(o : Ql l)‖ < 1
def PtInt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R : CompleteNoetherianLocalAlgebra E) (x : R.R →ₐ[OE E] Ql l),
  FiniteDimensional ℚ_[l] E → (∀ r, ‖x r‖ ≤ 1) ∧
  (∃ c < (1 : ℝ), ∀ N : ℕ, ∀ r ∈ maximalIdeal R.R ^ N, ‖x r‖ ≤ c ^ N) ∧
  ∀ (n : ℕ) (H : Subgroup G) (ρb : Rep n (kl l)) (ρ : Rep n R.R), IsLift E H ρb (maximalIdeal R.R) ρ →
    (∃ σ, IsPt H ρ (x : R.R →+* Ql l) σ) ∧ ∀ σ, IsPt H ρ (x : R.R →+* Ql l) σ → σ ∈ Lifts H ρb
def ExtendedUniversalProperty : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (H : Subgroup G) (ρb : Rep n (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), FiniteDimensional ℚ_[l] E → IsClosed (H : Set G) → IsUniv E H ρb R ρ →
  (∀ (r : R.R) (N : ℕ), ∃ a ∈ Algebra.adjoin (OE E) {e : R.R | ∃ g ∈ H, ∃ i j, e = (ρ g).val i j},
    r - a ∈ maximalIdeal R.R ^ N) ∧
  ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (𝔞 : Ideal A) (σ : Rep n A), IsAdicComplete 𝔞 A →
    (∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ 𝔞) → IsLift E H ρb 𝔞 σ →
    ∃ f : R.R →ₐ[OE E] A, (∀ r ∈ maximalIdeal R.R, f r ∈ 𝔞) ∧
      ∀ g ∈ H, push (f : R.R →+* A) ρ g = σ g
def UnivEx : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (H : Subgroup G) (ρb : Rep n (kl l)),
  FiniteDimensional ℚ_[l] E → Good l H → Over E H ρb → ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUniv E H ρb R ρ
def DefFld : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H : Subgroup G) (σ : Rep n (Ol l)), Good l H →
  IsRep H σ → ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g ∈ H, ∀ i j, (gen σ g).val i j ∈ E
def Dens : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R : CompleteNoetherianLocalAlgebra E), FiniteDimensional ℚ_[l] E →
  (∀ 𝔮 : Ideal R.R, 𝔮.IsPrime → (l : R.R) ∉ 𝔮 → ∀ r ∉ 𝔮,
    ∃ x : R.R →ₐ[OE E] Ql l, 𝔮 ≤ RingHom.ker x ∧ x r ≠ 0) ∧
  ∀ 𝔭 : Ideal (Ql l ⊗[OE E] R.R), 𝔭.IsPrime → ∀ c ∉ 𝔭,
    ∃ x : R.R →ₐ[OE E] Ql l, 𝔭 ≤ RingHom.ker (bar x) ∧ bar x c ≠ 0
def CompleteLocalAlgebraBaseChange : Prop := ∀ (l : ℕ) [Fact l.Prime] (E E' : Cf l) (h : E ≤ E') (R : CompleteNoetherianLocalAlgebra E),
  FiniteDimensional ℚ_[l] E' → ∃ (R' : CompleteNoetherianLocalAlgebra E') (ι : R.R →+* R'.R),
    (∀ o : OE E, ι (algebraMap _ _ o) = algebraMap (OE E') _ ⟨o, h o.2.1, o.2.2⟩) ∧
    (∀ r ∈ maximalIdeal R.R, ι r ∈ maximalIdeal R'.R) ∧
    (∀ r' : R'.R, r' ∈ Submodule.span (OE E') (Set.range ι)) ∧
    ∀ x : R.R →ₐ[OE E] Ql l, ∃ x' : R'.R →ₐ[OE E'] Ql l, ∀ r, x' (ι r) = x r
def FormallySmoothLocallyDomain : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A]
  [IsNoetherianRing A] (x : A →ₐ[OE E] Ql l), FSmooth E A → (∀ a, x a ∈ E) →
  ∀ a b : A, a * b = 0 → ∃ c, x c ≠ 0 ∧ (c * a = 0 ∨ c * b = 0)
def AnalyticIdentityTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ 𝒜 : Subalgebra (Ql l) (Ol l → ℂ_[l]),
  (∀ f, f ∈ 𝒜 ↔ IsUniformLimitOfPolynomials f) ∧ Closed 𝒜 ∧
  ∀ f ∈ 𝒜, f ≠ 0 → ∀ᶠ k : ℕ in Filter.atTop, f ((l : Ol l) ^ k) ≠ 0

def RegAlg : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H : Subgroup G) (ρb : Rep n (kl l)),
  (∀ c : Ql l, Reg H ρb fun _ => c) ∧ (∀ f g, Reg H ρb f → Reg H ρb g → Reg H ρb (f + g)) ∧
  (∀ f g, Reg H ρb f → Reg H ρb g → Reg H ρb (f * g)) ∧
  (∀ g ∈ H, ∀ i j, Reg H ρb fun σ => (gen σ g).val i j) ∧
  (Good l H → ∀ f, Reg H ρb f → ∀ σ ∈ Lifts H ρb, ∀ σ', (∀ g ∈ H, σ g = σ' g) → f σ = f σ')
def RegIff : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (H : Subgroup G) (ρb : Rep n (kl l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), FiniteDimensional ℚ_[l] E → Good l H → IsUniv E H ρb R ρ →
  (∀ σ ∈ Lifts H ρb, ∃! x : R.R →ₐ[OE E] Ql l, IsPt H ρ (x : R.R →+* Ql l) σ) ∧
  (∀ f, Reg H ρb f → ∃ c : Ql l ⊗[OE E] R.R,
    ∀ (x : R.R →ₐ[OE E] Ql l) σ, IsPt H ρ (x : R.R →+* Ql l) σ → f σ = bar x c) ∧
  ∀ c : Ql l ⊗[OE E] R.R, ∃ f, Reg H ρb f ∧
    ∀ (x : R.R →ₐ[OE E] Ql l) σ, IsPt H ρ (x : R.R →+* Ql l) σ → f σ = bar x c
def FunFam : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H : Subgroup G) (ρb : Rep n (kl l)) (X : Type)
  (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (ρ : X → Rep n (Ol l)), Good l H → Closed 𝒜 → Fam H ρb ρ →
  (∀ g ∈ H, ∀ i j, (fun x => (((gen (ρ x) g).val i j : Ql l) : ℂ_[l])) ∈ 𝒜) →
  ∀ f, Reg H ρb f → (fun x => ((f (ρ x) : Ql l) : ℂ_[l])) ∈ 𝒜
def Ops : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H H' : Subgroup G), Good l H → Good l H' →
  ∀ ρ₀ : Rep n (Ol l), IsRep H ρ₀ →
  (∀ (X : GL (Fin n) (Ol l)) (s : G), (∀ g ∈ H', s⁻¹ * g * s ∈ H) → ∀ f,
    Reg H' (red (cj X fun g => ρ₀ (s⁻¹ * g * s))) f →
    Reg H (red ρ₀) fun σ => f (cj X fun g => σ (s⁻¹ * g * s))) ∧
  (∀ w : Rep n (Ol l), IsRep H w → ∀ f,
    (Reg H (red (tens ρ₀ w)) f → Reg H (red ρ₀) fun σ => f (tens σ w)) ∧
    (Reg H (red (tens w ρ₀)) f → Reg H (red ρ₀) fun σ => f (tens w σ))) ∧
  ∀ θ : G → (Ol l)ˣ, IsRep H (dg (n := n) fun _ => θ) → ∀ f,
    Reg H (red (tw (dual ρ₀) θ)) f → Reg H (red ρ₀) fun σ => f (tw (dual σ) θ)
def Bridge : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (H : Subgroup G) (ρ₁ ρ₂ : Rep n (Ol l))
  (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), FiniteDimensional ℚ_[l] E → Good l H → IsUniv E H (red ρ₁) R ρ →
  ((∃ x₁ x₂ : R.R →ₐ[OE E] Ql l, IsPt H ρ (x₁ : R.R →+* Ql l) ρ₁ ∧
    IsPt H ρ (x₂ : R.R →+* Ql l) ρ₂ ∧ OnComp x₁ x₂) ↔ Conn H (fun _ => True) ρ₁ ρ₂) ∧
  (OnQuot H R ρ (Ifl l R.R) ρ₁ ρ₂ ↔ Conn H (fun _ => True) ρ₁ ρ₂) ∧
  ∀ S I, IsQuot H R ρ S I → (OnQuot H R ρ I ρ₁ ρ₂ ↔ Conn H S ρ₁ ρ₂)

def GoodLoc : Prop := ∀ (l : ℕ) (k : Fld) (P : Ideal Zb), l.Prime → FiniteDimensional ℚ k →
  P.IsMaximal → Good l (loc k P)
def Unr : Prop := ∀ (k : Fld) (P : Ideal Zb) (φ : G), FiniteDimensional ℚ k → P.IsMaximal →
  IsFrob k P φ → (∀ N : Fld, FiniteDimensional ℚ N → ∀ g ∈ loc k P, ∃ (a : ℕ) (σ u : G),
    σ ∈ Ine P ⊓ Gal k ∧ u ∈ loc k P ∧ u ∈ Gal N ∧ g = σ * φ ^ a * u) ∧
  ∀ d : ℕ, 0 < d → ∃ ξ : G → Multiplicative (ZMod d), IsHom (loc k P) ξ ∧ Sm (loc k P) ξ ∧
    ξ φ = Multiplicative.ofAdd 1 ∧ ∀ σ ∈ Ine P ⊓ Gal k, ξ σ = 1
def Tm : Prop := ∀ (p : ℕ) (P : Ideal Zb) (N : Fld), p.Prime → P.IsMaximal → (p : Zb) ∈ P →
  FiniteDimensional ℚ N →
  (∀ (g : G) (a : ℕ), g ∈ Dec P → (∀ x : Zb, g • x - x ^ a ∈ P) → ∀ τ ∈ Ine P,
    ∃ j : ℕ, (g * τ * g⁻¹ * (τ ^ a)⁻¹) ^ p ^ j ∈ Gal N) ∧
  ∀ k : Fld, ∃ τ₀ ∈ Ine P ⊓ Gal k, ∀ τ ∈ Ine P ⊓ Gal k, ∃ i j : ℕ, (τ * (τ₀ ^ i)⁻¹) ^ p ^ j ∈ Gal N
def LargeEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
  ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ Large E k P
end T
end LocalLiftingRing
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace LocalLiftingRing
section Adic
variable {R : Type} [CommRing R] {I J : Ideal R}

theorem haus_of (h : ∀ x, (∀ n, x ∈ I ^ n) → x = 0) : IsHausdorff I R :=
  ⟨fun x hx => h x fun n => by simpa [SModEq.zero] using hx n⟩
theorem haus_eq [IsHausdorff I R] {x y : R} (h : ∀ n, x - y ∈ I ^ n) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n => by simpa [SModEq.sub_mem] using h n
theorem prec_of (h : ∀ f : ℕ → R, (∀ m n, m ≤ n → f m - f n ∈ I ^ m) →
    ∃ L, ∀ N, ∃ n, N ≤ n ∧ f n - L ∈ I ^ N) : IsPrecomplete I R := ⟨fun f hf => by
  have hf' : ∀ m n, m ≤ n → f m - f n ∈ I ^ m := fun m n hmn => by
    simpa [SModEq.sub_mem] using hf hmn
  obtain ⟨L, hL⟩ := h f hf'
  refine ⟨L, fun N => ?_⟩
  obtain ⟨n, hn, h1⟩ := hL N
  simpa [SModEq.sub_mem] using add_mem (hf' N n hn) h1⟩
theorem cauchy_of {f : ℕ → R} (hf : ∀ n, f n - f (n + 1) ∈ I ^ n) (m n : ℕ) (h : m ≤ n) :
    f m - f n ∈ I ^ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => simpa using add_mem ih (Ideal.pow_le_pow_right h (hf n))
theorem prec_ex [IsPrecomplete I R] (f : ℕ → R) (hf : ∀ m n, m ≤ n → f m - f n ∈ I ^ m) :
    ∃ L, ∀ n, f n - L ∈ I ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f fun {m n} h => by
    simpa [SModEq.sub_mem] using hf m n h
  exact ⟨L, fun n => by simpa [SModEq.sub_mem] using hL n⟩
theorem prec_cof [IsPrecomplete J R] (k : ℕ) (h1 : I ^ (k + 1) ≤ J) (h2 : J ≤ I) :
    IsPrecomplete I R := prec_of fun f hf => by
  obtain ⟨L, hL⟩ := prec_ex (I := J) (fun n => f ((k + 1) * n)) fun m n h => by
    have := hf _ _ (Nat.mul_le_mul_left (k + 1) h)
    rw [pow_mul] at this
    exact Ideal.pow_right_mono h1 m this
  exact ⟨L, fun N => ⟨_, by nlinarith, Ideal.pow_right_mono h2 N (hL N)⟩⟩
theorem prec_surj {S : Type} [CommRing S] [IsPrecomplete I R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsPrecomplete (I.map φ) S := prec_of fun f hf => by
  have h1 : ∀ n, ∃ d ∈ I ^ n, φ d = f n - f (n + 1) := fun n => by
    have := hf n (n + 1) n.le_succ
    rwa [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective φ hφ] at this
  choose d hd hd' using h1
  obtain ⟨a, ha⟩ := hφ (f 0)
  let g : ℕ → R := fun n => a - ∑ i ∈ Finset.range n, d i
  have hg : ∀ n, φ (g n) = f n := fun n => by
    induction n with
    | zero => simp [g, ha]
    | succ n ih =>
      simp only [g, Finset.sum_range_succ, ← sub_sub] at ih ⊢
      rw [map_sub, ih, hd']; ring
  obtain ⟨L, hL⟩ := prec_ex (I := I) g (cauchy_of fun n => by
    simpa [g, Finset.sum_range_succ] using hd n)
  refine ⟨φ L, fun N => ⟨N, le_rfl, ?_⟩⟩
  rw [← hg, ← map_sub, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (hL N)
end Adic

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mem_coefficientRing_iff {x : Ql l} : x ∈ OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 :=
  and_congr Iff.rfl mem_padicClosureIntegers_iff_norm_le_one₂
theorem nle (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := (mem_coefficientRing_iff.1 o.2).2
theorem norm_l : ‖(l : Ql l)‖ < 1 := by
  have : (l : Ql l) = ((l : ℚ_[l]) : Ql l) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
theorem l_ne : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem norm_natCast_coefficientRing_lt_one : ‖((l : OE E) : Ql l)‖ < 1 := by simpa using norm_l
theorem dvd_of_norm {a b : OE E} (ha : (a : Ql l) ≠ 0) (h : ‖(b : Ql l)‖ ≤ ‖(a : Ql l)‖) : a ∣ b :=
  ⟨⟨b / a, mem_coefficientRing_iff.2 ⟨div_mem b.2.1 a.2.1, by
    rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩⟩, Subtype.ext (by
      simp [mul_div_cancel₀ _ ha])⟩
theorem norm_of_dvd {a b : OE E} (h : a ∣ b) : ‖(b : Ql l)‖ ≤ ‖(a : Ql l)‖ := by
  obtain ⟨c, rfl⟩ := h
  simpa using mul_le_of_le_one_right (norm_nonneg _) (nle c)
theorem unit_iff {o : OE E} : IsUnit o ↔ ¬ ‖(o : Ql l)‖ < 1 := by
  rw [isUnit_iff_dvd_one, not_lt]
  exact ⟨fun h => by simpa using norm_of_dvd h, fun h => dvd_of_norm
    (fun h0 => by rw [h0, norm_zero] at h; linarith) (by simpa using h)⟩
theorem res_iff {x : Ol l} : residue (Ol l) x = 0 ↔ ‖(x : Ql l)‖ < 1 := by
  rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, ← PadicAlgCl.valuation_coe]
  exact_mod_cast Iff.rfl
theorem residue_eq_zero_iff_norm_lt_one₃ {o : OE E} : rs E o = 0 ↔ ‖(o : Ql l)‖ < 1 := res_iff
theorem norm_add_lt_of_lt_of_lt₂ {x y : Ql l} {c : ℝ} (hx : ‖x‖ < c) (hy : ‖y‖ < c) : ‖x + y‖ < c :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
instance : IsLocalRing (OE E) := .of_isUnit_or_isUnit_one_sub_self fun a => by
  rw [unit_iff, unit_iff, ← not_and_or]
  exact fun h => by simpa using norm_add_lt_of_lt_of_lt₂ h.1 h.2
theorem mem_lam {o : OE E} : o ∈ maximalIdeal (OE E) ↔ ‖(o : Ql l)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, unit_iff, not_not]

theorem isCompact_coefficientRing (fd : FiniteDimensional ℚ_[l] E) : IsCompact (OE E : Set (Ql l)) := by
  let V : Submodule ℚ_[l] (Ql l) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[l] V := fd
  have := FiniteDimensional.proper ℚ_[l] V
  convert (isCompact_closedBall (0 : V) 1).image continuous_subtype_val using 1
  ext x
  simp only [SetLike.mem_coe, mem_coefficientRing_iff, Set.mem_image, mem_closedBall_zero_iff]
  exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨y, h, e⟩ => e ▸ ⟨y.2, h⟩⟩
theorem net (fd : FiniteDimensional ℚ_[l] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (OE E), ∀ o : OE E, ∃ t ∈ T, ‖((o - t : OE E) : Ql l)‖ < ε := by
  have : CompactSpace (OE E) := isCompact_iff_compactSpace.1 (isCompact_coefficientRing fd)
  obtain ⟨T, -, h1, h2⟩ := finite_cover_balls_of_compact (isCompact_univ (X := OE E)) hε
  refine ⟨h1.toFinset, fun o => ?_⟩
  simpa [Subtype.dist_eq, dist_eq_norm] using h2 (Set.mem_univ o)
theorem unif (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E, (ϖ : Ql l) ≠ 0 ∧ ‖(ϖ : Ql l)‖ < 1 ∧
    ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o := by
  classical
  obtain ⟨T, hT⟩ := net fd (norm_pos_iff.2 (l_ne (l := l)))
  obtain ⟨ϖ, h1, h2⟩ := Finset.exists_max_image ((insert (l : OE E) T).filter
    fun o : OE E => ‖(o : Ql l)‖ < 1) (fun o : OE E => ‖(o : Ql l)‖) ⟨l, by simpa using norm_l⟩
  have h3 : ‖(l : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ := by simpa using h2 l (by simpa using norm_l)
  have h4 : (ϖ : Ql l) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 l_ne).trans_le h3)
  refine ⟨ϖ, h4, (Finset.mem_filter.1 h1).2, fun o ho => dvd_of_norm h4 ?_⟩
  obtain ⟨t, ht, h5⟩ := hT o
  have h6 : ‖(t : Ql l)‖ < 1 := by
    have := norm_add_lt_of_lt_of_lt₂ ho ((norm_neg _).trans_lt (h5.trans norm_l))
    simpa using this
  have h7 := h2 t (by simp [ht, h6])
  have := IsUltrametricDist.norm_add_le_max ((o - t : OE E) : Ql l) t
  simpa using this.trans (max_le (h5.le.trans h3) h7)
theorem noethO (fd : FiniteDimensional ℚ_[l] E) : IsNoetherianRing (OE E) := by
  classical
  refine (isNoetherianRing_iff_ideal_fg _).2 fun I => ?_
  by_cases h : I = ⊥
  · exact h ▸ Submodule.fg_bot
  obtain ⟨x, hx, h0⟩ := I.ne_bot_iff.1 h
  have h0' : (x : Ql l) ≠ 0 := fun e => h0 (Subtype.ext e)
  obtain ⟨T, hT⟩ := net fd (norm_pos_iff.2 h0')
  refine ⟨insert x (T.filter (· ∈ I)), le_antisymm (Ideal.span_le.2 fun y hy => ?_) fun y hy => ?_⟩
  · simp only [Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff, Set.mem_ofPred_eq] at hy
    rcases hy with rfl | hy
    exacts [hx, hy.2]
  · obtain ⟨t, ht, h1⟩ := hT y
    obtain ⟨c, hc⟩ := dvd_of_norm h0' h1.le
    have h2 : t ∈ I := sub_sub_cancel y t ▸ I.sub_mem hy (hc ▸ I.mul_mem_right c hx)
    rw [sub_eq_iff_eq_add.1 hc]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.subset_span (by simp [ht, h2]))
theorem complO (fd : FiniteDimensional ℚ_[l] E) {a : OE E} (h0 : (a : Ql l) ≠ 0)
    (h1 : ‖(a : Ql l)‖ < 1) : IsAdicComplete (Ideal.span {a}) (OE E) := by
  have := noethO fd
  have hm : ∀ (x : OE E) N, x ∈ Ideal.span {a} ^ N ↔ ‖(x : Ql l)‖ ≤ ‖(a : Ql l)‖ ^ N := fun x N => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨fun h => by simpa using norm_of_dvd h,
      fun h => dvd_of_norm (by simp [h0]) (by simpa using h)⟩
  have : IsHausdorff (Ideal.span {a}) (OE E) := .of_isDomain _ (by
    rw [Ne, Ideal.span_singleton_eq_top, unit_iff]; exact not_not.2 h1)
  have : IsPrecomplete (Ideal.span {a}) (OE E) := prec_of fun f hf => by
    obtain ⟨L, hL, φ, hφ, h⟩ := (isCompact_coefficientRing fd).tendsto_subseq fun n => (f n).2
    refine ⟨⟨L, hL⟩, fun N => ?_⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 h _ (pow_pos (norm_pos_iff.2 h0) N)
    refine ⟨φ (max M N), (le_max_right _ _).trans (hφ.id_le _), (hm _ _).2 ?_⟩
    simpa [dist_eq_norm] using (hM _ (le_max_left M N)).le
  exact ⟨⟩
theorem complO' (fd : FiniteDimensional ℚ_[l] E) : IsAdicComplete (maximalIdeal (OE E)) (OE E) := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  exact this ▸ complO fd h0 h1

theorem oEx : T.OEx := fun l _ E fd => by
  obtain ⟨T, hT⟩ := net fd one_pos
  obtain ⟨ϖ, -, h1, h2⟩ := unif fd
  refine ⟨?_, ⟨ϖ, h1, h2⟩, noethO fd, complO fd (by simpa using l_ne) norm_natCast_coefficientRing_lt_one, inferInstance,
    complO' fd, fun o => mem_lam⟩
  refine Set.Finite.subset (T.finite_toSet.image (rs E)) ?_
  rintro _ ⟨o, rfl⟩
  obtain ⟨t, ht, h⟩ := hT o
  exact ⟨t, ht, by rw [eq_comm, ← sub_eq_zero, ← map_sub]; exact residue_eq_zero_iff_norm_lt_one₃.2 h⟩

noncomputable def integersCompleteLocal (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) : CompleteNoetherianLocalAlgebra E where
  R := OE E
  noeth := noethO fd
  complete := complO' fd
  lam := fun _ h => mem_lam.2 h
  res := fun r => ⟨r, by simp⟩

end LocalLiftingRing
end
section

open scoped NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LocalLiftingRing.B

lemma resolv_sum {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω c) (hc : 0 < c) :
    ∑ j ∈ Finset.range c, ∑ i ∈ Finset.range c, (ω ^ j) ^ i • u i = (c : K) • u 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [Nat.cast_smul_eq_nsmul]
  · intro i hi h0
    rw [← Finset.sum_smul]
    have h1 : ω ^ i ≠ 1 := hω.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.1 hi)
    have h2 := mul_geom_sum (ω ^ i) c
    rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero,
      or_iff_right (sub_ne_zero.2 h1)] at h2
    simp only [pow_right_comm ω _ i, h2, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hc) h

lemma resolv_eig {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ζ : K}
    (f : V →+ V) (hζ : ζ ^ c = 1) (hu : u c = u 0) (hf : ∀ i, f (ζ ^ i • u i) = ζ ^ i • u (i + 1)) :
    ζ • f (∑ i ∈ Finset.range c, ζ ^ i • u i) = ∑ i ∈ Finset.range c, ζ ^ i • u i := by
  rw [map_sum, Finset.smul_sum]
  simp only [hf, smul_smul, ← pow_succ']
  have h1 := Finset.sum_range_succ' (fun i => ζ ^ i • u i) c
  rw [Finset.sum_range_succ, hζ, hu, pow_zero] at h1
  exact (add_right_cancel h1).symm

variable {P : Ideal Zb} {p : ℕ}

lemma not_mem_cop (hP : P.IsMaximal) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p) :
    (n : Zb) ∉ P := ImprimitiveImage.notMem_of_coprime hP.ne_top h hn.symm

lemma cop_pos (hp : p.Prime) {n : ℕ} (hn : n.Coprime p) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using hn))

lemma root_int {z : Qb} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ∃ y : Zb, (y : Qb) = z ∧ y ^ n = 1 :=
  ⟨⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩, rfl, NumberField.RingOfIntegers.ext hz⟩

lemma inertia_fixes_rootOfUnity₃ (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {g : G} (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have := hP.isPrime
  exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (not_mem_cop hP h hn) hy hg)

lemma frob_fix (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {φ : G} (hφ : IsFrob ⊥ P φ) : φ z = z ^ p := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have h2 := hφ.2 y
  rw [card_bot hp hP h] at h2
  have := kummer_eq (not_mem_cop hP h hn) (y := y ^ p) (y' := φ • y)
    (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hy]
      exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ a) _ (cop_pos hp hn)))
    (by rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]) h2
  exact congrArg (fun x : Zb => (x : Qb)) this

lemma unit_form (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e ≠ 0 ∧ ∀ y ∈ N, y ≠ 0 → ∃ (k : ℤ) (A B : Zb), A ∉ P ∧ B ∉ P ∧
      y ^ e / (p : Qb) ^ k * B = A := by
  have := nf N
  set v := placeUnderMaximalIdeal₃ N P
  have p0 : (p : N) ≠ 0 := by exact_mod_cast hp.ne_zero
  have vp : v.valuation N (p : N) ≠ 0 := by simpa using p0
  have lt : v.valuation N (p : N) < 1 := by
    have := (v.valuation_lt_one_iff_mem (K := N) (p : 𝓞 N)).2 ((nat_mem_under N P p).2 h)
    simpa using this
  have lt' : WithZero.log (v.valuation N (p : N)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log vp]; simpa using lt
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 lt'.le)
  refine ⟨e, by omega, fun y hy y0 => ?_⟩
  let y' : N := ⟨y, hy⟩
  have vy : v.valuation N y' ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun a => y0 (congrArg Subtype.val a)
  set k := -WithZero.log (v.valuation N y') with hk
  have h1 : v.valuation N (y' ^ e / (p : N) ^ k) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, ← WithZero.exp_log vy, ← WithZero.exp_log vp,
      ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    simp only [nsmul_eq_mul, smul_eq_mul, ← he, hk]; ring
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := N) _ h1.le
  have hb : (b : 𝓞 N) ∉ v.asIdeal := b.2
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := N), ← hab, map_mul, h1,
      (v.valuation_eq_one_iff_notMem (K := N)).2 hb, mul_one]
  refine ⟨k, algebraMap _ Zb a, algebraMap _ Zb (b : 𝓞 N), ha, hb, ?_⟩
  have := congrArg (fun x : N => (x : Qb)) hab
  push_cast at this
  exact this

lemma no_eig (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = p → ∀ g ∈ Ine P, g z = z →
      ∀ y ∈ N, y ≠ 0 → ∀ (ζ : Qb) (r : ℕ), r.Coprime p → ζ ^ r = 1 → ζ * g y = y → ζ = 1 := by
  obtain ⟨e, e0, he⟩ := unit_form hP hp h N
  obtain ⟨a, e', hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0 p hp.ne_one
  have hc' : e'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  refine ⟨e', hc', fun z hz g hg gz y hy y0 ζ r hr hζ hgy => ?_⟩
  obtain ⟨k, A, B, hA, hB, e1⟩ := he y hy y0
  have ep := cop_pos hp hc'
  set x := y ^ p ^ a / z ^ k with hx
  have e2 : (x * B) ^ e' = ((A * B ^ (e' - 1) : Zb) : Qb) := by
    have : x ^ e' = y ^ (p ^ a * e') / (p : Qb) ^ k := by
      rw [hx, div_pow, ← pow_mul, ← hz, ← zpow_natCast z, ← zpow_natCast (z ^ k), ← zpow_mul,
        ← zpow_mul, mul_comm k]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    change _ = (A : Qb) * (B : Qb) ^ (s.succ - 1)
    rw [mul_pow, this, ← e1]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  let C : Zb := ⟨x * B, IsIntegral.of_pow ep (e2 ▸ (A * B ^ (e' - 1)).2)⟩
  have e3 : C ^ e' = A * B ^ (e' - 1) := NumberField.RingOfIntegers.ext e2
  have hC : C ∉ P := fun c => by
    have := P.pow_mem_of_mem c _ ep
    rw [e3] at this
    exact (hP.isPrime.mem_or_mem this).elim hA fun b => hB (hP.isPrime.mem_of_pow_mem _ b)
  obtain ⟨ξ, rfl, hξ⟩ := root_int (cop_pos hp hr) hζ
  have gx : (ξ : Qb) ^ p ^ a * g x = x := by
    rw [hx, map_div₀, map_zpow₀, gz, map_pow, ← mul_div_assoc, ← mul_pow, hgy]
  have e4 : ξ ^ p ^ a * g • C * B = C * g • B := NumberField.RingOfIntegers.ext (by
    change (ξ : Qb) ^ p ^ a * g (x * B) * B = x * B * g B
    rw [map_mul, ← mul_assoc, gx]; ring)
  have e5 : (ξ ^ p ^ a - 1) * (C * B) ∈ P := by
    have := P.sub_mem (P.mul_mem_left C (hg B)) (P.mul_mem_left (ξ ^ p ^ a * B) (hg C))
    convert this using 1
    linear_combination e4
  have e6 : ξ ^ p ^ a - 1 ∈ P := (hP.isPrime.mem_or_mem e5).resolve_right fun c =>
    (hP.isPrime.mem_or_mem c).elim hC hB
  have e7 := kummer_eq (not_mem_cop hP h hr) (y := 1) (y' := ξ ^ p ^ a)
    ((Ideal.ne_top_iff_one P).1 hP.ne_top) (by rw [pow_right_comm, hξ, one_pow, one_pow]) e6
  have : ξ = 1 := (pow_eq_one_iff_of_coprime (hr.pow_right a)).1 ⟨hξ, e7⟩
  rw [this]; rfl

lemma wild (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = p → ∀ w ∈ Ine P, w z = z →
      ∃ b : ℕ, w ^ p ^ b ∈ Gal N := by
  obtain ⟨N', fd, le, nm⟩ := exists_normal N
  have : (Gal N').Normal := ⟨fun n hn g => nm g n hn⟩
  have D0 : (Gal N').index ≠ 0 := by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  obtain ⟨b, M, hc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0 p hp.ne_one
  have hc' : M.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  have M0 := cop_pos hp hc'
  have := fd_cyc M0
  obtain ⟨e, he, H⟩ := no_eig hP hp h (N' ⊔ AutomorphyLiftingStatement.cyc M)
  refine ⟨e, he, fun z hz w hw wz => ⟨b, mem_Gal.2 fun y hy => ?_⟩⟩
  set g := w ^ p ^ b with hg
  have gI : g ∈ Ine P := pow_mem hw _
  have gz : g z = z := mem_Gal_adjoin.1 (pow_mem (mem_Gal_adjoin.2 wz) _)
  have gM : g ^ M ∈ Gal N' := by rw [hg, ← pow_mul, ← hD]; exact (Gal N').pow_index_mem w
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  let u : ℕ → Qb := fun i => (g ^ i) y
  have uN : ∀ i, u i ∈ N' := fun i => mem_of_fixed fun n hn => by
    have := mem_Gal.1 (nm (g ^ i)⁻¹ n hn) y (le hy)
    rw [inv_inv] at this
    change (n * g ^ i) y = (g ^ i) y
    rw [show n * g ^ i = g ^ i * ((g ^ i)⁻¹ * n * g ^ i) by group, AlgEquiv.mul_apply, this]
  have key : ∀ j : ℕ, g (∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i) =
      ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i := fun j => by
    have hj : (ω ^ j) ^ M = 1 := by rw [pow_right_comm, hω.pow_eq_one, one_pow]
    have e1 := resolv_eig u (g : Qb →+* Qb).toAddMonoidHom hj
      (by simpa [u] using mem_Gal.1 gM y (le hy)) (fun i => by
        change g ((ω ^ j) ^ i * (g ^ i) y) = (ω ^ j) ^ i * (g ^ (i + 1)) y
        rw [map_mul, map_pow, inertia_fixes_rootOfUnity₃ hP hp h hc' hj gI, pow_succ' g, AlgEquiv.mul_apply])
    by_cases h0 : ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i = 0
    · rw [h0, map_zero]
    · have e2 := H z hz g gI gz _ (sum_mem fun i _ => mul_mem (pow_mem
        ((le_sup_right : AutomorphyLiftingStatement.cyc M ≤ _) (IntermediateField.subset_adjoin ℚ _ hj)) i)
        ((le_sup_left : N' ≤ _) (uN i))) h0 _ M hc' hj e1
      rw [e2, one_smul] at e1
      rw [e2]; exact e1
  have e3 : g ((M : Qb) • u 0) = (M : Qb) • u 0 := by
    rw [← resolv_sum u hω M0, map_sum]; exact Finset.sum_congr rfl fun j _ => key j
  simpa [u, M0.ne'] using e3

lemma pow_apply_root {g : G} {z c : Qb} (h : g z = c * z) (hc : g c = c) (k : ℕ) :
    (g ^ k) z = c ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, h]; ring

lemma ratio_pow {g : G} {z : Qb} {e : ℕ} (hp : p.Prime) (hz : z ^ e = p) : (g z / z) ^ e = 1 := by
  rw [div_pow, ← map_pow, hz, map_natCast, div_self (by exact_mod_cast hp.ne_zero)]

lemma root_ne {z : Qb} {e : ℕ} (hp : p.Prime) (he : 0 < e) (hz : z ^ e = p) : z ≠ 0 := by
  rintro rfl; rw [zero_pow he.ne'] at hz; exact hp.ne_zero (by exact_mod_cast hz.symm)


lemma conj_mem_inertia₅ {g τ : G} (hg : g ∈ Dec P) (hτ : τ ∈ Ine P) : g * τ * g⁻¹ ∈ Ine P := by
  have := mem_Ine_smul (P := P) (g := g) (x := g * τ * g⁻¹)
  rw [mem_Dec.1 hg] at this
  exact this.2 (by simpa [mul_assoc] using hτ)

lemma pow_fix (hP : P.IsMaximal) (hp : p.Prime) (h : (p : Zb) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {φ : G} {a : ℕ} (hφ : ∀ x : Zb, φ • x - x ^ a ∈ P) : φ z = z ^ a := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have := kummer_eq (not_mem_cop hP h hn) (y := y ^ a) (y' := φ • y)
    (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hy]
      exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ a) _ (cop_pos hp hn)))
    (by rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]) (hφ y)
  exact congrArg (fun x : Zb => (x : Qb)) this

theorem _root_.LocalLiftingRing.tm : T.Tm := by
  intro p P N hp hP h fd
  obtain ⟨e, he, H⟩ := wild hP hp h N
  have e0 := cop_pos hp he
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) e0
  have z0 := root_ne hp e0 hz
  have e2 : ∀ g ∈ Ine P, ∀ φ : G, g (φ z) = g z / z * φ z := fun g hg φ => by
    have e1 : φ z = φ z / z * z := by field_simp
    rw [e1, map_mul, inertia_fixes_rootOfUnity₃ hP hp h he (ratio_pow hp hz) hg]; field_simp
  have key : ∀ a ∈ Ine P, ∀ b ∈ Ine P, a z = b z → ∃ j : ℕ, (a * b⁻¹) ^ p ^ j ∈ Gal N :=
    fun a ha b hb hab => H z hz _ (mul_mem ha (inv_mem hb)) (by
      rw [AlgEquiv.mul_apply, e2 a ha, hab, ← e2 b hb]; exact b.apply_symm_apply z)
  have pw : ∀ g ∈ Ine P, ∀ k, (g ^ k) z = (g z / z) ^ k * z := fun g hg =>
    pow_apply_root (by field_simp) (inertia_fixes_rootOfUnity₃ hP hp h he (ratio_pow hp hz) hg)
  refine ⟨fun φ a hφ ha g hg => key _ (conj_mem_inertia₅ hφ hg) _ (pow_mem hg _) ?_, fun k => ?_⟩
  · rw [pw g hg, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e2 g hg, map_mul,
      pow_fix hP hp h he (ratio_pow hp hz) ha]
    congr 1
    exact φ.apply_symm_apply z
  · have : NeZero e := ⟨e0.ne'⟩
    let θ : ↥(Ine P ⊓ Gal k) →* rootsOfUnity e Qb := MonoidHom.mk'
      (fun g => rootsOfUnity.mkOfPowEq _ (ratio_pow (g := g.1) hp hz)) fun a b => by
        ext
        simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul, AlgEquiv.mul_apply]
        rw [e2 _ a.2.1]; field_simp
    obtain ⟨⟨_, s, rfl⟩, hs⟩ := IsCyclic.exists_monoid_generator (α := θ.range)
    refine ⟨s, s.2, fun τ hτ => ?_⟩
    obtain ⟨i, hi⟩ := hs ⟨_, ⟨τ, hτ⟩, rfl⟩
    refine ⟨i, key _ hτ.1 _ (pow_mem s.2.1 _) ?_⟩
    have := congrArg (fun x : θ.range => ((x.1.1 : Qbˣ) : Qb)) hi
    simp only [θ, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, MonoidHom.mk'_apply,
      rootsOfUnity.coe_mkOfPowEq] at this
    rw [pw _ s.2.1, this]; field_simp

end LocalLiftingRing.B
end
section

open scoped TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World TensorProductLifting GaloisComparison IsLocalRing Polynomial

namespace LocalLiftingRing
def At (l : ℕ) (k : Fld) (P : Ideal Zb) : Prop := FiniteDimensional ℚ k ∧ P.IsMaximal ∧ (l : Zb) ∈ P
def Dep {l : ℕ} [Fact l.Prime] (k : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily l) : Prop :=
  ∀ j j', Induces j P → Induces j' P → (∀ a ∈ k, j a = j' a) → h j = h j'

structure Laws (D : PH) : Prop where
  res : ∀ (n l : ℕ) [Fact l.Prime] k k' P (σ σ' : Rep n (Ol l)), At l k P → At l k' P →
    loc k' P ≤ loc k P → IsRep (loc k P) σ → IsRep (loc k' P) σ' → Iso (loc k' P) (gen σ) (gen σ') →
    (D.cris n l k P σ → D.cris n l k' P σ') ∧ ∀ h, D.dR n l k P σ h → D.dR n l k' P σ' h
  uniq : ∀ (n l : ℕ) [Fact l.Prime] k P (σ : Rep n (Ol l)) h h', At l k P → IsRep (loc k P) σ →
    D.dR n l k P σ h → (D.dR n l k P σ h' ↔ ∀ j, Induces j P → h j = h' j)
  dep : ∀ (n l : ℕ) [Fact l.Prime] k P (σ : Rep n (Ol l)) h, At l k P → IsRep (loc k P) σ →
    D.dR n l k P σ h → Dep k P h
  ex : ∀ (n l : ℕ) [Fact l.Prime] k P (σ : Rep n (Ol l)), At l k P → IsRep (loc k P) σ →
    D.cris n l k P σ → ∃ h, D.dR n l k P σ h
  desc : ∀ (n l : ℕ) [Fact l.Prime] k k' P (σ : Rep n (Ol l)) h, At l k P → At l k' P → k ≤ k' →
    IsRep (loc k P) σ → Dep k P h → D.cris n l k' P σ → D.dR n l k' P σ h → D.dR n l k P σ h
  tens : ∀ (n l : ℕ) [Fact l.Prime] k P, At l k P →
    (∀ σ σ' : Rep n (Ol l), IsRep (loc k P) σ → IsRep (loc k P) σ' → D.cris n l k P σ →
      D.cris n l k P σ' → D.cris (n * n) l k P (tens σ σ')) ∧
    ∀ h h', ∃ h'', ∀ σ σ' : Rep n (Ol l), IsRep (loc k P) σ → IsRep (loc k P) σ' →
      D.dR n l k P σ h → D.dR n l k P σ' h' → D.dR (n * n) l k P (tens σ σ') h''
  dual : ∀ (n l : ℕ) [Fact l.Prime] k P (c : ℕ) (θ : G → (Ol l)ˣ), At l k P →
    (∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) →
    (∀ σ : Rep n (Ol l), IsRep (loc k P) σ → D.cris n l k P σ → D.cris n l k P (tw (dual σ) θ)) ∧
    ∀ h, ∃ h', (Regular n P h → Regular n P h') ∧ ∀ σ : Rep n (Ol l), IsRep (loc k P) σ →
      D.dR n l k P σ h → D.dR n l k P (tw (dual σ) θ) h'
  move : ∀ (n l : ℕ) [Fact l.Prime] k k' P (s : G), At l k P → At l k' (s • P) →
    (∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P) →
    (∀ σ : Rep n (Ol l), IsRep (loc k P) σ → D.cris n l k P σ →
      D.cris n l k' (s • P) fun g => σ (s⁻¹ * g * s)) ∧
    ∀ h, ∃ h', (Regular n P h → Regular n (s • P) h') ∧ ∀ σ : Rep n (Ol l), IsRep (loc k P) σ →
      D.dR n l k P σ h → D.dR n l k' (s • P) (fun g => σ (s⁻¹ * g * s)) h'
  ine : ∀ (n l : ℕ) [Fact l.Prime] k P (a b : Fin n → G → (Ol l)ˣ), At l k P →
    IsRep (loc k P) (dg a) → IsRep (loc k P) (dg b) → (∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) →
    D.cris n l k P (dg b) → D.cris n l k P (dg a) ∧ ∀ h, D.dR n l k P (dg b) h → D.dR n l k P (dg a) h

namespace T
def SimIff (D : PH) : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb)
  (ρ₁ ρ₂ : Rep n (Ol l)), simB D n l k P ρ₁ ρ₂ ↔ FiniteDimensional ℚ k ∧ P.IsMaximal ∧
    ∃ X : GL (Fin n) (Ol l), ((l : Zb) ∉ P → Conn (loc k P) (fun _ => True) ρ₁ (cj X ρ₂)) ∧
      ((l : Zb) ∈ P → ∃ h k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧
        Conn (loc k P) (D.S k k' P h) ρ₁ (cj X ρ₂))
def ConnOps : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H H' : Subgroup G), Good l H → Good l H' →
  ∀ (S : Rep n (Ol l) → Prop) (ρ₁ ρ₂ : Rep n (Ol l)), Conn H S ρ₁ ρ₂ → Conn H S ρ₂ ρ₁ ∧
  (∀ (X : GL (Fin n) (Ol l)) (s : G) (S' : Rep n (Ol l) → Prop) (σ₁ σ₂ : Rep n (Ol l)),
    (∀ g ∈ H', s⁻¹ * g * s ∈ H) →
    (∀ σ σ', IsRep H σ → S σ → (∀ g ∈ H', σ' g = X * σ (s⁻¹ * g * s) * X⁻¹) → S' σ') →
    (∀ g ∈ H', σ₁ g = X * ρ₁ (s⁻¹ * g * s) * X⁻¹) → (∀ g ∈ H', σ₂ g = X * ρ₂ (s⁻¹ * g * s) * X⁻¹) →
    Conn H' S' σ₁ σ₂) ∧
  (∀ (S₂ : Rep n (Ol l) → Prop) (S' : Rep (n * n) (Ol l) → Prop) w₁ w₂, Conn H S₂ w₁ w₂ →
    (∀ σ w, IsRep H σ → IsRep H w → S σ → S₂ w → S' (tens σ w)) →
    Conn H S' (tens ρ₁ w₁) (tens ρ₂ w₂)) ∧
  ∀ (θ : G → (Ol l)ˣ) (S' : Rep n (Ol l) → Prop), IsRep H (dg (n := n) fun _ => θ) →
    (∀ σ, IsRep H σ → S σ → S' (tw (dual σ) θ)) → Conn H S' (tw (dual ρ₁) θ) (tw (dual ρ₂) θ)
def Curve : Prop := ∀ (l n : ℕ) [Fact l.Prime] (H : Subgroup G) (ρb : Rep n (kl l))
  (ρ : Ol l → Rep n (Ol l)), Good l H → Fam H ρb ρ →
  (∀ g ∈ H, ∀ i j, IsUniformLimitOfPolynomials fun y => (((gen (ρ y) g).val i j : Ql l) : ℂ_[l])) →
  (∀ f y, Reg H ρb f → f (ρ y) ≠ 0 → ∀ᶠ k : ℕ in Filter.atTop, f (ρ ((l : Ol l) ^ k)) ≠ 0) ∧
    Irred H ρb (Set.range ρ)
def ConnUnr : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
  P.IsMaximal → (∀ ρ ρ' : Rep n (Ol l), IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    (∀ g ∈ loc k P, red ρ' g = red ρ g) → Unram k P (gen ρ) → Unram k P (gen ρ') →
    Conn (loc k P) (fun _ => True) ρ ρ') ∧
  ∀ a b : Fin n → G → (Ol l)ˣ, IsRep (loc k P) (dg a) → IsRep (loc k P) (dg b) →
    (∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) → (∀ g ∈ loc k P, red (dg a) g = red (dg b) g) →
    Conn (loc k P) (fun σ => ∃ c, σ = dg c ∧ ∀ j, ∀ g ∈ Ine P ⊓ Gal k, c j g = a j g) (dg a) (dg b)
def Triv : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep n (Ol l)),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → (∀ g ∈ loc k P, ρ' g = 1) →
  Conn (loc k P) (fun _ => True) ρ ρ' → Unram k P (gen ρ)
def InertialTypeOfConnectedLifts : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep n (Ol l)),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → Conn (loc k P) (fun _ => True) ρ ρ' →
  (∀ σ ∈ Ine P ⊓ Gal k, (gen ρ σ).val.charpoly = (gen ρ' σ).val.charpoly) ∧
  ∀ q t θ, t.Prime → orderOf (q : ZMod t) = n → Tame P t θ → Dec P ≤ Gal k →
    TypeAt k P ρ' q θ → TypeAt k P ρ q θ
def StShape {n l : ℕ} [Fact l.Prime] (k : Fld) (P : Ideal Zb) (φ : G) (R : Rep n (Ol l)) : Prop :=
  (∀ σ ∈ Ine P ⊓ Gal k, (gen R σ).val.charpoly = (X - 1) ^ n) ∧ ∃ a : Ql l, a ≠ 0 ∧
    (gen R φ⁻¹).val.charpoly = ∏ i : Fin n, (X - C (a * (qq k P : Ql l) ^ (i : ℕ)))
def LocalLiftingAuxiliaryStatement : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (R ρ : Rep n (Ol l)) (φ : G),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → IsFrob k P φ →
  Conn (loc k P) (fun _ => True) R ρ → (∀ σ ∈ Ine P ⊓ Gal k, IsNilpotent ((gen ρ σ).val - 1)) →
  (∃ σ ∈ Ine P ⊓ Gal k, ((gen ρ σ).val - 1) ^ (n - 1) ≠ 0) → StShape k P φ R
def LiftsConnectAwayFromEll : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep n (Ol l)),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → loc k P ≤ Gal (cyc l) →
  IsRep (loc k P) ρ → IsRep (loc k P) ρ' → (∀ g ∈ loc k P, red ρ g = 1) →
  (∀ g ∈ loc k P, red ρ' g = 1) → Flag (loc k P) ρ 1 → Flag (loc k P) ρ' 1 →
  Conn (loc k P) (fun _ => True) ρ ρ'
def ConnEq (D : PH) : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily l)
  (ρ ρ' : Rep n (Ol l)), At l k P → k ≤ k' → FiniteDimensional ℚ k' →
  Conn (loc k P) (D.S k k' P h) ρ ρ' →
  (∀ ρ'', Conn (loc k P) (D.S k k' P h) ρ' ρ'' → Conn (loc k P) (D.S k k' P h) ρ ρ'') ∧
  (Regular n P h → D.cris n l k P ρ' → D.cris n l k P ρ)
def Crit (D : PH) : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k k' : Fld) (P : Ideal Zb) (h : HodgeTateWeightFamily l)
  (X : Type) (𝒜 : Subalgebra (Ql l) (X → ℂ_[l])) (ρb : Rep n (kl l)) (ρ : X → Rep n (Ol l)),
  At l k P → k ≤ k' → FiniteDimensional ℚ k' → IsDomain 𝒜 → Closed 𝒜 → Fam (loc k P) ρb ρ →
  (∀ g ∈ loc k P, ∀ i j, (fun x => (((gen (ρ x) g).val i j : Ql l) : ℂ_[l])) ∈ 𝒜) →
  (∀ x, D.S k k' P h (ρ x)) → ∀ x x', simB D n l k P (ρ x) (ρ x')
def LatticesConnectOverExtension (D : PH) : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep n (Ol l)),
  At l k P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' → Iso (loc k P) (gen ρ) (gen ρ') →
  D.cris n l k P ρ → ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ simB D n l k' P ρ ρ'
def ThorneConnectsRelationAgrees (D : PH) : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb)
  (ρ₁ ρ₂ : Rep n (Ol l)), thorneRelation D n l k P ρ₁ ρ₂ ↔ simB D n l k P ρ₁ ρ₂ ∧
    ((l : Zb) ∈ P → ∃ h, D.dR n l k P ρ₂ h ∧ Regular n P h)
def Indep : Prop := ∀ (n l : ℕ) [Fact l.Prime] (H : Subgroup G)
  (ρ : Rep n (Ol l)) (X : GL (Fin n) (Ol l)), Good l H → IsRep H ρ →
  (∀ g ∈ H, red (cj X ρ) g = red ρ g) → ∀ Z ⊆ Lifts H (red ρ), Irred H (red ρ) Z →
  Irred H (red ρ) {σ | ∃ Y : GL (Fin n) (Ol l), (∀ g ∈ H, red (cj Y ρ) g = red ρ g) ∧
    ∃ σ₀ ∈ Z, σ = cj Y σ₀}
end T

variable {m : ℕ} (D : PH) (W : World m) (X : Ext W)
structure HasConcreteFields : Prop where
  simB : W.simB = simB D m
  simV : X.V.simB = LocalLiftingRing.simB D (m * m)
  cris : W.cris = D.cris m
  pd : W.pd = pd D m
  eta : ∀ (l : ℕ) [Fact l.Prime] k P ρ ρ' h, At l k P → IsRep (loc k P) ρ → IsRep (loc k P) ρ' →
    D.dR m l k P ρ h → D.dR m l k P ρ' h → W.eta l k P ρ' → W.eta l k P ρ

def SteinbergLiftStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ R : Rep m (Ol l)) (φ : G),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → IsFrob k P φ → W.sp l k P ρ →
  W.simB l k P R ρ → T.StShape k P φ R
def LocalLiftsConnectAwayFromEll : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l)),
  FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P → loc k P ≤ Gal (cyc l) →
  IsRep (loc k P) ρ → IsRep (loc k P) ρ' → (∀ g ∈ loc k P, red ρ g = 1) →
  (∀ g ∈ loc k P, red ρ' g = 1) → Flag (loc k P) ρ 1 → Flag (loc k P) ρ' 1 → W.simB l k P ρ ρ'
def SimEqW : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ', (l : Zb) ∈ P →
  W.simB l k P ρ ρ' → (W.pd l k P ρ' → W.pd l k P ρ) ∧
    (W.pd l k P ρ' → W.cris l k P ρ' → W.cris l k P ρ) ∧ (W.eta l k P ρ' → W.eta l k P ρ)

end LocalLiftingRing
end
section

open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison TensorProductLifting

namespace LocalLiftingRing
section
variable {m : ℕ} (W : World m) (X : Ext W)
structure LocalConditionsStable : Prop where
  stable_cris : Stable W.cris
  stable_eta : Stable W.eta
  stable_special₂ : Stable W.sp
  fontaineLaffaille_potDiagonalisable : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∈ P →
    UnramAt P (W.fld π) → W.unr π P → W.wt π + 2 ≤ l → W.pd l (W.fld π) P (W.r π l ι)
  ord_lift : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → loc k P ≤ Gal (cyc l) → ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧
      (∀ g ∈ loc k P, red ρ g = 1) ∧ W.pd l k P ρ ∧ W.cris l k P ρ ∧ W.eta l k P ρ
  ss : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (V : Submodule (Ql l) (Fin m → Ql l)),
    (∀ g ∈ Gal (W.fld π), ∀ v ∈ V, (gen (W.r π l ι) g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule (Ql l) (Fin m → Ql l),
      (∀ g ∈ Gal (W.fld π), ∀ v ∈ V', (gen (W.r π l ι) g).val *ᵥ v ∈ V') ∧ IsCompl V V'
  special_regular : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ → W.sp l k P ρ → ∃ σ ∈ Ine P ⊓ Gal k,
      IsNilpotent ((gen ρ σ).val - 1) ∧ ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0
  sp_of : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∉ P → IsRep (loc k P) ρ →
    (∀ σ ∈ Ine P ⊓ Gal k, IsNilpotent ((gen ρ σ).val - 1)) →
    (∃ σ ∈ Ine P ⊓ Gal k, ((gen ρ σ).val - 1) ^ (m - 1) ≠ 0) → W.sp l k P ρ
  pure : ∀ F E₀ π, W.RC F E₀ π → ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (P : Ideal Zb) φ,
    P.IsMaximal → (l : Zb) ∉ P → IsFrob (F ⊔ E₀) P φ →
    ∃ (N : Matrix (Fin m) (Fin m) (Ql l)) (t : G → Ql l) (w : ℝ), IsNilpotent N ∧
      (∀ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), ∃ (g : Matrix (Fin m) (Fin m) (Ql l)) (n : ℕ), 0 < n ∧ g ^ n = 1 ∧
        Commute g N ∧ (gen (W.r π l ι) σ).val = g * IsNilpotent.exp (t σ • N)) ∧
      (∃ σ ∈ Ine P ⊓ Gal (F ⊔ E₀), t σ ≠ 0) ∧
      N * (gen (W.r π l ι) φ⁻¹).val = (qq (F ⊔ E₀) P : Ql l) • ((gen (W.r π l ι) φ⁻¹).val * N) ∧
      ResidualImage.IsPure (qq (F ⊔ E₀) P) (Matrix.toLin' ((gen (W.r π l ι) φ⁻¹).val.map ι))
        (Matrix.toLin' (N.map ι)) w

structure AutomorphyLiftingInputs : Prop where
  automorphy_descent_rank_sq : ∀ (F F' E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep (m * m) (Ol l)), TR F → TR F' → ImaginaryQuadratic E₀ →
    SolStep F F' → Adm F E₀ R → Irr (Gal (F' ⊔ E₀)) (gen R) →
    (X.V.Auto F E₀ l ι R ↔ X.V.Auto F' E₀ l ι R)
  tho17 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R R' : Rep (m * m) (Ol l)), Odd (m * m) → TR F →
    ImaginaryQuadratic E₀ → Adm F E₀ R → Adm F E₀ R' → X.V.Auto F E₀ l ι R' →
    Iso (Gal (F ⊔ E₀)) (red R) (red R') → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → X.V.simB l (F ⊔ E₀) P R R') → X.V.Auto F E₀ l ι R
  tho12 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) π, l ≠ 2 →
    NoZeta l (F ⊔ E₀) → W.RC F E₀ π → W.w0 π → Adm F E₀ R →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.st π P ∧
      ∃ χ, Flag (loc (F ⊔ E₀) P) R χ ∧ ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), χ g = 1) → W.Auto F E₀ l ι R
  b221 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) θ, TR F → ImaginaryQuadratic E₀ → Adm F E₀ R →
    Irr (Gal (F ⊔ E₀)) (gen R) → Ch W F E₀ θ → (X.autE l ι F E₀ (tw R θ) ↔ W.Auto F E₀ l ι R)
  b224 : ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] ι (R w : Rep m (Ol l)) θ, TR F → ImaginaryQuadratic E₀ →
    Cyc m F F' E₀ σ → Adm F E₀ R → Irr (Gal (F' ⊔ E₀)) (gen R) → Ch W F' E₀ θ →
    IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w → Irr (Gal (F ⊔ E₀)) (gen (tens R w)) →
    X.V.Auto F E₀ l ι (tens R w) → X.autE l ι F' E₀ (tw R θ)
  ai : ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] ι (R w : Rep m (Ol l)) θ, m.Prime → m ≠ 2 → TR F →
    ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ → Adm F E₀ R → Ch W F' E₀ θ → IsInd (F ⊔ E₀) (F' ⊔ E₀) σ θ w →
    Irr (Gal (F ⊔ E₀)) (gen (tens R w)) → X.autE l ι F' E₀ (tw R θ) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' k a b, P'.IsMaximal ∧ Same F P' P ∧
      F ⊔ E₀ ≤ k ∧ FiniteDimensional ℚ k ∧ IsRep (loc k P') (dg a) ∧ IsRep (loc k P') (dg b) ∧
      W.cris l k P' (dg a) ∧ W.cris l k P' (dg b) ∧
      X.V.simB l k P' (tens R w) (tens (dg a) (dg b)) ∧
      ∀ g ∈ Dec P', Function.Injective fun x : Fin m × Fin m =>
        X.hw l P' (a x.1) g + X.hw l P' (b x.2) g) → X.V.Auto F E₀ l ι (tens R w)
  a25 : ∀ (F F' E₀ : Fld) σ (l : ℕ) [Fact l.Prime] (T : Finset (Ideal Zb))
    (ψ : Ideal Zb → Fin m → G → (Ol l)ˣ), Odd m → TR F → ImaginaryQuadratic E₀ → Cyc m F F' E₀ σ →
    (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F (F' ⊔ E₀)) → (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) →
    (∀ P ∈ T, IsRep (loc (F ⊔ E₀) P) (dg (ψ P)) ∧
      ((l : Zb) ∈ P → W.cris l (F ⊔ E₀) P (dg (ψ P)))) →
    ∃ θ, Ch W F' E₀ θ ∧ ∀ P ∈ T, ∀ j, ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), θ ((σ j)⁻¹ * g * σ j) = ψ P j g
  tame : ∀ (l : ℕ) [Fact l.Prime] (s : ℕ) (P : Ideal Zb), s.Prime → s ≠ l → P.IsMaximal →
    (s : Zb) ∉ P → Dec P ≤ Gal (cyc s) → ∃ ψ : G → (Ol l)ˣ, IsRep (Dec P) (dg (n := m) fun _ => ψ) ∧
      ∃ x ∈ Ine P, IsLocalRing.residue (Ol l) (ψ x) ≠ 1
  chr_fin : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (θ : G → (Ol l)ˣ), FiniteDimensional ℚ k →
    IsRep (Gal k) (dg (n := m) fun _ => θ) → ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal N, θ g = 1
  potentiallyCrystalline_of_type : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) P ρ q θ, FiniteDimensional ℚ k → W.pct l k P ρ q θ → IsPotentiallyCrystalline W l k P ρ
  cris_res : ∀ (l : ℕ) [Fact l.Prime] (k k' : Fld) P ρ, FiniteDimensional ℚ k → FiniteDimensional ℚ k' →
    loc k' P ≤ loc k P → W.cris l k P ρ → W.cris l k' P ρ
  cris_ine : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) P (a b : Fin m → G → (Ol l)ˣ), FiniteDimensional ℚ k →
    P.IsMaximal → (l : Zb) ∈ P → IsRep (loc k P) (dg a) → IsRep (loc k P) (dg b) →
    (∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) → W.cris l k P (dg b) → W.cris l k P (dg a)
  hodgeTateWeights_eq_consecutive : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ χ, FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∈ P → W.eta l k P ρ → W.simB l k P ρ (dg χ) → ∀ g ∈ Dec P, ∃ e : Equiv.Perm (Fin m),
      ∀ j, X.hw l P (χ j) g = (e j).val
  hodge_tate_weights_eq : ∀ F E₀ π lam (l : ℕ) [Fact l.Prime] ι (k : Fld) (P : Ideal Zb) χ, W.RC F E₀ π → X.wl π lam →
    F ⊔ E₀ ≤ k → FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∈ P →
    W.simB l k P (W.r π l ι) (dg χ) → ∀ g ∈ Dec P, ∃ e : Equiv.Perm (Fin m),
      ∀ j, X.hw l P (χ j) g = lam (e j) + ((m : ℤ) - 1 - (e j).val)
  wl_det : ∀ F E₀ π lam, W.RC F E₀ π → X.wl π lam → ∑ j, lam j = 0 → ∀ (l : ℕ) [Fact l.Prime] ι,
    ∃ n : ℕ, 0 < n ∧ ∀ g ∈ Gal (F ⊔ E₀),
      ((gen (W.r π l ι) g).val.det * eps l g ^ (∑ i : Fin m, i.val)) ^ n = 1

structure PotentialDiagonalizabilityInputs (J : ℕ) : Prop where
  pd : PD W
  w2 : ∃ spread n0, AlgebraicModularFormInputs W X spread n0
  lemma71 : ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ, FiniteDimensional ℚ k → P.IsMaximal →
    IsRep (loc k P) ρ → W.sp l k P ρ →
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1
  seed : ∀ (F E₀ N : Fld), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    ∃ (M : Fld) (π₀ : W.Cusp), FiniteDimensional ℚ M ∧ GalOver (F ⊔ E₀) M ∧ LinearlyDisjointFromGalois (F ⊔ E₀) N M ∧
      W.RC F E₀ π₀ ∧ W.w0 π₀ ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
      (∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' M →
        Irr (Gal N') (gen (W.r π₀ l ι))) ∧
      ∀ F' : Fld, TR F' → F ≤ F' → LinearlyDisjointFromGalois (F ⊔ E₀) (F' ⊔ E₀) M → W.Auto F' E₀ l ι (W.r π₀ l ι)
  ind : IndLift m
  p92 : TensorProductLifting.ResidualImageStructure W J
  p63 : TensorProductLifting.UnitaryHeckeAlgebraExistsOverRank W

structure CompatibilityLocalInputs : Prop where
  compat : W.GaloisRepCompatibility
  loc : LocalConditionsStable W
  printed : MaassForm.ExplicitHypotheses.CitedGlobalFacts W
end

open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData AutomorphicComparison SymplecticTransfer WhittakerFunctionals MaassForm
structure LiteratureHypotheses (X : TensorProductLifting.Model) : Prop where
  nt : GaloisComparison.NumberTheoryFacts
  lf : LocalFacts X.W
  af : AutFacts X.W
  gf : GalFacts X.W
  serre : GaloisComparison.Serre X.W
  A : ∀ K n lam v₀ h1 h2 h3, TensorProductLifting.AnalyticHypotheses (X.D.glob K n lam v₀ h1 h2 h3)
  nine : ∀ m h h2, CompatibilityLocalInputs (X.W9 m h h2)
  nineT : ∀ m h h2, AutomorphyLiftingInputs (X.W9 m h h2) (X.X m h h2)
  gl2 : (∀ v₀, GL2QuotientFiniteVolume RatAsTotallyRealField.K {v₀}) ∧ (∀ v₀, FlathGL2 RatAsTotallyRealField.K {v₀}) ∧ SquareIntegrableParameterBounded X.D.R
structure AuxiliaryHypotheses (X : TensorProductLifting.Model) : Prop where
  l11 : GaloisComparison.TransferAutomorphicProperties X.W
  nine : ∀ m h h2, PotentialDiagonalizabilityInputs (X.W9 m h h2) (X.X m h h2) (X.J m)
end LocalLiftingRing
end
