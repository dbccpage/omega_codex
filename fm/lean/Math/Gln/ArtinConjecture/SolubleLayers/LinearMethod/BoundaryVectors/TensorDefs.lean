import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingDefs
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

def flat (𝒱 : Weight N) : Weight N where
  wt i := 𝒱.low + N - 1 - (i : ℕ)
  anti a b h := by have : (a : ℕ) < b := h; dsimp only; omega
  low := 𝒱.low
  isLeast := by
    obtain ⟨i, -⟩ := 𝒱.isLeast.1
    have := i.2
    exact ⟨⟨⟨N - 1, by omega⟩, by dsimp only; omega⟩, by rintro _ ⟨j, rfl⟩; have := j.2; dsimp only; omega⟩
  d := Unit
  poly := 1
  poly_one R _ := by simp
  poly_mul R _ g h := by simp
  indep := by simp [Fintype.linearIndependent_iff]
  hw _ := 0
  highestWeightEq := by simp
  homog _ _ := by simp [MvPolynomial.isHomogeneous_one]
  vec := 1
  vec_ne := one_ne_zero
  poly_vec R _ g _ := by simp

variable (K N) in
abbrev Mat : Type := Matrix (Fin N) (Fin N) K

variable (K N) in
abbrev GG : Type := GL (Fin N) K × GL (Fin N) K

variable (F : Model 𝔈 K) (𝒱 : Weight N)

variable (N) in
abbrev Two : Type := F.Idx N ⊕ F.Idx N

def Pos (x : Pt K) : Prop := ∀ s, F.PosOn s 𝒱 x.χ

variable (K) in
def coef₂ : Submodule ℂ_[p] (GG K N → ℂ_[p]) :=
  .span _ {f | ∃ Φ Φ', IsCc Φ ∧ IsCc Φ' ∧ f = fun k => coef 𝒱 Φ k.1 * coef 𝒱 Φ' k.2}

def fac (x : Pt K) : ℂ_[p] := gauss F x ^ N * (p : ℂ_[p]) ^ (x.n * size 𝒱 x.χ)

variable (N) in
def dil (n : ℕ) : M p (Two N F) →L[ℂ_[p]] M p (Two N F) := 𝔈.pull (.diagonal fun _ => (p : Q2 p) ^ (n / 2))

def nt (x : Pt K) : (GG K N → ℂ_[p]) →ₗ[ℂ_[p]] M p (Two N F) := Classical.epsilon fun L => ∀ Φ Φ', IsCc Φ → IsCc Φ' →
  L (fun k => coef 𝒱 Φ k.1 * coef 𝒱 Φ' k.2) =
    fac F 𝒱 x • dil N F x.n ((tf F 𝒱 true x.χ Φ).tmul (tf F 𝒱 false x.χ fun k => Φ' (cen N F x.η₂⁻¹ * k)))

variable (N) in
def den : Two N F → (Two N F → 𝔈.X) → ℂ_[p] :=
  Sum.elim (fun i x => F.coord true (F.emb (true, i.1)) (x ∘ .inl) i.2.1 i.2.2)
    fun i x => F.coord false (F.emb (false, i.1)) (x ∘ .inr) i.2.1 i.2.2

def pt₂ (k : Mat K N × Mat K N) : Two N F → 𝔈.X := Sum.elim (F.pt true k.1) (F.pt false k.2)

def entry (u v : Emb p K → 𝒱.d) (σ : Emb p K) : MvPolynomial (Fin N × Fin N) ℂ_[p] :=
  (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)

def pol₂ (Ψ : Mat K N × Mat K N → ℂ_[p]) (f f' : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (k : Emb p K → ℤ) :
    M p (Two N F) :=
  (𝔈.disc (Two N F)).dfrac (den N F) (pt₂ F) Ψ (fun x => F.num true f k (x ∘ .inl) * F.num false f' k (x ∘ .inr))
    (MvPolynomial.rename .inl (F.weightDetPolynomial true f k) * MvPolynomial.rename .inr (F.weightDetPolynomial false f' k))

structure IsGood (f : GG K N → ℂ_[p]) : Prop where
  mem : f ∈ coef₂ K 𝒱
  supp : support f ⊆ cpt K N ×ˢ cpt K N
  int : ∀ k, f k ∈ W2 p
  inv : ∀ z k k', f (cen N F z * k, k') = f (k, cen N F z * k')

structure Interp [IsLocalRing (Z2 p)] {G α : Type} [CommGroup G] [TopologicalSpace G] {E : Edge p G} (S : Site K E)
    (v : Pt K → α → ℂ_[p]) (A : α → E.𝔸 (Z2 p)) : Prop where
  null : ∃ c, Bdry.Null c A
  val : ∀ᶠ y in S.far 𝔈 ℂ_[p], Pos F 𝒱 y.1 → ∀ a, E.val inc (A a) y.2 = v y.1 a

variable (N) in
structure Frame where
  o : F.Idx N
  ω : Q2 p
  B : F.Idx N → Mat K N
  B_o : B o = 1
  small : ∀ i ≠ o, ∀ r c, ‖B i r c‖ ≤ (p : ℝ)⁻¹ ^ 2
  co : Mat K N ≃ₗ[ℚ_[p]] F.Idx N → Q2 p
  sum_co : ∀ k, ∑ i, IntermediateField.inclusion F.le (co k i) • B i = k
  tr : Mat K N →ₗ[ℚ_[p]] Q2 p
  e2_tr : ∀ s k, e2 s (tr k) = ∑ i, embIn ℂ_[p] (F.emb (s, i)) k.trace
  dual : F.Idx N → Mat K N
  tr_dual : ∀ l k, tr (dual l * k) = co k l
  isThin : IsThin ω o fun l => .of fun i j => co (B i * B j) l

namespace Frame
variable {F} (𝔉 : Frame N F) (j : ℕ)

abbrev γ (l : F.Idx N) : Matrix (F.Idx N) (F.Idx N) (Q2 p) := .of fun i j => 𝔉.co (𝔉.B i * 𝔉.B j) l

def E (κ : Mat K N) : (Two N F → 𝔈.X) → ℂ_[p] := weil 𝔈 (.of fun i j => 𝔉.tr (κ * (𝔉.B i * 𝔉.B j)))

def b₀ : Two N F → Mat K N := Sum.elim 𝔉.dual fun l => IntermediateField.inclusion F.le 𝔉.ω • 𝔉.dual l

def b (i : Two N F) : Mat K N := (p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i

def g : (Two N F → 𝔈.X) → ℂ_[p] := 𝔉.E (-((p : ℚ_[p]) ^ (2 * j))⁻¹ • 1) * ∏ i, WeilPairingCoordinate 𝔈 𝔉.ω 𝔉.γ i

end Frame

def lattice {I : Type} [Fintype I] (b : I → Mat K N) : Set (Mat K N) := Set.range fun k : I → ℤ_[p] => ∑ i, (k i : ℚ_[p]) • b i

variable {F} in
def Frame.U (𝔉 : Frame N F) (j : ℕ) : Set (GG K N) :=
  {k | (∀ l, ‖𝔉.co k.1.1 l‖ ≤ 1) ∧ (∀ l, ‖𝔉.co k.2.1 l‖ ≤ 1) ∧ k.1.1 * k.2.1 - 1 ∈ lattice (𝔉.b j)}

def prodFn (U : Set (GG K N)) (C : 𝒱.End K ℂ_[p]) : GG K N → ℂ_[p] := U.indicator fun k => coef 𝒱 (fun _ => C) (k.1 * k.2)

def katz {I : Type} [Fintype I] (b : I → Mat K N) (χ : Kˣ →ₜ* ℂ_[p]ˣ) (C : 𝒱.End K ℂ_[p]) (k : I →₀ ℕ) : ℂ_[p] :=
  ext0 (fun g : GL (Fin N) K => (C * 𝒱.loc (χ * algHom fun _ => -(N : ℤ)) g).trace) (latPt b k)

end ArtinSoluble.L.Vec
