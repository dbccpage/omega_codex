import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.BigHeckeAlgebra
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Twist
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Identities
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter Polynomial
open PadicHodge (Qp)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {C : Type} [NormedField C] [NormedAlgebra (Qp p) C]

variable (C) in
theorem exists_lsum : ∃ f : (ℕ → C) →ₗ[C] C, ∀ a, Summable a → f a = ∑' i, a i := by
  let M : Submodule C (ℕ → C) := ⟨⟨⟨{a | Summable a}, Summable.add⟩, summable_zero⟩, fun c _ h => Summable.const_smul c h⟩
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (p := M)
    (⟨⟨fun a => ∑' i, a.1 i, fun a b => Summable.tsum_add a.2 b.2⟩, fun c a => tsum_mul_left⟩ : M →ₗ[C] C)
  exact ⟨f, fun a h => LinearMap.congr_fun hf ⟨a, h⟩⟩

def lsum : (ℕ → C) →ₗ[C] C := (exists_lsum C).choose

theorem lsum_eq {a : ℕ → C} (h : Summable a) : lsum a = ∑' i, a i := (exists_lsum C).choose_spec a h

def frob (K : LimitField p) (w : Place p) : K.toSubgroup := Classical.epsilon fun φ => w.IsFrob K φ.1

def Sys.IsGalois {K : LimitField p} {B R ν : Type} [CommRing B] [Algebra (Qp p) B] [CommRing R] [IsLocalRing R]
    [Algebra ℤ_[p] R] [Fintype ν] [DecidableEq ν] (θ : Sys K B) (S : Set (Place p)) (Ln : Set (Marked p))
    (U : MatRep K.toSubgroup ν R) (j : R →+* B) (u : B) : Prop :=
  ∃ Δ : Finset (Marked p) → R, ∀ J : Finset (Marked p), ↑J ⊆ Ln → New K S J →
    (∀ T, IsLevel K T → S ⊆ T → New K T J → HasChart K T J → θ.raw T J = θ.eul (T \ S) * (∏ q ∈ J, θ.cof q) * u * j (Δ J)) ∧
    ∀ M ℓ e, IsLineMat 1 M ℓ 0 0 → M *ᵥ e = e → ℓ ⬝ᵥ e = 1 →
      (∃ k, Corank U (U.tate ℤ_[p]) {q ∈ Ln | U (inK _ q.φ) = M} ℓ e Δ J k) ∧
        Adjugate U (U.tate ℤ_[p]) {q ∈ Ln | U (inK _ q.φ) = M} ℓ e Δ J

namespace Fields.TotallyRealLayer
variable (L : D.TotallyRealLayer) (V : MatRep L.G (ZMod p) (Qp p)) (S : Set (Place p))

def flipCocycles (τ : ZMod D.f) (T : Set (Place p)) : Set (L.G → ZMod p → Qp p) :=
  {h | h ∈ V.selmerCocyclesTrivialOn ℤ_[p] T (S \ (D.E.P ∪ (D.g₀ • D.w).prime D.𝔨)) ∧ ∀ g ∈ D.𝔨,
    P.KerExpStar (L.H g) (P.ofMatrix (V ∘ L.loc g)) (P.idem p D.f τ) (h ∘ L.loc g) ∧
    P.ImExp (L.H (g * D.g₀)) (P.ofMatrix (V ∘ L.loc (g * D.g₀))) (P.idem p D.f τ) (h ∘ L.loc (g * D.g₀))}

structure Regular : Prop where
  atP : ∀ g ∈ D.E.E, P.Generic (L.H g) (P.ofMatrix (V ∘ L.loc g))
  atPbar : ∀ g ∉ D.E.E, ¬ P.HasBePeriod (L.H g) (P.ofMatrix (V ∘ L.loc g))
  tame : ∀ w ∈ S \ pPlaces p, localInv V.lin w = ⊥

def OnTame {X : Type} [TopologicalSpace X] (F : L.G → X) : Prop :=
  Continuous F ∧ ∀ a b, (∀ l ∈ Tame L.K S, l a = l b) → F a = F b

structure IsCyc (η : L.G →* (Qp p)ˣ) : Prop extends L.IsReal η where
  cyc : ∀ g : L.G, eps p g = 1 → η g = 1

end Fields.TotallyRealLayer

variable (Y C) in
structure Zeta where
  bd : P.Boundary p C
  τ₀ : ZMod D.f
  e : D.TotallyRealLayer → ℕ → Y.𝕋
  e_null : ∀ L (n : ℕ), ∀ᶠ i in atTop, e L i ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ n
  H : D.TotallyRealLayer → Place p → Y.𝕋[X]
  θ : ∀ L : D.TotallyRealLayer, ZMod D.f → Set (Place p) → ℕ → (L.G → Qp p) →ₗ[Qp p] C
  θB : ∀ L : D.TotallyRealLayer, (L.G → ℤ_[p]) → Set (Place p) → ℕ → (L.G → Qp p) →ₗ[Qp p] bd.F
  z : D.TotallyRealLayer → ℕ → Y.𝕋ˣ
  b : ∀ L : D.TotallyRealLayer, ℕ → L.G
  const : ∀ L : D.TotallyRealLayer, (L.G →* (Qp p)ˣ) → ℕ → Cˣ
  e₀ : ℕ

namespace Zeta
variable (Z : Zeta Y C) (L : D.TotallyRealLayer) (τ : ZMod D.f)

def val (y : Y.𝕋 → Qp p) (χ : L.G →* (Qp p)ˣ) (S : Set (Place p)) : (L.G → Qp p) →ₗ[Qp p] C :=
  (lsum.restrictScalars (Qp p)) ∘ₗ (LinearMap.pi fun i => y (Z.e L i) • Z.θ L τ S i) ∘ₗ
    LinearMap.mulLeft (Qp p) fun g => (χ g : Qp p)

def euler {R : Type} [CommRing R] (x : Y.𝕋 →+* R) (χ : L.G → R) (w : Place p) : R[X] :=
  ((Z.H L w).map x).comp (Polynomial.C (χ (frob L.K w)) * X)

def sys (x : Y.Pt) (χ : L.G →* (Qp p)ˣ) : Sys L.K C :=
  ⟨Z.val L τ x χ, Z.euler L ((algebraMap (Qp p) C).comp x.toRingHom) fun g => algebraMap (Qp p) C (χ g)⟩

def jet (J : Y.Jet) (χ : L.G →* (Qp p)ˣ) : Sys L.K (J.A ⊗[Qp p] C) :=
  ⟨fun S => ∑ i, TensorProduct.mk _ _ _ (Module.finBasis (Qp p) J.A i) ∘ₗ
      Z.val L τ (fun a => (Module.finBasis (Qp p) J.A).repr (J.x a) i) χ S,
    Z.euler L (Algebra.TensorProduct.includeLeftRingHom.comp J.x) fun g => algebraMap (Qp p) _ (χ g)⟩

def n (t : Idx) : ℕ := (Y.τ₁ - Z.τ₀).val + D.f * t.2.2

def scale (t : Idx) : C := (p : C) ^ (Z.n t * (Z.e₀ * L.K.toSubgroup.relIndex D.K))

variable {L} (𝒯 : Torus Y L) (s : Seq Y) (η : L.G →* (Qp p)ˣ)

def crit (t : Idx) : P.Chars p (Fin 𝒯.k) := 𝒯.θ Z.bd.toRoots (Z.n t) * (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1)

def flat : Sys L.K (Lim C) :=
  ⟨fun S => (Lim.mkₐ p).toLinearMap ∘ₗ LinearMap.pi fun t => Z.scale L t • Z.val L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η) S,
    Z.euler L ((Val p C).subtype.comp (s.val C)) (limChar C fun t => 𝒯.twist (Z.crit 𝒯 t) * η)⟩

def U : MatRep L.G (ZMod p) (Val p C) := (Y.rep L (s.val C)).twist (valChar C fun t => 𝒯.twist (Z.crit 𝒯 t) * η)

def IsBd (f : 𝒯.Λ →+* Val p C) : Prop := ∃ g : Idx → 𝒯.Λ →+* Qp p,
  (∀ t, 𝒯.IsPoint (g t) (s.x t.1).toRingHom fun a => Z.crit 𝒯 t a) ∧ ∀ r, (f r : Lim C) = Lim.of C (g · r)

end Zeta

variable (Y) in
structure Formal {B : Type} [CommRing B] [Algebra (Qp p) B] (τ : ZMod D.f) (θ : ∀ L : D.TotallyRealLayer, (L.G →* (Qp p)ˣ) → Sys L.K B) :
    Prop where
  norm : ∀ L (𝒯 : Torus Y L), ∀ ξ ∈ 𝒯.X τ, ∀ η, L.IsReal η → (θ L (𝒯.twist ξ * η)).NormRel (𝒯.S ∪ L.ram η)
  artin : ∀ L (𝒯 : Torus Y L), ∀ ξ ∈ 𝒯.X τ, ∀ L' (h : L.Abelian L'), IsStep L.F L'.F ∨ UnramOutside L.K L'.K (pPlaces p) →
    ∀ T, IsLevel L.K T → 𝒯.S ⊆ T → ∀ l ∈ Tame L.K T,
      (θ L' ((𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1)))).arc T (l ∘ Subgroup.inclusion (L.K_mono h.1)) =
        ∏ᶠ η ∈ L.chars L', (θ L (𝒯.twist ξ * η)).arc (T ∪ L.ram η) l
  invariant : ∀ L (𝒯 : Torus Y L), ∀ ξ ∈ 𝒯.X τ, ∀ L' (h : L.Abelian L') T, IsLevel L.K T → 𝒯.S ⊆ T →
    ∀ γ ∈ L.K, ∀ c : L'.G → L'.G, (∀ g, (c g : 𝔾 p) = γ * g * γ⁻¹) → ∀ F ∈ Fn (Tame L'.K T),
      (θ L' ((𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1)))).m T (F ∘ c) =
        (θ L' ((𝒯.twist ξ).comp (Subgroup.inclusion (L.K_mono h.1)))).m T F

structure Imports (Z : Zeta Y C) : Prop where
  H_eq : ∀ L : D.TotallyRealLayer, ∀ w ∉ D.R, D.Good w → w.IsDeep L.K → ∀ φ : L.G, w.IsFrob L.K φ →
    (Z.H L w).map (algebraMap _ Y.Loc) = (Y.ρ.res L.le φ).charpolyRev
  hol : ∀ L (𝒯 : Torus Y L) τ η, L.IsReal η → ∀ T, IsLevel L.K T → 𝒯.S ∪ L.ram η ⊆ T → ∀ r : ℝ, 0 < r → r < 1 →
    ∃ M : ℝ, ∀ i (F : L.G → Qp p), L.OnTame T F → (∀ g, ‖F g‖ ≤ 1) → ∃ a : MvPowerSeries (Fin 𝒯.k) C, P.ConvOn r a ∧
      (∀ n, ‖a.coeff n‖ * r ^ n.degree ≤ M) ∧ ∀ ξ ∈ 𝒯.X τ, (∀ j, ‖P.coord ξ j‖ ≤ r) →
        Z.θ L τ T i (fun g => (𝒯.twist ξ * η) g * F g) = P.ev a ξ
  point : ∀ τ x, Formal Y τ fun L => Z.sys L τ x
  jet : ∀ τ J, Formal Y τ fun L => Z.jet L τ J
  bound : ∀ L (𝒯 : Torus Y L) T, IsLevel L.K T → 𝒯.S ⊆ T → ∀ i (F : L.G → Qp p), Continuous F →
    (∀ a b, (∀ l ∈ Homs L.K T, l a = l b) → F a = F b) → (∀ r : ℝ, (∀ g, ‖F g‖ ≤ r) → ‖Z.θB L (𝒯.l 𝒯.ell) T i F‖ ≤ r) ∧
      (F ∈ Set.range up → Z.θB L (𝒯.l 𝒯.ell) T i F ∈ Z.bd.O (Set.range fun a : Y.O => algebraMap (Qp p) C (algebraMap _ _ a)))
  value : ∀ L (𝒯 : Torus Y L) τ, ∀ ξ ∈ 𝒯.X τ, ∀ η, L.IsCyc η → ∃ n₀, ∀ T, IsLevel L.K T → 𝒯.S ⊆ T →
    Z.bd.Bounded n₀ {a | ∃ (i : ℕ) (F : L.G → ℤ_[p]), L.OnTame T F ∧ a = Z.θB L (𝒯.l 𝒯.ell) T i fun g => (𝒯.twist ξ * η) g * zq (F g)} ∧
    ∀ n ≥ n₀, Z.τ₀ + n = τ → ∀ F : L.G → ℤ_[p], L.OnTame T F → ∀ y : Y.𝕋 →ₗ[Y.O] Qp p,
      (∀ r > 0, ∃ m : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal Y.𝕋 ^ m, ‖y a‖ ≤ r) →
      ∀ χ, χ = 𝒯.twist (𝒯.θ Z.bd.toRoots n * ξ) * η →
      ∑' i, y (Z.e L i) • Z.bd.ι n (Z.θB L (𝒯.l 𝒯.ell) T i fun g => (𝒯.twist ξ * η) g * zq (F g)) =
        Z.const L (𝒯.twist ξ * η) n * (χ (Z.b L n) : Qp p) •
          Z.val L τ (fun a => y (Z.z L n * a)) χ T fun g => zq (F (Z.b L n * g))
  const_eq : ∀ (L : D.TotallyRealLayer) χ χ', (∀ w ∈ pPlaces p, ∀ g : L.G, ↑g ∈ w.D → (χ : L.G →* (Qp p)ˣ) g = (χ' : L.G →* (Qp p)ˣ) g) →
    Z.const L χ = Z.const L χ'
  KuriharaZerosAndRatios : ∀ L (𝒯 : Torus Y L) τ, ∀ ξ ∈ 𝒯.X τ, ∀ η, L.IsReal η → ∀ T, IsLevel L.K T → 𝒯.S ∪ L.ram η ⊆ T →
    ∀ V, V = (Y.rep L Y.x₀.toRingHom).twist (𝒯.twist ξ * η) → ∀ θ, θ = Z.sys L τ Y.x₀ (𝒯.twist ξ * η) → L.Regular V T →
    ∀ W : Finset (Marked p), ↑W ⊆ 𝒯.Lines → New L.K T W → HasChart L.K T W →
    ∀ ℓ : W → ZMod p → Qp p, (∀ q : W, IsLineMat 1 (V (inK _ q.1.φ)) (ℓ q) 0 0) →
    ∀ d : Finset W → C, (∀ J, d J = θ.raw T (J.image (↑)) / ∏ q ∈ J, θ.cof q) →
      (∀ J, d J ≠ 0 ↔ ∀ h ∈ L.flipCocycles V T τ (lev L.K T W), (∀ i, sf L.K Subtype.val ℓ h (Charts.sel J i) = 0) →
        h ∈ LinearMap.range (cobd V.lin)) ∧
      ∀ h : W → L.G → ZMod p → Qp p, (∀ j, h j ∈ L.flipCocycles V T τ (lev L.K T W)) → ∀ J J',
        (Matrix.of fun i j => sf L.K Subtype.val ℓ (h j) (Charts.sel J' i)).det • d J =
          (Matrix.of fun i j => sf L.K Subtype.val ℓ (h j) (Charts.sel J i)).det • d J'
  Cb : ∀ L (𝒯 : Torus Y L) (s : Seq Y) η, s.Monomial → L.IsCyc η →
    (Z.flat 𝒯 s η).IsGalois 𝒯.S 𝒯.Lines (Z.U 𝒯 s η) (Val p C).subtype 1
  GaloisNumberTheorem : ∀ L (𝒯 : Torus Y L) (s : Seq Y) (m : ℕ), 𝒯.Full → s.Generic → 0 < m → (∀ g ∈ L.K, (p : ℤ_[p]) ^ m ∣ eps p g - 1) →
    ∀ [Algebra 𝒯.Λ (Val p C)], Z.IsBd 𝒯 s (algebraMap _ _) →
    ∀ (ι : Type) [Fintype ι] [LinearOrder ι] (Q : ι ↪ Marked p), Y.Probes L (Finset.univ.map Q) →
    ∀ ℓ : ι → ZMod p → Val p C, (∀ i, IsLineMat 1 (Z.U 𝒯 s 1 (inK _ (Q i).φ)) (ℓ i) 0 0) →
    ∃ (sign : ι → ℤˣ) (d : Finset ι → Val p C),
      (∀ J, (Z.flat 𝒯 s 1).raw 𝒯.S (J.map Q) = (∏ i ∈ J, (Z.flat 𝒯 s 1).cof (Q i)) * d J) ∧
      T.HasThreeRoots (p ^ m) (p * L.K.toSubgroup.relIndex D.E.E) (p * L.K.toSubgroup.relIndex D.𝔨) sign
        (fun J => (Z.U 𝒯 s 1).galVec 𝒯.Λ 𝒯.S (𝒯.S \ D.E.P) Q ℓ (Charts.sel J))
        (fun J => (Z.U 𝒯 s 1).galVec 𝒯.Λ 𝒯.S (𝒯.S \ D.E.star.P) Q ℓ (Charts.sel J)) d
  P82 : P.P8_2 p
  P83 : P.P8_3 p
  P92 : P.P9_2 p
  big : Nonempty (Big Y Z.bd)

end ArtinSoluble.D
