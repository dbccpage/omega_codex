import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.Defs

open Filter Matrix Function NumberField
open GaussianFoundations.Lie (IsLie IsSimple Exp)
open GaussianFoundations.Ideles (Class Place primeClass archIdele)
open SteinbergRankThree (classNorm primeUnder)
open ModelCorollaries.Statement (Rep)
open Subgroup (zpowers center)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace GeneralLinearForms.Unique

section
variable {G G' : Cpt} {A : Subgroup G} [A.Normal]
abbrev CircleCharacters (A : Subgroup G) := A →* Circle
def act (g : G) (χ : CircleCharacters A) : CircleCharacters A := χ.comp (MulAut.conjNormal g⁻¹).toMonoidHom
def trc (U : Subgroup G) (θ : CircleCharacters A → CircleCharacters A) (y : CircleCharacters A) : CircleCharacters A := ∏ᶠ x : G ⧸ U, act x.out (θ (act x.out⁻¹ y))
def ann (X : Subgroup (CircleCharacters A)) : Subgroup G := (⨅ χ ∈ X, MonoidHom.ker χ).map A.subtype
def Stable (Y : Subgroup (CircleCharacters A)) : Prop := ∀ g, ∀ y ∈ Y, act g y ∈ Y
def Realised (H : Subgroup G) (χ : CircleCharacters A) : Prop :=
  ∃ (d : ℕ) (ρ : Rep H d), IrrOn {h : H | h.1 ∈ G0 G} ρ ∧ ∀ (a : A) (h : H), h.1 = a.1 → (ρ h).1 = (χ a : ℂ) • 1
def Piece (Y : Subgroup (CircleCharacters A)) (U : Subgroup G) (θ : CircleCharacters A → CircleCharacters A) : Prop :=
  ∃ (U₀ : Subgroup G) (u : G), IsOpen (U₀ : Set G) ∧ Normalises u U₀ ∧ U = zpowers u ⊔ U₀ ∧ ∀ y ∈ Y, θ y ∈ Y ∧ (∀ y' ∈ Y, θ (y * y') = θ y * θ y') ∧
    (∀ g ∈ U, θ (act g y) = act g (θ y)) ∧ (∀ g ∈ U₀, act g (θ y) = θ y) ∧ ∀ H, U₀ ≤ H → H ≤ U → (∀ g ∈ H, act g (θ y) = θ y) → Realised H (θ y)
def Good (X : Subgroup (CircleCharacters A)) : Prop := IsClosed (A : Set G) ∧ A ≤ IdentityComponentCentre₂ G ∧ (∀ χ ∈ X, Continuous χ) ∧ ∀ s : Finset (CircleCharacters A), (∀ χ ∈ s, χ ∈ X) → ∃ Y ≤ X, (∀ χ ∈ s, χ ∈ Y) ∧ Stable Y ∧
  ∃ (n : ℕ) (U : Fin n → Subgroup G) (θ : Fin n → CircleCharacters A → CircleCharacters A), (∀ k, Piece Y (U k) (θ k)) ∧ ∀ y ∈ Y, ∏ k, trc (U k) (θ k) y = y

variable (S : G → G' → Prop) (Φ Q : Subgroup (G × G'))
def Sig (p : G × G') : Prop := Normalises p Φ ∧ Inside (zpowers p ⊔ Φ) S
def Upto (A : Subgroup G) : Prop := A.Normal ∧ IsClosed (A : Set G) ∧ A ≤ IdentityComponentCentre₂ G ∧ Φ ≤ Q ∧ (∀ a ∈ A, (a, 1) ∈ Q) ∧ (∀ g, ∃ g', (g, g') ∈ Q) ∧ ∀ p ∈ Q, ∃ a ∈ A, Sig S Φ ((a, 1) * p)
def Splits (Y : Subgroup (CircleCharacters A)) (U : Subgroup G) (θ : CircleCharacters A → CircleCharacters A) : Prop := ∃ F : G × G' → CircleCharacters A → Circle, ∀ p ∈ Q, p.1 ∈ U → ∀ y ∈ Y,
  (∀ y' ∈ Y, F p (y * y') = F p y * F p y') ∧ (∀ q ∈ Q, q.1 ∈ U → F (p * q) y = F p y * F q (act p.1⁻¹ y)) ∧
  (∀ a : A, p = (a.1, 1) → F p y = θ y a) ∧ (Sig S Φ p → act p.1 y = y → F p y = 1)
end

def ForAligned (P : ∀ G G' : Cpt, (G → G' → Prop) → Subgroup (G × G') → Prop) : Prop := ForStrong fun G G' _ γ γ' S => ∀ Φ, Aligned γ γ' S Φ → P G G' S Φ
def Types (G : Cpt) : Prop := ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ (V : Subgroup G) (_ : V.Normal) (c : G) (m : CircleCharacters V → ℤ), V ≤ H ∧ IsOpen (V : Set G) ∧ c ^ 2 ∈ V ∧
  (∀ χ ψ : CircleCharacters V, Continuous χ → Continuous ψ → m (χ * ψ) = m χ + m ψ ∧ m (act c χ) = -m χ) ∧
  (∀ (χ : CircleCharacters V) (n : ℕ), Continuous χ → 0 < n → (∀ g, m (act g χ) = 0) → ∃ ψ : CircleCharacters V, Continuous ψ ∧ IsOfFinOrder (ψ ^ n / χ)) ∧
  ∃ η : CircleCharacters V, Continuous η ∧ m η = 1 ∧ ∀ g ∉ zpowers c ⊔ V, m (act g η) = 0
def Hilbert (G : Cpt) : Prop := ∀ (V : Subgroup G) (g : G) (p : ℕ) (η : V →ₜ* Circle), IsOpen (V : Set G) → Normalises g V → g ∉ V → p.Prime → g ^ p ∈ V →
  (∀ v x : V, x.1 = (g * v) ^ p → η x = 1) → ∃ ψ : V →ₜ* Circle, ∀ v x : V, x.1 = g⁻¹ * v * g → η v = ψ x / ψ v
def Perfect (K : Cpt) : Prop := ConnectedSpace K ∧ Der K = ⊤
def HasCen {K : Cpt} {d : ℕ} (ρ : Rep K d) (χ : CircleCharacters (center K)) : Prop := IrrOn Set.univ ρ ∧ ∀ z : center K, (ρ z).1 = (χ z : ℂ) • 1

def St_dual : Prop := ∀ (A : Cpt) (Y : Subgroup (A →* Circle)), (∀ y ∈ Y, Continuous y) → (∀ t : Y →* Circle, ∃ a, ∀ y : Y, t y = y.1 a) ∧
  ((∀ a, (∀ y ∈ Y, y a = 1) → a = 1) → ∀ χ : A →* Circle, Continuous χ → χ ∈ Y)
def St_centre : Prop := (∀ (K H : Cpt) [ConnectedSpace K] (f : K →ₜ* H), Surjective f → f '' center K = center H) ∧ ∀ G : Cpt,
  (IdentityComponentCentre₂ G).Normal ∧ (Der G).Normal ∧ (CentralIsogenyKernel G).Normal ∧ IdentityComponentCentre₂ G ⊔ Der G = G0 G ∧ IsConnected (Der G : Set G) ∧ ⁅Der G, Der G⁆.topologicalClosure = Der G ∧
  (∀ (N : Subgroup G) (d : ℕ) (ρ : Rep N d), ∃ (e : ℕ) (π : Rep G e), IsOpen ((G0 G ⊔ componentMapKernel π : Subgroup G) : Set G) ∧ ∀ x : N, π x = 1 → ρ x = 1) ∧
  ∀ χ : G0 G →ₜ* Circle, ∃ (V : Subgroup G) (ψ : V →ₜ* Circle), IsOpenNormal V ∧ ∀ (x : G0 G) (v : V), v.1 = x.1 → ψ v = χ x
def St_s : Prop := ForAligned fun G G' S Φ => (∃ Q, Upto S Φ Q (IdentityComponentCentre₂ G)) ∧ ∀ Q A, Upto S Φ Q A → (∀ p, ∀ q ∈ Q, Sig S Φ p → Sig S Φ (q * p * q⁻¹)) ∧
  ∀ (H : Subgroup G) (χ : CircleCharacters A), IsOpen (H : Set G) → Realised H χ →
    ∃ s : ↥(Q ⊓ H.prod ⊤) →* Circle, ∀ p, (∀ a : A, p.1 = (a.1, 1) → s p = χ a) ∧ (Sig S Φ p.1 → s p = 1)
def St_piece : Prop := ForAligned fun G _ S Φ => ∀ Q (A : Subgroup G) [A.Normal] (Y : Subgroup (CircleCharacters A)) U θ, Upto S Φ Q A → Stable Y → Piece Y U θ → Splits S Φ Q Y U θ
def St_cor : Prop := ForAligned fun G _ S Φ => ∀ Q (A U : Subgroup G) [A.Normal] (Y : Subgroup (CircleCharacters A)) θ, Upto S Φ Q A → Stable Y → IsOpen (U : Set G) →
  Splits S Φ Q Y U θ → Splits S Φ Q Y ⊤ (trc U θ)
def St_cut : Prop := ForAligned fun G _ S Φ => ∀ Q (A : Subgroup G) [A.Normal] (X : Subgroup (CircleCharacters A)), Upto S Φ Q A → Good X → ∃ Q', Upto S Φ Q' (ann X)
def St_iso : Prop := ForAligned fun G G' S Φ => (∀ p ∈ Φ, p.1 ∈ CentralIsogenyKernel G ↔ p.2 ∈ CentralIsogenyKernel G') ∧ ∀ Q [(CentralIsogenyKernel G).Normal] [(CentralIsogenyKernel G').Normal], Upto S Φ Q (CentralIsogenyKernel G) →
  ∃ e : G ⧸ CentralIsogenyKernel G ≃ₜ* G' ⧸ CentralIsogenyKernel G', ∀ g, ∃ g', S g g' ∧ e (QuotientGroup.mk g) = QuotientGroup.mk g'
def LocallyTrivialCocycleTrivial : Prop := ∀ (G : Cpt) (A : Subgroup G) [A.Normal] (X : Subgroup (CircleCharacters A)) (z : G → A), Good X → (∀ g h, ∀ χ ∈ X, χ (z (g * h)) = χ (z g) * act g⁻¹ χ (z h)) →
  (∀ g, ∀ x ∈ G0 G, ∃ y ∈ G0 G, z g * (g * x) * (y * (g * x) * y⁻¹)⁻¹ ∈ ann X) → ∃ b ∈ A, ∀ g, b * (z g * g) * b⁻¹ * g⁻¹ ∈ ann X
def St_abel : Prop := ∀ (G : Cpt) [(IdentityComponentCentre₂ G).Normal], Types G → ∃ X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G)), Good X ∧ ann X = IdentityComponentCentre₂ G ⊓ Der G
def St_chamber : Prop := ForPin fun K _ r j _ P => Perfect K → Submodule.span ℝ (Set.range P.a) = ⊤ ∧ ∀ b : K ≃ₜ* K, ∃ (y : K) (β : RealCoordinateSpace₂ r ≃ₗ[ℝ] RealCoordinateSpace₂ r) (σ : Equiv.Perm (Fin P.l)),
  (∀ Z, y * b (Exp (j Z)) * y⁻¹ = Exp (j (β Z))) ∧ (∀ i Z, P.a (σ i) (β Z) = P.a i Z) ∧ ∀ i k, P.a (σ k) (P.h (σ i)) = 0 ↔ P.a k (P.h i) = 0
def St_tree : Prop := ∀ (l : ℕ) (D : SimpleGraph (Fin l)), D.Connected →
  (∀ x : Fin l → ℝ, (∀ i, 0 < x i) → ∑ i, ∑ k, (if D.Adj i k then x i * x k else 0) < 2 * ∑ i, x i ^ 2) → Nat.card (D ≃g D) ∣ 6
def St_six : Prop := ∀ (K : Cpt) [IsLie K] [ConnectedSpace K] (B : Subgroup (MulAut K)), IsSimple K → (∀ b ∈ B, Continuous b) → (MulAut.conj : K →* MulAut K).range.relIndex B ∣ 6
def St_cartan : Prop := ForPin fun K _ r j _ P => ConnectedSpace K →
  let Tp (μ : RealWeightSpace r) (χ : CircleCharacters (center K)) := ∃ (d : ℕ) (ρ : Rep K d) (v : Fin d → ℂ), HasCen ρ χ ∧ High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v
  Tp 0 1 ∧ (∀ μ χ ν ψ, Tp μ χ → Tp ν ψ → Tp (μ + ν) (χ * ψ)) ∧ (∀ μ χ i, Tp μ χ → 0 ≤ μ (P.h i) ∧ (0 < μ (P.h i) → Tp (μ + μ - P.a i) (χ * χ))) ∧
  ∀ (d e : ℕ) (ρ : Rep K d) (π : Rep K e) μ v w, IrrOn Set.univ ρ → IrrOn Set.univ π → High (HermitianGenerator ρ ∘ j) (P.e ρ) μ v → High (HermitianGenerator π ∘ j) (P.e π) μ w → tr ρ = tr π
def St_stable : Prop := ∀ (K : Cpt) [IsLie K] (χ : CircleCharacters (center K)), Perfect K → Continuous χ → ∃ (d : ℕ) (ρ : Rep K d), HasCen ρ χ ∧
  ∀ b : K ≃ₜ* K, (∀ z z' : center K, z'.1 = b z → χ z' = χ z) → tr ρ ∘ b = tr ρ
def St_tate : Prop := ∀ (G C : Cpt) (f : C →ₜ* G) (i : Circle →ₜ* C), Hilbert G → IsOpen (Set.range f) → componentMapKernel f = i.toMonoidHom.range → componentMapKernel f ≤ center C →
  (∀ z, i z ∈ Der C → z = 1) → ∃ ξ : C →ₜ* Circle, ∀ z, ξ (i z) = z
def St_real : Prop := ∀ (G : Cpt) [(IdentityComponentCentre₂ G ⊓ Der G).Normal] (H : Subgroup G) (χ : CircleCharacters (IdentityComponentCentre₂ G ⊓ Der G)), Hilbert G → IsOpen (H : Set G) → Continuous χ → (∀ g ∈ H, act g χ = χ) → Realised H χ
def St_factor : Prop := ∀ (G : Cpt), ∀ m ∈ Mx G,
  (∀ s : Finset (Subgroup G), (∀ n ∈ s, n ∈ Mx G ∧ n ≠ m) → ∀ z ∈ IdentityComponentCentre₂ G ⊓ Der G, ∃ z₁ ∈ IdentityComponentCentre₂ G ⊓ Der G, z₁⁻¹ * z ∈ ⁅Der G, m⁆.topologicalClosure ∧ ∀ n ∈ s, z₁ ∈ ⁅Der G, n⁆.topologicalClosure) ∧
  ∃ U₀ U : Subgroup G, (∀ g, g ∈ U ↔ Normalises g m) ∧ IsOpen (U₀ : Set G) ∧ U₀ ≤ U ∧ (∀ g ∈ U, Normalises g U₀) ∧ U₀.relIndex U ∣ 6 ∧ ⁅U₀, IdentityComponentCentre₂ G ⊓ Der G⁆ ≤ ⁅Der G, m⁆.topologicalClosure
def St_flat : Prop := ∀ (G : Cpt) [(IdentityComponentCentre₂ G ⊓ Der G).Normal], Hilbert G → ∃ X : Subgroup (CircleCharacters (IdentityComponentCentre₂ G ⊓ Der G)), Good X ∧ ann X = CentralIsogenyKernel G
def St_lifts : Prop := ∀ G : Cpt, Lifts G → CentralIsogenyKernel G = ⊥
def St_isog : Prop := ∀ (ι : Type) (G G' Γ : Cpt) (F : ι → G → Prop) (F' : ι → G' → Prop) (γ : G →ₜ* Γ) (γ' : G' →ₜ* Γ), Generic Γ → Alike F F' → Same F F' γ γ' →
  Types G → Hilbert G → Isogenous F F' γ γ'

section
variable (E : Type) [Field E] [NumberField E]
abbrev HCh := Class E →ₜ* Circle
variable {E}
def mv (δ : Gal(E/ℚ)) (χ : HCh E) : HCh E := χ.comp (classNorm δ.toRingEquiv.toRingHom)
def back (δ : Gal(E/ℚ)) (w : Place E) : Place E := primeUnder δ.toRingEquiv.toRingHom w
end
def ChevalleySUnitCongruence : Prop := ∀ (E : Type) [Field E] [NumberField E] (n : ℕ), 0 < n → ∃ N : ℕ, 0 < N ∧ ∀ u : (𝓞 E)ˣ, (N : 𝓞 E) ∣ u.1 - 1 → ∃ v, u = v ^ n
def St_crit : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ χ : HCh E, (∀ x : (mixedEmbedding.mixedSpace E)ˣ, χ (archIdele x : Class E) = 1) → IsOfFinOrder χ) ∧ ∀ f : (mixedEmbedding.mixedSpace E)ˣ →ₜ* Circle,
  (∃ χ : HCh E, ∀ x : (mixedEmbedding.mixedSpace E)ˣ, χ (archIdele x : Class E) = f x) ↔ ∃ n : ℕ, 0 < n ∧ ∀ (u : (𝓞 E)ˣ) x, x.1 = mixedEmbedding E (u.1 : E) → f x ^ n = 1
def St_weil : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E], ∃ (c : Gal(E/ℚ)) (m : HCh E → ℤ), c ^ 2 = 1 ∧
  (∀ χ ψ, m (χ * ψ) = m χ + m ψ ∧ m (mv c χ) = -m χ) ∧ (∀ χ (n : ℕ), 0 < n → (∀ δ, m (mv δ χ) = 0) → ∃ ψ, IsOfFinOrder (ψ ^ n / χ)) ∧ ∃ η, m η = 1 ∧ ∀ δ ∉ zpowers c, m (mv δ η) = 0
def HeckeCharacterHilbertNinety : Prop := ∀ (E : Type) [Field E] [NumberField E] (δ : Gal(E/ℚ)) (χ : HCh E), (orderOf δ).Prime → ∏ k ∈ Finset.range (orderOf δ), mv (δ ^ k) χ = 1 →
  (∀ᶠ w in cofinite, back δ w = w → χ (primeClass w) = 1) → ∃ ψ, χ = mv δ ψ / ψ
def HeckeCharacterArtinEquiv : Prop := ∀ (M : Model) (E : Type) [Field E] [NumberField E] (Λ : LanglandsGroupTheory.Labels M.N E), ModelCorollaries.Statement.Claims E → ∃ art : HCh E ≃* (Λ.group →ₜ* Circle),
  ∀ χ η, art χ = η ↔ ∀ᶠ w in cofinite, ∀ u, Λ.IsFrob w u → η u = χ (primeClass w)
def St_moves : Prop := ∀ (M : Model) (E : Type) [Field E] [NumberField E] (Λ : LanglandsGroupTheory.Labels M.N E) (N : Subgroup M.Z), (∀ g, g ∈ N ↔ Normalises g Λ.group) →
  Λ.group.relIndex N = Nat.card Gal(E/ℚ) → ∃ δ : N →* Gal(E/ℚ), Surjective δ ∧ ∀ g : N, (δ g = 1 ↔ g.1 ∈ Λ.group) ∧ ∀ᶠ w in cofinite, ∀ u, Λ.IsFrob w u →
    (∀ u' : Λ.group, u'.1 = g.1⁻¹ * u * g → Λ.IsFrob (back (δ g) w) u') ∧
    (back (δ g) w = w → u.1 ∈ Subgroup.closure (Set.range fun v : Λ.group => (g.1 * v) ^ orderOf (δ g)))
def St_feed : Prop := (∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E) → ∀ M : Model, Types { G := M.Z.ker } ∧ Hilbert { G := M.Z.ker }

end GeneralLinearForms.Unique
