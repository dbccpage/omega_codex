import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.StatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part01.StatementsPart03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis Cor Ac)
section
variable {p : ℕ} [Fact p.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap p Ω κ) (U : ValuationSubring F) (x w : F)
def IsTailCondition : Prop := LiesOverGaussPoint₂ b x U ∧ w ∈ U ∧ U.valuation (w ^ p - w - x ^ 2) < 1 ∧ ∀ y ∈ U, ∀ A, A = Subring.closure ({x, w} ∪ algebraMap Ω F '' b.O) → ∃ c ∈ A, ∃ c' ∈ A, U.valuation c = 1 ∧ U.valuation (y * c - c') < 1
def ActsOnTailReduction (s : ConstantPreservingAut₃ Ω F) (α : Ω) (a n : ℕ) : Prop := (∀ y, s.σ y ∈ U ↔ y ∈ U) ∧ U.valuation (s.σ x - α • x) < 1 ∧ U.valuation (s.σ w - a * w - n) < 1
variable {l r : ℕ} [Fact l.Prime] (T : PicardTorsionBasis l Ω F) (s : ConstantPreservingAut₃ Ω F) (A : Fin r → Fin r → Pic Ω F →+ Pic Ω F) (N : ℕ)
def op : End ℚ_[l] (Fin r → Fin T.w → ℚ_[l]) := (N : ℚ_[l])⁻¹ • LinearMap.pi fun i => ∑ j, ms T s ∘ₗ mq T (A i j) ∘ₗ LinearMap.proj j
variable {G : Type} [Group G] (I : Set G) (o : G → End ℚ_[l] (Fin r → Fin T.w → ℚ_[l])) (wt : Fin r → ℕ) (n : ℕ) (Λ : Submodule ℤ_[l] (Fin r → Fin T.w → ℚ_[l])) (B : LinearMap.BilinForm ℤ_[l] Λ) (ρ : G → (End ℤ_[l] Λ)ˣ)
def LatticeWithFormAndAction : Prop := Λ.FG ∧ Submodule.span ℚ_[l] (Λ : Set (Fin r → Fin T.w → ℚ_[l])) = (o 1).range ∧ finrank ℚ_[l] (o 1).range = n ∧ (∃ ζ β, ∃ c ≠ (0 : ℚ_[l]), RootsOfUnityCondition l ζ ∧ BilinearFormAtAllLevels ζ T β ∧ ∀ v v', B v v' = c * ∑ i, wt i * β (v.1 i) (v'.1 i)) ∧
  ∀ γ ∈ I, ProPCurves.E.IsLatticeIsometry B (ρ γ) ∧ ∀ v, ((ρ γ).1 v).1 = o γ v
end
def LR : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun p _ Ω _ F _ _ _ _ b _ _ k₁ τ T => ∀ (G J X : Type) [Group G] [Fintype J] (π : G →* Au p) (s : G → ConstantPreservingAut₃ Ω F) (k₀ : FinitePadicSubfield p) (d : G) (a : ℕ) (t : F) (U : J → _) (x w : J → F) (bl : J → X) (V : Submodule ℚ_[p] (Fin T.w → ℚ_[p])) (g : G →* End ℚ_[p] V) (I : Set G),
  I = {γ | PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π γ)} → Transcendental Ω t → (∀ γ, AbsoluteGenusZero.N.AutLiesOver b (s γ) (π γ) ∧ (s γ).σ t = t ∧ (∀ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ) ∧ ∀ v, (g γ v).1 = ms T (s γ) v) → π d = 1 → (s d).σ ^ p = 1 →
  (∀ σ, IsIsometryFixingField k₁ σ → Commute (τ σ).σ (s d).σ ∧ ∃ γ, π γ = σ ∧ s γ = τ σ) → V = (ms T (s d) - 1).range → finrank ℚ_[p] V ≤ Fintype.card J * (p - 1) → orderOf (a : ZMod p) = p - 1 →
  (∀ i, IsTailCondition b (U i) (x i) (w i) ∧ ActsOnTailReduction (U i) (x i) (w i) (s d) 1 1 1 ∧ (∃ θ ∈ I, ∃ α, ActsOnTailReduction (U i) (x i) (w i) (s θ) α a 0 ∧ (s d).σ * (s θ).σ = (s θ).σ * (s d).σ ^ a) ∧ (∀ j, bl i = bl j → ∃ γ ∈ I, ∀ y, (s γ).σ y ∈ U j ↔ y ∈ U i) ∧
    ∃ P H : Subgroup G, (∃ m, H.relIndex P = p ^ m) ∧ (∀ γ ∈ P, γ ∈ I ∧ ActsOnTailReduction (U i) (x i) (w i) (s γ) 1 1 0 ∧ (γ ∈ H → ∀ j, ActsOnTailReduction (U j) (x j) (w j) (s γ) 1 1 0)) ∧ (H.subgroupOf P).Normal ∧ ∀ j ≠ i, ∃ γ ∈ P, ∃ n, ¬ p ∣ n ∧ ActsOnTailReduction (U j) (x j) (w j) (s γ) 1 1 n) →
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis p Ω F') (t' : F') (r : ℕ) (ψ : V →ₗ[ℚ_[p]] Fin r → Fin T'.w → ℚ_[p]) (s' : G → ConstantPreservingAut₃ Ω F') (A : G → Fin r → Fin r → Pic Ω F' →+ Pic Ω F') (N : G → ℕ) (wt : Fin r → ℕ), Ac b.j k₁ τ' → Transcendental Ω t' → Function.Injective ψ → (∀ i, wt i ≠ 0) → (s' 1).σ = 1 →
  (∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i)) → (∀ γ ∈ I, AbsoluteGenusZero.N.AutLiesOver b (s' γ) (π γ) ∧ (s' γ).σ t' = t' ∧ N γ ≠ 0 ∧ (∀ i j, Cor (A γ i j)) ∧ ψ ∘ₗ g γ = op T' (s' γ) (A γ) (N γ) ∘ₗ ψ ∧ (op T' (s' γ) (A γ) (N γ)).range ≤ ψ.range) →
  (∀ (l : ℕ) [Fact l.Prime] (T'' : PicardTorsionBasis l Ω F') Λ B ρ, l ≠ p → LatticeWithFormAndAction T'' I (fun γ => op T'' (s' γ) (A γ) (N γ)) wt (finrank ℚ_[p] V) Λ B ρ → ∃ e, ProPCurves.E.IsOrthogonalLineBlocks p a B (ρ d).1 e bl) ∧
  ((∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ (T'' : PicardTorsionBasis l Ω F') (Λ : _) (B : _) (ρ : _) (J' X' : Type) (_ : Fintype J') (e : _) (bl' : J' → X'), LatticeWithFormAndAction T'' I (fun γ => op T'' (s' γ) (A γ) (N γ)) wt (finrank ℚ_[p] V) Λ B ρ ∧ ProPCurves.E.IsOrthogonalLineBlocks p a B (ρ d).1 e bl' ∧
    ∀ (S : Set X) (S' : Set X'), (bl ⁻¹' S).ncard = (bl' ⁻¹' S').ncard → bl ⁻¹' S = ∅ ∨ bl ⁻¹' S = Set.univ) → ψ ∈ Submodule.span ℚ_[p] {χ | ∀ i, ∃ φ, IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (χ v i)})
set_option synthInstance.maxHeartbeats 200000 in
def TailLinesIsomorphic : Prop := ForallLocalCurveAction fun p _ Ω _ F _ _ _ _ b _ _ _ Λ _ T M c => ∀ q k₀ C (J : Type) (U : J → _) (x w : J → F), IsDegreeForm c q → Λ.IsCompatibleCyclotomicDatum k₀ C → (∀ i, IsTailCondition b (U i) (x i) (w i) ∧ U i ∈ Set.range M.V) → ∃ (N : Type) (_ : AddCommGroup N) (j : J → N →+ LAdicHomSpace c) (R : Ω → ℕ → ℕ → N → N) (I : Fin 2 → N → N),
  (∃ u, ∀ i, j i u ≠ 0) ∧ (∀ α α' (a : ℕ), ¬ p ∣ a → ‖b.j (α ^ 2 - a)‖ < 1 → ‖b.j (α' ^ 2 - a)‖ < 1 → ∃ e : ℤˣ, ∀ i u, j i (R α' a 0 u) = e • j i (R α a 0 u)) ∧ ∀ i u, (j i u).1 ∈ c.lat ∧ (∀ s, (j i (I s u)).1 = Λ.Y.I s ∘ₗ (j i u).1) ∧ (∀ n, R 1 1 n u = (R 1 1 1)^[n] u) ∧
    ∑ n ∈ Finset.range p, j i (R 1 1 n u) = 0 ∧ (∀ i' u', q (j i u) (j i u') = q (j i' u) (j i' u') ∧ (U i ≠ U i' → q (j i u) (j i' u') = 0)) ∧ ∀ σ ∈ C.I, ∀ s (g : End ℚ_[p] c.U), AbsoluteGenusZero.N.AutLiesOver b s σ → s.σ M.t = M.t → (∀ v, (g v).1 = ms T s v) →
      (∀ α a n, ActsOnTailReduction (U i) (x i) (w i) s α a n → ‖b.j (α ^ 2 - a)‖ < 1 ∧ C.t σ ∘ₗ (j i (R α a n u)).1 = (j i u).1 ∘ₗ g) ∧ ∀ i', (∀ y, s.σ y ∈ U i ↔ y ∈ U i') → ∃ u', C.t σ ∘ₗ (j i' u').1 = (j i u).1 ∘ₗ g
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
