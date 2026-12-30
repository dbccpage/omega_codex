import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part02
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.ProLSectionsOverRationals PadicSections.G.HR
section D
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
abbrev Val (V : HPlace k F) (f : F) (c : k) := PadicSections.V.IsValueAtPlace V f c
def IsPrincipalDivisorOf (f : F) (D : HDiv k F) : Prop := f ≠ 0 ∧ IsDivOf k F f D
abbrev P2 (R : Type) [CommRing R] := Polynomial (Polynomial R)
def ev {R A : Type} [CommRing R] [CommRing A] (i : R →+* A) (Y w : A) (p : P2 R) : A := p.eval₂ (Polynomial.eval₂RingHom i Y) w
variable (O : ValuationSubring k) (r : O →+* k')
def IsReductionOfClosedFields : Prop := IsAlgClosed k ∧ IsAlgClosed k' ∧ IsLocalHom r
def IsCompatibleWithReduction (g : k ≃+* k) (g' : k' ≃+* k') : Prop := (∀ c, g c ∈ O ↔ c ∈ O) ∧ ∀ c c' : O, c'.1 = g c → r c' = g' (r c)
def up : O →+* F := (algebraMap k F).comp O.subtype
def dn : O →+* F' := (algebraMap k' F').comp r
def HasGaussResidue (Y w : F) (Y' w' : F') (f : F) (f' : F') : Prop := ∃ p q : P2 O, f * ev (up O) Y w q = ev (up O) Y w p ∧
  ev (dn O r) Y' w' q ≠ 0 ∧ f' ≠ 0 ∧ f' * ev (dn O r) Y' w' q = ev (dn O r) Y' w' p
def PlaceReducesTo (Y w : F) (Y' w' : F') (V : HPlace k F) (V' : HPlace k' F') : Prop :=
  ∃ t s : O, Val V Y t ∧ Val V w s ∧ Val V' Y' (r t) ∧ Val V' w' (r s)
structure IsPlaneModelOfCover (Y w : F) (Y' w' : F') (G H : P2 O) (ϖ : O) : Prop where
  rd : IsReductionOfClosedFields O r ∧ IsFunField k F ∧ IsFunField k' F' ∧ adjoin k {Y, w} = ⊤ ∧ adjoin k' {Y', w'} = ⊤ ∧ ∀ c : O, (∀ i, ϖ ^ i ∣ c) → c = 0
  eq : G.Monic ∧ ev (up O) Y w (G + Polynomial.C (Polynomial.C ϖ) * H) = 0 ∧ ev (dn O r) Y' w' G = 0 ∧
    ∀ p : P2 k', p.degree < G.degree → ev (algebraMap k' F') Y' w' p = 0 → p = 0
  sep : ev (dn O r) Y' w' G.derivative ≠ 0
  gal : IsGalois k⟮Y⟯ F ∧ ∀ γ : F ≃ₐ[k⟮Y⟯] F, ∃ a b : k, γ w = algebraMap k F a * w + algebraMap k F b
  pts : ∀ t : O, (∀ V : HPlace k F, Val V Y t → w ∈ V.1) ∧
    ∀ s : O, ev (RingHom.id O) t s (G + Polynomial.C (Polynomial.C ϖ) * H) = 0 → ∃ V : HPlace k F, Val V Y t ∧ Val V w s
def AutReducesTo₂ (Y w : F) (Y' w' : F') (s : ConstantPreservingAut₃ k F) (s' : ConstantPreservingAut₃ k' F') : Prop := ∃ g g', OnK s g ∧ OnK s' g' ∧ IsCompatibleWithReduction O r g g' ∧
  HasGaussResidue O r Y w Y' w' (s.σ Y) (s'.σ Y') ∧ HasGaussResidue O r Y w Y' w' (s.σ w) (s'.σ w')
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {a : Fin n → Option k}
def HasFractionalPart (c : ℚ_[l]) (y : PruferGroup l) : Prop := ∃ q : ℚ, (q : AddCircle (1 : ℚ)) = y.1 ∧ ‖c - q‖ ≤ 1
def EmbeddingFixingSet (i : F →+* MarkedLineTower l a) : Set (MarkedLineGaloisGroup l a) := {g | ∀ f, g (i f) = i f}
def IsTowerLayer₂ (e : PruferGroup l → k) (i : F →+* MarkedLineTower l a) : Prop := IsAlgClosed k ∧ PadicSections.V.IsCharZeroOrAlgOverFinite k ∧ IsFunField k F ∧ Function.Injective e ∧
  (∀ y y', e (y + y') = e y * e y') ∧ (∀ c, i (algebraMap k F c) = cM l a c) ∧ tM l a ∈ i.range
def IsKummerPairingPicardTorsion (e : PruferGroup l → k) (i : F →+* MarkedLineTower l a) (T : PicardTorsionBasis l k F) (μ : MarkedLineGaloisGroup l a → Fin T.w → ℚ_[l]) : Prop :=
  ∀ v (r : ℕ) (D : HDiv k F) f, T.b v = QuotientAddGroup.mk D → IsPrincipalDivisorOf f (l ^ r • D) →
    ∃ y, y ^ l ^ r = i f ∧ ∀ g ∈ EmbeddingFixingSet i, ∀ u, HasFractionalPart (μ g ⬝ᵥ v) u → g y = cM l a (e u) * y
def qc {ι : Type} (v : ι → ℚ_[l]) : ι → ℂ_[l] := fun i => algebraMap ℚ_[l] ℂ_[l] (v i)
def ch (l : ℕ) [Fact l.Prime] (g : k ≃+* k) : ℂ_[l] := zc ((cyclotomicCharacter k l g : ℤ_[l]ˣ) : ℤ_[l])
def IsUnramifiedAdditiveHom (H : Set (MarkedLineGaloisGroup l a)) (φ : MarkedLineGaloisGroup l a → ℂ_[l]) : Prop :=
  (∀ g ∈ H, ∀ h ∈ H, φ (g * h) = φ g + φ h) ∧ ContinuousOn φ H ∧ ∀ W : SectionDatumSenTheory.PuncturedLineTowerPlace l a, ∀ g ∈ H, g ∈ twStab W → φ g = 0
def IsKummerClassMatrix (z w : F) (z' w' : F') (T : PicardTorsionBasis l k F) (T' : PicardTorsionBasis l k' F') (ζ : ConstantPreservingAut₃ k' F') (M : Matrix (Fin T'.w) (Fin T.w) ℚ_[l]) : Prop :=
  ∀ v (N : ℕ) (D : HDiv k F) f f', T.b v = QuotientAddGroup.mk D → IsPrincipalDivisorOf f (l ^ N • D) → HasGaussResidue O r z w z' w' f f' →
    ∃ D' : HDiv k' F', IsPrincipalDivisorOf (ζ.σ f' / f') (l ^ N • D') ∧ T'.b (M *ᵥ v) = QuotientAddGroup.mk D'
def IsArtinSchreierCurve (l : ℕ) (Y w : F) : Prop := l.Prime ∧ l ≠ 2 ∧ CharP k l ∧ IsAlgClosed k ∧ Transcendental k w ∧ adjoin k {Y, w} = ⊤ ∧ w ^ l - w = Y ^ 2
def IsStableAlgClosedEmbedding (j : k →+* ℂ_[l]) : Prop := IsAlgClosed k ∧ (∀ c, IsAlgebraic ℚ_[l] (j c)) ∧ ∀ σ : Au l, Iso σ → ∃ g : k ≃+* k, ∀ c, j (g c) = σ (j c)
def IsSimpleCriticalPoint (l j : ℕ) (y u : k) : Prop := (u - y) * (u - 1) + l ^ j * u * (y - 1) = 0 ∧ 2 * u - y - 1 + l ^ j * (y - 1) ≠ 0 ∧ u * (u - 1) * (u - y) ≠ 0
end D
def PicardTorsionBasisExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], PadicSections.V.IsCharZeroOrAlgOverFinite k → IsFunField k F →
  (l : k) ≠ 0 → Nonempty (PicardTorsionBasis l k F)
def TM : Prop := ∀ (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] (T : PicardTorsionBasis l k F),
  (∀ (w : ℕ) (φ : (Fin w → ℚ_[l]) →+ Pic k F), (∀ v, (∀ i, ‖v i‖ ≤ 1) → φ v = 0) → ∃! M : Matrix (Fin T.w) (Fin w) ℚ_[l], ∀ v, φ v = T.b (M *ᵥ v)) ∧
  (∀ f f', T.mt (f + f') = T.mt f + T.mt f' ∧ T.mt (f.comp f') = T.mt f * T.mt f') ∧
  (∀ s s' : ConstantPreservingAut₃ k F, ∃ t : ConstantPreservingAut₃ k F, t.σ = s.σ * s'.σ) ∧
  ∀ s s' t : ConstantPreservingAut₃ k F, (s.σ = 1 → Pic.push s = AddMonoidHom.id _ ∧ T.m s = 1) ∧
    (t.σ = s.σ * s'.σ → Pic.push t = (Pic.push s).comp (Pic.push s') ∧ T.m t = T.m s * T.m s')
def WeilPairingOnPicardTorsion : Prop := ∀ (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (T : PicardTorsionBasis l k F), PadicSections.V.IsCharZeroOrAlgOverFinite k →
  IsFunField k F → (l : k) ≠ 0 → ∃ J : Matrix _ _ ℂ_[l], Jᵀ = -J ∧ J.det ≠ 0 ∧ ∀ s g, OnK s g → (T.m s)ᵀ * J * T.m s = ch l g • J
def LF : Prop := ∀ (l p f : ℕ) [Fact l.Prime] (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] (T : PicardTorsionBasis l k F) s g,
  p.Prime → p ≠ l → 0 < f → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → OnK s g → (∀ c, g c = c ^ p ^ f) → (∀ z, ∃ N > 0, (s.σ ^ N) z = z) →
  ∃ Q : Polynomial ℤ, (T.m s).charpoly = Q.map (Int.castRingHom _) ∧ ∀ α : ℂ, Polynomial.aeval α Q = 0 → ‖α‖ ^ 2 = (p : ℝ) ^ f
def FrattiniOnPuncturedLine : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] (a : Fin n → Option k), (l : k) ≠ 0 → none ∈ Set.range a →
  (∀ c m, some c ∈ Set.range a → ∃ y : MarkedLineTower l a, y ^ l ^ m = tM l a - cM l a c) ∧ ∀ D : Subgroup (MarkedLineGaloisGroup l a), IsClosed (D : Set (MarkedLineGaloisGroup l a)) →
    (∀ g : MarkedLineGaloisGroup l a, ∃ d ∈ D, ∀ c (y : MarkedLineTower l a), some c ∈ Set.range a → y ^ l = tM l a - cM l a c → d y = g y) → D = ⊤
def K1 : Prop := ∀ (l n N : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] (a : Fin n → Option k) e (i : F →+* MarkedLineTower l a), IsTowerLayer₂ e i →
  IsOpen (EmbeddingFixingSet i) ∧ (∀ y, (∀ g ∈ EmbeddingFixingSet i, g y = y) → y ∈ i.range) ∧ ∀ f (D : HDiv k F), IsPrincipalDivisorOf f D →
    ((∃ D', D = l ^ N • D') ↔ ∃ y, y ^ l ^ N = i f ∧ ∀ W : SectionDatumSenTheory.PuncturedLineTowerPlace l a, ∀ g ∈ EmbeddingFixingSet i, g ∈ twStab W → g y = y)
def K2 : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] (a : Fin n → Option k) e (i : F →+* MarkedLineTower l a) (T : PicardTorsionBasis l k F),
  IsTowerLayer₂ e i → (∃ μ, IsKummerPairingPicardTorsion e i T μ) ∧ ∀ μ, IsKummerPairingPicardTorsion e i T μ → (∀ b, IsUnramifiedAdditiveHom (EmbeddingFixingSet i) fun g => qc (μ g) b) ∧ μ '' EmbeddingFixingSet i = {v | ∀ b, ‖v b‖ ≤ 1} ∧
    ∀ (φ : MarkedLineTower l a ≃+* MarkedLineTower l a) s g, OnK s g → (∀ f, φ (i f) = i (s.σ f)) → ∀ f ∈ EmbeddingFixingSet i, ∀ f', twIsConj φ f f' →
      f' ∈ EmbeddingFixingSet i ∧ qc (μ f') ᵥ* T.m s = ch l g • qc (μ f)
def K3 : Prop := ∀ (l n : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] (a : Fin n → Option k) e (i : F →+* MarkedLineTower l a) (T : PicardTorsionBasis l k F) μ,
  IsTowerLayer₂ e i → IsKummerPairingPicardTorsion e i T μ → ∀ φ, IsUnramifiedAdditiveHom (EmbeddingFixingSet i) φ → ∃ v, ∀ g ∈ EmbeddingFixingSet i, φ g = qc (μ g) ⬝ᵥ v
def C0 : Prop := ∀ (l j m : ℕ) (k : Type) [Field k] (y : k), 0 < l → ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (z w : F),
  Transcendental k z ∧ adjoin k {z, w} = ⊤ ∧ w ^ l ^ m = hh l j m (algebraMap k F y) z
def C1 : Prop := ∀ (l j m : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (y : k) (z w : F), Cv l j m y z w → IsFunField k F ∧
  Module.finrank k⟮z⟯ F = l ^ m ∧ IsGalois k⟮z⟯ F ∧ (∀ g : k ≃+* k, g y = y → (∀ ξ, ξ ^ l ^ m = 1 → ∃ s, FixesBaseScalesFibre z w s g ξ) ∧
    ∀ β, y ≠ 0 → β ^ l ^ m = y ^ (l ^ j + 1) → ∃ s, ActsByTwistedInvolution y z w s g β) ∧
  (∀ (s s' : ConstantPreservingAut₃ k F) g, OnK s g → OnK s' g → s.σ z = s'.σ z → s.σ w = s'.σ w → s = s') ∧
  ∀ t s : k, s ^ l ^ m = hh l j m y t → ∃ V : HPlace k F, Val V z t ∧ Val V w s
def C2 : Prop := ∀ (l j m : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (y : k) (z w : F), Cv l j m y z w →
  ∀ s ξ (V : HPlace k F), FixesBaseScalesFibre z w s 1 ξ → ξ ^ l = 1 → V.1.valuation w ≠ 1 → HPlace.push s V = V
def SmoothPlanePointProposition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F) (G : P2 k) (t s : k) (V : HPlace k F), IsFunField k F →
  adjoin k {Y, w} = ⊤ → ev (algebraMap k F) Y w G = 0 → ev (RingHom.id k) t s G.derivative ≠ 0 → Val V Y t → Val V w s →
  IsUnif V (Y - algebraMap k F t) ∧ ∀ V' : HPlace k F, Val V' Y t → Val V' w s → V' = V
def T1 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring k) (r : O →+* k')
    (Y w : F) (Y' w' : F') G H ϖ, IsPlaneModelOfCover O r Y w Y' w' G H ϖ →
  (∀ t s : O, ev r (r t) (r s) G = 0 → ∃ s' : O, r s' = r s ∧ ev (RingHom.id O) t s' (G + Polynomial.C (Polynomial.C ϖ) * H) = 0) ∧
  ∀ p : P2 O, (ev (up O) Y w p = 0 → ev (dn O r) Y' w' p = 0) ∧
    (ev (up O) Y w p ≠ 0 → ∃ (c : O) (q : P2 O), ev (up O) Y w p = up O c * ev (up O) Y w q ∧ ev (dn O r) Y' w' q ≠ 0)
def T2 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring k) (r : O →+* k')
    (Y w : F) (Y' w' : F') G H ϖ, IsPlaneModelOfCover O r Y w Y' w' G H ϖ → ∃ (V : ValuationSubring F) (R : V →+* F'), IsLocalHom R ∧
  (∀ c, algebraMap k F c ∈ V ↔ c ∈ O) ∧ (∀ f ≠ 0, ∃ c, V.valuation f = V.valuation (algebraMap k F c)) ∧
  (∀ f f', HasGaussResidue O r Y w Y' w' f f' ↔ f' ≠ 0 ∧ ∃ h : f ∈ V, R ⟨f, h⟩ = f') ∧
  ∀ s s' f f', AutReducesTo₂ O r Y w Y' w' s s' → HasGaussResidue O r Y w Y' w' f f' → HasGaussResidue O r Y w Y' w' (s.σ f) (s'.σ f')
def T2b : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring k) (r : O →+* k')
    (Y w : F) (Y' w' : F') G H ϖ, IsPlaneModelOfCover O r Y w Y' w' G H ϖ → ∀ f f' N, 0 < N → HasGaussResidue O r Y w Y' w' f (f' ^ N) → ∃ h, HasGaussResidue O r Y w Y' w' h f'
def T3 (R : ℤ → ℤ → Prop) : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (O : ValuationSubring k) (r : O →+* k') (Y w : F) (Y' w' : F') G H ϖ, IsPlaneModelOfCover O r Y w Y' w' G H ϖ →
  ∀ (p : P2 O) D D' (V' : HPlace k' F'), IsPrincipalDivisorOf (ev (up O) Y w p) D → IsPrincipalDivisorOf (ev (dn O r) Y' w' p) D' → Y' ∈ V'.1 →
    V'.1.valuation (ev (dn O r) Y' w' G.derivative) = 1 → R (D.sum fun V n => if PlaceReducesTo O r Y w Y' w' V V' then n else 0) (D' V')
def T3a : Prop := T3 (· ≤ ·)
def T3b : Prop := T3 (· = ·)
def R1 : Prop := ∀ (l j m : ℕ) [Fact l.Prime] (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (O : ValuationSubring k) (r : O →+* k') (y : O) (z w : F) (z' w' : F'), IsReductionOfClosedFields O r → Cv l j m y.1 z w → Cv l j m (r y) z' w' →
  IsPlaneModelOfCover O r z w z' w' (Polynomial.X ^ l ^ m - Polynomial.C (hh l j m (Polynomial.C y) Polynomial.X)) 0 0 ∧
  ∀ (T : PicardTorsionBasis l k F) (T' : PicardTorsionBasis l k' F') ζ ξ, FixesBaseScalesFibre z' w' ζ 1 ξ → ξ ^ l = 1 → ∃ M, IsKummerClassMatrix O r z w z' w' T T' ζ M ∧
    ∀ s s', AutReducesTo₂ O r z w z' w' s s' → s'.σ * ζ.σ = ζ.σ * s'.σ → T'.m s' * M.map (algebraMap _ _) = M.map (algebraMap _ _) * T.m s
def PicardTorsionAuxiliaryProposition : Prop := ∀ (l j m : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F] (y : k) (z w : F) (T : PicardTorsionBasis l k F) s ξ (θ : ℂ_[l]),
  Cv l j m y z w → FixesBaseScalesFibre z w s 1 ξ → IsPrimitiveRoot ξ (l ^ m) → θ ≠ 1 →
  Module.finrank ℂ_[l] (Module.End.eigenspace (Matrix.toLin' (T.m s)) θ) ≤ if y = 0 then 1 else 2
def A1 : Prop := ∀ (l : ℕ) (k : Type) [Field k], (l.Prime → l ≠ 2 → CharP k l → IsAlgClosed k → ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (Y w : F), IsArtinSchreierCurve (k := k) l Y w) ∧
  ∀ (F : Type) [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w → IsFunField k F ∧ (∃! V : HPlace k F, Y ∉ V.1) ∧
    (∀ p : P2 k, p.degree < l → ev (algebraMap k F) Y w p = 0 → p = 0) ∧ (∀ t s : k, s ^ l - s = t ^ 2 → ∃! V : HPlace k F, Val V Y t ∧ Val V w s) ∧
    ∀ g : k ≃+* k, ∃ s : ConstantPreservingAut₃ k F, OnK s g ∧ s.σ Y = Y ∧ s.σ w = w
def A2 : Prop := ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F), IsArtinSchreierCurve (k := k) l Y w →
  ∀ V V' : HPlace k F, Val V Y 0 → Val V' Y 0 → V ≠ V' → Finsupp.single V 1 - Finsupp.single V' 1 ∉ Prin k F ∧
    Finsupp.single V 2 - Finsupp.single V' 2 ∈ Prin k F
def A3 : Prop := ∀ (l f : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] (Y w : F) (s : ConstantPreservingAut₃ k F) g, IsArtinSchreierCurve (k := k) l Y w → OnK s g → s.σ Y = Y → s.σ w = w →
  (∀ c, g c = c ^ l ^ (4 * f)) → ∀ D : HDiv k F, D.deg = 0 → HDiv.push s D - l ^ (2 * f) • D ∈ Prin k F
def CyclotomicModelPolynomial : Prop := ∀ (l m : ℕ) (R : Type) [CommRing R] [IsDomain R] (π : R), l.Prime → l ≠ 2 → IsPrimitiveRoot (1 + π) l → ∃ H : Polynomial R,
  (1 + Polynomial.C π * Polynomial.X) ^ l ^ (m + 1) = 1 + Polynomial.C (l ^ m * π ^ l) * (Polynomial.X ^ l - Polynomial.X + Polynomial.C π * H)
def FrobeniusLiftExists₂ : Prop := ∀ (l : ℕ) [Fact l.Prime], (∀ k : FinitePadicSubfield l, ∃ (σ : Au l) (f : ℕ), 0 < f ∧ IsIsometryFixingField k σ ∧ ∀ c, ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ f‖ < 1) ∧
  ∀ σ σ' : Au l, Iso σ → Iso σ' → ∀ c, ‖c‖ ≤ 1 → ‖(σ * σ' * σ⁻¹ * σ'⁻¹) c - c‖ < 1
def I1 : Prop := ∀ (l j : ℕ) [Fact l.Prime] (k : Type) [Field k] (ι : k →+* ℂ_[l]) (y u : k), IsSimpleCriticalPoint l j y u → ∀ᶠ m in atTop,
  ∀ (F k' F' : Type) [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring k) (r : O →+* k') (z w : F) (Y' w' : F') (π : O) (α : k),
    (∀ c, c ∈ O ↔ ‖ι c‖ ≤ 1) → IsReductionOfClosedFields O r → Cv l j m y z w → IsArtinSchreierCurve (k := k') l Y' w' → IsPrimitiveRoot (1 + π) l → α ^ l ^ m = hh l j m y u →
    ∃ (ρ : k) (Y v : F) (H : P2 O), ρ ≠ 0 ∧ ρ ^ 2 ∈ Subfield.closure {y, u, π.1} ∧ z = algebraMap k F u + algebraMap k F ρ * Y ∧
      w * algebraMap k F (u - 1) = algebraMap k F α * (z - 1) * (1 + up O π * v) ∧
      IsPlaneModelOfCover O r Y v Y' w' (Polynomial.X ^ l - Polynomial.X - Polynomial.C (Polynomial.X ^ 2)) H π
def I2 : Prop := ∀ (l : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] (O : ValuationSubring k) (r : O →+* k')
    (Y v : F) (Y' w' : F') H π (I : HPlace k' F'), IsArtinSchreierCurve (k := k') l Y' w' → Y' ∉ I.1 →
    IsPlaneModelOfCover O r Y v Y' w' (Polynomial.X ^ l - Polynomial.X - Polynomial.C (Polynomial.X ^ 2)) H π →
  ∃ J : Pic k F →+ Pic k' F', (∀ x, ∃ D : HDiv k' F', D.deg = 0 ∧ J x = QuotientAddGroup.mk D) ∧
    (∀ V V', PlaceReducesTo O r Y v Y' w' V V' → J (QuotientAddGroup.mk (Finsupp.single V 1)) = QuotientAddGroup.mk (Finsupp.single V' 1 - Finsupp.single I 1)) ∧
    ∀ s s', AutReducesTo₂ O r Y v Y' w' s s' → s.σ Y = Y → s.σ v = v → ∀ x, J (Pic.push s x) = Pic.push s' (J x)
def I3 : Prop := ∀ (l j : ℕ) [Fact l.Prime] (k : Type) [Field k] (ι : k →+* ℂ_[l]) (y u : k), IsStableAlgClosedEmbedding ι → IsSimpleCriticalPoint l j y u → ∀ᶠ m in atTop,
  ∀ (F : Type) [Field F] [Algebra k F] (z w : F) (ζ γ : ConstantPreservingAut₃ k F) (ξ η α : k) g, Cv l j m y z w → FixesBaseScalesFibre z w ζ 1 ξ → IsPrimitiveRoot ξ (l ^ m) →
    FixesBaseScalesFibre z w γ g η → g ξ = ξ → g u = u → g y = y → (∀ c, (‖ι c‖ ≤ 1 ↔ ‖ι (g c)‖ ≤ 1) ∧ (‖ι c‖ ≤ 1 → ‖ι (g c - c)‖ < 1)) → α ^ l ^ m = hh l j m y u → g α ≠ η * α →
    ∃ J : Finset F, ∀ c : ℕ, ∃ (x : Pic k F) (N : ℕ), 2 ^ N • x = 0 ∧
      Polynomial.aeval ((Pic.push ζ).toIntLinearMap : Module.End ℤ _) (Polynomial.cyclotomic (l ^ m) ℤ) x = 0 ∧
      2 ^ c • ((((Pic.push γ).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic k F)) x ∉ FrobeniusEigenRelationSubgroup ι J
def CompatibleRootsOfUnityProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (y : ℚ_[l]) (ξ : Au l → ℕ → ℂ_[l]), l ≠ 2 → y ≠ 1 → (∀ σ m, Iso σ → ξ σ 0 = 1 ∧ ξ σ (m + 1) ^ l = ξ σ m) →
  ∀ᶠ j in atTop, ∃ (u : ℚ_[l]) (σ : Au l), IsSimpleCriticalPoint l j y u ∧ Iso σ ∧ chi σ = 1 ∧ ∀ᶠ m in atTop, ∀ α : ℂ_[l],
    α ^ l ^ m = algebraMap ℚ_[l] ℂ_[l] (hh l j m y u) → σ α ≠ ξ σ m ^ ((l ^ j + 1) / 2) * α
def CyclotomicMinimalPolynomial : Prop := ∀ (l m : ℕ) [Fact l.Prime] (θ : ℂ_[l]), l ≠ 2 → 0 < m → IsPrimitiveRoot θ (l ^ m) →
  (Polynomial.cyclotomic (l ^ m) ℤ).map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ ∧ ∃ P : Polynomial ℤ, P.Monic ∧
    P.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] (θ + θ⁻¹) ∧
    Polynomial.cyclotomic (l ^ m) ℤ ∣ P.comp (Polynomial.X + Polynomial.X ^ (l ^ m - 1))
end PadicSections.G.ArtinSchreierPicard
