import Mathlib
open MeasureTheory Matrix Complex Filter
open scoped Classical TensorProduct
noncomputable section
namespace LocalLanglandsLocalField
structure LF where
  K : Type
  [fld : Field K]
  [val : ValuativeRel K]
  [top : TopologicalSpace K]
  [loc : IsNonarchimedeanLocalField K]
  [chr : CharZero K]
instance (x : LF) : Field x.K := x.fld
instance (x : LF) : ValuativeRel x.K := x.val
instance (x : LF) : TopologicalSpace x.K := x.top
instance (x : LF) : IsNonarchimedeanLocalField x.K := x.loc
instance (x : LF) : CharZero x.K := x.chr
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
namespace LF
variable (x : LF)
abbrev Kb := AlgebraicClosure x.K
abbrev G (n : ℕ) := GL (Fin n) x.K
abbrev O : Subring x.K := (ValuativeRel.valuation x.K).integer
def q : ℕ := Nat.card (IsLocalRing.ResidueField x.O)
def ab (a : x.K) : ℝ := if a = 0 then 0 else
  (x.q : ℝ) ^ (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt x.K (ValuativeRel.valuation x.K a)).log
def IntegralGeneralLinear (n : ℕ) : Subgroup (x.G n) := (GeneralLinearGroup.map x.O.subtype).range
instance : MeasurableSpace x.K := borel _
instance (n : ℕ) : MeasurableSpace (x.IntegralGeneralLinear n) := borel _
def W : Subgroup ((x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) := Subgroup.closure
  {w | w.2 = .ofAdd 1 ∧ ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → w.1 ζ = ζ ^ x.q}
variable {x}
def deg (w : x.W) : ℤ := w.1.2.toAdd
def weilNormComplexPow (s : ℂ) (w : x.W) : ℂ := (x.q : ℂ) ^ (deg w * s)
end LF
open LF
structure Ext (x y : LF) where
  f : x.K →+* y.K
  cont : Continuous f
  b : x.Kb ≃+* y.Kb
  comm : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (f a)
variable {x y : LF} {l m n : ℕ}
def Ext.deg (e : Ext x y) : ℕ := letI := e.f.toAlgebra; Module.finrank x.K y.K
def Ext.nm (e : Ext x y) (a : y.K) : x.K := letI := e.f.toAlgebra; Algebra.norm x.K a
def Ext.tr (e : Ext x y) (a : y.K) : x.K := letI := e.f.toAlgebra; Algebra.trace x.K y.K a
def Ext.Im (e : Ext x y) (w' : y.W) (w : x.W) : Prop := ∀ z, e.b (w.1.1 z) = w'.1.1 (e.b z)

structure FrobeniusSemisimpleWeilDeligneRep (x : LF) (n : ℕ) where
  ρ : x.W →* Mat n
  N : Mat n
  smooth : IsOpen {w | ρ w = 1}
  nil : IsNilpotent N
  rel : ∀ w, ρ w * N = weilNormComplexPow 1 w • (N * ρ w)
  ss : ∀ w, Module.End.IsSemisimple (ρ w).mulVecLin
namespace FrobeniusSemisimpleWeilDeligneRep
def tr (V : FrobeniusSemisimpleWeilDeligneRep x n) (w : x.W) : ℂ := (V.ρ w).trace
def Irr (V : FrobeniusSemisimpleWeilDeligneRep x n) : Prop := 0 < n ∧ ∀ S : Submodule ℂ (Fin n → ℂ), (∀ w, ∀ a ∈ S, V.ρ w *ᵥ a ∈ S) → S = ⊥ ∨ S = ⊤
def IsSum {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, FrobeniusSemisimpleWeilDeligneRep x (d i)) (s : ι → ℂ) (U : FrobeniusSemisimpleWeilDeligneRep x n) : Prop := n = ∑ i, d i ∧
  ∃ j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, ⨆ i, LinearMap.range (j i).mulVecLin = ⊤ ∧
    ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w, U.ρ w * j i = weilNormComplexPow (s i) w • (j i * (V i).ρ w)
def Iso (V U : FrobeniusSemisimpleWeilDeligneRep x n) : Prop := ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧ ∀ w, U.ρ w * X.val = X.val * V.ρ w
def IsTensorProduct₂ (V : FrobeniusSemisimpleWeilDeligneRep x n) (V' : FrobeniusSemisimpleWeilDeligneRep x m) (U : FrobeniusSemisimpleWeilDeligneRep x l) : Prop := l = n * m ∧
  ∃ t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ, Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤ ∧
    ∀ a b, U.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b) ∧ ∀ w, U.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b)
def IsDual (V U : FrobeniusSemisimpleWeilDeligneRep x n) : Prop :=
  ∃ B : GL (Fin n) ℂ, V.Nᵀ * B.val = -(B.val * U.N) ∧ ∀ w, (V.ρ w)ᵀ * B.val * U.ρ w = B.val
def IsTensorSpecial (k : ℕ) (V : FrobeniusSemisimpleWeilDeligneRep x m) (U : FrobeniusSemisimpleWeilDeligneRep x n) : Prop := n = (k + 1) * m ∧ ∃ j : Matrix (Fin n) (Fin m) ℂ,
  ⨆ i : ℕ, LinearMap.range (U.N ^ i * j).mulVecLin = ⊤ ∧ ∀ w, U.ρ w * j = weilNormComplexPow (-k / 2) w • (j * V.ρ w)
def IsEssSquareIntegrableParameter (U : FrobeniusSemisimpleWeilDeligneRep x n) (t : ℝ) : Prop :=
  (∃ m k, ∃ V : FrobeniusSemisimpleWeilDeligneRep x m, V.Irr ∧ V.IsTensorSpecial k U) ∧ ∀ w, ‖(U.ρ w).det‖ = ‖weilNormComplexPow (n * t) w‖
def IsRes (e : Ext x y) (V : FrobeniusSemisimpleWeilDeligneRep x n) (U : FrobeniusSemisimpleWeilDeligneRep y n) : Prop :=
  ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧ ∀ w' w, e.Im w' w → U.ρ w' * X.val = X.val * V.ρ w
def IsInd {ι : Type} [Fintype ι] {y : ι → LF} (e : ∀ i, Ext x (y i)) (V : ∀ i, FrobeniusSemisimpleWeilDeligneRep (y i) m) (U : FrobeniusSemisimpleWeilDeligneRep x n) : Prop :=
  n = ∑ i, (e i).deg * m ∧ ∃ j : ι → Matrix (Fin n) (Fin m) ℂ,
    ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤ ∧
    ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w' w, (e i).Im w' w → U.ρ w * j i = j i * (V i).ρ w'
def inv (V : FrobeniusSemisimpleWeilDeligneRep x n) : Submodule ℂ (Fin n → ℂ) := ⨅ w, ⨅ _ : deg w = 0, LinearMap.ker (V.ρ w - 1).mulVecLin
def inertiaInvariantsKerMonodromy₂ (V : FrobeniusSemisimpleWeilDeligneRep x n) : Submodule ℂ (Fin n → ℂ) := V.inv ⊓ LinearMap.ker V.N.mulVecLin
end FrobeniusSemisimpleWeilDeligneRep
def detOn (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) : ℂ :=
  if h : ∀ a ∈ S, A.mulVecLin a ∈ S then LinearMap.det (A.mulVecLin.restrict h) else 0
def FrobeniusSemisimpleWeilDeligneRep.InverseLFactor (V : FrobeniusSemisimpleWeilDeligneRep x n) (Φ : x.W) (s : ℂ) : ℂ := detOn (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy₂
abbrev EpsilonSystem := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
def FrobeniusSemisimpleWeilDeligneRep.weilDeligneEpsilon (ε : EpsilonSystem) (V : FrobeniusSemisimpleWeilDeligneRep x n) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ := ε x ψ (V.tr * weilNormComplexPow s) *
  (detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy₂)

abbrev ArtinMapFamily₂ := ∀ x : LF, x.W →* x.Kˣ
def IsArt (a : ArtinMapFamily₂) : Prop := ∀ x, Function.Surjective (a x) ∧ (∀ w, x.ab (a x w) = (x.q : ℝ) ^ deg w) ∧
  ∀ (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] [IsAbelianGalois x.K L] (w : x.W),
    (∀ z ∈ L, w.1.1 z = z) ↔ ∃ b : L, (a x w : x.K) = Algebra.norm x.K b

structure Irr (x : LF) (n : ℕ) where
  V : Type
  [addCommGroup₂ : AddCommGroup V]
  [mod : Module ℂ V]
  π : Representation ℂ (x.G n) V
  smooth : ∀ a, IsOpen {g | π g a = a}
  irr : π.IsIrreducible
instance (σ : Irr x n) : AddCommGroup σ.V := σ.addCommGroup₂
instance (σ : Irr x n) : Module ℂ σ.V := σ.mod
namespace Irr
def IsTwistByCharacter (σ : Irr x n) (χ : x.Kˣ →* ℂˣ) (τ : Irr x n) : Prop :=
  ∃ e : σ.V ≃ₗ[ℂ] τ.V, ∀ g a, τ.π g (e a) = (χ (GeneralLinearGroup.det g) : ℂ) • e (σ.π g a)
abbrev Iso (σ τ : Irr x n) : Prop := σ.IsTwistByCharacter 1 τ
def IsDual (σ τ : Irr x n) : Prop :=
  ∃ B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ g a b, B (σ.π g a) (τ.π g b) = B a b
def IsCentralCharacter₂ (σ : Irr x n) (ω : x.Kˣ →* ℂˣ) : Prop := ∀ z a, σ.π (GeneralLinearGroup.scalar (Fin n) z) a = (ω z : ℂ) • a
def IsSupercuspidalRep₂ (σ : Irr x n) : Prop := ∀ i, 0 < i → i < n →
  Submodule.span ℂ {c | ∃ (u : x.G n) (a : σ.V), (∀ k l, (u.val - 1) k l ≠ 0 → k.val < i ∧ i ≤ l.val) ∧ c = σ.π u a - a} = ⊤
def LocalWhittakerModel (σ : Irr x n) (ψ : AddChar x.K Circle) : Set (x.G n → ℂ) := {W | ∃ (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V),
  (∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) ∧ W = fun g => Λ (σ.π g a)}
def Generic (σ : Irr x n) : Prop := ∀ ψ : AddChar x.K Circle, Continuous ψ → ψ ≠ 1 → ∃ W ∈ σ.LocalWhittakerModel ψ, W ≠ 0
end Irr
section induction
variable {r : ℕ} {d : Fin r → ℕ}
def Ind (e : (Σ i, Fin (d i)) ≃ Fin n) (σ : ∀ i, Irr x (d i)) (z : Fin r → ℂ) : Set (x.G n → ⨂[ℂ] i, (σ i).V) :=
  {f | IsOpen {k | ∀ g, f (g * k) = f g} ∧ ∀ (p : x.G n) (l : ∀ i, x.G (d i)) g,
    p.val.BlockTriangular (fun a => (e.symm a).1) → (∀ i a b, p.val (e ⟨i, a⟩) (e ⟨i, b⟩) = (l i).val a b) →
    f (p * g) = (∏ i, (x.ab (l i).val.det : ℂ) ^ (z i + (∑ j with i < j, (d j : ℂ) - ∑ j with j < i, (d j : ℂ)) / 2)) •
      PiTensorProduct.map (fun i => (σ i).π (l i)) (f g)}
def IsQuotientOfInduced₂ (σ : ∀ i, Irr x (d i)) (z : Fin r → ℂ) (τ : Irr x n) : Prop :=
  ∃ (e : (Σ i, Fin (d i)) ≃ Fin n) (T : (x.G n → ⨂[ℂ] i, (σ i).V) →ₗ[ℂ] τ.V), Monotone (fun a => (e.symm a).1) ∧
    T '' Ind e σ z = Set.univ ∧ ∀ f ∈ Ind e σ z, ∀ h, T (fun g => f (g * h)) = τ.π h (T f)
end induction

def ev (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if h : M.det ≠ 0 then W (GeneralLinearGroup.mkOfDetNeZero M h) else 0
def tilde (W : x.G n → ℂ) (g : x.G n) : ℂ := ev W ((g⁻¹).valᵀ.submatrix Fin.rev id)
structure MeasureData (x : LF) where
  ψ : AddChar x.K Circle
  cont : Continuous ψ
  ne : ψ ≠ 1
  dx : Measure x.K
  [haar : dx.IsAddHaarMeasure]
  self : dx x.O * dx {b | ∀ a ∈ x.O, ψ (a * b) = 1} = 1
  ϖ : x.Kˣ
  unif : x.ab ϖ = (x.q : ℝ)⁻¹
  dk : ∀ m, Measure (x.IntegralGeneralLinear m)
  haarK : ∀ m, (dk m).IsHaarMeasure
variable (D : MeasureData x)
def unipotentQuotientIntegral (f : x.G m → ℂ) : ℂ := ∑' a : Fin m → ℤ, (∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
  ∫ k, ev f (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m
def blk (n : ℕ) {j : ℕ} (h : x.G m) (u : Fin j × Fin m → x.K) : Matrix (Fin n) (Fin n) x.K := of fun a b =>
  if hb : b.val < m then (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
    if hj : a.val - m < j then u (⟨a - m, hj⟩, ⟨b, hb⟩) else 0) else if a = b then 1 else 0
def LocalRankinSelbergIntegralLowerRank (j : ℕ) (W : x.G n → ℂ) (W' : x.G m → ℂ) (s : ℂ) : ℂ := unipotentQuotientIntegral D fun h =>
  (∫ u : Fin j × Fin m → x.K, ev W (blk n h u) ∂Measure.pi fun _ => D.dx) * W' h *
    (x.ab h.val.det : ℂ) ^ (s - ((n : ℂ) - m) / 2)
def LocalRankinSelbergIntegralEqualRank (W W' : x.G (n + 1) → ℂ) (φ : (Fin (n + 1) → x.K) → ℂ) (s : ℂ) : ℂ :=
  unipotentQuotientIntegral D fun g => W g * W' g * φ (g.val (Fin.last n)) * (x.ab g.val.det : ℂ) ^ s
def hat (φ : (Fin n → x.K) → ℂ) (b : Fin n → x.K) : ℂ := ∫ a, φ a * (D.ψ (a ⬝ᵥ b) : ℂ) ∂Measure.pi fun _ => D.dx
def partialLongWeylTranslate₂ (m : ℕ) (W : x.G n → ℂ) (g : x.G n) : ℂ := ev W (g.val * of fun a b =>
  if a.val < m then (if a = b then 1 else 0) else if a.val + b.val + 1 = n + m then 1 else 0)
def IsLaurentContinuationOfRatio (x : LF) (P Ψ e : ℂ → ℂ) : Prop :=
  (∃ (p : Polynomial ℂ) (N : ℕ), ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s)) ∧
  ∃ c : ℝ, ∀ s : ℂ, c < s.re → e s = Ψ s * P s
def HasLocalFunctionalEquation₂ (x : LF) (𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))) (P Pd ε : ℂ → ℂ) : Prop :=
  (∃ Ψ ∈ Submodule.span ℂ (Prod.fst '' 𝓘), IsLaurentContinuationOfRatio x P Ψ 1) ∧ (∃ Ψ ∈ Submodule.span ℂ (Prod.snd '' 𝓘), IsLaurentContinuationOfRatio x Pd Ψ 1) ∧
  ∀ Ψ ∈ 𝓘, ∃ e e', IsLaurentContinuationOfRatio x P Ψ.1 e ∧ IsLaurentContinuationOfRatio x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s
def HasLAndEpsilonFactors (σ : Irr x n) (τ : Irr x m) (P Pd ε : ℂ → ℂ) : Prop := ∀ ω, τ.IsCentralCharacter₂ ω →
  (m < n → HasLocalFunctionalEquation₂ x {Ψ | ∃ W ∈ σ.LocalWhittakerModel D.ψ, ∃ W' ∈ τ.LocalWhittakerModel D.ψ⁻¹,
    Ψ = (LocalRankinSelbergIntegralLowerRank D 0 W W', LocalRankinSelbergIntegralLowerRank D (n - m - 1) (partialLongWeylTranslate₂ m (tilde W)) (tilde W'))} P Pd fun s => ω (-1) ^ (n - 1) * ε s) ∧
  ∀ k (h : n = k + 1) (h' : m = k + 1), HasLocalFunctionalEquation₂ x {Ψ | ∃ W ∈ (h ▸ σ : Irr x (k + 1)).LocalWhittakerModel D.ψ,
    ∃ W' ∈ (h' ▸ τ : Irr x (k + 1)).LocalWhittakerModel D.ψ⁻¹, ∃ φ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
    Ψ = (LocalRankinSelbergIntegralEqualRank D W W' φ, LocalRankinSelbergIntegralEqualRank D (tilde W) (tilde W') (hat D φ))} P Pd fun s => ω (-1) ^ (n - 1) * ε s

structure IsEps (a : ArtinMapFamily₂) (ε : EpsilonSystem) : Prop where
  ne : ∀ x (D : MeasureData x) n (V : FrobeniusSemisimpleWeilDeligneRep x n), ε x D.ψ V.tr ≠ 0
  add : ∀ x (D : MeasureData x) n m l (V : FrobeniusSemisimpleWeilDeligneRep x n) (V' : FrobeniusSemisimpleWeilDeligneRep x m) (U : FrobeniusSemisimpleWeilDeligneRep x l), U.tr = V.tr + V'.tr →
    ε x D.ψ U.tr = ε x D.ψ V.tr * ε x D.ψ V'.tr
  ind : ∀ x y (e : Ext x y) (D : MeasureData x) (D' : MeasureData y) m n (V V' : FrobeniusSemisimpleWeilDeligneRep y m) (U U' : FrobeniusSemisimpleWeilDeligneRep x n), (∀ b, D'.ψ b = D.ψ (e.tr b)) →
    FrobeniusSemisimpleWeilDeligneRep.IsInd (fun _ : Unit => e) (fun _ => V) U → FrobeniusSemisimpleWeilDeligneRep.IsInd (fun _ : Unit => e) (fun _ => V') U' →
    ε x D.ψ U.tr * ε y D'.ψ V'.tr = ε x D.ψ U'.tr * ε y D'.ψ V.tr
  one : ∀ x (D : MeasureData x) (σ τ : Irr x 1) χ (V V' : FrobeniusSemisimpleWeilDeligneRep x 1) Φ, σ.IsCentralCharacter₂ χ → τ.IsCentralCharacter₂ 1 → (∀ w, (V.ρ w).det = χ (a x w)) →
    V.IsDual V' → deg Φ = -1 → HasLAndEpsilonFactors D σ τ (V.InverseLFactor Φ) (V'.InverseLFactor Φ) fun s => ε x D.ψ (V.tr * weilNormComplexPow s)
abbrev Rec := ∀ x n, Irr x n → FrobeniusSemisimpleWeilDeligneRep x n
structure IsLocalLanglandsCorrespondence (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Prop where
  inj : ∀ x n (σ τ : Irr x n), σ.Iso τ ↔ (r x n σ).Iso (r x n τ)
  surj : ∀ x n (V : FrobeniusSemisimpleWeilDeligneRep x n), ∃ σ, (r x n σ).Iso V
  cc : ∀ x n (σ : Irr x n) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r x n σ).ρ w).det = ω (a x w)
  tw : ∀ x n (σ τ : Irr x n) (χ : x.Kˣ →* ℂˣ), Continuous χ → σ.IsTwistByCharacter χ τ → ∃ X : GL (Fin n) ℂ, (r x n τ).N * X.val = X.val * (r x n σ).N ∧
    ∀ w, (r x n τ).ρ w * X.val = (χ (a x w) : ℂ) • (X.val * (r x n σ).ρ w)
  dual : ∀ x n (σ τ : Irr x n), σ.IsDual τ → (r x n σ).IsDual (r x n τ)
  pair : ∀ x (D : MeasureData x) n m (σ : Irr x n) (τ : Irr x m) (U U' : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, 0 < m → σ.Generic → τ.Generic →
    (r x n σ).IsTensorProduct₂ (r x m τ) U → U.IsDual U' → deg Φ = -1 → HasLAndEpsilonFactors D σ τ (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε Φ D.ψ)
  sc : ∀ x n (σ : Irr x n), 0 < n → (σ.IsSupercuspidalRep₂ ↔ (r x n σ).Irr)
  seg : ∀ x m n k (σ : Irr x m) (τ : Irr x n), 0 < m → σ.IsSupercuspidalRep₂ → IsQuotientOfInduced₂ (fun _ : Fin (k + 1) => σ) (fun i => i - k / 2) τ →
    (r x m σ).IsTensorSpecial k (r x n τ)
  lang : ∀ x n k (d : Fin k → ℕ) (σ : ∀ i, Irr x (d i)) (t : Fin k → ℝ) (τ : Irr x n), Antitone t →
    (∀ i, (r x _ (σ i)).IsEssSquareIntegrableParameter (t i)) → IsQuotientOfInduced₂ σ 0 τ → FrobeniusSemisimpleWeilDeligneRep.IsSum (fun i => r x _ (σ i)) 0 (r x n τ)
def LocalDataExist : Prop := (∀ (p : ℕ) [Fact p.Prime], ∃ (x : LF) (c : x.K ≃+* ℚ_[p]), Continuous c) ∧
  (∀ (x : LF) (L : IntermediateField x.K x.Kb), FiniteDimensional x.K L →
    ∃ (y : LF) (e : Ext x y), ∀ z, z ∈ L ↔ ∃ a : y.K, e.b z = algebraMap _ _ a) ∧
  (∀ x : LF, Nonempty (MeasureData x) ∧ (∀ ψ : AddChar x.K Circle, Continuous ψ → ψ ≠ 1 → ∃ D : MeasureData x, D.ψ = ψ) ∧
    ∃ Φ : x.W, deg Φ = -1) ∧ ∀ x y (e : Ext x y) w', ∃! w, e.Im w' w
def IsLanglandsTriple (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
def HenniartUniqueness (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Prop := ∀ (x : LF) (r' : ∀ n, Irr x n → FrobeniusSemisimpleWeilDeligneRep x n),
  (∀ n (σ : Irr x n), 0 < n → σ.IsSupercuspidalRep₂ → (r' n σ).Irr) →
  (∀ (σ : Irr x 1) ω, σ.IsCentralCharacter₂ ω → ∀ w, ((r' 1 σ).ρ w).det = ω (a x w)) →
  (∀ (D : MeasureData x) n m (σ : Irr x n) (τ : Irr x m) (U U' : FrobeniusSemisimpleWeilDeligneRep x (n * m)) Φ, 0 < m → m < n → σ.IsSupercuspidalRep₂ → τ.IsSupercuspidalRep₂ →
    (r' n σ).IsTensorProduct₂ (r' m τ) U → U.IsDual U' → deg Φ = -1 → HasLAndEpsilonFactors D σ τ (U.InverseLFactor Φ) (U'.InverseLFactor Φ) (U.weilDeligneEpsilon ε Φ D.ψ)) →
  ∀ n (σ : Irr x n), 0 < n → σ.IsSupercuspidalRep₂ → (r' n σ).Iso (r x n σ)
def Natural (a : ArtinMapFamily₂) (ε : EpsilonSystem) (r : Rec) : Prop := ∀ x y (e : Ext x y),
  (∀ w' w, e.Im w' w → (a x w : x.K) = e.nm (a y w')) ∧ (e.deg = 1 →
    (∀ (D : MeasureData x) (D' : MeasureData y) n (V : FrobeniusSemisimpleWeilDeligneRep x n) (U : FrobeniusSemisimpleWeilDeligneRep y n), (∀ b, D.ψ b = D'.ψ (e.f b)) → FrobeniusSemisimpleWeilDeligneRep.IsRes e V U →
      ε x D.ψ V.tr = ε y D'.ψ U.tr) ∧
    ∀ n (σ : Irr x n) (τ : Irr y n) (j : σ.V ≃ₗ[ℂ] τ.V),
      (∀ g b, j (σ.π g b) = τ.π (GeneralLinearGroup.map e.f g) (j b)) → FrobeniusSemisimpleWeilDeligneRep.IsRes e (r x n σ) (r y n τ))
def LocalLanglandsCorrespondence₅ : Prop := LocalDataExist ∧ (∃ a ε r, IsLanglandsTriple a ε r) ∧ (∀ a a', IsArt a → IsArt a' → a = a') ∧
  (∀ a ε ε', IsArt a → IsEps a ε → IsEps a ε' → ∀ x (D : MeasureData x) n (V : FrobeniusSemisimpleWeilDeligneRep x n), ε x D.ψ V.tr = ε' x D.ψ V.tr) ∧
  (∀ a ε r a' ε' r', IsLanglandsTriple a ε r → IsLanglandsTriple a' ε' r' → ∀ x n σ, (r x n σ).Iso (r' x n σ)) ∧
  ∀ a ε r, IsLanglandsTriple a ε r → HenniartUniqueness a ε r ∧ Natural a ε r
end LocalLanglandsLocalField
end
