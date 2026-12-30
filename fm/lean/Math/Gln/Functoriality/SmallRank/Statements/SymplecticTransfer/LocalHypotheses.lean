import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalGlobalData
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
def hc {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then MvPolynomial.eval t (MvPolynomial.hsymm ι ℂ k.toNat) else 0
def lastZ {n : ℕ} (μ : Fin n → ℤ) : ℤ := eA n ℤ ⬝ᵥ μ
def schur {n : ℕ} (μ : Fin n → ℤ) (y : Fin n → ℂ) : ℂ := (∏ i, y i) ^ lastZ μ *
  (Matrix.of fun i j : Fin n => hc y (μ i - lastZ μ - i + j)).det
def oddOrthogonalCharacter {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Fin n → ℤ) (t : ι → ℂ) : ℂ :=
  (Matrix.of fun i j : Fin n => hc t (μ i - i + j) - hc t (μ i - i - j - 2)).det
def soEig {n : ℕ} (t : Fin n → ℂˣ) : Option (Fin n ⊕ Fin n) → ℂ :=
  fun a => a.elim 1 (Sum.elim (fun i => (t i : ℂ)) fun i => ((t i)⁻¹ : ℂˣ))
def InHowe (n : ℕ) : Prop := ∀ (t : Fin n → ℂˣ) (y : Fin n → ℂ), (∀ a i, ‖soEig t a * y i‖ < 1) →
  HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => oddOrthogonalCharacter μ.1 (soEig t) * schur μ.1 y)
    ((∏ i, ∏ j ∈ Finset.Ici i, (1 - y i * y j)) / ∏ a, ∏ i, (1 - soEig t a * y i))
def InSchurBd (n : ℕ) : Prop := ∀ (μ : Fin n → ℤ) (y : Fin n → ℂ), Antitone μ → (∀ i, y i ≠ 0) →
  ∃ π : Equiv.Perm (Fin n), ‖schur μ y‖ ≤
    (∏ i, ∏ j ∈ Finset.Ioi i, (1 + (μ i : ℝ) - μ j)) * ∏ i, ‖y (π i)‖ ^ μ i
def InSchurDual (n : ℕ) : Prop := ∀ (μ : Fin n → ℤ) (y : Fin n → ℂ), Antitone μ → (∀ i, y i ≠ 0) →
  schur (fun i => -μ i.rev) y = schur μ (fun i => (y i)⁻¹) ∧
  ∀ c : ℂ, c ≠ 0 → schur μ (fun i => c * y i) = c ^ (∑ i, μ i) * schur μ y
def JacEig {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X] (V : Submodule ℂ (H → X))
    (U : Subgroup H) (t : H) (lam : ℂ) : Prop :=
  let VU := Submodule.span ℂ {x | ∃ u ∈ U, ∃ ξ ∈ V, x = rt u ξ - ξ}
  ∃ ξ ∈ V, ξ ∉ VU ∧ rt t ξ - lam • ξ ∈ VU
def om (n i : ℕ) : Fin n → ℤ := fun a => if (a : ℕ) < i then 1 else 0
def NonzeroOnDiagonalLines {σ : Type} (G : (σ → ℂ) → ℂ) : Prop := ∀ z₀ : σ → ℂ, ∃ s : ℂ, G (fun i => z₀ i + s) ≠ 0
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) (𝔣 : Fam n v)
abbrev Fam.Z := Fin 𝔣.β.r → ℂ
abbrev Fam.Fn := GL (Fin n) (Fv F v) → 𝔣.Y
abbrev Fam.Lam := 𝔣.Z → (𝔣.Fn →ₗ[ℂ] ℂ)
def Fam.Flat (ξ : 𝔣.Z → 𝔣.Fn) : Prop :=
  (∀ z, ξ z ∈ 𝔣.InducedFamilySpace z) ∧ ∀ z z', ∀ k ∈ IntegralGLSubgroup v (Fin n), ξ z k = ξ z' k
def Fam.Jac (ψ : AddChar (Fv F v) Circle) (Λ : 𝔣.Lam) : Prop :=
  (∀ z, 𝔣.IsWhittakerFunctional₂ ψ z (Λ z) ∧ (∃ ξ ∈ 𝔣.InducedFamilySpace z, Λ z ξ ≠ 0) ∧
    ∀ Λ', 𝔣.IsWhittakerFunctional₂ ψ z Λ' → ∃ c : ℂ, ∀ ξ ∈ 𝔣.InducedFamilySpace z, Λ' ξ = c * Λ z ξ) ∧
  (∀ ξ, 𝔣.Flat ξ → ∀ a, LocalFactorsTheory.Laurent (qv v) fun z => Λ z (rt a (ξ z))) ∧
  ∀ z (s : ℂ), ∀ ξ ∈ 𝔣.InducedFamilySpace z, Λ (fun i => z i + s) (fun g => (‖g.val.det‖ : ℂ) ^ s • ξ g) = Λ z ξ
def tw (du : Bool) (a : GL (Fin n) (Fv F v)) : GL (Fin n) (Fv F v) := if du then starGL a else a
def IsInducedSection (du : Bool) (z : 𝔣.Z) (f : M.G → 𝔣.Fn) : Prop :=
  (∀ x, f x ∈ 𝔣.InducedFamilySpace z) ∧ (∀ x, f (M.zz * x) = -f x) ∧
  (∀ a b x, f (M.mt a * M.nt b * x) =
    (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (((n : ℂ) + 1) / 2)) • rt (tw du a) (f x)) ∧
  IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}
def FlatSec (du : Bool) (f : 𝔣.Z → M.G → 𝔣.Fn) : Prop := (∀ z, IsInducedSection M 𝔣 du z (f z)) ∧
  ∀ x, M.pr x ∈ Kv n v → 𝔣.Flat fun z => f z x
def signedDualTwist (du : Bool) (a : GL (Fin n) (Fv F v)) : GL (Fin n) (Fv F v) :=
  if du then dSign n _ * starGL a else a
def wh (Λ : 𝔣.Lam) (du : Bool) (z : 𝔣.Z) (f : M.G → 𝔣.Fn) (x : M.G) (a : GL (Fin n) (Fv F v)) : ℂ :=
  Λ z (rt (signedDualTwist du a) (f x))
def Jn (n : ℕ) (A : Type) [CommRing A] : GL (Fin n) A :=
  Classical.epsilon fun g => ∀ i j, g.val i j = if j = i.rev then 1 else 0
def w0 : M.G := M.mt (Jn n _) * M.wt
instance (priority := high) symMeas : MeasurableSpace (Sym n (Fv F v)) := borel _
def volU (n : ℕ) (v : Pl F) : Measure (Sym n (Fv F v)) := normalizedAddHaar _ {b | IsIntegralMatrix₃ v b.1}
def IsIntertwiningExpansion (Λ : 𝔣.Lam) (du : Bool) (f : 𝔣.Z → M.G → 𝔣.Fn) (D : 𝔣.Z → ℂ) {m : ℕ}
    (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn) : Prop :=
  LocalFactorsTheory.Laurent (qv v) D ∧ NonzeroOnDiagonalLines D ∧ (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 (!du) (f' l)) ∧
  ∃ X : ℝ, ∀ z : 𝔣.Z, (∀ i, X < (if du then -1 else 1) * (z i).re) → ∀ x a,
    Integrable (fun b => Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
    D z * ∫ b, Λ z (rt a (f z ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v =
      ∑ l, ρ l z * Λ z (rt a (f' l z x))
def SectionSpace (du : Bool) (z : 𝔣.Z) : Submodule ℂ (M.G → 𝔣.Fn) := Submodule.span ℂ {f | IsInducedSection M 𝔣 du z f}
def SectionSpaceIrreducible (z : 𝔣.Z) : Prop := ∀ W ≤ SectionSpace M 𝔣 false z, IsRightInvariantSpace W → W = ⊥ ∨ W = SectionSpace M 𝔣 false z
def Fam.y (χ z : 𝔣.Z) : Fin n → ℂ := fun a => χ (𝔣.β.blk a) * (qv v : ℂ) ^ (-z (𝔣.β.blk a))
def IsCasselmanShalika (ψ : AddChar (Fv F v) Circle) (y : Fin n → ℂ) (W : GL (Fin n) (Fv F v) → ℂ) : Prop :=
  ∀ u μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), UniT u → W (u * tμ n v μ * k) =
    (ψ (supA u.val) : ℂ) * if Antitone μ then (δnh v μ : ℂ) * schur μ y else 0
def IsSph (W : GL (Fin n) (Fv F v) → ℂ) (f : M.G → GL (Fin n) (Fv F v) → ℂ) : Prop :=
  IsSec M ⊤ 0 f ∧ f 1 = W ∧ ∀ x k, f (x * M.s k) = f x
def iSym (y : Fin n → ℂ) (X : ℂ) : ℂ := ∏ i, ∏ j ∈ Finset.Ici i, (1 - y i * y j * X)
def InJac (ψ : AddChar (Fv F v) Circle) : Prop := ∃ Λ, 𝔣.Jac ψ Λ
def InAdm : Prop := ∀ i, Admis (𝔣.δ i).π
def InExpGL : Prop := ∀ z i lam, 1 ≤ i → i ≤ n → JacEig (𝔣.InducedFamilySpace z) (unipotentRadicalGL (om n i) _) (tμ n v (om n i)) lam →
  ∃ I : Finset (Fin n), I.card = i ∧ ‖lam‖ ≤ δnh v (om n i) * qv v ^ (-∑ a ∈ I, (z (𝔣.β.blk a)).re)
def KirillovModelInduced (ψ : AddChar (Fv F v) Circle) : Prop := ∀ Λ, 𝔣.Jac ψ Λ → ∀ du z (J : Subgroup (GL (Fin n) (Fv F v))),
  IsOpen (J : Set (GL (Fin n) (Fv F v))) → J ≤ IntegralGLSubgroup v _ → (∀ u ∈ J, UniT u → ψ (supA u.val) = 1) →
  ∃ ξ ∈ 𝔣.InducedFamilySpace z, ∀ p : GL (Fin n) (Fv F v), eA n _ ᵥ* p.val = eA n _ →
    (p ∈ J → Λ z (rt (signedDualTwist du p) ξ) = 1) ∧ (Λ z (rt (signedDualTwist du p) ξ) ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J)
def CasselmanShalikaGL (ψ : AddChar (Fv F v) Circle) : Prop := 𝔣.Good ψ → ∀ χ, 𝔣.IsSat χ → ∀ Λ, 𝔣.Jac ψ Λ →
  ∀ ξ, 𝔣.Flat ξ → (∀ z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (ξ z) = ξ z) → ξ 0 ≠ 0 →
  (∃ (c : ℂ) (e : Fin 𝔣.β.r → ℤ), c ≠ 0 ∧ ∀ z, ∃ W, IsCasselmanShalika ψ (𝔣.y χ z) W ∧ ∀ a, Λ z (rt a (ξ z)) =
    c * (∏ i, (qv v : ℂ) ^ (e i * z i)) * (∏ i, ∏ j ∈ Finset.Ioi i,
      (1 - 𝔣.y χ z i / 𝔣.y χ z j / (qv v : ℂ))) * W a) ∧
  ∀ z, (Antitone fun i => (z i).re) → Submodule.span ℂ (Set.range fun a => rt a (ξ z)) = 𝔣.InducedFamilySpace z
def InRat : Prop := ∀ Λ, 𝔣.Jac ψ Λ → ∀ du, ∃ D, ∀ f, FlatSec M 𝔣 du f →
  ∃ m, ∃ (ρ : Fin m → 𝔣.Z → ℂ), ∃ f', IsIntertwiningExpansion M 𝔣 Λ du f D ρ f'
def InInv2 : Prop := ∀ Λ, 𝔣.Jac ψ Λ → ∀ du, ∃ a b : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) a ∧
  LocalFactorsTheory.Laurent (qv v) b ∧ NonzeroOnDiagonalLines a ∧ NonzeroOnDiagonalLines b ∧ ∀ f D m (ρ : Fin m → 𝔣.Z → ℂ) f' D' m'
    (ρ' : Fin m → Fin m' → 𝔣.Z → ℂ) (f'' : Fin m → Fin m' → 𝔣.Z → M.G → 𝔣.Fn), FlatSec M 𝔣 du f → IsIntertwiningExpansion M 𝔣 Λ du f D ρ f' →
    (∀ l, IsIntertwiningExpansion M 𝔣 Λ (!du) (f' l) D' (ρ' l) (f'' l)) → ∀ z x g,
    b z * ∑ l, ∑ l', ρ l z * ρ' l l' z * Λ z (rt g (f'' l l' z x)) = a z * D z * D' z * Λ z (rt g (f z x))
def InIrr : Prop := ∀ G : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) G →
  (∀ z, (∀ i, (z i).re = 0) → SectionSpaceIrreducible M 𝔣 z → G z = 0) → G = 0
def SunFourierJacobiUniqueness : Prop := ∀ 𝒲, IsWhittakerModel₂ ψ 𝒲 → ∀ z₀ : 𝔣.Z, ∃ S : Set ℝ, S.Countable ∧ ∀ s : ℝ, s ∉ S →
  ∀ T : Fin 2 → (𝒲 →ₗ[ℂ] SchwartzBruhatSpace n v →ₗ[ℂ] SectionSpace M 𝔣 false (fun i => z₀ i + s) →ₗ[ℂ] ℂ),
    (∀ j (x : M.G) W W' Φ f f', W'.1 = rt (M.pr x) W.1 → f'.1 = rt x f.1 →
      T j W' (M.ω x Φ) f' = T j W Φ f) → ∃ c : Fin 2 → ℂ, c ≠ 0 ∧ ∑ j, c j • T j = 0
def localFieldHaar (v : Pl F) : Measure (Fv F v) := normalizedAddHaar _ {x | ‖x‖ ≤ 1}
def GindikinKarpelevichFactorisation : Prop := 𝔣.Good ψ → ∀ χ, 𝔣.IsSat χ → ∀ du : Bool, ∃ X : ℝ, ∀ z : 𝔣.Z,
  (∀ i, X < (if du then -1 else 1) * (z i).re) → ∀ W f f', IsCasselmanShalika ψ (𝔣.y χ z) W →
  IsSph M (if du then dualWhittaker₂ W else W) f → IsSph M (if du then W else dualWhittaker₂ W) f' → ∀ x a,
  let y : Fin n → ℂ := if du then fun i => (𝔣.y χ z i)⁻¹ else 𝔣.y χ z
  ∀ s : Fin n → ℂ, (∀ i, (qv v : ℂ) ^ (-s i) = y i) →
  ∫ b, f ((w0 M)⁻¹ * M.nt b * x) (dSign n _ * starGL a) ∂volU n v =
    (∏ i, ∏ j ∈ Finset.Ioi i, (1 - y i * y j / (qv v : ℂ)) / (1 - y i * y j)) *
    (∏ i, ∫ β, starRingEnd ℂ (∫ t in Metric.closedBall (0 : Fv F v) 1, (ψ (β * t ^ 2 / 2) : ℂ) ∂localFieldHaar v) *
      ((max 1 ‖β‖ : ℝ) : ℂ) ^ (-(s i + 1 / 2)) ∂localFieldHaar v) * f' x a
def UnramifiedIntertwiningFormula : Prop := 𝔣.Good ψ → ∀ χ, 𝔣.IsSat χ → ∀ du : Bool, ∃ X : ℝ, ∀ z : 𝔣.Z,
  (∀ i, X < (if du then -1 else 1) * (z i).re) → ∀ W f f', IsCasselmanShalika ψ (𝔣.y χ z) W →
  IsSph M (if du then dualWhittaker₂ W else W) f → IsSph M (if du then W else dualWhittaker₂ W) f' → ∀ x a,
  let y : Fin n → ℂ := if du then fun i => (𝔣.y χ z i)⁻¹ else 𝔣.y χ z
  iSym y 1 * ∫ b, f ((w0 M)⁻¹ * M.nt b * x) (dSign n _ * starGL a) ∂volU n v =
    iSym y (qv v : ℂ)⁻¹ * f' x a
def IwasawaDecompositionMeasure (n : ℕ) (v : Pl F) : Prop := (∀ f : Sp n (Fv F v) → ℂ, IsLocallyConstant f →
  (∀ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ g, f (x * g) = f g) → ∀ g,
  iwasawaLOneNorm n v (rt g f) = iwasawaLOneNorm n v f ∧ (iwasawaLOneNorm n v f < ⊤ → iwasawaIntegral n v (rt g f) = iwasawaIntegral n v f)) ∧
  (∀ g : Sp n (Fv F v), ∃ a b, ∃ k ∈ Kv n v, g = mS a * nS b * k) ∧
  ∀ g : GL (Fin n) (Fv F v), ∃ u μ, ∃ k ∈ IntegralGLSubgroup v (Fin n), UniT u ∧ g = u * tμ n v μ * k
end loc
end SymplecticTransfer
