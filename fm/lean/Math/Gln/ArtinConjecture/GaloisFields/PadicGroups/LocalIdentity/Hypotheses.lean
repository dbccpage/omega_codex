import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitObjects
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def IsWhittakerFunctional {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) : Prop :=
  ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
    Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b
def WhittakerFunctionalUnique : Prop := ∀ (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 → ∀ (n : ℕ) (σ : LocalCorrespondence.Irr x n)
  (Λ₁ Λ₂ : σ.V →ₗ[ℂ] ℂ), IsWhittakerFunctional ψ σ Λ₁ → IsWhittakerFunctional ψ σ Λ₂ → Λ₁ ≠ 0 → ∃ c : ℂ, Λ₂ = c • Λ₁
def SupercuspidalWhittakerMirabolicSupport : Prop := ∀ (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 → ∀ (m : ℕ)
  (σ : LocalCorrespondence.Irr x (m + 1)), σ.SC → ∀ W ∈ σ.Wh ψ, ∃ C : Set (x.G m), IsCompact C ∧ ∀ h : x.G m,
    LocalCorrespondence.ev W (QL.d1 h.val) ≠ 0 → ∃ u c : x.G m, (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ c ∈ C ∧ h = u * c

def lowerUnipotentBlock₂ {x : LocalCorrespondence.LF} (n r l : ℕ) (X : Fin l × Fin r → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if i = c then 1 else if h : r ≤ i.val ∧ i.val < r + l ∧ c.val < r then X (⟨i.val - r, by omega⟩, ⟨c.val, h.2.2⟩) else 0
def WhittakerUnipotentIntegral {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n r j : ℕ) (W : x.G n → ℂ) : ℂ :=
  ∫ X : Fin (j - r) × Fin r → x.K, LocalCorrespondence.ev W (lowerUnipotentBlock₂ n r (j - r) X) ∂Measure.pi fun _ => D.dx
def upperLeftBlockEmbed {x : LocalCorrespondence.LF} (n : ℕ) {r : ℕ} (a : Matrix (Fin r) (Fin r) x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i j =>
  if h : i.val < r ∧ j.val < r then a ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0
def blockShiftPermMatrix {x : LocalCorrespondence.LF} (n r : ℕ) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if n - r ≤ i.val then (if i.val = c.val + (n - r) then 1 else 0) else (if c.val = i.val + r then 1 else 0)
def absDetCpow {x : LocalCorrespondence.LF} {r : ℕ} (a : x.G r) (z : ℂ) : ℂ := ((‖a.val.det‖ : ℝ) : ℂ) ^ z

def RankinSelbergFunctionalEquationOddRank : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r : ℕ), 0 < r → r < n → Odd n →
  ∀ (σ : LocalCorrespondence.Irr x n) (σ' : LocalCorrespondence.Irr x r), σ.Generic → σ'.Generic → ∀ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ σ' P Pd ε → IsNormalizedLocalFactors x P Pd ε →
  ∀ V ∈ σ.Wh D.ψ, ∀ W' ∈ σ'.Wh D.ψ⁻¹, ∃ eB : ℂ → ℂ,
    LocalCorrespondence.Quot x (fun s => P (1 / 2 + s))
      (fun s => LocalCorrespondence.iwasawaIntegral₂ D fun a : x.G r => WhittakerUnipotentIntegral D n r (n - 1) (fun g => LocalCorrespondence.ev V (g.val * upperLeftBlockEmbed n a.val)) * W' a *
        absDetCpow a (s + ((n : ℂ) - r - 1) / 2)) eB ∧
    ∃ C : ℝ, ∀ s : ℂ, s.re < C →
      LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G r => LocalCorrespondence.ev V (blockShiftPermMatrix n r * upperLeftBlockEmbed n a.val) * W' a * absDetCpow a (s + ((n : ℂ) - r - 1) / 2)) =
        rankinSelbergGamma D σ σ' (1 / 2 + s) * eB s / P (1 / 2 + s)
def lowerUnipotentRow {x : LocalCorrespondence.LF} (n r j : ℕ) (v : Fin r → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if i = c then 1 else if h : i.val + 1 = j ∧ c.val < r then v ⟨c.val, h.2⟩ else 0
def upperUnipotentColumn {x : LocalCorrespondence.LF} (n r j : ℕ) (z : Fin r → x.K) : Matrix (Fin n) (Fin n) x.K := Matrix.of fun i c =>
  if i = c then 1 else if h : c.val = j ∧ i.val < r then z ⟨i.val, h.2⟩ else 0

def WhittakerOrbitalStep : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n r j : ℕ), r < j → j < n → ∀ (σ : LocalCorrespondence.Irr x n),
  ∀ W ∈ σ.Wh D.ψ, ∀ (η : (Fin r → x.K) → ℂ), IsLocallyConstant η → HasCompactSupport η → ∀ a : x.G r,
    WhittakerUnipotentIntegral D n r (j - 1) (fun g => ∫ v, η v * LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val * lowerUnipotentRow n r j v) ∂Measure.pi fun _ => D.dx) =
      ((‖a.val.det‖ : ℝ) : ℂ) * WhittakerUnipotentIntegral D n r j (fun g => ∫ z, (∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ)
        ∂Measure.pi fun _ => D.dx) * LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val * upperUnipotentColumn n r j z) ∂Measure.pi fun _ => D.dx)
def mirabolicMatrix {K : Type} [Field K] {r' : ℕ} (h : Matrix (Fin r') (Fin r') K) (c : Fin r' → K) :
    Matrix (Fin (r' + 1)) (Fin (r' + 1)) K := Matrix.of fun i j =>
  if hi : i.val < r' then (if hj : j.val < r' then h ⟨i, hi⟩ ⟨j, hj⟩ else c ⟨i, hi⟩) else if i = j then 1 else 0
def kirillovInnerProduct {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (W W₁ : x.G (m + 1) → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W₁ (QL.d1 h.val))
def SpecialD {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {r' : ℕ} (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K))
    (W : x.G (r' + 1) → ℂ) : Prop :=
  (∀ (h : x.G r') (c : Fin r' → x.K), LocalCorrespondence.ev W (mirabolicMatrix h.val c) ≠ 0 →
    ∃ (u : x.G (r' + 1)) (p : Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K),
      (u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1) ∧ p ∈ V ∧ mirabolicMatrix h.val c = u.val * p) ∧
  (∀ (h : x.G r') (c : Fin r' → x.K), mirabolicMatrix h.val c ∈ V → LocalCorrespondence.ev W (mirabolicMatrix h.val c) = W 1) ∧
  W 1 ≠ 0 ∧ kirillovInnerProduct D W W = conj (W 1)

def HasExponentsBelowHalf {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, LocalCorrespondence.WD x (d i)) (t : Fin k → ℂ), (∀ i, (V i).IsEssentiallyDiscreteParameter 0) ∧ (∀ i, |(t i).re| < 1 / 2) ∧
    LocalCorrespondence.WD.IsSum V t (rr x n σ)

def GamFlat (G : Glob F k) (Q : QL G) {r' : ℕ} (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (pa pb : Polynomial ℂ) : Prop :=
  pb ≠ 0 ∧ ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, ∀ Fs : (Fin (r' + 1) → Q.y.K) → ℂ, IsLocallyConstant Fs → HasCompactSupport Fs →
    ∃ ra rb rda rdb : Polynomial ℂ, rb ≠ 0 ∧ rdb ≠ 0 ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re → Q.flickerIntegral W' Fs z * rb.eval ((Q.y.q : ℂ) ^ (-z)) = ra.eval ((Q.y.q : ℂ) ^ (-z))) ∧
      (∃ c : ℝ, ∀ z : ℂ, c < z.re → Q.dualFlickerIntegral W' Fs z * rdb.eval ((Q.y.q : ℂ) ^ (-z)) = rda.eval ((Q.y.q : ℂ) ^ (-z))) ∧
      ∀ z : ℂ, rda.eval ((Q.y.q : ℂ) ^ (-(1 - z))) * rb.eval ((Q.y.q : ℂ) ^ (-z)) * pb.eval ((Q.y.q : ℂ) ^ (-z)) =
        pa.eval ((Q.y.q : ℂ) ^ (-z)) * ra.eval ((Q.y.q : ℂ) ^ (-z)) * rdb.eval ((Q.y.q : ℂ) ^ (-(1 - z)))

def FlickerGammaFactorExists : Prop := ∀ (G : Glob F k) (Q : QL G) (r' : ℕ) (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic →
  ∃ pa pb : Polynomial ℂ, GamFlat G Q σ' pa pb

def InertLocalIdentity (G : Glob F k) (m r' : ℕ) (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ) : Prop :=
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : Fam Q m Φ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ pa pb : Polynomial ℂ, GamFlat G Q σ' pa pb →
    ∀ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
      (∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
        Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁) →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, SpecialD Q.Dx V W' →
      ∃ ha hb : Polynomial ℂ, hb ≠ 0 ∧
        (∃ C : ℝ, ∀ s : ℂ, s.re < C → (∫ o, E.f o * rankinSelbergGamma Q.Dx (E.τ o) σ' (1 / 2 + s) ∂E.μ) *
          hb.eval ((Q.x.q : ℂ) ^ (-s)) = ha.eval ((Q.x.q : ℂ) ^ (-s))) ∧
        ∀ s : ℂ, M₀ ≤ s.re → ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
          pa.eval ((Q.y.q : ℂ) ^ (-(2 * s))) * J * hb.eval ((Q.x.q : ℂ) ^ (-s)) =
            Q.inertProportionalityFactor c j lam ωP s * ha.eval ((Q.x.q : ℂ) ^ (-s)) * pb.eval ((Q.y.q : ℂ) ^ (-(2 * s)))

def Unr (G : Glob F k) (Q : QL G) : Prop :=
  ((∀ a : Q.x.K, ‖a‖ ≤ 1 → Q.Dx.ψ a = 1) ∧ ∃ a : Q.x.K, ‖a‖ ≤ Q.x.q ∧ Q.Dx.ψ a ≠ 1) ∧
  ((∀ a : Q.y.K, ‖a‖ ≤ 1 → Q.Dy.ψ a = 1) ∧ ∃ a : Q.y.K, ‖a‖ ≤ Q.y.q ∧ Q.Dy.ψ a ≠ 1)

def InertUnramifiedWhittakerValue : Prop := ∀ (G : Glob F k) (Q : QL G) (m : ℕ), Odd (m + 1) → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → Unr G Q →
  let Φ₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ := fun s => if Q.InLocalSymmetricSpace s ∧ ∀ i j, ‖s i j‖ ≤ 1 then 1 else 0
  (∀ (g h : Q.x.G (m + 1)), (∀ i j, ‖h.val i j‖ ≤ 1) → (∀ i j, ‖(h⁻¹).val i j‖ ≤ 1) →
    Q.InertWhittakerOfTestFunction Φ₀ (g * h) = Q.InertWhittakerOfTestFunction Φ₀ g) ∧
  ∀ (μ : Fin (m + 1) → ℤ) (g : Q.x.G (m + 1)),
    g.val = Matrix.diagonal (fun i => ((Q.Dx.ϖ ^ μ i : Q.x.Kˣ) : Q.x.K)) →
    Q.InertWhittakerOfTestFunction Φ₀ g = if Antitone μ then
      ∏ i : Fin (m + 1), ((Q.x.q : ℂ) ^ (-(((m : ℤ) - 2 * i.val) * μ i : ℤ) : ℂ)) ^ (1 / 2 : ℂ) else 0

def EllipticParameterPrimeRank : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (σ : LocalCorrespondence.Irr x n),
  n.Prime → Odd n → ArtinGalois.EllipticPrimeRank.Ell e σ → ∃ (y : LocalCorrespondence.LF) (j : LocalCorrespondence.Ext x y) (χ : LocalCorrespondence.WD y 1) (ϖ : x.Kˣ), j.deg = n ∧ RamanujanSelberg.Unif x.v ϖ ∧
    (∃ ϖ' : y.Kˣ, (ϖ' : y.K) = j.f ϖ ∧ RamanujanSelberg.Unif y.v ϖ') ∧
    LocalCorrespondence.WD.IsInd (fun _ : Fin 1 => j) (fun _ => χ) (r x n σ) ∧
    (∀ ϖ' : y.Kˣ, RamanujanSelberg.Unif y.v ϖ' →
      (∀ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' e (a y w : y.K) → LocalCorrespondence.LF.deg w = 0 → χ.ρ w = 1) ∧
      (∃ w : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ χ.ρ w ≠ 1) ∧
      ∀ t : y.K ≃+* y.K, (∀ b, t (j.f b) = j.f b) → t ≠ RingEquiv.refl _ →
        ∃ w w' : y.W, ArtinGalois.EllipticPrimeRank.Congr y ϖ' (e - 1) (a y w : y.K) ∧ LocalCorrespondence.LF.deg w = 0 ∧ (a y w' : y.K) = t (a y w) ∧
          χ.ρ w ≠ χ.ρ w')

def SplitWhittakerProductOfUnique : Prop := WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → SplitWhittakerProductFormula (F := F) (k := k)
def SplitDeepPlaceWhittakerOfProduct : Prop := WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → ArtinGalois.EllipticPrimeRank.E1 → SplitWhittakerProductFormula (F := F) (k := k) → SplitDeepPlaceWhittakerBound (F := F) (k := k)
def SplitFixedPlaceWhittakerOfProduct : Prop := WhittakerFunctionalUnique → SupercuspidalWhittakerMirabolicSupport → SplitWhittakerProductFormula (F := F) (k := k) → SplitFixedPlaceWhittakerVectors (F := F) (k := k)
def WhittakerOrbitalStepClaim : Prop := WhittakerOrbitalStep
def L5 : Prop := WhittakerFunctionalUnique → FlickerGammaFactorExists (F := F) (k := k)

def InertUnramifiedWhittakerClaim : Prop := InertUnramifiedWhittakerValue (F := F) (k := k)
def E1 : Prop := ArtinGalois.EllipticPrimeRank.E1
def E2p : Prop := RankinSelbergFunctionalEquationOddRank → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank
end ArtinGalois.EllipticWhittakerLocal
