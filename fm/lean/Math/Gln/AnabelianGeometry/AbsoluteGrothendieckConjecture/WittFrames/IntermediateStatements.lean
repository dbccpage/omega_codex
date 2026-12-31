import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Statement

namespace AbsoluteGrothendieck.WittFrames
noncomputable section

def IsSphericallyCompleteSeq (K : Type) [NormedField K] : Prop :=
  ∀ (x : ℕ → K) (r : ℕ → ℝ), Antitone r → (∀ n : ℕ, ‖x (n + 1) - x n‖ ≤ r n) →
    ∃ y : K, ∀ n : ℕ, ‖y - x n‖ ≤ r n

def Full (K : Type) [NormedField K] : Prop := ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r

structure Big (K : Type) [NormedField K] : Prop where
  ultra : IsUltrametricDist K
  completeSpace₂ : CompleteSpace K
  alg : IsAlgClosed K
  sph : IsSphericallyCompleteSeq K
  full : Full K

def ResOnto {E K : Type} [Field E] [NormedField K] (j : E →+* K) : Prop :=
  ∀ y : K, ‖y‖ ≤ 1 → ∃ a : E, ‖y - j a‖ < 1

def Iso {E K : Type} [NormedField E] [NormedField K] (j : E →+* K) : Prop := ∀ x : E, ‖j x‖ = ‖x‖

def Aut {E K : Type} [Field E] [NormedField K] (j : E →+* K) (i : K →+* K) : Prop :=
  Iso i ∧ ∀ a : E, i (j a) = j a

def IsIntegralMatrix {K : Type} [NormedField K] {h : ℕ} (M : Matrix (Fin h) (Fin h) K) : Prop :=
  ∀ a b : Fin h, ‖M a b‖ ≤ 1

def HahnSeriesFieldExistence : Prop := ∀ (k : Type) [Field k],
  ∃ (K : Type) (_ : NontriviallyNormedField K), IsUltrametricDist K ∧ CompleteSpace K ∧ IsSphericallyCompleteSeq K ∧ Full K ∧
    ∃ ι : k →+* K, (∀ a : k, ‖ι a‖ ≤ 1) ∧ ResOnto ι

def SphericallyCompleteAlgClosedCriterion : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (K : Type) [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] (ι : k →+* K),
  IsSphericallyCompleteSeq K → Full K → (∀ a : k, ‖ι a‖ ≤ 1) → ResOnto ι → IsAlgClosed K

def CoefficientProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [NormedField E] [IsUltrametricDist E]
  [IsAlgClosed E] [CharP E p],
  ∃ k : Subfield E, IsAlgClosed k ∧ (∀ a : E, a ∈ k → ‖a‖ ≤ 1) ∧ ResOnto k.subtype

def Uniqueness₂ : Prop := ∀ (F : Type) [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (K₁ K₂ : Type) [NormedField K₁] [IsUltrametricDist K₁] [NormedField K₂] [IsUltrametricDist K₂]
  (a : L →+* K₁) (b : L →+* K₂),
  (∀ x : F, ‖a (algebraMap F L x)‖ = ‖x‖) → (∀ x : F, ‖b (algebraMap F L x)‖ = ‖x‖) →
  ∀ z : L, ‖a z‖ = ‖b z‖

def FactorisationProperty : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] (K₁ K₂ : Type) [NormedField K₁] [NormedField K₂]
  (a : F →+* K₁) (b : F →+* K₂) (y : K₁) (y' : K₂),
  (∀ x : F, ‖a x‖ = ‖b x‖) → (∀ x : F, ‖y - a x‖ = ‖y' - b x‖) →
  ∀ P : Polynomial F, ‖P.eval₂ a y‖ = ‖P.eval₂ b y'‖

def ExtensionStatement : Prop := ∀ (E₁ : Type) [NormedField E₁] [IsUltrametricDist E₁] [CompleteSpace E₁] [IsAlgClosed E₁]
  (K : Type) [NormedField K] (G : Subring (E₁ × K)), Big K →
  (∀ x : E₁ × K, x ∈ G → ‖x.1‖ = ‖x.2‖) →
  (∀ y : E₁, ‖y‖ ≤ 1 → ∃ x : E₁ × K, x ∈ G ∧ ‖y - x.1‖ < 1) →
  ∃ i : E₁ →+* K, Iso i ∧ ∀ x : E₁ × K, x ∈ G → i x.1 = x.2

def IsometricAutomorphismMovesPoint : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] (K : Type) [NormedField K] (j : E →+* K)
  (y y' : K), Big K → ResOnto j → (∀ a : E, ‖y - j a‖ = ‖y' - j a‖) →
  ∃ i : K →+* K, Aut j i ∧ i y = y'

def ResidueSurjectiveFieldStep : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] (K : Type) [NormedField K] (j : E →+* K)
  (y : K) (T : Finset K), Big K → ResOnto j →
  (∀ i : K →+* K, Aut j i → ∃ t : K, t ∈ T ∧ ‖y / i y - t‖ < 1) → ∃ a : E, ‖j a‖ = ‖y‖

def AutomorphismMovesOffFiniteSet : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] (K : Type) [NormedField K] (j : E →+* K)
  (y : K) (q : ℕ) (T : Finset K), Big K → ResOnto j → 0 < q →
  (∀ i : K →+* K, Aut j i → ∃ t : K, t ∈ T ∧ ‖(i y - y) ^ q - t‖ < 1) → ∃ a : E, ‖y - j a‖ ≤ 1

structure NormOn {K : Type} [NormedField K] {h : ℕ} (N : (Fin h → K) → ℝ) : Prop where
  eq_zero : ∀ x : Fin h → K, N x = 0 → x = 0
  add_le : ∀ x y : Fin h → K, N (x + y) ≤ max (N x) (N y)
  smul : ∀ (c : K) (x : Fin h → K), N (c • x) = ‖c‖ * N x

def IsOrthonormalFamilyFor {K : Type} [NormedField K] {h l : ℕ} (N : (Fin h → K) → ℝ) (e : Fin l → Fin h → K) : Prop :=
  ∀ y : Fin l → K, N (∑ a : Fin l, y a • e a) = ‖y‖

def BestApproximationExistence : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (h l : ℕ) (N : (Fin h → K) → ℝ)
  (e : Fin l → Fin h → K) (w : Fin h → K), IsSphericallyCompleteSeq K → NormOn N → IsOrthonormalFamilyFor N e →
  ∃ y : Fin l → K, ∀ y' : Fin l → K, N (w - ∑ a : Fin l, y a • e a) ≤ N (w - ∑ a : Fin l, y' a • e a)

def OrthonormalBasisExistence : Prop := ∀ (E : Type) [Field E] (K : Type) [NormedField K] [IsUltrametricDist K] (j : E →+* K)
  (h : ℕ) (N : (Fin h → K) → ℝ), NormOn N →
  (∀ (l : ℕ) (e : Fin l → Fin h → E) (w : Fin h → E), IsOrthonormalFamilyFor N (fun (a : Fin l) (b : Fin h) => j (e a b)) →
    (∀ y : Fin l → K, (fun b : Fin h => j (w b)) ≠ ∑ a : Fin l, y a • (fun b : Fin h => j (e a b))) →
    ∃ (y : Fin l → E) (ρ : E),
      N ((fun b : Fin h => j (w b)) - ∑ a : Fin l, j (y a) • (fun b : Fin h => j (e a b))) = ‖j ρ‖ ∧
      ∀ y' : Fin l → K, ‖j ρ‖ ≤ N ((fun b : Fin h => j (w b)) - ∑ a : Fin l, y' a • (fun b : Fin h => j (e a b)))) →
  ∃ e : Matrix (Fin h) (Fin h) E, ∀ x : Fin h → K, N ((e.map j).mulVec x) = ‖x‖

def FrameModP : Prop := ∀ (K : Type) [NormedField K] (h : ℕ) (G Gi : ℕ → Matrix (Fin h) (Fin h) K) (m : ℕ → K),
  Big K → (∀ j : ℕ, m j ≠ 0) → (∀ j : ℕ, G j * Gi j = 1) →
  (∀ i j : ℕ, i ≤ j → IsIntegralMatrix (Gi i * G j) ∧ IsIntegralMatrix (m i • (Gi j * G i))) →
  ∃ f fi : Matrix (Fin h) (Fin h) K, f * fi = 1 ∧ ∀ j : ℕ, IsIntegralMatrix (Gi j * f) ∧ IsIntegralMatrix (m j • (fi * G j))

def DescentModP : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] (K : Type) [NormedField K] (j : E →+* K)
  (h : ℕ) (f fi : Matrix (Fin h) (Fin h) K), Big K → ResOnto j → f * fi = 1 →
  (∀ i : K →+* K, Aut j i → IsIntegralMatrix (fi * f.map i) ∧ IsIntegralMatrix (fi.map i * f)) →
  (∀ a b : Fin h, ∃ T : Finset K, ∀ i : K →+* K, Aut j i → ∃ t : K, t ∈ T ∧ ‖(fi * f.map i) a b - t‖ < 1) →
  ∃ e ei : Matrix (Fin h) (Fin h) E, e * ei = 1 ∧ IsIntegralMatrix (fi * e.map j) ∧ IsIntegralMatrix (ei.map j * f)

section
variable (p : ℕ) [Fact p.Prime]

structure Sys {K : Type} [NormedField K] {h : ℕ} (μ : ℕ → WittVector p K) (ξ : WittVector p K)
    (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)) : Prop where
  mu_int : ∀ j n : ℕ, ‖(μ j).coeff n‖ ≤ 1
  mu_ne : ∀ j : ℕ, (μ j).coeff 0 ≠ 0
  mu_lim : Filter.Tendsto (fun j : ℕ => ‖(μ j).coeff 0‖) Filter.atTop (nhds 1)
  xi : ∀ n : ℕ, ‖(ξ - (p : WittVector p K)).coeff n‖ < 1
  mu_frob : ∀ j : ℕ, WittVector.frobenius (μ (j + 1)) = μ j
  inv : ∀ j : ℕ, g j * gi j = 1
  le : ∀ i j : ℕ, i ≤ j → IsIntegralWittMatrix p (gi i * g j) ∧ IsIntegralWittMatrix p (μ i • (gi j * g i))
  fr : ∀ j : ℕ, IsIntegralWittMatrix p (gi j * (g (j + 1)).map WittVector.frobenius) ∧
      IsIntegralWittMatrix p (ξ • ((gi (j + 1)).map WittVector.frobenius * g j))

def Fr {K : Type} [NormedField K] {h : ℕ} (gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K))
    (f : Matrix (Fin h) (Fin h) (WittVector p K)) : Prop :=
  (∀ j : ℕ, IsIntegralWittMatrix p (gi j * f)) ∧
    Filter.Tendsto (fun j : ℕ => ‖(gi j * f).det.coeff 0‖) Filter.atTop (nhds 1)

def VertexKernelSecondStep : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p] (h : ℕ)
  (μ : ℕ → WittVector p K) (ξ : WittVector p K) (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K))
  (f : Matrix (Fin h) (Fin h) (WittVector p K)), Sys p μ ξ g gi → Fr p gi f →
  ∃ fi : Matrix (Fin h) (Fin h) (WittVector p K), f * fi = 1 ∧ (∀ j : ℕ, IsIntegralWittMatrix p (μ j • (fi * g j))) ∧
    IsIntegralWittMatrix p (fi * f.map WittVector.frobenius) ∧ IsIntegralWittMatrix p (ξ • (fi.map WittVector.frobenius * f)) ∧
    ∀ f' : Matrix (Fin h) (Fin h) (WittVector p K), (∀ j : ℕ, IsIntegralWittMatrix p (gi j * f')) → IsIntegralWittMatrix p (fi * f')

def FinitenessProperties : Prop := ∀ (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] (h : ℕ)
  (Ψ : Matrix (Fin h) (Fin h) (WittVector p κ)), Ψ.det ≠ 0 → ∀ (n : ℕ) (a b : Fin h),
  Set.Finite {x : κ | ∃ u : Matrix (Fin h) (Fin h) (WittVector p κ),
    Ψ * u.map WittVector.frobenius = u * Ψ ∧ (u a b).coeff n = x}

def WittFrameKeyStatement : Prop := ∀ (E : Type) [Field E] (K : Type) [NormedField K] [CharP K p] (j : E →+* K) (h : ℕ)
  (μ : ℕ → WittVector p K) (ξ : WittVector p K) (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K))
  (f fi : Matrix (Fin h) (Fin h) (WittVector p K)), Big K → ResOnto j → Sys p μ ξ g gi →
  (∀ i : K →+* K, Aut j i → ∀ l : ℕ, (gi l).map (WittVector.map i) = gi l) →
  Fr p gi f → f * fi = 1 →
  (∀ i : K →+* K, Aut j i → IsIntegralWittMatrix p (fi * f.map (WittVector.map i)) ∧ IsIntegralWittMatrix p (fi.map (WittVector.map i) * f)) ∧
  ∀ (n : ℕ) (a b : Fin h), ∃ T : Finset K, ∀ i : K →+* K, Aut j i →
    ∃ t : K, t ∈ T ∧ ‖((fi * f.map (WittVector.map i) - 1) a b).coeff n - t‖ < 1

def FrameOverBigField : Prop := ∀ (K : Type) [NormedField K] [CharP K p] (h : ℕ)
  (μ : ℕ → WittVector p K) (ξ : WittVector p K) (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)),
  Big K → Sys p μ ξ g gi → ∃ f : Matrix (Fin h) (Fin h) (WittVector p K), Fr p gi f

def FrameDescent : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] (K : Type) [NormedField K] [CharP K p]
  (j : E →+* K) (h : ℕ)
  (μ : ℕ → WittVector p K) (ξ : WittVector p K) (g gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K))
  (f : Matrix (Fin h) (Fin h) (WittVector p K)), Big K → ResOnto j → Sys p μ ξ g gi →
  (∀ i : K →+* K, Aut j i → ∀ l : ℕ, (gi l).map (WittVector.map i) = gi l) → Fr p gi f →
  ∃ e : Matrix (Fin h) (Fin h) (WittVector p E), Fr p gi (e.map (WittVector.map j))

end
end
end AbsoluteGrothendieck.WittFrames
