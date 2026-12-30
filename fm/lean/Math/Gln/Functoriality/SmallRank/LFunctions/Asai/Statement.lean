import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.HoweVectors
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
def asaiEulerPolynomial {P : Type} (O : Finset P) (t : P → Multiset ℂ) : Polynomial ℂ :=
  if e : ∃ p : P × P, p.1 ≠ p.2 ∧ O = {p.1, p.2} then AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.tens (t e.choose.1) (t e.choose.2)) else ∏ w ∈ O, asP (t w)
def Cont {K : Type} [Field K] [NumberField K] (P : Pl K → Polynomial ℂ) (S : Finset (Pl K)) : Prop :=
  ∃ (f : ℂ → ℂ) (x₀ : ℝ), DifferentiableOn ℂ f {s | 1 < s.re} ∧ ∀ s : ℂ, x₀ < s.re →
    HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) (f s)
section defs
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ}
def lcm {v : Pl K} (w : placesOver₃ L v) : Fv K v →+* Fv L w.1 := (exists_completion_hom_of_mem_plOv w.2).choose
variable (L) in
def Spl (v : Pl K) : Prop := (placesOver₃ L v).card = 2 ∧ ∀ w : placesOver₃ L v, SymplecticTransfer.qv w.1 = SymplecticTransfer.qv v ∧ ∀ x, ‖lcm w x‖ = ‖x‖
variable (L) in
def Ine (v : Pl K) : Prop := (placesOver₃ L v).card = 1 ∧ ∀ w : placesOver₃ L v, SymplecticTransfer.qv w.1 = SymplecticTransfer.qv v ^ 2 ∧ ∀ x, ‖lcm w x‖ = ‖x‖ ^ 2
variable (K L) in
structure Emb where
  δ : Lˣ
  R : ArchimedeanCompletionProduct K →+* ArchimedeanCompletionProduct L
  F : FiniteAdeles₄ K →+* FiniteAdeles₄ L
  nd : ∀ y : L, (∀ x : ArchimedeanCompletionProduct K, trI ((φK L (δ * y)).1 * R x) = 0) → y ∈ range (algebraMap K L)
  R_norm : ∀ x, ‖R x‖ = ‖x‖
  R_smul : ∀ (r : ℝ) x, R (r • x) = r • R x
  F_cont : Continuous F
  F_ev : ∀ (v : Pl K) (w : placesOver₃ L v) x, ev w.1 (F x) = lcm w (ev v x)
  rat : ∀ a : K, (R (φK K a).1, F (φK K a).2) = φK L (algebraMap K L a)
  dk : dK L = 2 * dK K
  trR : ∀ x, trI ((φK L δ).1 * R x) = 0
  prodAdditiveCharacterTrivial : ∀ (v : Pl K) (x : Fv K v), ∏ w : placesOver₃ L v, psi w.1 (algebraMap L (Fv L w.1) δ * lcm w x) = 1
  trA : ∀ x : AdeleRingProduct K, χK L (φK L δ * (R x.1, F x.2)) = 1
  ae : ∀ᶠ v : Pl K in cofinite, Spl L v ∨ Ine L v
def χa (a : Lˣ) : AddChar (AdeleRingProduct L) ℂ := (χK L).mulShift (φK L a)
def diagonalPowerMatrix₂ (a : Lˣ) (n : ℕ) : GL (Fin n) L := SymplecticTransfer.dg fun i => a ^ (n - 1 - i.val)
namespace Emb
variable (E : Emb K L)
def A : AdeleRingProduct K →+* AdeleRingProduct L := E.R.prodMap E.F
def ι : G K n →* G L n := MonoidHom.mk' (fun g => LocalHarmonicAnalysis.FlathNumberField.tG (GeneralLinearGroup.map E.A (jG g))) fun a b => by
  apply LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective
  simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
def D (n : ℕ) : G L n := rationalToAdelicGL₄ L _ (diagonalPowerMatrix₂ E.δ n)
def κ (g : G K n) : G L n := E.D n * E.ι g * (E.D n)⁻¹
def κI (h : ArchimedeanGL₃ K n) : ArchimedeanGL₃ L n := (E.κ (h, 1)).1
def κv {v : Pl K} (w : placesOver₃ L v) (g : GLv (Fin n) v) : GLv (Fin n) w.1 :=
  cp w.1 (E.D n).2 * GeneralLinearGroup.map (lcm w) g * (cp w.1 (E.D n).2)⁻¹
def Fl (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) {v : Pl K} (Φ : (Fin n → Fv K v) → ℂ) (s : ℂ) (g : GLv (Fin n) v) : ℂ :=
  (∏ w : placesOver₃ L v, W w.1 (E.κv w g)) * Φ (SymplecticTransfer.eA n _ ᵥ* g.val) * ((‖g.val.det‖ : ℝ) : ℂ) ^ s
def Z (j : ℕ) (h : n ≤ m) (φ : G L m → ℂ) (g : G K n) : ℂ := PartialWhittakerCoefficient (χa E.δ) j φ (em h (E.ι g))
end Emb
def uu (x : AdelicRowVector K (Fin n)) : G K (n + 1) := (RankinSelbergTheory.C2.yk (Nat.lt_succ_self n) x).1
def IsNormOneFundamentalDomain (j : ℕ) (μ : Measure (GG K n)) (D : Set (GG K n)) : Prop :=
  IsFundamentalDomain ((ΓR K n j).comap (G1 K (Fin n)).subtype) D μ
def m1 (g : G K n) : ℝ := min 1 (min (dd g) (dd' g))
def IsKirillovTestFunction (Ω : Set (ArchimedeanGL₃ K n)) (f : ArchimedeanGL₃ K n → ℂ) : Prop := Continuous f ∧ f 1 = 1 ∧ (∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb true u * f h) ∧
  ∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ
end defs
def ForAllEmbeddingData (P : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L], Emb K L → Prop) : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : Emb K L), P K L E
def EmbEx : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
  IsTotallyComplex K → Module.finrank K L = 2 → Nonempty (Emb K L)
def Cmp : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n : ℕ, Continuous (E.ι : G K n → _) ∧
  (∀ γ, E.ι (rationalToAdelicGL₄ K (Fin n) γ) = rationalToAdelicGL₄ L _ (GeneralLinearGroup.map (algebraMap K L) γ)) ∧
  (∀ m (h : n ≤ m) g, E.ι (em h g) = em h (E.ι g)) ∧ (∀ x : AdelicRowVector K (Fin n), E.ι (uu x) = uu fun i => E.A (x i)) ∧
  (∀ g : G K n, ad (E.ι g) = ad g ^ 2 ∧ lr (E.ι g) = (fun i => E.A (lr g i)) ∧ (0 < n → dd (E.ι g) ≤ dd g ∧ dd' (E.ι g) ≤ dd' g)) ∧
  (∀ N k (x : AdelicRowVector K (Fin n)), wt N k (fun i => E.A (x i)) = wt N k x) ∧
  (∀ g : G K n, (E.κ g).1 = E.κI g.1 ∧ ∀ (v : Pl K) (w : placesOver₃ L v), cp w.1 (E.κ g).2 = E.κv w (cp v g.2)) ∧
  (∀ u : G K n, SymplecticTransfer.UniT (jG u) → SymplecticTransfer.UniT (jG (E.κ u)) ∧ χK L (SymplecticTransfer.supA (jG (E.κ u)).val) = 1) ∧
  (∀ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular (E.κI u) ∧ cb true (E.κI u) = 1) ∧
  ∀ (v : Pl K) (u : GLv (Fin n) v), SymplecticTransfer.UniT u → (∀ w, SymplecticTransfer.UniT (E.κv w u)) ∧ ∏ w : placesOver₃ L v, psi w.1 (SymplecticTransfer.supA (E.κv w u).val) = 1
def Conj : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : Lˣ), IsNondegenerateAdeleCharacter (χa a) ∧
  (∀ n (A : G L n → ℂ), Continuous A → IsMirabolicRationalInvariant A → ∀ g, PartialWhittakerCoefficient (χa a) 1 A g = PartialWhittakerCoefficient (χK L) 1 A (rationalToAdelicGL₄ L _ (diagonalPowerMatrix₂ a n) * g)) ∧
  ∀ n m (l : n < m) (φ : G L m → ℂ), 0 < n → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → ∃ M : ℕ, 0 < M ∧ ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∀ h,
    ‖PartialWhittakerCoefficient (χa a) n φ (em l.le h)‖ ≤ C * small2 h ^ N * wt M N (lr h)
def Step : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] (e : H →* G K (n + 1)) (μ' : Measure H) (μ : Measure (GG K n)), IsClosedEmbedding e →
  G1 K (Fin (n + 1)) ≤ e.range → μ'.IsHaarMeasure → μ.IsHaarMeasure → ∃ ν : Measure (G K (n + 1)), SFinite ν ∧
  ∀ j ≤ n, ∀ D' D, IsFundamentalDomain ((ΓR K (n + 1) j).comap e) D' μ' → IsNormOneFundamentalDomain j μ D → ∀ F : G K (n + 1) → ℂ, Measurable F →
    (∀ γ ∈ ΓR K (n + 1) j, ∀ g, F (γ * g) = F g) → IntegrableOn (fun x => F (e x)) D' μ' →
    (∀ᵐ x ∂ν, Integrable (fun p : GG K n × AdelicRowVector K (Fin n) => F (uu p.2 * em n.le_succ p.1.1 * x))
      ((μ.restrict D).prod ((μV K (Fin n)).restrict (AdelicVectorFundamentalDomain K (Fin n))))) ∧
    ∫ x in D', F (e x) ∂μ' = ∫ x, ∫ h in D, ∫ u in AdelicVectorFundamentalDomain K (Fin n), F (uu u * em n.le_succ h.1 * x) ∂μV K (Fin n) ∂μ ∂ν
def AveragedFourierExpansion : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n m (l : n < m) (φ : G L m → ℂ) (γ : {ξ : Fin n → K // ξ ≠ 0} → GL (Fin n) K),
  0 < n → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → (∀ ξ, SymplecticTransfer.eA n K ᵥ* (γ ξ).val = ξ.1) → ∀ h : G K n,
  ∫ u in AdelicVectorFundamentalDomain K (Fin n), E.Z (n + 1) l φ (uu u * em n.le_succ h) ∂μV K (Fin n) = ∑' ξ, E.Z n l.le φ (rationalToAdelicGL₄ K _ (γ ξ) * h)
def AsaiMirabolicConvergence : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n (μ : Measure (GG K n)), μ.IsHaarMeasure → (∀ j, ∃ D, IsNormOneFundamentalDomain j μ D) ∧
  ∀ m (l : n < m) (φ : G L m → ℂ) D, 0 < n → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → IsNormOneFundamentalDomain (n - 1) μ D → IntegrableOn (fun h : GG K n => E.Z n l.le φ h.1) D μ
def AsaiUnfolding : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n (μ : Measure (G K (n + 1))) DP DN (F B : G K (n + 1) → ℂ), μ.IsHaarMeasure →
  IsRationalFundamentalDomain n μ DP → IsRationalFundamentalDomain 0 μ DN → Measurable F → Measurable B → IsMirabolicRationalInvariant F → IsAdelicUnipotentInvariant B → IntegrableOn F DP μ → IntegrableOn B DN μ →
  (∀ x, ∃ φ : G L (n + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ ∧ ∀ g : G K (n + 1), lr g = lr 1 → ad g = 1 →
    F (g * x) = φ (E.ι g) ∧ B (g * x) = PartialWhittakerCoefficient (χa E.δ) 1 φ (E.ι g)) → ∫ g in DP, F g ∂μ = ∫ g in DN, B g ∂μ
def KirillovKernelExistence : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ), 0 < n → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ L n), ∃ f, IsKirillovTestFunction Ω f ∧
  ∀ φ : G L n → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ → ∃ A : G L n → ℂ, Continuous A ∧ IsMirabolicRationalInvariant A ∧
    (∀ x, ∃ φ' : G L n → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ' ∧ ∀ p, lr p = lr 1 → A (p * x) = φ' p) ∧ (∀ h r, PartialWhittakerCoefficient (χK L) 1 A (h, r) = f h * PartialWhittakerCoefficient (χK L) 1 φ (1, r)) ∧
    ∀ x (N : ℕ), ∃ C, ∀ g, ‖A (g * x)‖ ≤ C * m1 g ^ N * (1 + ‖inf (lr g)‖) ^ (-(N : ℝ))
def Hol : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (F : G K n → ℂ) (M : ℕ), 0 < n →
  μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → Measurable F → 0 < M → (∀ N : ℕ, ∃ C, ∀ g, ‖F g‖ ≤ C * m1 g ^ N * wt M N (lr g)) →
  (∀ s : ℂ, 1 < s.re → IntegrableOn (fun g => F g * (ad g : ℂ) ^ s) DP μ) ∧
  DifferentiableOn ℂ (fun s : ℂ => ∫ g in DP, F g * (ad g : ℂ) ^ s ∂μ) {s | 1 < s.re}
def LittlewoodIdentityStatement : Prop := ∀ (n : ℕ) (α : Fin n → ℂ) (X : ℂ) (R : ℝ), (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ R) → X ≠ 0 → 1 ≤ R → R ^ 2 * ‖X‖ < 1 →
  HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ} => SymplecticTransfer.schur μ.1 α * X ^ ∑ i, μ.1 i)
    ((∏ i, (1 - α i * X)) * ∏ i, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * X ^ 2))⁻¹ ∧
  ∃ S ≤ (1 - R ^ 2 * ‖X‖)⁻¹ ^ (n * n),
    HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ} => ‖SymplecticTransfer.schur μ.1 α‖ * ‖X‖ ^ ∑ i, μ.1 i) S
def AsaiUnramifiedLocalIntegral : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n (v : Pl K) (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (α : Pl L → Fin n → ℂ) (R : ℝ)
  (s : ℂ), 0 < n → (Spl L v ∨ Ine L v) → (∀ w ∈ placesOver₃ L v, SymplecticTransfer.Unram w (psi w) ∧ ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧
    SymplecticTransfer.IsCasselmanShalika (psi w) (α w) (W w) ∧ ∀ i, α w i ≠ 0 ∧ ‖α w i‖ ≤ R) → 1 ≤ R →
  (E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s 1 = 1 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∀ g, E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s (g * k) = E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s g) ∧
  (R ^ 2 * SymplecticTransfer.qv v ^ (-s.re) < 1 → Integrable (E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) ∧
    intN (E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s) = ((asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ ∧
    1 ≤ ∫ g, ‖E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v ∧
    ∫ g, ‖E.Fl W (SymplecticTransfer.integralVectorIndicator n v) s g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v ≤ (1 - R ^ 2 * SymplecticTransfer.qv v ^ (-s.re))⁻¹ ^ (n * n))
def AsaiLocalIntegralAnyPlace : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n (v : Pl K) (ρ : ∀ w : Pl L, AutomorphicComparison.Rp (GLv (Fin n) w)), 0 < n →
  (∀ w, IsIrreducibleGeneric₂ (ρ w) (psi w)) → ∃ (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (Φ : (Fin n → Fv K v) → ℂ) (c : ℂ), c ≠ 0 ∧
    (∀ w, W w ∈ Wh (ρ w) (psi w)) ∧ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v ∧ ∀ s, Integrable (E.Fl W Φ s) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) ∧ intN (E.Fl W Φ s) = c
def Arch : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ n (ν : Measure (ArchimedeanGL₃ K n)) (s₀ : ℂ), IsSec ν → ∃ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ L n), ∀ f, IsKirillovTestFunction Ω f →
  (∀ s : ℂ, Integrable (fun h => f (E.κI h) * (adI h : ℂ) ^ s) ν) ∧
  Differentiable ℂ (fun s : ℂ => ∫ h, f (E.κI h) * (adI h : ℂ) ^ s ∂ν) ∧ ∫ h, f (E.κI h) * (adI h : ℂ) ^ s₀ ∂ν ≠ 0
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Module Filter Topology
open scoped Classical WithZeroTopology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem cnt {P : Type} (O : Finset P) (f : P → ℕ) (h1 : ∀ w ∈ O, 1 ≤ f w) (hs : ∑ w ∈ O, f w = 2) :
    (O.card = 2 ∧ ∀ w ∈ O, f w = 1) ∨ (O.card = 1 ∧ ∀ w ∈ O, f w = 2) := by
  have c : O.card ≤ 2 := by simpa [hs] using Finset.card_nsmul_le_sum O f 1 h1
  have : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 := by omega
  rcases this with hc | hc | hc
  · rw [Finset.card_eq_zero.1 hc] at hs; simp at hs
  · right
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    simp at hs ⊢; exact hs
  · left
    obtain ⟨a, b, n, rfl⟩ := Finset.card_eq_two.1 hc
    rw [Finset.sum_pair n] at hs
    have := h1 a (by simp)
    have := h1 b (by simp)
    refine ⟨hc, ?_⟩
    simp; omega
theorem sum_ramificationIdx_mul_inertiaDeg_placesOver (v : Pl K) : ∑ w ∈ placesOver₃ L v, v.asIdeal.ramificationIdx' w.asIdeal * v.asIdeal.inertiaDeg' w.asIdeal = finrank K L := by
  have s := Ideal.sum_ramification_inertia (R := 𝓞 K) (S := 𝓞 L) (K := K) (L := L) (p := v.asIdeal) v.ne_bot
  have e : IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L) = (placesOver₃ L v).image HeightOneSpectrum.asIdeal := by
    ext P
    rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot, Finset.mem_image]
    constructor
    · rintro ⟨hP, hL⟩
      exact ⟨⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, mem_placesOver_iff₃.2 hL.over.symm, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨(mem_placesOver_iff₃.1 hw).symm⟩⟩
  rw [e, Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h] at s
  exact s
theorem unr_ae : ∀ᶠ v : Pl K in cofinite, ∀ w ∈ placesOver₃ L v, v.asIdeal.ramificationIdx' w.asIdeal = 1 := by
  have hf := Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))
  filter_upwards [(hf.image fun w : Pl L => w.under (𝓞 K)).compl_mem_cofinite] with v hv w hw
  have hn : ¬ w.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L) := fun c => hv ⟨w, c, HeightOneSpectrum.ext (mem_placesOver_iff₃.1 hw)⟩
  have u := not_dvd_differentIdeal_iff.1 hn
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(mem_placesOver_iff₃.1 hw).symm⟩
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot]
  exact Ideal.ramificationIdx_eq_one_iff.2 u
theorem qv_eq_pow_inertiaDeg {v : Pl K} (w : placesOver₃ L v) : SymplecticTransfer.qv w.1 = SymplecticTransfer.qv v ^ (v.asIdeal.inertiaDeg' w.1.asIdeal) := by
  have : w.1.asIdeal.LiesOver v.asIdeal := ⟨(mem_placesOver_iff₃.1 w.2).symm⟩
  unfold SymplecticTransfer.qv
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.1.asIdeal v.asIdeal v.isPrime v.ne_bot]
  push_cast; rfl
theorem f_pos {v : Pl K} (w : placesOver₃ L v) : 1 ≤ v.asIdeal.inertiaDeg' w.1.asIdeal := by
  by_contra c
  have h := qv_eq_pow_inertiaDeg w
  rw [show v.asIdeal.inertiaDeg' w.1.asIdeal = 0 by omega, pow_zero] at h
  exact (SymplecticTransfer.one_lt_residueCard₇ w.1).ne' h
theorem nrm_f {v : Pl K} (w : placesOver₃ L v) (he : v.asIdeal.ramificationIdx' w.1.asIdeal = 1) (x : Fv K v) :
    ‖lcm w x‖ = ‖x‖ ^ (v.asIdeal.inertiaDeg' w.1.asIdeal) := by
  have : w.1.asIdeal.LiesOver v.asIdeal := ⟨(mem_placesOver_iff₃.1 w.2).symm⟩
  have ex := (exists_completion_hom_of_mem_plOv w.2).choose_spec
  have val : ∀ x, Valued.v (lcm w x) = Valued.v x := fun x =>
    WeilDeligneTheory.F.dense_ext ((WeilDeligneTheory.F.cont_val _).comp ex.1) (WeilDeligneTheory.F.cont_val _) (fun a => by
      simp only [Function.comp]
      rw [ex.2 a, WeilDeligneTheory.F.val_alg, WeilDeligneTheory.F.val_alg,
        ← HeightOneSpectrum.valuation_liesOver L v w.1 a, he, pow_one]) x
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, norm_zero, zero_pow (by have := f_pos w; omega)]
  · have hk : Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) := (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm
    rw [SymplecticTransfer.norm_of_val w.1 ((val x).trans hk), SymplecticTransfer.norm_of_val v hk, qv_eq_pow_inertiaDeg w, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]
theorem ae_spl (h2 : finrank K L = 2) : ∀ᶠ v : Pl K in cofinite, Spl L v ∨ Ine L v := by
  filter_upwards [unr_ae (L := L)] with v hv
  have s := sum_ramificationIdx_mul_inertiaDeg_placesOver (L := L) v
  rw [Finset.sum_congr rfl (fun w hw => by rw [hv w hw, one_mul]), h2] at s
  rcases cnt _ _ (fun w hw => f_pos ⟨w, hw⟩) s with ⟨c, h⟩ | ⟨c, h⟩
  · refine .inl ⟨c, fun w => ⟨?_, fun x => ?_⟩⟩
    · rw [qv_eq_pow_inertiaDeg w, h _ w.2, pow_one]
    · rw [nrm_f w (hv _ w.2), h _ w.2, pow_one]
  · refine .inr ⟨c, fun w => ⟨?_, fun x => ?_⟩⟩
    · rw [qv_eq_pow_inertiaDeg w, h _ w.2]
    · rw [nrm_f w (hv _ w.2), h _ w.2]
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace AsaiHolomorphy
open RankinSelbergTheory.C2 LocalHarmonicAnalysis.StrongMultiplicityOne₂ CellEstimates.MirabolicSeriesAndConstantTerms WhittakerFunctionals EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ}
theorem em_em {k : ℕ} (h : n ≤ m) (h' : k ≤ n) (g : G K k) : em h (em h' g) = em (h'.trans h) g :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [toAdelicGL_blockEmbedding, toAdelicGL_blockEmbedding, toAdelicGL_blockEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb])
theorem em_self (h : n ≤ n) (g : G K n) : em h g = g := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [toAdelicGL_blockEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self])
theorem jG_unipotent (x : AdelicRowVector K (Fin n)) : jG (uu x) = LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self n) x := jH_yk_eq_xk _ x
theorem embed_unipotent (l : n < m) (x : AdelicRowVector K (Fin n)) : em (show n + 1 ≤ m from l) (uu x) = (yk l x).1 :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by rw [toAdelicGL_blockEmbedding, jG_unipotent, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_xk']; exact (jH_yk_eq_xk l x).symm)
instance (j : ℕ) : Countable (ΓR K n j) := by
  unfold ΓR
  exact ((Set.to_countable (rowGrp n j K : Set (GL (Fin n) K))).image (rationalToAdelicGL₄ K (Fin n))).to_subtype
instance (j : ℕ) : Countable ((ΓR K n j).comap (G1 K (Fin n)).subtype) :=
  Function.Injective.countable (f := fun x => (⟨x.1.1, x.2⟩ : ΓR K n j)) fun a b e =>
    Subtype.ext (Subtype.ext (congrArg (fun x : ΓR K n j => x.1) e))
theorem exists_coset_representatives_normOne (hn : 0 < n) : ∃ γ : {ξ : Fin n → K // ξ ≠ 0} → GL (Fin n) K, (∀ ξ, SymplecticTransfer.eA n K ᵥ* (γ ξ).val = ξ.1) ∧
    RepsOf ((ΓR K n n).comap (G1 K (Fin n)).subtype) ((ΓR K n (n - 1)).comap (G1 K (Fin n)).subtype) fun ξ => rG (γ ξ) := by
  obtain ⟨γ, a, b, c⟩ := exists_mirabolic_coset_representatives (F := K) hn
  exact ⟨γ, a, b, fun δ h => c δ.1 h⟩
variable (E : Emb K L) (hC : Cmp) (hJ : Conj)
include hC hJ
theorem Z_cont (j) (l : n ≤ m) {φ : G L m → ℂ} (h : IsSmoothBoundedCuspidal φ) : Continuous (E.Z j l φ) :=
  (W_cont (hJ L E.δ).1 h.cont j).comp ((em_cont l).comp (hC K L E n).1)
theorem Z_rat {j} (l : n ≤ m) (hj : j + 1 ≤ m) {φ : G L m → ℂ} (h : IsSmoothBoundedCuspidal φ) :
    ∀ γ ∈ ΓR K n j, ∀ g, E.Z (j + 1) l φ (γ * g) = E.Z (j + 1) l φ g := by
  rintro _ ⟨γ, a, rfl⟩ g
  have b : GeneralLinearGroup.map (algebraMap K L) γ ∈ rowGrp n j L := fun i k hi hk => by
    show algebraMap K L (γ.val i k) = _
    rw [a i k hi hk]; split_ifs <;> simp
  simp only [Emb.Z, map_mul, (hC K L E n).2.1, em_rat]
  exact W_row (hJ L E.δ).1 (pa_of_au h.toAu) hj (emb_row l b) _
theorem Z_one (l : n < m) (hn : 0 < n) {φ : G L m → ℂ} (h : IsSmoothBoundedCuspidal φ) (u) (g : G K n) :
    E.Z 1 (show n + 1 ≤ m from l) φ (uu u * em n.le_succ g) = E.Z 1 l.le φ g := by
  simp only [Emb.Z, map_mul, (hC K L E n).2.2.1, (hC K L E n).2.2.2.1, em_em, embed_unipotent l]
  rw [W_V (hJ L E.δ).1 (pa_of_au h.toAu) (adelicColumnRadical_anti hn (yk_mem_VV l _)), superdiagonalSum_columnUnipotent₂]
  have : (fun i => E.A (u i)) ⬝ᵥ SymplecticTransfer.eA n (AdeleRingProduct L) = E.A (u ⬝ᵥ SymplecticTransfer.eA n (AdeleRingProduct K)) := by
    simp only [dotProduct, map_sum, map_mul, SymplecticTransfer.eA]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [this, show χa E.δ (E.A _) = 1 from E.trA _, one_mul]
theorem zetaIntegral_mul_right (j) (l : n ≤ m) (φ : G L m → ℂ) (g x) : E.Z j l φ (g * x) = E.Z j l (SymplecticTransfer.rt (em l (E.ι x)) φ) g := by
  simp only [Emb.Z, map_mul, RankinSelbergTheory.PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
omit hC hJ in
def U (n : ℕ) : Prop := ∀ m (l : n < m) (φ : G L m → ℂ) (μ : Measure (GG K n)) DP DN, 0 < n → IsSmoothBoundedCuspidal φ → μ.IsHaarMeasure →
  IsNormOneFundamentalDomain (n - 1) μ DP → IsNormOneFundamentalDomain 0 μ DN → IntegrableOn (fun h : GG K n => E.Z 1 l.le φ h.1) DN μ →
  ∫ h in DP, E.Z n l.le φ h.1 ∂μ = ∫ h in DN, E.Z 1 l.le φ h.1 ∂μ
variable (hS : Step) (hP : AveragedFourierExpansion) (hI : AsaiMirabolicConvergence)
include hS hP hI
theorem gen (hU : U E n) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (e : H →* G K (n + 1)) (μ' : Measure H) (he : IsClosedEmbedding e)
    (hr : G1 K (Fin (n + 1)) ≤ e.range) (hμ : μ'.IsHaarMeasure) {DP DN}
    (dP : IsFundamentalDomain ((ΓR K (n + 1) n).comap e) DP μ') (dN : IsFundamentalDomain ((ΓR K (n + 1) 0).comap e) DN μ')
    {F B : G K (n + 1) → ℂ} (mF : Measurable F) (mB : Measurable B) (iF : ∀ γ ∈ ΓR K (n + 1) n, ∀ g, F (γ * g) = F g)
    (iB : ∀ γ ∈ ΓR K (n + 1) 0, ∀ g, B (γ * g) = B g) (nF : IntegrableOn (fun x => F (e x)) DP μ')
    (nB : IntegrableOn (fun x => B (e x)) DN μ')
    (h : ∀ x, ∃ (m : ℕ) (l : n + 1 ≤ m) (φ : G L m → ℂ), IsSmoothBoundedCuspidal φ ∧ ∀ u (g : GG K n),
      F (uu u * em n.le_succ g.1 * x) = E.Z (n + 1) l φ (uu u * em n.le_succ g.1) ∧
      B (uu u * em n.le_succ g.1 * x) = E.Z 1 l φ (uu u * em n.le_succ g.1)) :
    ∫ x in DP, F (e x) ∂μ' = ∫ x in DN, B (e x) ∂μ' := by
  let μ : Measure (GG K n) := Measure.haar
  have hm : μ.IsHaarMeasure := inferInstance
  obtain ⟨ν, -, k⟩ := hS K n H e μ' μ he hr hμ hm
  obtain ⟨f, i⟩ := hI K L E n μ hm
  choose D hD using f
  rw [(k n le_rfl _ _ dP (hD n) F mF iF nF).2, (k 0 n.zero_le _ _ dN (hD 0) B mB iB nB).2]
  refine integral_congr_ae ((k 0 n.zero_le _ _ dN (hD 0) B mB iB nB).1.mono fun x hx => ?_)
  obtain ⟨m, l, φ, s, q⟩ := h x
  have hx' := hx.integral_prod_left
  simp only [fun u g => (q u g).1, fun u g => (q u g).2] at hx' ⊢
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  obtain ⟨γ, a, b⟩ := exists_coset_representatives_normOne (K := K) hn
  simp only [Z_one E hC hJ l hn s, integral_const, probReal_univ, one_smul] at hx' ⊢
  rw [← hU m l φ μ (D (n - 1)) (D 0) hn s hm (hD _) (hD _) hx']
  rw [setIntegral_eq_setIntegral_tsum (hD n) (hD (n - 1)) (Subgroup.comap_mono (ΓR_le (n.sub_le 1))) b (f := fun g => E.Z n (Nat.le_of_succ_le l) φ g.1)
    ((Z_cont E hC hJ n _ s).comp continuous_subtype_val).measurable (fun δ d z => ?_) (i m l φ _ hn s (hD _))]
  · exact integral_congr_ae (Eventually.of_forall fun g => hP K L E n m l φ γ hn s a g.1)
  · have := Z_rat E hC hJ (j := n - 1) (Nat.le_of_succ_le l) (by omega) s δ.1 d z.1
    rwa [show n - 1 + 1 = n by omega] at this
theorem u_all (n : ℕ) : U E n := by
  induction n with
  | zero => intro m l φ μ DP DN h; omega
  | succ n ih =>
    intro m l φ μ DP DN _ s hm dP dN i
    exact gen E hC hJ hS hP hI ih (G1 K (Fin (n + 1))).subtype μ isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal (by simp) hm dP dN
      (Z_cont E hC hJ _ _ s).measurable (Z_cont E hC hJ _ _ s).measurable (Z_rat E hC hJ _ l.le s)
      (Z_rat E hC hJ _ (by omega) s) ((hI K L E _ μ hm).2 m l φ _ n.succ_pos s dP) i
      fun x => ⟨m, l.le, _, RankinSelbergTheory.L2.smoothCuspidal_rightTranslate s _, fun u g => ⟨zetaIntegral_mul_right E hC hJ _ _ _ _ _, zetaIntegral_mul_right E hC hJ _ _ _ _ _⟩⟩
end AsaiHolomorphy
open AsaiHolomorphy RankinSelbergTheory.C2 in
theorem asaiUnfolding_of_averagedFourierExpansion (hC : Cmp) (hJ : Conj) (hS : Step) (hP : AveragedFourierExpansion) (hI : AsaiMirabolicConvergence) : AsaiUnfolding := by
  intro K L _ _ _ _ _ E n μ DP DN F B hm dP dN mF mB iF iB nF nB h
  refine gen E hC hJ hS hP hI (u_all E hC hJ hS hP hI n) (MonoidHom.id _) μ .id (fun x _ => ⟨x, rfl⟩) hm
    (by rw [Subgroup.comap_id]; exact dP) (by rw [Subgroup.comap_id]; exact dN) mF mB iF
    (fun γ a => iB γ (RankinSelbergTheory.Eu.uniT_jG_iff_mem_UA.2 (RankinSelbergTheory.Eu.ΓR_le a))) nF nB fun x => ?_
  obtain ⟨φ, s, q⟩ := h x
  refine ⟨n + 1, le_rfl, φ, s, fun u g => ?_⟩
  have un : SymplecticTransfer.UniT (jG (uu u)) := jG_unipotent u ▸ LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _
  simp only [Emb.Z, em_self, W_top]
  refine q _ ?_ ?_
  · rw [lr_N n.succ_pos _ un]
    funext j
    simp only [lr, rationalVector_lastBasisVector, act, eA_vecMul_eq_last_row n.succ_pos]
    show (jG (em _ g.1)).val _ j = _
    rw [toAdelicGL_blockEmbedding, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, dif_neg (by simp), map_one]
  · rw [ad_N _ un, ad, det_em]; exact mem_normOneSubgroup.1 g.2
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace AsaiHolomorphy
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ}
theorem mem_placesOver_iff_under_eq {v : Pl K} {w : Pl L} : w ∈ placesOver₃ L v ↔ w.under (𝓞 K) = v :=
  mem_placesOver_iff₃.trans ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h, fun h => h ▸ rfl⟩
theorem eventually_forall_placesOver {p : Pl L → Prop} (h : ∀ᶠ w in cofinite, p w) : ∀ᶠ v : Pl K in cofinite, ∀ w ∈ placesOver₃ L v, p w := by
  refine Filter.eventually_cofinite.2 (((Filter.eventually_cofinite.1 h).image fun w => w.under (𝓞 K)).subset fun v hv => ?_)
  simp only [mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, a, b⟩ := hv
  exact ⟨w, b, mem_placesOver_iff_under_eq.1 a⟩
theorem fib {h : Pl L → ℂ} (hf : (Function.mulSupport h).Finite) : ∏ᶠ w, h w = ∏ᶠ v : Pl K, ∏ w : placesOver₃ L v, h w.1 := by
  let S : Finset (Pl K) := hf.toFinset.image fun w => w.under (𝓞 K)
  rw [finprod_eq_prod_of_mulSupport_subset (s := S.biUnion (placesOver₃ L)), finprod_eq_prod_of_mulSupport_subset (s := S),
    Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun v _ => (Finset.prod_coe_sort _ _).symm
  · intro a _ b _ ne
    exact Finset.disjoint_left.2 fun w x y => ne ((mem_placesOver_iff_under_eq.1 x).symm.trans (mem_placesOver_iff_under_eq.1 y))
  · intro v hv
    obtain ⟨w, -, e⟩ := Finset.exists_ne_one_of_prod_ne_one hv
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨w.1, hf.mem_toFinset.2 e, mem_placesOver_iff_under_eq.1 w.2⟩)
  · intro w hw
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_image.2 ⟨w, hf.mem_toFinset.2 hw, rfl⟩, mem_placesOver_iff_under_eq.2 rfl⟩)
theorem lcm_ex {v : Pl K} (w : placesOver₃ L v) : WeilDeligneTheory.F.Ex (algebraMap K L) (lcm w) := (exists_completion_hom_of_mem_plOv w.2).choose_spec
theorem lcm_le {v : Pl K} (w : placesOver₃ L v) {b : Fv K v} (hb : ‖b‖ ≤ 1) : ‖lcm w b‖ ≤ 1 := by
  obtain ⟨e, -, he⟩ := (lcm_ex w).val (mem_placesOver_iff₃.1 w.2)
  rw [WeilDeligneTheory.F.nle, he]; exact pow_le_one₀ (by simp) (WeilDeligneTheory.F.nle.1 hb)
variable (E : Emb K L)
def W1 (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (v : Pl K) (g : GLv (Fin n) v) : ℂ := ∏ w : placesOver₃ L v, W w.1 (E.κv w g)
theorem κv_mul {v : Pl K} (w : placesOver₃ L v) (a b : GLv (Fin n) v) : E.κv w (a * b) = E.κv w a * E.κv w b := by
  simp only [Emb.κv, map_mul]; group
theorem κv_cont {v : Pl K} (w : placesOver₃ L v) : Continuous (E.κv w : GLv (Fin n) v → _) :=
  (continuous_const.mul (Units.continuous_iff.2 ⟨Units.continuous_val.matrix_map (lcm_ex w).1,
    Units.continuous_coe_inv.matrix_map (lcm_ex w).1⟩)).mul continuous_const
theorem localRankinSelbergIntegrand_eq_asaiLocalIntegrand (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ) (s) :
    LocalRankinSelbergIntegrand (W1 E W) (fun _ _ => 1) Φ s = fun v => E.Fl W (Φ v) s := by
  funext v g; simp only [LocalRankinSelbergIntegrand, W1, Emb.Fl, mul_one]
theorem le_of (hC : Cmp) (hn : 0 < n) {π : Cusp L (Fin n)} (u : π.Unitary) {W} (hW : Adm true π W)
    {Φ : ∀ v : Pl K, (Fin n → Fv K v) → ℂ} (hΦ : AdmΦ Φ) : EqualRankIntegral.EulerProductLocalData (fun _ => 1) (W1 E W) (fun _ _ => 1) Φ := by
  have m : ∀ w, W w ∈ Wh (π.loc w) (psi w) := fun w => C4.ψt w ▸ hW.1 w
  refine ⟨hn, fun v => continuous_finsetProd _ fun w _ => ((C4.gw facEx hn u w.1).cont (m _)).comp (κv_cont E w),
    fun _ => continuous_const, fun v => ((isLocalBruhatFamily_of_admissible hΦ).1 v).1.continuous, fun v a ha g => ?_, fun v a ha g => by simp, ?_,
    Eventually.of_forall fun _ => ⟨rfl, fun _ _ _ => rfl⟩, hΦ.2⟩
  · obtain ⟨p, q⟩ := (hC K L E n).2.2.2.2.2.2.2.2.2 v a ha
    simp only [W1, κv_mul, fun w : placesOver₃ L v => whittaker_unipotent_mul₅ (m w.1) (p w), Finset.prod_mul_distrib]
    congr 1
    exact (map_prod Circle.coeHom _ _).symm.trans (congrArg _ q)
  · filter_upwards [eventually_forall_placesOver (K := K) (hW.2.and (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ (E.D n).2))] with v h
    refine ⟨Finset.prod_eq_one fun w _ => by simp [Emb.κv, (h w.1 w.2).1.1], fun k hk g => Finset.prod_congr rfl fun w _ => ?_⟩
    rw [κv_mul]
    refine (h w.1 w.2).1.2 _ (mul_mem (mul_mem (h w.1 w.2).2 ?_) (inv_mem (h w.1 w.2).2)) _
    exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => lcm_le w ((SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 i j), fun i j => lcm_le w ((SymplecticTransfer.mem_integralGLSubgroup.1 hk).2 i j)⟩
theorem sc_smul {φ : G K n → ℂ} (s : IsSmoothBoundedCuspidal φ) (c : ℂ) : IsSmoothBoundedCuspidal (c • φ) := by
  obtain ⟨U, hU, hf⟩ := s.lev
  refine ⟨⟨⟨continuous_const.mul s.cont, fun γ g => by simp [s.inv]⟩, fun g b hb ν E q x => ?_⟩, RankinSelbergTheory.A1.smoothFunction_const_mul s.sm c,
    ⟨U, hU, fun u hu g => by simp [hf u hu]⟩, fun k => (s.bd k).elim fun B h => ⟨_, RankinSelbergTheory.A1.sem_const_mul s.sm h c⟩⟩
  exact (integral_const_mul c _).trans (mul_eq_zero_of_right c (s.cuspidalTranslate g b hb ν E q x))
theorem lr_mul {p x : G K n} (h : lr p = lr 1) : lr (p * x) = lr x := by
  rw [lr, act_mul, show act _ p = lr 1 from h, lr, act_one, lr]
theorem WK_congr_of_lr_eq (hn : 0 < n) (χ) {a b : G K n → ℂ} (h : ∀ p, lr p = lr 1 → a p = b p) {p} (hp : lr p = lr 1) :
    PartialWhittakerCoefficient χ 1 a p = PartialWhittakerCoefficient χ 1 b p := by
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have : SymplecticTransfer.UniT (jG u.1.1) := fun i j l =>
    (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 u.2 i j (Or.inl l)).trans (by simp [one_apply, eq_comm])
  simp only [h _ ((lr_N hn _ this p).trans hp)]
theorem WK_mul_of_uniT {A : G K n → ℂ} (h : IsMirabolicAutomorphic A) {a : G K n} (ha : SymplecticTransfer.UniT (jG a)) (g) :
    PartialWhittakerCoefficient (χK K) 1 A (a * g) = χK K (SymplecticTransfer.supA (jG a).val) * PartialWhittakerCoefficient (χK K) 1 A g :=
  W_V (k := 1) LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK h (v := ⟨a, mem_normOneSubgroup.2 ((mul_one a ▸ ad_N a ha 1).trans (by simpa using ad_rat (K := K) (ι := Fin n) 1))⟩)
    (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.2 fun i j l => (ha i j (Fin.le_def.2 (by omega))).trans (by simp [one_apply, eq_comm])) g
set_option maxHeartbeats 800000 in
theorem glob (hC : Cmp) (hJ : Conj) (hU : AsaiUnfolding) (hT : KirillovKernelExistence) (hH : Hol) {π : Cusp L (Fin (n + 1))} (u : π.Unitary)
    (μ : Measure (G K (n + 1))) (hμ : μ.IsHaarMeasure) {DN} (dN : IsRationalFundamentalDomain 0 μ DN) {Ω} (hΩ : Ω ∈ 𝓝 (1 : ArchimedeanGL₃ L (n + 1))) :
    ∃ f, IsKirillovTestFunction Ω f ∧ ∀ W (Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ), Adm true π W → AdmΦ Φ → ∃ I : ℂ → ℂ,
      DifferentiableOn ℂ I {s | 1 < s.re} ∧ ∀ s : ℂ, 1 < s.re →
        IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ →
        I s = ∫ g in DN, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g ∂μ := by
  have hn := n.succ_pos
  obtain ⟨f, kf, T⟩ := hT L (n + 1) hn Ω hΩ
  refine ⟨f, kf, fun W Φ hW hΦ => ?_⟩
  obtain ⟨w, -, w1, -, fa⟩ := (facEx L (n + 1) π true hn u).2.2
  obtain ⟨φ, -, sφ, eφ⟩ := fa π u (facEx L (n + 1) π true hn u).2.1 W hW
  obtain ⟨A, cA, pA, tA, wA, bA⟩ := T φ sφ
  obtain ⟨DP, dP⟩ := (RankinSelbergTheory.L2.exists_fundamentalDomain_holds K (n + 1) μ hμ).1 n
  obtain ⟨c1, c2, -, -, c5, c6, c7, c8, c9, -⟩ := hC K L E (n + 1)
  have sb := (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨M, β, M0, β0, hb⟩ := sb.lev
  let b : G K (n + 1) → ℂ := fun g => pf Φ (fin (lr g))
  have cb' : Continuous b := sb.1.continuous.comp (continuous_pi fun i => ((continuous_apply i).comp lr_cont).snd)
  let F : G K (n + 1) → ℂ := fun g => A (E.ι g * (E.D _)⁻¹) * b g
  have cF : Continuous F := (cA.comp (c1.mul continuous_const)).mul cb'
  obtain ⟨i, d⟩ := hH K (n + 1) μ DP F M hn hμ dP cF.measurable M0 fun N => by
    obtain ⟨C, hC⟩ := bA (E.D _)⁻¹ N
    have m0 : ∀ {X : Type} [Field X] [NumberField X] (g : G X (n + 1)), 0 ≤ m1 g := fun g =>
      le_min zero_le_one (le_min (normalizedMinimalVector_pos g).le (normalizedMinimalVector_pos _).le)
    refine ⟨|C| * β, fun g => ?_⟩
    by_cases e : b g = 0
    · simp only [F, e, mul_zero, norm_zero]
      have := m0 g; have := wt_nonneg M N (lr g); positivity
    have lv : Lev M (lr g) := (hb _).2 e
    have w1 : wt M N (lr (E.ι g)) = wt M N (lr g) := by rw [(c5 g).2.1, c6]
    have lv' : Lev M (lr (E.ι g)) := by
      by_contra z
      rw [wt, if_neg z, wt, if_pos lv] at w1
      exact absurd w1.symm (by positivity)
    have k : ‖A (E.ι g * (E.D _)⁻¹)‖ ≤ |C| * m1 g ^ N * wt M N (lr g) := by
      refine (hC _).trans ?_
      rw [← w1, wt, if_pos lv']
      refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (m0 _) ?_ N) (pow_nonneg (m0 _) N)
        (abs_nonneg C)) (by positivity)
      exact min_le_min_left _ (min_le_min ((c5 g).2.2 hn).1 ((c5 g).2.2 hn).2)
    rw [norm_mul]
    exact (mul_le_mul k (hb _).1 (norm_nonneg _) ((norm_nonneg _).trans k)).trans_eq (by ring)
  refine ⟨_, d, fun s hs hi => ?_⟩
  have LE := le_of E hC hn u hW hΦ
  have eB : ∀ g, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g =
      PartialWhittakerCoefficient (χK L) 1 A (E.κ g) * b g * (ad g : ℂ) ^ s := fun g => by
    have := LE.global_integrand_eq_pureTensor_equalRank (fun h => f (E.κI h)) (fun _ => 1) (fun _ => 1) s g
    simp only [mul_one, one_mul, finprod_one, localRankinSelbergIntegrand_eq_asaiLocalIntegrand] at this
    rw [← this, show E.κ g = ((E.κ g).1, (E.κ g).2) from rfl, wA, show χK L = χb L true from rfl, eφ, pW, w1, one_mul,
      fib (K := K) (LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS hW.2 _), (c7 g).1]
    simp only [(c7 g).2, mul_assoc]
    rfl
  have κm : ∀ a b : G K (n + 1), E.κ (a * b) = E.κ a * E.κ b := fun a b => by simp only [Emb.κ, map_mul]; group
  have cκ : Continuous (E.κ : G K (n + 1) → _) := (continuous_const.mul c1).mul continuous_const
  simp only [eB] at hi ⊢
  rw [funext eB] at hi
  refine hU K L E n μ DP DN _ _ hμ dP dN (cF.mul (ad_cpow_cont s)).measurable
    ((((W_cont LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK cA 1).comp cκ).mul cb').mul (ad_cpow_cont s)).measurable ?_ ?_ (i s hs) hi fun x => ?_
  · intro γ a g
    simp only [F, b, lr_P hn γ a, ad_P γ a]
    obtain ⟨γ, a, rfl⟩ := a
    rw [map_mul, c2, mul_assoc (rationalToAdelicGL₄ L _ _), pA _ (mem_ΓR.2 fun i k hi hk => ?_)]
    show algebraMap K L (γ.val i k) = _
    rw [a i k hi hk]; split_ifs <;> simp
  · intro a ha g
    simp only [b, lr_N hn a ha, ad_N a ha, κm]
    rw [WK_mul_of_uniT (mirabolicAutomorphic_of_continuous_of_invariant cA pA) (c8 a ha).1, (c8 a ha).2, one_mul]
  · obtain ⟨φ', s', e'⟩ := tA (E.ι x * (E.D _)⁻¹)
    refine ⟨(b x * (ad x : ℂ) ^ s) • φ', sc_smul s' _, fun g h1 h2 => ?_⟩
    have l' : lr (E.ι g) = lr 1 := by rw [(c5 g).2.1, h1, ← (c5 1).2.1, map_one]
    have e1 : b (g * x) = b x := by simp only [b, lr_mul h1]
    rw [e1, ad_mul, h2, one_mul]
    constructor
    · simp only [F, e1, map_mul, mul_assoc, e' _ l', Pi.smul_apply, smul_eq_mul]; ring
    · have : _ = PartialWhittakerCoefficient (χK L) 1 A (E.D _ * _) := (hJ L E.δ).2.1 _ A cA pA (E.ι g * (E.ι x * (E.D _)⁻¹))
      rw [Emb.κ, mul_assoc (E.D _), map_mul, mul_assoc (E.ι g), ← this,
        show PartialWhittakerCoefficient (χa E.δ) 1 A (E.ι g * (E.ι x * (E.D _)⁻¹)) = PartialWhittakerCoefficient (χa E.δ) 1 (SymplecticTransfer.rt (E.ι x * (E.D _)⁻¹) A) (E.ι g) by
          simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc], WK_congr_of_lr_eq hn _ (a := SymplecticTransfer.rt _ A) (b := φ') (fun p hp => e' p hp) l']
      simp only [PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
end AsaiHolomorphy
end CMBaseChange
end
end
section
open NumberField Module
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK trI archimedeanTrace_rational archimedeanTrace_add)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem isTotallyComplex_of_extension (h : IsTotallyComplex K) : IsTotallyComplex L := ⟨fun w => by
  by_contra c
  exact (InfinitePlace.not_isComplex_iff_isReal.2 ((InfinitePlace.not_isComplex_iff_isReal.1 c).comap (algebraMap K L)))
    (h.isComplex _)⟩
def complexPlaceComap (h : IsTotallyComplex K) (w : CP L) : CP K := ⟨w.1.comap (algebraMap K L), h.isComplex _⟩
theorem cmp_surj (h : IsTotallyComplex K) : Function.Surjective (complexPlaceComap (L := L) h) := fun u => by
  obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (k := K) (K := L) u.1
  exact ⟨⟨w, (isTotallyComplex_of_extension h).isComplex w⟩, Subtype.ext hw⟩
open Classical in
def cj (h : IsTotallyComplex K) (w : CP L) : ℂ →+* ℂ :=
  if w.1.embedding.comp (algebraMap K L) = (complexPlaceComap h w).1.embedding then RingHom.id ℂ else starRingEnd ℂ
theorem norm_placeConj (h : IsTotallyComplex K) (w : CP L) (z : ℂ) : ‖cj h w z‖ = ‖z‖ := by
  unfold cj; split_ifs <;> simp
theorem placeConj_real_smul (h : IsTotallyComplex K) (w : CP L) (r : ℝ) (z : ℂ) : cj h w (r • z) = r • cj h w z := by
  unfold cj; split_ifs <;> simp
theorem placeConj_embedding_eq (h : IsTotallyComplex K) (w : CP L) (a : K) : cj h w (coE (complexPlaceComap h w) a) = coE w (algebraMap K L a) := by
  have e : (complexPlaceComap h w).1 = InfinitePlace.mk (w.1.embedding.comp (algebraMap K L)) := by
    show w.1.comap _ = _
    rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  unfold cj coE
  split_ifs with c
  · rw [← c]; rfl
  · rcases InfinitePlace.embedding_mk_eq (w.1.embedding.comp (algebraMap K L)) with g | g
    · rw [← e] at g; exact absurd g.symm c
    · rw [← e] at g; rw [g]; simp [ComplexEmbedding.conjugate_coe_eq]
def InfiniteAdeleMap₂ (h : IsTotallyComplex K) : ArchimedeanCompletionProduct K →+* ArchimedeanCompletionProduct L :=
  (RingHom.pi fun w : RP L => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 ((isTotallyComplex_of_extension h).isComplex _))).prod
    (RingHom.pi fun w : CP L => (cj h w).comp ((Pi.evalRingHom _ (complexPlaceComap h w)).comp (RingHom.snd _ _)))
theorem infiniteAdeleMap_snd (h : IsTotallyComplex K) (x : ArchimedeanCompletionProduct K) (w : CP L) : (InfiniteAdeleMap₂ h x).2 w = cj h w (x.2 (complexPlaceComap h w)) := rfl
theorem empty_case (h : IsTotallyComplex K) : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (h.isComplex _) w.2⟩
theorem norm_eq_norm_snd_of_isTotallyComplex (h : IsTotallyComplex K) (x : ArchimedeanCompletionProduct K) : ‖x‖ = ‖x.2‖ := by
  have := empty_case h
  rw [Prod.norm_def, max_eq_right]
  rw [Subsingleton.elim x.1 0, norm_zero]; exact norm_nonneg _
theorem norm_infiniteAdeleMap (h : IsTotallyComplex K) (x : ArchimedeanCompletionProduct K) : ‖InfiniteAdeleMap₂ (L := L) h x‖ = ‖x‖ := by
  rw [norm_eq_norm_snd_of_isTotallyComplex (isTotallyComplex_of_extension h), norm_eq_norm_snd_of_isTotallyComplex h]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => ?_)
  · rw [infiniteAdeleMap_snd, norm_placeConj]; exact norm_le_pi_norm _ _
  · obtain ⟨w, rfl⟩ := cmp_surj (L := L) h u
    rw [← norm_placeConj h w, ← infiniteAdeleMap_snd]; exact norm_le_pi_norm (InfiniteAdeleMap₂ h x).2 w
theorem infiniteAdeleMap_smul (h : IsTotallyComplex K) (r : ℝ) (x : ArchimedeanCompletionProduct K) : InfiniteAdeleMap₂ (L := L) h (r • x) = r • InfiniteAdeleMap₂ h x := by
  have := empty_case (isTotallyComplex_of_extension (L := L) h)
  refine Prod.ext (Subsingleton.elim _ _) (funext fun w => ?_)
  exact placeConj_real_smul h w r _
theorem infiniteAdeleMap_diagonal (h : IsTotallyComplex K) (a : K) : InfiniteAdeleMap₂ (L := L) h (φK K a).1 = (φK L (algebraMap K L a)).1 := by
  have := empty_case (isTotallyComplex_of_extension (L := L) h)
  exact Prod.ext (Subsingleton.elim _ _) (funext fun w => placeConj_embedding_eq h w a)
def trL (F : Type) [Field F] [NumberField F] : ArchimedeanCompletionProduct F →ₗ[ℝ] ℝ where
  toFun := trI
  map_add' := archimedeanTrace_add
  map_smul' r x := by
    simp only [trI, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
      Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by ring
theorem tr_tower (z : L) (a : K) : trI (φK K (Algebra.trace K L z * a)).1 = trI (φK L (z * algebraMap K L a)).1 := by
  rw [archimedeanTrace_rational, archimedeanTrace_rational, ← Algebra.trace_trace (S := K) (T := L) (z * algebraMap K L a), mul_comm z, ← Algebra.smul_def,
    map_smul, smul_eq_mul, mul_comm]
theorem tr_key (h : IsTotallyComplex K) (z : L) (x : ArchimedeanCompletionProduct K) :
    trI ((φK L z).1 * InfiniteAdeleMap₂ h x) = trI ((φK K (Algebra.trace K L z)).1 * x) := by
  let Rl : ArchimedeanCompletionProduct K →ₗ[ℝ] ArchimedeanCompletionProduct L := { toFun := InfiniteAdeleMap₂ h, map_add' := map_add _, map_smul' := infiniteAdeleMap_smul h }
  let T₁ : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (trL L).comp ((LinearMap.mulLeft ℝ (φK L z).1).comp Rl)
  let T₂ : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (trL K).comp (LinearMap.mulLeft ℝ (φK K (Algebra.trace K L z)).1)
  have : T₁ = T₂ := (mixedEmbedding.latticeBasis K).ext fun i => by
    rw [mixedEmbedding.latticeBasis_apply]
    show trI ((φK L z).1 * InfiniteAdeleMap₂ h (φK K _).1) = trI ((φK K _).1 * (φK K _).1)
    rw [infiniteAdeleMap_diagonal, ← Prod.fst_mul, ← Prod.fst_mul, ← map_mul, ← map_mul]
    exact (tr_tower _ _).symm
  exact LinearMap.congr_fun this x
theorem ex_δ (h2 : finrank K L = 2) : ∃ δ : Lˣ, Algebra.trace K L δ = 0 ∧ ∀ z, Algebra.trace K L z = 0 → ∃ c : K, c • (δ : L) = z := by
  have s := Algebra.trace_surjective K L
  have k := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [LinearMap.range_eq_top.2 s, finrank_top, h2, finrank_self] at k
  obtain ⟨v, hv, hall⟩ := finrank_eq_one_iff'.1 (show finrank K (LinearMap.ker (Algebra.trace K L)) = 1 by omega)
  have hv' : (v : L) ≠ 0 := fun e => hv (Subtype.ext e)
  refine ⟨Units.mk0 _ hv', v.2, fun z hz => ?_⟩
  obtain ⟨c, hc⟩ := hall ⟨z, hz⟩
  exact ⟨c, congrArg Subtype.val hc⟩
theorem trace_eq_zero_of_forall_infiniteTrace_eq_zero (h : IsTotallyComplex K) (z : L) (hz : ∀ x : ArchimedeanCompletionProduct K, trI ((φK L z).1 * InfiniteAdeleMap₂ h x) = 0) : Algebra.trace K L z = 0 := by
  by_contra c
  have := hz (φK K (Algebra.trace K L z)⁻¹).1
  rw [tr_key, ← Prod.fst_mul, ← map_mul, mul_inv_cancel₀ c, map_one, ] at this
  have e := archimedeanTrace_rational (1 : K)
  rw [map_one, this] at e
  have t : Algebra.trace ℚ K 1 = finrank ℚ K := by simpa using Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  rw [t] at e
  have : (finrank ℚ K : ℝ) = 0 := by exact_mod_cast e.symm
  exact (finrank_pos (R := ℚ) (M := K)).ne' (by exact_mod_cast this)
theorem absDegree_eq_two_mul_of_finrank_eq_two (h2 : finrank K L = 2) : dK L = 2 * dK K := by
  have a : ∀ (F : Type) [Field F] [NumberField F], dK F = finrank ℚ F := fun F _ _ => by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
    unfold dK InfinitePlace.nrRealPlaces InfinitePlace.nrComplexPlaces
    congr!
  rw [a, a, ← finrank_mul_finrank ℚ K L, h2, mul_comm]
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ diagonal_mem_integralGL_iff mem_integralGLSubgroup δnh integralVectorIndicator eA IsCasselmanShalika)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
section loc
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ} {v : Pl K} {w : Pl L}
theorem map_K (f : Fv K v →+* Fv L w) (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) :
    GeneralLinearGroup.map f k ∈ IntegralGLSubgroup w (Fin n) := by
  obtain ⟨a, b⟩ := mem_integralGLSubgroup.1 hk
  refine mem_integralGLSubgroup.2 ⟨fun i j => hf _ (a i j), fun i j => ?_⟩
  rw [← map_inv]; exact hf _ (b i j)
theorem map_diagonalGL₃ (f : Fv K v →+* Fv L w) (t : Fin n → (Fv K v)ˣ) :
    GeneralLinearGroup.map f (dg t) = dg fun i => Units.map f.toMonoidHom (t i) :=
  Units.ext (Matrix.ext fun i j => by
    by_cases e : i = j
    · subst e; simp [diagonalGL_val]
    · simp [diagonalGL_val, e])
theorem map_t (f : Fv K v →+* Fv L w) (hn : ‖f (unif v).val‖ = (qv w)⁻¹) (μ : Fin n → ℤ) :
    ∃ k ∈ IntegralGLSubgroup w (Fin n), GeneralLinearGroup.map f (tμ n v μ) = tμ n w μ * k := by
  let c : (Fv L w)ˣ := (unif w)⁻¹ * Units.map f.toMonoidHom (unif v)
  have c1 : ‖c.val‖ = 1 := by
    have := SymplecticTransfer.residueCard_pos₃ w
    simp only [c, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, SymplecticTransfer.norm_unif]
    show _ * ‖f (unif v).val‖ = 1
    rw [hn]; field_simp
  refine ⟨dg fun i => c ^ μ i, diagonal_mem_integralGL_iff.2 fun i => ?_, ?_⟩
  · rw [Units.val_zpow_eq_zpow_val, norm_zpow, c1, _root_.one_zpow]
  · rw [tμ, tμ, map_diagonalGL₃, ← diagonalGL_mul₂]
    congr 1; funext i
    simp only [Pi.mul_apply, c, mul_zpow, map_zpow, _root_.inv_zpow, mul_inv_cancel_left]
end loc
section emb
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {v : Pl K}
variable (L) in
def GdU (v : Pl K) : Prop := ∀ w : placesOver₃ L v, (∀ x, ‖x‖ ≤ 1 → ‖lcm w x‖ ≤ 1) ∧ ‖lcm w (unif v).val‖ = (qv w.1)⁻¹
theorem Spl.gd (h : Spl L v) : GdU L v := fun w => by
  obtain ⟨q, e⟩ := h.2 w
  exact ⟨fun x hx => (e x).trans_le hx, by rw [e, SymplecticTransfer.norm_unif, q]⟩
theorem Ine.gd (h : Ine L v) : GdU L v := fun w => by
  obtain ⟨q, e⟩ := h.2 w
  exact ⟨fun x hx => by rw [e]; exact pow_le_one₀ (norm_nonneg _) hx, by rw [e, SymplecticTransfer.norm_unif, q, inv_pow]⟩
namespace Emb
variable (E : Emb K L)
theorem D_eq (w : Pl L) : cp w (E.D n).2 = dg fun i : Fin n => Units.map (algebraMap L (Fv L w)).toMonoidHom (E.δ ^ (n - 1 - i.val)) :=
  Units.ext (Matrix.ext fun i j => by
    by_cases e : i = j
    · subst e; simp [D, diagonalPowerMatrix₂, rationalToAdelicGL₄, diagonalGL_val]; rfl
    · simp [D, diagonalPowerMatrix₂, rationalToAdelicGL₄, diagonalGL_val, e])
theorem D_K {w : Pl L} (hd : ‖algebraMap L (Fv L w) E.δ‖ = 1) : cp w (E.D n).2 ∈ IntegralGLSubgroup w (Fin n) := by
  rw [D_eq]
  refine diagonal_mem_integralGL_iff.2 fun i => ?_
  simp [hd]
theorem κv_mul (w : placesOver₃ L v) (g h : GLv (Fin n) v) : E.κv w (g * h) = E.κv w g * E.κv w h := by
  simp only [κv, map_mul]; group
theorem κv_one (w : placesOver₃ L v) : E.κv w (1 : GLv (Fin n) v) = 1 := by simp [κv]
theorem κv_K (hg : GdU L v) (w : placesOver₃ L v) (hd : ‖algebraMap L (Fv L w.1) E.δ‖ = 1) {k : GLv (Fin n) v}
    (hk : k ∈ IntegralGLSubgroup v (Fin n)) : E.κv w k ∈ IntegralGLSubgroup w.1 (Fin n) :=
  mul_mem (mul_mem (E.D_K hd) (map_K _ (hg w).1 hk)) (inv_mem (E.D_K hd))
theorem κv_t (hg : GdU L v) (w : placesOver₃ L v) (hd : ‖algebraMap L (Fv L w.1) E.δ‖ = 1) (μ : Fin n → ℤ) {k : GLv (Fin n) v}
    (hk : k ∈ IntegralGLSubgroup v (Fin n)) : ∃ k' ∈ IntegralGLSubgroup w.1 (Fin n), E.κv w (tμ n v μ * k) = tμ n w.1 μ * k' := by
  obtain ⟨c, hc, e⟩ := map_t (lcm w) (hg w).2 μ
  refine ⟨c * E.κv w k, mul_mem hc (E.κv_K hg w hd hk), ?_⟩
  have cm : cp w.1 (E.D n).2 * GeneralLinearGroup.map (lcm w) (tμ n v μ) =
      GeneralLinearGroup.map (lcm w) (tμ n v μ) * cp w.1 (E.D n).2 := by
    rw [D_eq, tμ, map_diagonalGL₃, diagonalGL_comm₂]
  rw [κv_mul, ← mul_assoc, ← e]
  have : E.κv w (tμ n v μ) = GeneralLinearGroup.map (lcm w) (tμ n v μ) := by
    rw [κv, cm, mul_inv_cancel_right]
  rw [this]
end Emb
end emb
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif dg diagonalGL_val diagonalGL_mul₂ diagonalGL_comm₂ diagonal_mem_integralGL_iff mem_integralGLSubgroup δnh integralVectorIndicator eA IsCasselmanShalika lastZ normalizedHaar)
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add normDetPow_of_mem_integralGL)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN lm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
section gen
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
abbrev NonnegDominantWeight (n : ℕ) := {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ lastZ μ}
set_option synthInstance.maxHeartbeats 400000 in
theorem gen_int {f : GLv (Fin n) v → ℂ} {c : (Fin n → ℤ) → ℂ} {A : ℂ}
    (hf : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (tμ n v μ * k) = δnh v μ ^ 2 * c μ)
    (h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → c μ = 0) (hA : HasSum (fun μ : NonnegDominantWeight n => c μ.1) A) :
    AutomorphicRepresentationsGL.intN f = A := by
  have a := (Subtype.val_injective.hasSum_iff (f := c) fun μ e => h0 μ fun z => e ⟨⟨μ, z⟩, rfl⟩).1 hA
  refine Eq.trans (tsum_congr fun μ => ?_) a.tsum_eq
  have : (δnh v μ : ℂ) ≠ 0 := by exact_mod_cast (LocalHarmonicAnalysis.Sph.δnh_pos μ).ne'
  simp only [hf μ _ (Subtype.prop _), integral_const, probReal_univ, one_smul]
  push_cast; field_simp
set_option synthInstance.maxHeartbeats 400000 in
theorem gen_abs {f : GLv (Fin n) v → ℂ} {c : (Fin n → ℤ) → ℂ} {S : ℝ} (hc : Continuous f)
    (hf : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), f (tμ n v μ * k) = δnh v μ ^ 2 * c μ)
    (h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → c μ = 0) (hS : HasSum (fun μ : NonnegDominantWeight n => ‖c μ.1‖) S) :
    ∫⁻ g, ‖f g‖ₑ ∂mN n v = ENNReal.ofReal S := by
  have s3 := (Subtype.val_injective.hasSum_iff (f := fun μ => ‖c μ‖) fun μ e => by
    simp only [h0 μ fun z => e ⟨⟨μ, z⟩, rfl⟩, norm_zero]).1 hS
  rw [lm (fun g => ‖f g‖ₑ) hc.enorm.measurable, ← s3.tsum_eq]
  refine Eq.trans (tsum_congr fun μ => ?_) (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s3.summable).symm
  have := LocalHarmonicAnalysis.Sph.δnh_pos (v := v) μ
  simp only [hf μ _ (Subtype.prop _), lintegral_const, measure_univ, mul_one]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg this.le, inv_mul_cancel_left₀ (by positivity)]
theorem gen_real {f : GLv (Fin n) v → ℂ} {S : ℝ} (hc : Continuous f) (hS0 : 0 ≤ S)
    (h : ∫⁻ g, ‖f g‖ₑ ∂mN n v = ENNReal.ofReal S) :
    Integrable f (mN n v) ∧ ∫ g, ‖f g‖ ∂mN n v = S := by
  refine ⟨⟨hc.aestronglyMeasurable, by rw [HasFiniteIntegral, h]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hc.aestronglyMeasurable, h, ENNReal.toReal_ofReal hS0]
theorem modulusNegHalf_eq_of_qv_eq {w : Pl F} {K : Type} [Field K] [NumberField K] {v : Pl K} (h : qv w = qv v) (μ : Fin n → ℤ) : δnh w μ = δnh v μ := by
  rw [SymplecticTransfer.δnh, SymplecticTransfer.δnh, h]
theorem modulusNegHalf_eq_sq_of_qv_eq_sq {w : Pl F} {K : Type} [Field K] [NumberField K] {v : Pl K} (h : qv w = qv v ^ 2) (μ : Fin n → ℤ) :
    δnh w μ = δnh v μ ^ 2 := by
  rw [SymplecticTransfer.δnh, SymplecticTransfer.δnh, h, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_natCast (qv v) 2, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ v).le, ← Real.rpow_natCast (_ ^ _) 2,
    ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ v).le, mul_comm]
end gen
section emb
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {v : Pl K}
namespace Emb
variable (E : Emb K L) (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (α : Pl L → Fin n → ℂ)
def fU (g : GLv (Fin n) v) : ℂ := (∏ w : placesOver₃ L v, W w.1 (E.κv w g)) * integralVectorIndicator n v (eA n _ ᵥ* g.val)
variable (L) in
def AsaiLocalHypotheses (v : Pl K) (E : Emb K L) (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (α : Pl L → Fin n → ℂ) : Prop :=
  ∀ w ∈ placesOver₃ L v, ‖algebraMap L (Fv L w) E.δ‖ = 1 ∧ IsCasselmanShalika (psi w) (α w) (W w)
variable {E W α}
theorem asaiLocalIntegrand_eq_mul_normDet (s : ℂ) (g : GLv (Fin n) v) : E.Fl W (integralVectorIndicator n v) s g = E.fU W g * SymplecticTransfer.E2.nd s g := rfl
theorem fU_mul_of_mem_integralGL (hg : GdU L v) (h : AsaiLocalHypotheses L v E W α) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (g : GLv (Fin n) v) :
    E.fU W (g * k) = E.fU W g := by
  unfold fU
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [κv_mul, cs_K (h w.1 w.2).2 (E.κv_K hg w (h w.1 w.2).1 hk)]
  · rw [Units.val_mul, ← vecMul_vecMul, integralVectorIndicator, integralVectorIndicator, LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hk]
theorem continuous_unramifiedIntegrand (hg : GdU L v) (h : AsaiLocalHypotheses L v E W α) : Continuous (E.fU W : GLv (Fin n) v → ℂ) :=
  (SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨_, SymplecticTransfer.integralGLSubgroup_open, fun k hk => funext fun g => fU_mul_of_mem_integralGL hg h hk g⟩ :
    SymplecticTransfer.FSmooth (E.fU W : GLv (Fin n) v → ℂ)).isLocallyConstant.continuous
theorem fU_torus_mul_eq_prod_sch (hg : GdU L v) (h : AsaiLocalHypotheses L v E W α) (μ : Fin n → ℤ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) :
    E.fU W (tμ n v μ * k) = (∏ w : placesOver₃ L v, (δnh w.1 μ : ℂ) * LocalHarmonicAnalysis.Sph.dominantSchur μ (α w.1)) * if 0 ≤ lastZ μ then 1 else 0 := by
  unfold fU
  rw [one_t μ hk]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  obtain ⟨k', hk', e⟩ := E.κv_t hg w (h w.1 w.2).1 μ hk
  rw [e, cs_t (h w.1 w.2).2 _ hk']
theorem fU_one_eq_one (hg : GdU L v) (h : AsaiLocalHypotheses L v E W α) : E.fU W (1 : GLv (Fin n) v) = 1 := by
  have : (integralVectorIndicator n v (eA n _ ᵥ* (1 : GLv (Fin n) v).val)) = 1 := by
    have := one_t (v := v) (0 : Fin n → ℤ) (one_mem _)
    rw [if_pos (lastZ_nonneg (μ := (0 : Fin n → ℤ)) fun _ => le_rfl), mul_one, show tμ n v (0 : Fin n → ℤ) = 1 from Units.ext (Matrix.ext fun i j => by by_cases e : i = j <;> simp [tμ, diagonalGL_val, e])] at this
    exact this
  unfold fU
  rw [this, mul_one]
  exact Finset.prod_eq_one fun w _ => by rw [κv_one, cs_one (h w.1 w.2).2]
theorem asaiLocalIntegrand_mul_integralGL (hg : GdU L v) (h : AsaiLocalHypotheses L v E W α) (s : ℂ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (g : GLv (Fin n) v) :
    E.Fl W (integralVectorIndicator n v) s (g * k) = E.Fl W (integralVectorIndicator n v) s g := by
  rw [asaiLocalIntegrand_eq_mul_normDet, asaiLocalIntegrand_eq_mul_normDet, fU_mul_of_mem_integralGL hg h hk, normDetPow_mul, normDetPow_of_mem_integralGL _ hk, mul_one]
theorem asaiLocalIntegrand_one (hg : GdU L v) (h : AsaiLocalHypotheses L v E W α) (s : ℂ) : E.Fl W (integralVectorIndicator n v) s (1 : GLv (Fin n) v) = 1 := by
  rw [asaiLocalIntegrand_eq_mul_normDet, fU_one_eq_one hg h]; simp [SymplecticTransfer.E2.nd]
end Emb
end emb
end CMBaseChange
end
end
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL RankinSelbergTheory
variable {n m : ℕ} {P : Type}
theorem eval_eulerPolynomial_ofFn (α : Fin n → ℂ) (x : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ (ms α)).eval x = ∏ i, (1 - α i * x) := by
  have : AutomorphicTensorProduct.eulerPolynomial₂ (ms α) = ∏ i, (1 - C (α i) * X) := by
    simp only [AutomorphicTensorProduct.eulerPolynomial₂, ms, Multiset.map_map]; rfl
  rw [this, eval_prod]; simp
theorem eval_eulerPolynomial_tensor (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.tens (ms α) (ms β))).eval x = eul α β x := by
  have : AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.tens (ms α) (ms β)) = ∏ i, ∏ j, (1 - C (α i * β j) * X) := by
    simp only [AutomorphicTensorProduct.eulerPolynomial₂, AutomorphicTensorProduct.tens, ms, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]; rfl
  rw [this, eval_prod, eul]; simp [eval_prod]
theorem pairs_prod (α : Fin n → ℂ) (g : ℂ → ℂ) :
    (((ms α).powersetCard 2).map fun T => g T.prod).prod = ∏ i, ∏ j ∈ Finset.Ioi i, g (α i * α j) := by
  have e : (((ms α).powersetCard 2).map fun T => g T.prod).prod = ∏ T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)), g (∏ i ∈ T, α i) := by
    rw [Multiset.powersetCard_map, Multiset.map_map, ← Finset.map_val_val_powersetCard, Multiset.map_map]; rfl
  rw [e, Finset.prod_sigma']
  refine (Finset.prod_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_).symm
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at h
    simp [Finset.mem_powersetCard, Finset.card_pair h.ne]
  · rintro ⟨i, j⟩ ha ⟨i', j'⟩ hb e
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at ha hb
    have h1 : i ∈ ({i', j'} : Finset (Fin n)) := e ▸ (by simp)
    have h2 : j ∈ ({i', j'} : Finset (Fin n)) := e ▸ (by simp)
    rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    all_goals first | rfl | exact (lt_irrefl _ ha).elim | exact (lt_irrefl _ hb).elim | exact (lt_asymm ha hb).elim
  · intro T hT
    obtain ⟨x, y, ne, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hT).2
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨⟨x, y⟩, by simpa using l, rfl⟩
    · exact ⟨⟨y, x⟩, by simpa using l, Finset.pair_comm _ _⟩
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi] at h
    simp only [Finset.prod_pair h.ne]
theorem eval_inertAsaiPolynomial (α : Fin n → ℂ) (x : ℂ) : (asP (ms α)).eval x = (∏ i, (1 - α i * x)) * ∏ i, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * x ^ 2) := by
  rw [asP, eval_mul, eval_eulerPolynomial_ofFn, expand_eval]
  congr 1
  have := pairs_prod α fun a => 1 - a * x ^ 2
  rw [← this, AutomorphicTensorProduct.eulerPolynomial₂, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp
theorem asaiEulerPolynomial_singleton {a : P} (t : P → Multiset ℂ) : asaiEulerPolynomial {a} t = asP (t a) := by
  rw [asaiEulerPolynomial, dif_neg, Finset.prod_singleton]
  rintro ⟨p, h, e⟩
  have a1 : p.1 ∈ ({a} : Finset P) := e ▸ by simp
  have a2 : p.2 ∈ ({a} : Finset P) := e ▸ by simp
  exact h ((Finset.mem_singleton.1 a1).trans (Finset.mem_singleton.1 a2).symm)
theorem prod_two {O : Finset P} {a b : P} (hab : a ≠ b) (hO : O = {a, b}) (ha : a ∈ O) (hb : b ∈ O) (h : O → ℂ) :
    ∏ w : O, h w = h ⟨a, ha⟩ * h ⟨b, hb⟩ := by
  let h' : P → ℂ := fun x => if hx : x ∈ O then h ⟨x, hx⟩ else 1
  have e : ∏ w : O, h w = ∏ w : O, h' w.1 := Finset.prod_congr rfl fun w _ => by simp [h']
  rw [e, Finset.prod_coe_sort O h']
  nth_rw 1 [hO]
  rw [Finset.prod_pair hab]
  simp [h', ha, hb]
end CMBaseChange
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv lastZ δnh integralVectorIndicator schur)
open SymplecticTransfer.E2 (normDetPow_mul normDetPow_of_mem_integralGL)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN Xs residueCardNegPow_ne_zero)
open LocalHarmonicAnalysis.Sph (dominantSchur)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {v : Pl K}
  {E : Emb K L} {W : ∀ w : Pl L, GLv (Fin n) w → ℂ} {α : Pl L → Fin n → ℂ} {R : ℝ}
abbrev UnramifiedAsaiIntegralFormula (E : Emb K L) (W : ∀ w : Pl L, GLv (Fin n) w → ℂ) (α : Pl L → Fin n → ℂ) (R : ℝ) (s : ℂ) (v : Pl K) : Prop :=
  Integrable (E.Fl W (integralVectorIndicator n v) s) (mN n v) ∧
    intN (E.Fl W (integralVectorIndicator n v) s) = ((asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)).eval ((qv v : ℂ) ^ (-s)))⁻¹ ∧
    1 ≤ ∫ g, ‖E.Fl W (integralVectorIndicator n v) s g‖ ∂mN n v ∧
    ∫ g, ‖E.Fl W (integralVectorIndicator n v) s g‖ ∂mN n v ≤ (1 - R ^ 2 * qv v ^ (-s.re))⁻¹ ^ (n * n)
theorem unramifiedAsaiIntegralFormula_of_inert (hL : LittlewoodIdentityStatement) (hI : Ine L v) (h : Emb.AsaiLocalHypotheses L v E W α) (hα : ∀ w ∈ placesOver₃ L v, ∀ i, α w i ≠ 0 ∧ ‖α w i‖ ≤ R)
    (hR : 1 ≤ R) {s : ℂ} (l : R ^ 2 * qv v ^ (-s.re) < 1) : UnramifiedAsaiIntegralFormula E W α R s v := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hI.1
  have mem : a ∈ placesOver₃ L v := ha ▸ Finset.mem_singleton_self a
  have one : ∀ z ∈ placesOver₃ L v, z = a := fun z hz => Finset.mem_singleton.1 (ha.subset hz)
  have : Subsingleton (placesOver₃ L v) := ⟨fun x y => Subtype.ext ((one _ x.2).trans (one _ y.2).symm)⟩
  have hg : GdU L v := hI.gd
  let c : (Fin n → ℤ) → ℂ := fun μ => if Antitone μ ∧ 0 ≤ lastZ μ then schur μ (α a) * Xs v s ^ ∑ i, μ i else 0
  have hf : ∀ μ, ∀ k ∈ IntegralGLSubgroup v (Fin n), E.Fl W (integralVectorIndicator n v) s (tμ n v μ * k) = δnh v μ ^ 2 * c μ := fun μ k hk => by
    rw [Emb.asaiLocalIntegrand_eq_mul_normDet, Emb.fU_torus_mul_eq_prod_sch hg h μ hk, Fintype.prod_subsingleton _ (⟨a, mem⟩ : placesOver₃ L v), normDetPow_mul, normDetPow_of_mem_integralGL _ hk, mul_one, normDetPow_torus,
      modulusNegHalf_eq_sq_of_qv_eq_sq (hI.2 ⟨a, mem⟩).1]
    simp only [c, dominantSchur]
    by_cases p : Antitone μ <;> by_cases q : 0 ≤ lastZ μ <;> simp [p, q]
    ring
  have h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → c μ = 0 := fun μ e => if_neg e
  obtain ⟨hA, S, Sb, hS⟩ := hL n (α a) (Xs v s) R (hα a mem) (residueCardNegPow_ne_zero s) hR (by rwa [norm_residueCard_cpow_neg₂])
  rw [norm_residueCard_cpow_neg₂] at Sb hS
  have hA' : HasSum (fun μ : NonnegDominantWeight n => c μ.1) _ := (funext fun μ : NonnegDominantWeight n => (by simp only [c, if_pos μ.2] : schur μ.1 (α a) * Xs v s ^ ∑ i, μ.1 i = c μ.1)) ▸ hA
  have hS' : HasSum (fun μ : NonnegDominantWeight n => ‖c μ.1‖) S := hs_congr' hS fun μ => by
    simp only [c, if_pos μ.2, norm_mul, norm_zpow, norm_residueCard_cpow_neg₂]
  have cn : Continuous (E.Fl W (integralVectorIndicator n v) s) := (Emb.continuous_unramifiedIntegrand hg h).mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.continuous_normDetPow _)
  have p1 : 1 ≤ S := by
    have := le_hasSum hS' ⟨0, antitone_const, lastZ_nonneg fun _ => le_rfl⟩ fun _ _ => norm_nonneg _
    refine le_trans ?_ this
    simp [c, show Antitone (0 : Fin n → ℤ) from antitone_const, lastZ_nonneg (μ := (0 : Fin n → ℤ)) fun _ => le_rfl,
      show schur (0 : Fin n → ℤ) (α a) = 1 from WhittakerFunctionals.schur_zero _]
  obtain ⟨i1, i2⟩ := gen_real cn (zero_le_one.trans p1) (gen_abs cn hf h0 hS')
  refine ⟨i1, ?_, by rw [i2]; exact p1, by rw [i2]; exact Sb⟩
  rw [gen_int hf h0 hA', show (asaiEulerPolynomial (placesOver₃ L v) fun w => ms (α w)) = asP (ms (α a)) by rw [ha, asaiEulerPolynomial_singleton], eval_inertAsaiPolynomial]
  rfl
theorem localForm_spl (hS : Spl L v) (h : Emb.AsaiLocalHypotheses L v E W α) {a b : Pl L} (hab : a ≠ b) (hO : placesOver₃ L v = {a, b}) :
    IsUnramifiedIntegrand (v := v) 0 (α a) (α b) (E.fU W) := by
  have ma : a ∈ placesOver₃ L v := by simp [hO]
  have mb : b ∈ placesOver₃ L v := by simp [hO]
  have hg : GdU L v := hS.gd
  refine ⟨Emb.continuous_unramifiedIntegrand hg h, fun μ k hk => ?_⟩
  rw [Emb.fU_torus_mul_eq_prod_sch hg h μ hk, prod_two hab hO ma mb]
  simp only
  rw [modulusNegHalf_eq_of_qv_eq (hS.2 ⟨a, ma⟩).1, modulusNegHalf_eq_of_qv_eq (hS.2 ⟨b, mb⟩).1]
  have : LocalHarmonicAnalysis.MirabolicRankinSelberg.ext n μ = μ := funext fun a => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext]
  simp only [neg_zero, SymplecticTransfer.E2.normDetPow_zero, Tm, dominantSchur, this]
  by_cases p : Antitone μ <;> by_cases q : 0 ≤ lastZ μ <;> simp [p, q]
  ring
theorem spl_case (hS : Spl L v) (h : Emb.AsaiLocalHypotheses L v E W α) (hα : ∀ w ∈ placesOver₃ L v, ∀ i, α w i ≠ 0 ∧ ‖α w i‖ ≤ R)
    (hR : 1 ≤ R) {s : ℂ} (l : R ^ 2 * qv v ^ (-s.re) < 1) : UnramifiedAsaiIntegralFormula E W α R s v := by
  obtain ⟨x, y, xy, e0⟩ := Finset.card_eq_two.1 hS.1
  have e : ∃ p : Pl L × Pl L, p.1 ≠ p.2 ∧ placesOver₃ L v = {p.1, p.2} := ⟨(x, y), xy, e0⟩
  obtain ⟨hab, hO⟩ := e.choose_spec
  have ma : e.choose.1 ∈ placesOver₃ L v := hO.symm.subset (by simp)
  have mb : e.choose.2 ∈ placesOver₃ L v := hO.symm.subset (by simp)
  have fm := localForm_spl hS h hab hO
  have ea : ∀ i, α e.choose.1 i ≠ 0 := fun i => (hα _ ma i).1
  have eb : ∀ i, α e.choose.2 i ≠ 0 := fun i => (hα _ mb i).1
  have aa : ∀ i, ‖α e.choose.1 i‖ ≤ R := fun i => (hα _ ma i).2
  have ab : ∀ i, ‖α e.choose.2 i‖ ≤ R := fun i => (hα _ mb i).2
  have fl : E.Fl W (integralVectorIndicator n v) s = fun g => E.fU W g * SymplecticTransfer.E2.nd (s - 0) g := funext fun g => by rw [Emb.asaiLocalIntegrand_eq_mul_normDet, sub_zero]
  have b : ∀ i j, ‖α e.choose.1 i * α e.choose.2 j‖ < qv v ^ s.re := fun i j => by
    have q := Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) s.re
    rw [Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le, ← div_eq_mul_inv, div_lt_one q] at l
    rw [norm_mul]
    exact lt_of_le_of_lt (by rw [sq]; exact mul_le_mul (aa i) (ab j) (norm_nonneg _) (zero_le_one.trans hR)) l
  obtain ⟨r1, r2⟩ := fm.real le_rfl ea eb aa ab l
  have rz := fm.zt le_rfl ea eb b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fl]; exact fm.int le_rfl ea eb aa ab l
  · rw [asaiEulerPolynomial, dif_pos e]
    show _ = ((AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.tens (ms (α e.choose.1)) (ms (α e.choose.2)))).eval _)⁻¹
    rw [eval_eulerPolynomial_tensor, ← rz, fl]; rfl
  · rw [fl]; exact r1
  · rw [fl]; exact r2
theorem locU (hL : LittlewoodIdentityStatement) : AsaiUnramifiedLocalIntegral := by
  intro K L _ _ _ _ _ E n v W α R s hn hv hw hR
  have hg : GdU L v := hv.elim Spl.gd Ine.gd
  have h : Emb.AsaiLocalHypotheses L v E W α := fun w m => ⟨(hw w m).2.1, (hw w m).2.2.1⟩
  have ha := fun w m => (hw w m).2.2.2
  refine ⟨⟨Emb.asaiLocalIntegrand_one hg h s, fun k hk g => Emb.asaiLocalIntegrand_mul_integralGL hg h s hk g⟩, fun l => ?_⟩
  rcases hv with hv | hv
  · exact spl_case hv h ha hR l
  · exact unramifiedAsaiIntegralFormula_of_inert hL hv h ha hR l
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CMBaseChange.AsaiIntegralAuxiliary
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg WeilRepresentationPresentation SymplecticTransfer.LB Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG n v) V} {Λ : V →ₗ[ℂ] ℂ}
def SupportedOnUnipotentCongruence (ψ : AddChar (Fv F v) Circle) (m : ℕ) (f : GG k v → ℂ) : Prop :=
  ∀ g, f g = 0 ∨ ∃ u κ, UniT u ∧ κ ∈ PrincipalCongruenceSubgroupGL v (Fin k) m ∧ g = u * κ ∧ f g = ψ (supA u.val)
theorem stage (h : Cond ψ c) (hs : Smooth π) (hΛ : IsWhittakerFunctionalGL π ψ Λ) {y1} (e : Λ y1 = 1) {m : ℕ} (m0 : 0 < m) (k : ℕ) :
    ∀ hn : k < n, ∃ y, Λ y = 1 ∧ SupportedOnUnipotentCongruence ψ m fun g : GG k v => Λ (π (emb hn.le g) y) := by
  induction k with
  | zero =>
    refine fun hn => ⟨y1, e, fun g => .inr ⟨1, 1, fun i => i.elim0, one_mem _, Units.ext (Subsingleton.elim _ _), ?_⟩⟩
    rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]
    simp [e, superdiagonalSum_one]
  | succ k ih =>
    intro hn
    obtain ⟨y, e1, P⟩ := ih (by omega)
    have hc := smooth_comp hs _ (emb_cont hn.le)
    obtain ⟨j, s, jm⟩ := ((eventually_isCommonLevel hc hc y y).and (eventually_ge_atTop m)).exists
    let X := XD_xk_of_smooth hn hs
    have A : ∀ g : GG (k + 1) v, Λ (π (emb hn.le g) (X.act h y (bl (eA _ _) (-j)))) =
        (bl (eA _ _) (-j)).1 (eA _ _ ᵥ* g.val) * Λ (π (emb hn.le g) y) := fun g => by
      refine X.functional_act_eq_apply_mul h y _ (Λ ∘ₗ π (emb hn.le g)) _ fun u _ => ?_
      rw [LinearMap.comp_apply, ← pi_mul, embed_mul_columnUnipotent, pi_mul, hΛ _ (uniT_xk _ _), supA_xk_eq_dotProduct, dotProduct_comm,
        dotProduct_mulVec, dotProduct_comm]; rfl
    refine ⟨X.act h y (bl (eA _ _) (-j)), ?_, fun g => ?_⟩
    · have := A 1
      simp only [map_one, Units.val_one, vecMul_one, ballIndicator_apply, sub_self, Module.End.one_apply] at this
      rw [this, if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le), one_mul, e1]
    beta_reduce
    rw [A]
    by_cases b : ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(j : ℤ))
    swap; · left; rw [ballIndicator_apply, if_neg b, zero_mul]
    obtain ⟨κ, k1, k2⟩ := trK s.1 b
    obtain ⟨g', u, e'⟩ := mirabolic_decomposition₂ (p := g * κ⁻¹) (by
      rw [Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp)
    rw [mul_inv_eq_iff_eq_mul] at e'
    have s1 : π (emb hn.le κ) y = y := (s.2 κ k1).1
    have V0 : Λ (π (emb hn.le g) y) = ψ (supA (xk (Nat.lt_succ_self k) u).val) * Λ (π (emb (by omega : k ≤ n) g') y) := by
      rw [e']
      simp only [map_mul, pi_mul, Module.End.mul_apply, s1, emb_emb]
      rw [hΛ _ (emb_uni _ (uniT_xk _ _)), emb_sup]
    rw [ballIndicator_apply, if_pos b, one_mul, V0]
    rcases P g' with z | ⟨u', κ', b1, b2, b3, b4⟩
    · left; exact mul_eq_zero_of_right _ z
    right
    refine ⟨_, emb (Nat.le_succ k) κ' * κ, (uniT_xk k.lt_succ_self u).mul (emb_uni k.le_succ b1),
      mul_mem (BaseChangeAndInduction.S3.emb_mem_principalCongruenceSubgroupGL k.le_succ m0 b2) (principalCongruenceSubgroupGL_anti jm k1), ?_, ?_⟩
    · rw [e', b3, map_mul]; simp only [mul_assoc]
    have b4' : Λ (π (emb (by omega : k ≤ n) g') y) = _ := b4
    rw [b4', superdiagonalSum_mul (uniT_xk _ _) (emb_uni _ b1), emb_sup, AddChar.map_add_eq_mul, Circle.coe_mul]
theorem exW {ρ : AutomorphicComparison.Rp (GG (k + 1) v)} (S : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ ψ) {m : ℕ} (m0 : 0 < m) :
    ∃ W ∈ Wh ρ ψ, W 1 = 1 ∧ ∀ p : GG (k + 1) v, eA _ _ ᵥ* p.val = eA _ _ → W p = 0 ∨
      ∃ u κ, UniT u ∧ κ ∈ PrincipalCongruenceSubgroupGL v (Fin (k + 1)) m ∧ p = u * κ ∧ W p = ψ (supA u.val) := by
  obtain ⟨Λ, T⟩ := S
  obtain ⟨c, h⟩ := exists_conductor ψ T.c T.c1
  obtain ⟨y1, e⟩ := T.one
  obtain ⟨y, e1, P⟩ := stage h T.s T.w e m0 k k.lt_succ_self
  refine ⟨_, T.wh.2 ⟨y, rfl⟩, by simpa [Wf] using e1, fun p hp => ?_⟩
  obtain ⟨g, u, rfl⟩ := mirabolic_decomposition₂ hp
  have V0 : Wf ρ.π Λ y (xk k.lt_succ_self u * emb k.le_succ g) =
      ψ (supA (xk k.lt_succ_self u).val) * Λ (ρ.π (emb k.le_succ g) y) := by
    simp only [Wf, pi_mul]
    rw [T.w _ (uniT_xk _ _)]
  rw [V0]
  rcases P g with z | ⟨u', κ', b1, b2, b3, b4⟩
  · left; exact mul_eq_zero_of_right _ z
  right
  refine ⟨_, emb k.le_succ κ', (uniT_xk k.lt_succ_self u).mul (emb_uni k.le_succ b1), BaseChangeAndInduction.S3.emb_mem_principalCongruenceSubgroupGL k.le_succ m0 b2, ?_, ?_⟩
  · rw [b3, map_mul, mul_assoc]
  have b4' : Λ (ρ.π (emb k.le_succ g) y) = _ := b4
  rw [b4', superdiagonalSum_mul (uniT_xk _ _) (emb_uni _ b1), emb_sup, AddChar.map_add_eq_mul, Circle.coe_mul]
end CMBaseChange.AsaiIntegralAuxiliary
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CMBaseChange.AsaiIntegralAuxiliary
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
section mat
variable {A B : Type} [Field A] [Field B] {n : ℕ} {f : A →+* B} {r : B → A}
structure Ret (f : A →+* B) (r : B → A) : Prop where
  add : ∀ x y, r (x + y) = r x + r y
  smul : ∀ a x, r (f a * x) = a * r x
  one : r 1 = 1
theorem Ret.zero (h : Ret f r) : r 0 = 0 := by simpa using h.smul 0 0
theorem Ret.sum (h : Ret f r) {ι : Type} (s : Finset ι) (g : ι → B) : r (∑ i ∈ s, g i) = ∑ i ∈ s, r (g i) :=
  map_sum (AddMonoidHom.mk' r h.add) g s
theorem Ret.id (h : Ret f r) (i j : Fin n) : r ((1 : Matrix (Fin n) (Fin n) B) i j) = (1 : Matrix (Fin n) (Fin n) A) i j := by
  by_cases e : i = j
  · subst e; simp [h.one]
  · simp [e, h.zero]
theorem desc_mat (h : Ret f r) (p : GL (Fin n) A) {c : GL (Fin n) B} (hc : UniT c) :
    ∃ c' : GL (Fin n) A, UniT c' ∧ ∀ i j, (c' * p).val i j = r ((c * GeneralLinearGroup.map f p).val i j) := by
  let M : Matrix (Fin n) (Fin n) A := of fun i j => r (c.val i j)
  have hM : ∀ i j, j ≤ i → M i j = (1 : Matrix _ _ A) i j := fun i j l => by
    show r (c.val i j) = _
    rw [hc i j l, h.id]
  have d : M.det = 1 := by
    rw [det_of_upperTriangular (fun i j l => (hM i j (le_of_lt l)).trans (one_apply_ne (ne_of_gt l)))]
    simp [hM]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M (by rw [d]; exact one_ne_zero), hM, fun i j => ?_⟩
  show (M * p.val) i j = r ((c.val * (GeneralLinearGroup.map f p).val) i j)
  rw [mul_apply, mul_apply, h.sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  show r (c.val i l) * p.val l j = r (c.val i l * f (p.val l j))
  rw [mul_comm, mul_comm (c.val i l), h.smul]
theorem diagonalGL_conj_val₂ (t : Fin n → Aˣ) (x : GL (Fin n) A) (i j) : (dg t * x * (dg t)⁻¹).val i j = (t i).val * x.val i j * ((t j)⁻¹).val := by
  show ((diagonal fun i => (t i).val) * x.val * diagonal fun i => ((t i)⁻¹).val) i j = _
  rw [mul_diagonal, diagonal_mul]
theorem unitriangular_diagonalGL_conj {t : Fin n → Aˣ} {u : GL (Fin n) A} (hu : UniT u) : UniT ((dg t)⁻¹ * u * dg t) := fun i j l => by
  show ((diagonal fun i => ((t i)⁻¹).val) * u.val * diagonal fun i => (t i).val) i j = _
  rw [mul_diagonal, diagonal_mul, hu i j l]
  by_cases e : i = j
  · subst e; simp
  · simp [e]
end mat
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n k : ℕ} {v : Pl K}
theorem lcm_ex (w : placesOver₃ L v) : WeilDeligneTheory.F.Ex (algebraMap K L) (lcm w) := (exists_completion_hom_of_mem_plOv w.2).choose_spec
theorem ex_ret {w : Pl L} {f : Fv K v →+* Fv L w} (hf : WeilDeligneTheory.F.Ex (algebraMap K L) f) :
    ∃ r : Fv L w → Fv K v, Ret f r ∧ Continuous r := by
  let _ := f.toAlgebra
  have := hf.smul
  have := hf.fin
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (Fv K v) (Fv L w))
    (LinearMap.ker_eq_bot.2 f.injective)
  refine ⟨g, ⟨map_add g, fun a x => ?_, ?_⟩, g.continuous_of_finiteDimensional⟩
  · rw [← smul_eq_mul a, ← map_smul, Algebra.smul_def]; rfl
  · simpa using LinearMap.congr_fun hg 1
namespace AsaiFieldEmbedding
variable (E : Emb K L)
theorem D_eq (w : Pl L) : cp w (E.D n).2 = dg fun i : Fin n => Units.map (algebraMap L (Fv L w)).toMonoidHom (E.δ ^ (n - 1 - i.val)) :=
  Units.ext (Matrix.ext fun i j => by
    by_cases e : i = j
    · subst e; simp [CMBaseChange.Emb.D, diagonalPowerMatrix₂, rationalToAdelicGL₄, diagonalGL_val]; rfl
    · simp [CMBaseChange.Emb.D, diagonalPowerMatrix₂, rationalToAdelicGL₄, diagonalGL_val, e])
theorem κ_mul (w : placesOver₃ L v) (g h : GLv (Fin n) v) : E.κv w (g * h) = E.κv w g * E.κv w h := by
  simp only [CMBaseChange.Emb.κv, map_mul]; group
theorem κ_one (w : placesOver₃ L v) : E.κv w (1 : GLv (Fin n) v) = 1 := by simp [CMBaseChange.Emb.κv]
theorem κ_cont (w : placesOver₃ L v) : Continuous (E.κv w : GLv (Fin n) v → _) := by
  have : Continuous (GeneralLinearGroup.map (lcm w) : GLv (Fin n) v → GLv (Fin n) w.1) :=
    Continuous.units_map _ (continuous_id.matrix_map (lcm_ex w).1)
  exact (continuous_const.mul this).mul continuous_const
theorem κ_small (w : placesOver₃ L v) (r : ℕ) : ∀ᶠ M in atTop, ∀ ω ∈ PrincipalCongruenceSubgroupGL v (Fin n) M, E.κv w ω ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) r := by
  have : E.κv w ⁻¹' (PrincipalCongruenceSubgroupGL w.1 (Fin n) r : Set _) ∈ 𝓝 (1 : GLv (Fin n) v) :=
    (κ_cont E w).continuousAt.preimage_mem_nhds ((principalCongruenceSubgroupGL_open r).mem_nhds (by simp [κ_one, one_mem]))
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL this
  filter_upwards [eventually_ge_atTop M] with M' a ω hω using hM ω (principalCongruenceSubgroupGL_anti a hω)
theorem mirabolic_vecMul_localEmbedding (w : placesOver₃ L v) {p : GLv (Fin (k + 1)) v} (h : eA _ _ ᵥ* p.val = eA _ _) :
    eA _ _ ᵥ* (E.κv w p).val = eA _ _ := by
  funext b
  have hp : p.val (Fin.last k) b = eA (k + 1) _ b := (LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ p.val b).symm.trans (congrFun h b)
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂, CMBaseChange.Emb.κv, D_eq, diagonalGL_conj_val₂]
  show _ * lcm w (p.val _ b) * _ = _
  rw [hp]
  by_cases e : b = Fin.last k
  · subst e; simp [eA]
  · have : ¬ ((b : ℕ) = k) := fun z => e (Fin.ext (by simpa using z))
    simp [eA, this]
theorem desc (w : placesOver₃ L v) {m0 : ℕ} (h0 : 0 < m0) : ∃ m, ∀ (p : GLv (Fin n) v) u κ, UniT u → κ ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m →
    E.κv w p = u * κ → ∃ u0 ω, UniT u0 ∧ ω ∈ PrincipalCongruenceSubgroupGL v (Fin n) m0 ∧ p = u0 * ω := by
  obtain ⟨r, hr, rc⟩ := ex_ret (lcm_ex w)
  obtain ⟨D, hD⟩ : ∃ D, D = cp w.1 (E.D n).2 := ⟨_, rfl⟩
  let T : GLv (Fin n) w.1 → Matrix (Fin n) (Fin n) (Fv K v) := fun κ => (D⁻¹ * κ * D).val.map r
  have c : Continuous T := (Units.continuous_val.comp ((continuous_const.mul continuous_id).mul continuous_const)).matrix_map rc
  have T1 : T 1 = 1 := Matrix.ext fun i j => by simp [T, hr.id]
  have : T ⁻¹' {g | Cong v m0 g} ∈ 𝓝 1 := c.continuousAt.preimage_mem_nhds
    ((cong_clopen m0).isOpen.mem_nhds (by rw [T1]; exact Cong.one m0))
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL this
  refine ⟨m, fun p u κ hu hκ e => ?_⟩
  obtain ⟨c', b, d⟩ := desc_mat hr p (c := D⁻¹ * u⁻¹ * D) (by rw [hD, D_eq]; exact unitriangular_diagonalGL_conj hu.inv)
  refine ⟨c'⁻¹, c' * p, b.inv, (mem_principalCongruenceSubgroupGL_pos h0).2 ?_, by group⟩
  have e' : κ = u⁻¹ * (D * GeneralLinearGroup.map (lcm w) p * D⁻¹) := by
    rw [hD]; exact eq_inv_mul_iff_mul_eq.2 e.symm
  have t : (c' * p).val = T κ := Matrix.ext fun i j => by
    rw [d]
    have : D⁻¹ * u⁻¹ * D * GeneralLinearGroup.map (lcm w) p = D⁻¹ * κ * D := by rw [e']; group
    rw [this]; rfl
  rw [t]; exact hm κ hκ
end AsaiFieldEmbedding
end CMBaseChange.AsaiIntegralAuxiliary
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CMBaseChange.AsaiIntegralAuxiliary
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer.LB Jac
open WeilRepresentationPresentation hiding psi
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {k : ℕ} {v : Pl K}
theorem ex_over (v : Pl K) : ∃ w : Pl L, w ∈ placesOver₃ L v := by
  have := v.isMaximal
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun e' => ?_⟩, mem_placesOver_iff₃.2 e⟩
  subst e'
  exact v.ne_bot (by rw [← e]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)))
theorem psi_small {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} (ψ : AddChar (Fv F v) Circle)
    (hc : Continuous ψ) (h1 : ψ ≠ 1) : ∃ r, ∀ t ∈ PrincipalCongruenceSubgroupGL v (Fin n) r, ψ (supA t.val) = 1 := by
  obtain ⟨c, hc', -⟩ := exists_conductor ψ hc h1
  have sc : Continuous fun t : GL (Fin n) (Fv F v) => supA t.val := by
    unfold supA
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    by_cases e : i ⋖ j
    · simpa [e] using Units.continuous_val.matrix_elem i j
    · simpa [e] using continuous_const
  have : (fun t : GL (Fin n) (Fv F v) => supA t.val) ⁻¹' {x | ‖x‖ < qv v ^ c} ∈ 𝓝 1 :=
    sc.continuousAt.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds (by
      simpa [superdiagonalSum_one] using residueCard_zpow_pos c))
  obtain ⟨r, hr⟩ := exists_principalCongruenceSubgroupGL this
  exact ⟨r, fun t ht => hc' _ (le_of_lt (hr t ht))⟩
theorem whittaker_invariant_principalCongruenceSubgroup {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle}
    {ρ : Rp (GLv (Fin n) v)} {W} (S : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ ψ) (h : W ∈ Wh ρ ψ) : ∃ r, ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) r, ∀ g, W (g * κ) = W g := by
  obtain ⟨Λ, T⟩ := S
  obtain ⟨y, rfl⟩ := T.wh.1 h
  obtain ⟨r, hr⟩ := exists_principalCongruenceSubgroupGL (Jac.smooth_iff.1 T.s y)
  refine ⟨r, fun κ hκ g => ?_⟩
  have : ρ.π κ y = y := hr κ hκ
  simp only [Wf, pi_mul, Module.End.mul_apply, this]
theorem core (E : Emb K L) (hU : ∀ u : GLv (Fin (k + 1)) v, UniT u → (∀ w, UniT (E.κv w u)) ∧
      ∏ w : placesOver₃ L v, psi w.1 (supA (E.κv w u).val) = 1)
    (ρ : ∀ w : Pl L, Rp (GLv (Fin (k + 1)) w)) (S : ∀ w, RankinSelbergTheory.IsIrreducibleGeneric₂ (ρ w) (psi w)) :
    ∃ (W : ∀ w : Pl L, GLv (Fin (k + 1)) w → ℂ) (Φ : (Fin (k + 1) → Fv K v) → ℂ), (∀ w, W w ∈ Wh (ρ w) (psi w)) ∧
      Φ ∈ SchwartzBruhatSpace (k + 1) v ∧ LocalHarmonicAnalysis.MirabolicRankinSelberg.Cv (fun g : GG (k + 1) v => (∏ w : placesOver₃ L v, W w.1 (E.κv w g)) * Φ (eA _ _ ᵥ* g.val)) ∧
      LocalHarmonicAnalysis.MirabolicRankinSelberg.Gd (fun g : GG (k + 1) v => (∏ w : placesOver₃ L v, W w.1 (E.κv w g)) * Φ (eA _ _ ᵥ* g.val)) := by
  obtain ⟨w0, hw0⟩ := ex_over (L := L) v
  let w0' : placesOver₃ L v := ⟨w0, hw0⟩
  have pc : ∀ w, Continuous (psi w) ∧ psi w ≠ 1 := fun w => let ⟨_, T⟩ := S w; ⟨T.c, T.c1⟩
  choose cw hcw using fun w => psi_small (n := k + 1) (psi w) (pc w).1 (pc w).2
  obtain ⟨m0, a0, m0p⟩ := ((eventually_all.2 fun w : placesOver₃ L v => AsaiFieldEmbedding.κ_small E (n := k + 1) w (cw w.1)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨m1, d1⟩ := AsaiFieldEmbedding.desc E (n := k + 1) w0' m0p
  let mm : Pl L → ℕ := fun w => cw w + m1 + 1
  choose W hW W1 Wp using fun w => exW (S w) (m := mm w) (Nat.succ_pos _)
  choose rw hr using fun w => whittaker_invariant_principalCongruenceSubgroup (S w) (hW w)
  obtain ⟨M, a1, Mp⟩ := ((eventually_all.2 fun w : placesOver₃ L v => AsaiFieldEmbedding.κ_small E (n := k + 1) w (rw w.1)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨W, (bl (eA _ _) (-(M : ℤ))).1, hW, (bl (eA _ _) (-(M : ℤ))).2, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : GG (k + 1) v → ℂ, f = fun g => (∏ w : placesOver₃ L v, W w.1 (E.κv w g)) * (bl (eA _ _) (-(M : ℤ))).1 (eA _ _ ᵥ* g.val) := ⟨_, rfl⟩
  rw [← hf]
  have cprod : ∀ (s : Finset (placesOver₃ L v)) (z : placesOver₃ L v → Circle), ∏ w ∈ s, (z w : ℂ) = ((∏ w ∈ s, z w : Circle) : ℂ) :=
    fun s z => (map_prod Circle.coeHom z s).symm
  have key : ∀ g, f g = 0 ∨ (f g = 1 ∧ ∃ u κ, UniT u ∧ κ ∈ IntegralGLSubgroup v (Fin (k + 1)) ∧ g = u * κ) := fun g => by
    by_cases b : ‖eA _ _ ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(M : ℤ))
    swap; · left; rw [hf]; simp only [ballIndicator_apply, if_neg b, mul_zero]
    by_cases z : ∃ w : placesOver₃ L v, W w.1 (E.κv w g) = 0
    · left
      obtain ⟨w, hw⟩ := z
      rw [hf]; simp only []
      rw [Finset.prod_eq_zero (Finset.mem_univ w) hw, zero_mul]
    push Not at z
    obtain ⟨κ, k1, k2⟩ := trK Mp b
    obtain ⟨p, hp'⟩ : ∃ p, p = g * κ⁻¹ := ⟨_, rfl⟩
    have hp : eA _ _ ᵥ* p.val = eA _ _ := by
      rw [hp', Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp
    have hg : g = p * κ := by simp [hp']
    have Wg : ∀ w : placesOver₃ L v, W w.1 (E.κv w g) = W w.1 (E.κv w p) := fun w => by
      rw [hg, AsaiFieldEmbedding.κ_mul]; exact hr _ _ (a1 w κ k1) _
    have fin : ∀ w : placesOver₃ L v, ∃ u κ', UniT u ∧ κ' ∈ PrincipalCongruenceSubgroupGL w.1 (Fin (k + 1)) (mm w.1) ∧ E.κv w p = u * κ' ∧
        W w.1 (E.κv w g) = psi w.1 (supA u.val) := fun w => by
      rcases Wp w.1 _ (AsaiFieldEmbedding.mirabolic_vecMul_localEmbedding E w hp) with y | ⟨u, κ', a, b, c, d⟩
      · exact absurd ((Wg w).trans y) (z w)
      · exact ⟨u, κ', a, b, c, (Wg w).trans d⟩
    obtain ⟨u1, κ1, c1, c2, c3, -⟩ := fin w0'
    obtain ⟨u0, ω, o1, o2, o3⟩ := d1 p u1 κ1 c1 (principalCongruenceSubgroupGL_anti (by simp only [mm, w0']; omega) c2) c3
    have val : ∀ w : placesOver₃ L v, W w.1 (E.κv w g) = psi w.1 (supA (E.κv w u0).val) := fun w => by
      obtain ⟨u, κ', a, b', c, d⟩ := fin w
      have U := (hU u0 o1).1 w
      have e1 : (E.κv w u0)⁻¹ * u = E.κv w ω * κ'⁻¹ := by
        have : u * κ' = E.κv w u0 * E.κv w ω := by rw [← c, o3, AsaiFieldEmbedding.κ_mul]
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]; exact this
      have t1 : psi w.1 (supA ((E.κv w u0)⁻¹ * u).val) = 1 := by
        rw [e1]; exact hcw w.1 _ (mul_mem (a0 w ω o2) (inv_mem (principalCongruenceSubgroupGL_anti (by simp only [mm]; omega) b')))
      have t2 := superdiagonalSum_mul U (U.inv.mul a)
      rw [mul_inv_cancel_left] at t2
      rw [d, t2, AddChar.map_add_eq_mul, t1, mul_one]
    right
    refine ⟨?_, u0, ω * κ, o1, mul_mem (principalCongruenceSubgroupGL_le₄ _ o2) (principalCongruenceSubgroupGL_le₄ _ k1), by rw [hg, o3, mul_assoc]⟩
    rw [hf]; simp only []
    rw [Finset.prod_congr rfl fun w _ => val w, ballIndicator_apply, if_pos b, mul_one, cprod, (hU u0 o1).2]
    simp
  refine ⟨⟨?_, fun u hu g => ?_, 0, 1, 1, le_rfl, fun μ κ hκ => ⟨fun nz i => ?_, ?_⟩⟩, ?_, fun g => ?_⟩
  · rw [hf]
    exact (continuous_finsetProd _ fun w _ => (RankinSelbergTheory.IsIrreducibleGeneric₂.cont (S w.1) (hW w.1)).comp (AsaiFieldEmbedding.κ_cont E w)).mul
      ((bl (eA _ _) (-(M : ℤ))).2.1.continuous.comp (continuous_const.matrix_vecMul Units.continuous_val))
  · rw [hf]; simp only []
    have e1 : eA (k + 1) (Fv K v) ᵥ* (u * g).val = eA _ _ ᵥ* g.val := by
      rw [Units.val_mul, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu]
    have e2 : ∀ w : placesOver₃ L v, W w.1 (E.κv w (u * g)) = psi w.1 (supA (E.κv w u).val) * W w.1 (E.κv w g) := fun w => by
      rw [AsaiFieldEmbedding.κ_mul]; exact RankinSelbergTheory.whittaker_unipotent_mul₅ (hW w.1) ((hU u hu).1 w) _
    rw [e1, Finset.prod_congr rfl fun w _ => e2 w, Finset.prod_mul_distrib, cprod, (hU u hu).2]
    simp
  · rcases key _ with y | ⟨-, u, κ', a, b, c⟩
    · exact absurd y nz
    · have := RankinSelbergTheory.WhittakerEstimates.t_mem hκ ⟨u, κ', a, b, c⟩
      simp [this]
  · rcases key (tμ _ v μ * κ) with y | ⟨y, -⟩
    · rw [y]; simp
    · rw [y]; simp
  · rw [hf]; simp only []
    simp [AsaiFieldEmbedding.κ_one, W1, ballIndicator_apply]
    exact pow_nonneg (residueCard_pos₃ v).le M
  · rcases key g with y | ⟨y, u, κ, a, b, rfl⟩
    · exact .inl y
    · refine .inr ⟨y, ?_⟩
      rw [Units.val_mul, det_mul, a.det, one_mul]; exact norm_det_integralGLSubgroup b
end CMBaseChange.AsaiIntegralAuxiliary
namespace CMBaseChange
open SymplecticTransfer AutomorphicRepresentationsGL
theorem asaiLocalIntegralAnyPlace_holds (hC : Cmp) : AsaiLocalIntegralAnyPlace := by
  intro K L _ _ _ _ _ E n v ρ hn S
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hU⟩ := hC K L E (k + 1)
  obtain ⟨W, Φ, hW, hΦ, cv, gd⟩ := AsaiIntegralAuxiliary.core E (hU v) ρ S
  obtain ⟨a, o⟩ := RankinSelbergTheory.one_of cv gd
  have a0 : a ≠ 0 := by
    rintro rfl
    have := o.2.2
    simp [intN] at this
  have fl : ∀ s, E.Fl W Φ s = fun g : LocalHarmonicAnalysis.MirabolicRankinSelberg.GG (k + 1) v => (∏ w : placesOver₃ L v, W w.1 (E.κv w g)) * Φ (eA _ _ ᵥ* g.val) := fun s => funext fun g => by
    rcases gd.2 g with z | ⟨z, d⟩
    · show _ * _ * _ = _
      beta_reduce at z
      rw [z, zero_mul]
    · show _ * _ * _ = _
      beta_reduce at z
      rw [z, d]; simp
  have hi := o.2.1.const_mul a⁻¹
  simp only [inv_mul_cancel_left₀ a0] at hi
  have hc := o.2.2
  rw [RankinSelbergTheory.intN_const_mul₃] at hc
  refine ⟨W, Φ, a⁻¹, inv_ne_zero a0, hW, hΦ, fun s => ?_⟩
  rw [fl]
  exact ⟨hi, eq_inv_of_mul_eq_one_right hc⟩
end CMBaseChange
end
end
