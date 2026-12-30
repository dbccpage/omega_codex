import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IwasawaIntegrationMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K)
  (Kp : ∀ n, Subgroup (GL (Fin n) K)) (Ts : ∀ n, Set (Mx n K → ℂ)) {n m : ℕ}
def IsPolynomialHeightHom (j : GL (Fin m) K →* G k n) : Prop := Continuous j ∧ ∃ (C : ℝ) (c : ℕ), ∀ x (D : ℝ), 1 ≤ D → HasEntriesBoundedBy D x → hh (j x) ≤ C * D ^ c
structure Gl (ι : K →ₙ+* Ad k) (π : Ad k →+* K) (S : Finset (Pl k)) : Prop where
  pr : Continuous π ∧ ∀ n (x : GL (Fin n) K), GeneralLinearGroup.map π (emb ι x) = x ∧ IsTrivialOff S (emb ι x) ∧
    lnd (emb ι x) = Real.log ‖x.val.det‖ ∧ ∀ y : G k n, GeneralLinearGroup.map π y = 1 → y * emb ι x = emb ι x * y
  hm : ∀ n, IsPolynomialHeightHom (emb ι : GL (Fin n) K →* G k n)
  kk : ∀ n, (∀ κ ∈ Kp n, InAdelicMaximalCompact (emb ι κ : G k n)) ∧ ∀ κ : G k n, InAdelicMaximalCompact κ → GeneralLinearGroup.map π κ ∈ Kp n
  off : ∀ n, ∀ v ∉ S, ∀ x : GL (Fin n) (v.adicCompletion k), GeneralLinearGroup.map π (finitePlaceEmbedding v x) = 1
  lev : ∀ n, (∀ Ψ ∈ Ts n, ∃ M, IsModulus₂ Set.univ M ∧ ∀ y : G k n, Near Set.univ 0 M y → lt (GeneralLinearGroup.map π y)⁻¹ Ψ = Ψ) ∧
    ∀ M (y : G k n), Near Set.univ 0 M y → Near Set.univ 0 M ((emb ι (GeneralLinearGroup.map π y))⁻¹ * y)
  orth : ∀ n (o : GL (Fin n) (EE k)), transposeInverse₃ o = o → ∃ o', transposeInverse₃ o' = o' ∧ jE o = emb ι (GeneralLinearGroup.map π (jE o)) * jE o'
structure ModerateFormSpace (j : GL (Fin n) K →* G k n) (S : Finset (Pl k)) (a : Sys k) (s₀ : ℂ) (m : ℕ) (h : ℂ → ℂ) (𝒜 : Submodule ℂ (G k n → ℂ)) : Prop where
  ne : 𝒜 ≠ ⊥
  mg : ∀ Φ ∈ 𝒜, ∃ r, HasModerateGrowthOfOrder r Φ
  sat : ∀ Φ ∈ 𝒜, ∀ v ∉ S, Sat v Φ (a v)
  kk : ∀ Φ ∈ 𝒜, ∀ κ, InAdelicMaximalCompact κ → (fun g => Φ (g * κ)) ∈ 𝒜
  fin : ∀ Φ ∈ 𝒜, FiniteDimensional ℂ (Submodule.span ℂ {F | ∃ κ ∈ Kp n, F = fun g => Φ (g * j κ)})
  rel : ∀ Φ ∈ 𝒜, Rel μ Ts j 𝒜 s₀ m h Φ
def GJa (ι : K →ₙ+* Ad k) (L : Form k → ℂ → ℂ) : Prop := (∀ f, Differentiable ℂ (L f)) ∧ (∀ f g, Same f g → L f = L g) ∧
  ∀ f : Form k, Pure f → ∀ Ψ ∈ Ts f.n, Ent μ (emb ι) Ψ f.φ (L f)
def Out (L : Form k → ℂ → ℂ) (a : Sys k) (s₀ : ℂ) (m : ℕ) (h : ℂ → ℂ) : Prop := ∃ (x : Multiset (ℝ × Form k × Sys k)) (S : Finset (Pl k)),
  (∀ p ∈ x, Par p.2.1 S p.2.2) ∧ (∀ v ∉ S, a v = x.bind fun p => (p.2.2 v).map (· * ((q v ^ p.1 : ℝ) : ℂ))) ∧
  (m : ℕ∞) ≤ analyticOrderAt (fun s => h s * (x.map fun p => L p.2.1 (s - p.1)).prod) s₀
structure WeightedInvariantFamily (T : Finset (Pl k)) (a : G k m → ℂ) (𝒲 : Set (G k (m + 1) → ℂ)) : Prop where
  wt : IsWhittakerTypeWeight T 1 a ∧ a 1 ≠ 0
  aut : Aut T a 𝒲
  mem : ∀ W ∈ 𝒲, Fam T 1 W ∧ Continuous W ∧ (∀ y, (fun g => W (g * y)) ∈ 𝒲) ∧ (∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M W) ∧
    (∀ C : Set (G k (m + 1)), IsCompact C → ∃ b : RationalUnipotentCosets k m → ℝ, Summable b ∧ ∀ g ∈ C, ∀ γ,
      ‖W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)‖ ≤ b γ) ∧
    ∀ x : G k (m + 1), ∃ (C : ℝ) (r : ℕ), ∀ y : GL (Fin (m + 1)) (EE k), ‖uw a W (jE y * x)‖ ≤ C * nm y ^ r
structure Ph (T : Finset (Pl k)) (𝒲 : Set (G k n → ℂ)) (Θ : (G k n → ℂ) → G k n → ℂ) : Prop where
  aut : ∀ W ∈ 𝒲, (∃ r, HasModerateGrowthOfOrder r (Θ W)) ∧ IsInvariantRationalUnipotentFromRow n (Θ W) ∧ (W ≠ 0 → Θ W ≠ 0)
  rt : ∀ W y, (∀ v ∈ T, gv v y = 1) → W ∈ 𝒲 → (fun g => W (g * y)) ∈ 𝒲 ∧ Θ (fun g => W (g * y)) = fun g => Θ W (g * y)
  lin : ∀ (ι : Type) (s : Finset ι) (c : ι → ℂ) (W : ι → G k n → ℂ), (∀ r ∈ s, W r ∈ 𝒲) → Θ (∑ r ∈ s, c r • W r) = ∑ r ∈ s, c r • Θ (W r)
  int : ∀ (X : Type) [MeasurableSpace X] (ν : Measure X) (y : X → G k n) (β : X → ℂ) (C : Set (G k n)), IsCompact C → Integrable β ν →
    (∀ F : G k n → ℂ, Continuous F → AEStronglyMeasurable (fun x => F (y x)) ν) → (∀ x, y x ∈ C ∧ ∀ v ∈ T, gv v (y x) = 1) → ∀ W ∈ 𝒲,
      Θ (fun g => ∫ x, W (g * y x) * β x ∂ν) = fun g => ∫ x, Θ W (g * y x) * β x ∂ν
end

def RealPlaceAdelicEmbedding : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (τ : k →+* ℂ), ∃ (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (ι : ℝ →ₙ+* Ad k),
  (∀ n, (emb ι : GL (Fin n) ℝ →* G k n) = infinitePlaceEmbedding _ e ∧ ∀ τ' ≠ τ, ∀ x : GL (Fin n) ℝ, gr τ' (emb ι x) = 1) ∧ Gl OO PolynomialGaussianFunctions ι (grA τ) ∅
def FinitePlaceAdelicEmbedding : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (v : Pl k), ∃ ι : v.adicCompletion k →ₙ+* Ad k,
  (∀ n, (emb ι : GL (Fin n) _ →* G k n) = finitePlaceEmbedding v) ∧ Gl (KO v) (TsF _) ι (pv v) {v}
def ZetaIntegralModerateGrowth : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ m n r (j : GL (Fin m) K →* G k n), IsPolynomialHeightHom j → (∀ Φ, HasModerateGrowthOfOrder r Φ → LG j Φ) ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ Ψ ∈ Ts m, ∀ Φ, HasModerateGrowthOfOrder r Φ →
    HasModerateGrowthOfOrder r (LocalGodementJacquetZeta μ j Ψ Φ s) ∧ (∀ i, ct i (LocalGodementJacquetZeta μ j Ψ Φ s) = LocalGodementJacquetZeta μ j Ψ (ct i Φ) s) ∧
    ∀ (c : ℂ) Φ', HasModerateGrowthOfOrder r Φ' → LocalGodementJacquetZeta μ j Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ j Ψ Φ s + LocalGodementJacquetZeta μ j Ψ Φ' s
def RapidlyDecreasingZetaIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ n (S' : Finset (Pl k)) b ω (e : G k n → ℂ), S ⊆ S' → ModerateHeckeVector S' b ω e → ∃ σ : ℝ, ∀ Ψ ∈ Ts n, ∀ s : ℂ, σ < s.re →
    IsRapidlyDecreasingOnBands (LocalGodementJacquetZeta μ (emb ι) Ψ e s) → ModerateHeckeVector S' b ω (LocalGodementJacquetZeta μ (emb ι) Ψ e s)
def GodementJacquetNonzeroVectorCuspForm : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ L n (h : 0 < n) (S' : Finset (Pl k)) b ω (e₀ : G k n → ℂ), GJa μ Ts ι L → S ⊆ S' → IsChar ω → ModerateHeckeVector S' b ω e₀ → e₀ ≠ 0 →
    ∃ h₀, Par ⟨n, h, e₀, h₀⟩ S' b ∧ ∀ e, ModerateHeckeVector S' b ω e → ∀ Ψ ∈ Ts n, ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k n → ℂ) (σ : ℝ),
      (∀ r, Differentiable ℂ (E r) ∧ ModerateHeckeVector S' b ω (f r)) ∧ ∀ s : ℂ, σ < s.re → ∀ g,
        L ⟨n, h, e₀, h₀⟩ s * LocalGodementJacquetZeta μ (emb ι) Ψ e s g = ∑ r, E r s * f r g
def FirstBlockZetaIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ i l r z c w y ω (j₁ : GL (Fin i) K →* G k (i + l)), CentralExponentRelation i l z c w y ω → (∀ a, j₁ a = bl (emb ι a) 1) → ∀ S' b (e : G k i → ℂ),
    ModerateHeckeVector S' b ω e → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ A ∈ Ts i, ∀ Θ, HasModerateGrowthOfOrder r Θ → PP z c Θ →
      dn w y e (LocalGodementJacquetZeta μ j₁ A Θ (s - l / 2)) = dn w y (LocalGodementJacquetZeta μ (emb ι) (fun x => A fun a b => x b a) e (s + y)) Θ
def St_dz2 : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ i l r z c w y ω (j₂ : GL (Fin l) K →* G k (i + l)), CentralExponentRelation i l z c w y ω → (∀ d, j₂ d = bl 1 (emb ι d)) → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
    ∀ S' b (e : G k i → ℂ), ModerateHeckeVector S' b ω e → ∀ D ∈ Ts l, ∀ Θ, HasModerateGrowthOfOrder r Θ → PP z c Θ →
      dn w y e (LocalGodementJacquetZeta μ j₂ D Θ (s + i / 2)) = LocalGodementJacquetZeta μ (emb ι) D (dn w y e Θ) s
def PoleClearingRankInduction : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ i l r z c w y ω S' b (L : ℂ → ℂ) (e : G k i → ℂ) (Θ : G k (i + l) → ℂ), CentralExponentRelation i l z c w y ω → ModerateHeckeVector S' b ω e → HasModerateGrowthOfOrder r Θ → PP z c Θ →
    FiniteDimensional ℂ (Submodule.span ℂ {F | ∃ κ ∈ Kp (i + l), F = fun g => Θ (g * emb ι κ)}) →
    (∀ A ∈ Ts i, ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k i → ℂ) (σ : ℝ), (∀ r, Differentiable ℂ (E r) ∧ ModerateHeckeVector S' b ω (f r)) ∧
      ∀ s : ℂ, σ < s.re → ∀ g, L s * LocalGodementJacquetZeta μ (emb ι) A e s g = ∑ r, E r s * f r g) → ∀ Ψ ∈ Ts (i + l),
    ∃ (N : ℕ) (E : Fin N → ℂ → ℂ) (f : Fin N → G k i → ℂ) (D : Fin N → Mx l K → ℂ) (κ : Fin N → GL (Fin (i + l)) K) (σ : ℝ),
      (∀ r, Differentiable ℂ (E r) ∧ ModerateHeckeVector S' b ω (f r) ∧ D r ∈ Ts l ∧ κ r ∈ Kp (i + l)) ∧ ∀ s : ℂ, σ < s.re → ∀ d,
        L (s + y) * dn w y e (LocalGodementJacquetZeta μ (emb ι) Ψ Θ s) d = ∑ r, E r s * LocalGodementJacquetZeta μ (emb ι) (D r) (dn w y (f r) fun g => Θ (g * emb ι (κ r))) s d
def St_up : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ i l S' a s₀ m h (𝒜 : Submodule ℂ (G k (i + l) → ℂ)), 0 < i → ModerateFormSpace μ Kp Ts (emb ι) S' a s₀ m h 𝒜 → (∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow (i + l) Φ) →
    (∃ Φ ∈ 𝒜, ct i Φ ≠ 0) → (∀ i', 0 < i' → i' < i → ∀ Φ ∈ 𝒜, ct i' Φ = 0) → ∃ (ℬ : Submodule ℂ (G k (i + l) → ℂ)) (z : (Ad k)ˣ) (c : ℂ) (w : ℝ),
      ModerateFormSpace μ Kp Ts (emb ι) S' a s₀ m h ℬ ∧ 0 < w ∧ lnd (blockScalarDiagonal i z : G k i) = -w ∧ ∀ Θ ∈ ℬ, PP z c Θ ∧ ∀ d, IsCuspidalFunction₂ fun x => Θ (bl x d)
def St_down : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ L i l S' a s₀ m h (ℬ : Submodule ℂ (G k (i + l) → ℂ)) z c w, GJa μ Ts ι L → S ⊆ S' → 0 < i → ModerateFormSpace μ Kp Ts (emb ι) S' a s₀ m h ℬ → 0 < w →
    lnd (blockScalarDiagonal i z : G k i) = -w → (∀ Θ ∈ ℬ, PP z c Θ ∧ ∀ d, IsCuspidalFunction₂ fun x => Θ (bl x d)) → ∃ S'' ⊇ S', ∃ (y : ℝ) (f : Form k) (b a' : Sys k)
      (𝒜 : Submodule ℂ (G k l → ℂ)), Par f S'' b ∧ (∀ v ∉ S'', a v = (b v).map (· * ((q v ^ y : ℝ) : ℂ)) + a' v) ∧
      ModerateFormSpace μ Kp Ts (emb ι) S'' a' s₀ m (fun s => h s * L f (s - y)) 𝒜 ∧ ∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow l Φ
def St_end : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ L, GJa μ Ts ι L → ∀ n S' a s₀ m h (𝒜 : Submodule ℂ (G k n → ℂ)), S ⊆ S' → Differentiable ℂ h → ModerateFormSpace μ Kp Ts (emb ι) S' a s₀ m h 𝒜 →
    (∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow n Φ) → Out L a s₀ m h
def ExistsMapOfFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (T : Finset (Pl k)) (m : ℕ) (a : G k m → ℂ) 𝒲, WeightedInvariantFamily T a 𝒲 → ∃ Θ, Ph T 𝒲 Θ
def St_a0 : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (K : Type) [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) Kp Ts (ι : K →ₙ+* Ad k) π S, Lc μ Kp Ts → Gl Kp Ts ι π S →
  ∀ n (T S' : Finset (Pl k)) 𝒲 Θ χ 𝒬 (l : (GL (Fin n) K → ℂ) →ₗ[ℂ] ℂ) (W' : G k n → ℂ) (W : (GL (Fin n) K → ℂ) → G k n → ℂ) a s₀ m,
    Ph T 𝒲 Θ → Disjoint T S → S ⊆ S' → T ⊆ S' → Src Kp Ts χ 𝒬 → (∀ g x, W' (g * emb ι x) = W' g) → (∀ v ∉ S', Sat v W' (a v)) →
    (∀ f g, W f g = l (fun x => f (x * GeneralLinearGroup.map π g)) * W' g) → (∃ f ∈ 𝒬, W f ≠ 0) →
    (∀ f ∈ 𝒬, W f ∈ 𝒲 ∧ IsZetaLeadingTerm μ Kp Ts χ s₀ m f ∧ ∀ f' β, Cpt β → Cnv μ (MonoidHom.id _) β f f' →
      Cnv μ (MonoidHom.id _) β (fun g => l fun x => f (x * g)) fun g => l fun x => f' (x * g)) →
    ∃ 𝒜 : Submodule ℂ (G k n → ℂ), ModerateFormSpace μ Kp Ts (emb ι) S' a s₀ m (fun _ => 1) 𝒜 ∧ ∀ Φ ∈ 𝒜, IsInvariantRationalUnipotentFromRow n Φ

end GeneralLinearForms.GodementJacquet
