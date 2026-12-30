import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HilbertEigenformVarieties.Part03

noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix Fr ValuationLiesOverPrime residueFieldSize₂ IntegersInComplex To AutomorphismCondition₂ InertiaFixesTwoPowerTorsion)
def up {G : Type} {l : ℕ} [Fact l.Prime] (ρ : G → M2 (PadicAlgCl l)) (σ : G) : M2 ℂ_[l] := (ρ σ).map (algebraMap _ _)
section
variable {F : IntermediateField ℚ Qb}
def Ct {k : Type} [NormedField k] (r : ComplexAutomorphismsOver F → M2 k) : Prop := ∀ ε > (0 : ℝ), ∃ S, ∀ σ : ComplexAutomorphismsOver F, Fix S σ.toRingEquiv → ∀ a b, ‖(r σ - 1) a b‖ < ε
variable {p : ℕ} [Fact p.Prime] (e : Qb →+* ℂ_[p])
def Mv (r : ComplexAutomorphismsOver F → M2 ℂ_[p]) : Prop := ∃ (E : _) (g : ℕ) (A : To F g) (ι : _) (j : _), A.IsAlgebraicAction ∧ A.HasRealMultiplication E ι ∧ A.IsPlaneActionOfEmbedding ι j r ∧ InertiaFixesTwoPowerTorsion e A ∧ ∀ (j₂ : IntegersInComplex E →+* ℂ_[2]) r₂, A.IsPlaneActionOfEmbedding ι j₂ r₂ → HilbertEigenformVarieties.NoLineStableUnder r₂ (AutomorphismCondition₂ e)
variable [NumberField F]
def Cp (a : HilbertEigenformVarieties.FinitePrime₅ F → ℂ) (κ : PadicAlgCl p ≃+* ℂ) (ρ : ComplexAutomorphismsOver F →* M2 (PadicAlgCl p)) : Prop := Ct ρ ∧
  ∃ B, ∀ v V (σ : ComplexAutomorphismsOver F), B < residueFieldSize₂ v → ValuationLiesOverPrime V v → Fr V (residueFieldSize₂ v) σ.toRingEquiv → κ (ρ σ).trace = a v ∧ (ρ σ).det = residueFieldSize₂ v
def Sy (ρ : ComplexAutomorphismsOver F →* M2 (PadicAlgCl p)) : Prop := ∃ N a f κ, N ≠ 0 ∧ HilbertEigenformVarieties.IsParallelWeightTwoEigenform N a f ∧ Cp a κ ρ ∧ Nk ρ (fun _ => True) ∧
  ∀ κ₂ : PadicAlgCl 2 ≃+* ℂ, ∃ ρ₂, Cp a κ₂ ρ₂ ∧ (∃ S, ∀ σ, AutomorphismCondition₂ e σ → Fix S σ.toRingEquiv → ρ₂ σ = 1) ∧ Nk ρ₂ (AutomorphismCondition₂ e)
end
def XA : Prop := ∀ F : IntermediateField ℚ Qb, (∃ ν : ComplexAutomorphismsOver F →* Qb ≃ₐ[F] Qb, Function.Surjective ν ∧ ∀ σ x, (ν σ x : ℂ) = σ x) ∧
  ∀ (p : ℕ) [Fact p.Prime] (e : Qb →+* ℂ_[p]), AutomorphismCondition₂ e (1 : ComplexAutomorphismsOver F) ∧ ∀ σ τ : ComplexAutomorphismsOver F, AutomorphismCondition₂ e σ → AutomorphismCondition₂ e τ → AutomorphismCondition₂ e (σ * τ)
def CH : Prop := ∀ (F : IntermediateField ℚ Qb) [NumberField F] (σ : ComplexAutomorphismsOver F) S (B : ℕ), ∃ (v : HilbertEigenformVarieties.FinitePrime₅ F) (V : _) (φ τ : ComplexAutomorphismsOver F) (n : ℤ), B < residueFieldSize₂ v ∧ ValuationLiesOverPrime V v ∧ Fr V (residueFieldSize₂ v) φ.toRingEquiv ∧
  (∀ l k : ℕ, l ≠ 0 → l ≤ B → ¬ HilbertEigenformVarieties.Dvd v (l ^ k)) ∧ Fix S (σ⁻¹ * (τ * φ ^ n * τ⁻¹)).toRingEquiv
def AA (P : ∀ (F : IntermediateField ℚ Qb) (g : ℕ) (A : To F g) (E : IntermediateField ℚ ℂ) (_ : IntegersInComplex E →+* AddMonoid.End A.Pt) (l : ℕ) [Fact l.Prime], Prop) : Prop :=
  ∀ F g A E ι (l : ℕ) [Fact l.Prime], To.HasRealMultiplication A E ι → P F g A E ι l
def PE : Prop := AA fun _ _ A E ι l _ => (∀ j : IntegersInComplex E →+* ℂ_[l], ∃ r, A.IsPlaneActionOfEmbedding ι j r) ∧ (∀ (j : IntegersInComplex E →+* ℂ_[l]) c, Fn ι j c → ∃ r : _ → M2 ℂ_[l], ∀ x ∈ A.TorusTateModule l, ∀ σ, c (A.α σ ∘ x) = r σ *ᵥ c x) ∧
  ∀ σ, (∀ (j : IntegersInComplex E →+* ℂ_[l]) r, A.IsPlaneActionOfEmbedding ι j r → r σ = 1) → ∀ (k : ℕ) x, l ^ k • x = 0 → A.α σ x = x
def PK : Prop := AA fun _ _ A E ι l _ => ∀ (j : IntegersInComplex E →+* ℂ_[l]) r, A.IsPlaneActionOfEmbedding ι j r → r 1 = 1 ∧ (∀ σ τ, r (σ * τ) = r σ * r τ) ∧ Ct r ∧
  (∀ X r', IsUnit X → (∀ σ, r' σ * X = X * r σ) → A.IsPlaneActionOfEmbedding ι j r') ∧
  ∀ σ u (q : ℕ), (∀ (k : ℕ) x, l ^ k • x = 0 → A.α σ (A.α σ x) - ι u (A.α σ x) + q • x = 0) → r σ * r σ - j u • r σ + (q : ℂ_[l]) • 1 = 0
def PL : Prop := ∀ (F : IntermediateField ℚ Qb) [NumberField F] g (A : HilbertEigenformVarieties.AV F g) E ι (l : ℕ) [Fact l.Prime] a κ ρ (j : IntegersInComplex E →+* ℂ_[l]) r, A.to.HasRealMultiplication E ι → A.BelongsToEigensystem a _ ι → Cp a κ ρ →
  Nk ρ (fun _ => True) → (∀ t, j t = algebraMap _ _ (κ.symm t)) → A.to.IsPlaneActionOfEmbedding ι j r → ∃ X, IsUnit X ∧ ∀ σ, up ρ σ * X = X * r σ
def MB : Prop := ∀ (F : IntermediateField ℚ Qb) [NumberField F] (p : ℕ) [Fact p.Prime] (e : Qb →+* ℂ_[p]) ρ, HilbertEigenformVarieties.Odd' F → Sy (F := F) e ρ → Mv e (up ρ)
def RS : Prop := ∀ (F F' : IntermediateField ℚ Qb) (p : ℕ) [Fact p.Prime] (e : Qb →+* ℂ_[p]) r (u : ComplexAutomorphismsOver F' →* ComplexAutomorphismsOver F), (∀ σ x, u σ x = σ x) → (∀ σ, AutomorphismCondition₂ e σ → σ ∈ u.range) → Mv e r → Mv e (r ∘ u)
def KF : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Subfield (PadicAlgCl p)) [NumberField K] (κ : ℂ ≃+* PadicAlgCl p), ∃ (F : IntermediateField ℚ Qb) (_ : NumberField F) (_ : F ≃+* K)
  (s : ComplexAutomorphismsOver F ≃* PadicAlgCl p ≃ₐ[K] PadicAlgCl p), (∀ x, x ∈ F ↔ κ x ∈ K) ∧ (∀ y ∈ K, ∃ x : Qb, κ x = y) ∧ ∀ σ x, s σ (κ x) = κ (σ x)
def RW : Prop := ∀ (F : IntermediateField ℚ Qb) [NumberField F], ∃ (b : Qa ≃+* Qb) (K : IntermediateField ℚ Qa) (_ : NumberField K) (i : K ≃+* F) (s : ComplexAutomorphismsOver F →* K.fixingSubgroup)
  (π : HilbertEigenformVarieties.FinitePrime₅ F ≃ HeightOneSpectrum (𝓞 K)), (∀ x, x ∈ K ↔ b x ∈ F) ∧ Function.Surjective s ∧ (∀ σ x, (b ((s σ).1 x) : ℂ) = σ (b x)) ∧
  (∀ U ∈ nhds (1 : K.fixingSubgroup), ∃ S, ∀ σ, Fix S σ.toRingEquiv → s σ ∈ U) ∧ (∀ v w, (∀ (x : 𝓞 K) (x' : 𝓞 F), i x = x' → (x ∈ v.asIdeal ↔ x' ∈ w.asIdeal)) → π w = v) ∧
  (∀ w, residueFieldSize₂ w = Ideal.absNorm (π w).asIdeal ∧ ∀ V, ValuationLiesOverPrime V w → ∃ P : Ideal (𝓞 Qa), (P.IsMaximal ∧ P.comap (algebraMap (𝓞 K) _) = (π w).asIdeal) ∧ ∀ σ q, Fr V q σ.toRingEquiv → Fb P q (s σ)) ∧
  ∀ (p : ℕ) [Fact p.Prime] (e : Qb →+* ℂ_[p]) (P : Ideal (𝓞 Qa)) σ, (∀ x, x ∈ P ↔ ‖e (b x)‖ < 1) → (AutomorphismCondition₂ e σ ↔ Fb P 1 (s σ))
def OfB : Prop := (XA → CH) ∧ (SH → LS → PA → PS → PE) ∧ (SH → PK) ∧ (CH → BR → TR → PW → PK → PL) ∧ (HilbertEigenformVarieties.ParallelWeightTwoVarietyOddDegree → (∀ F g (A : HilbertEigenformVarieties.AV F g), A.to.IsAlgebraicAction) → TR → KA → XA → PE → PK → PL → MB) ∧ (PE → RS) ∧ (XA → RW)
end ProPGrothendieck.GrothendieckReductions.S
