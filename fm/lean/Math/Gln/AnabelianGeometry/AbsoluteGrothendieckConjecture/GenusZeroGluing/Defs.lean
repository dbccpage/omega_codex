import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain Filter Topology
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ IsPlaceOverPoint Ine Geo Imm)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section Gp
variable {F : Type} [Group F] [TopologicalSpace F]
def IsPadicPower₂ (x : F) (u : ℤ_[l]) (y : F) : Prop := ∃ e : Multiplicative ℤ_[l] →* F,
  Continuous e ∧ e (Multiplicative.ofAdd 1) = x ∧ y = e (Multiplicative.ofAdd u)
def Fre {r : ℕ} (b : Fin r → F) : Prop := ProP l F ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ a : Fin r → P,
    ∃! t : F →* P, IsLocallyConstant t ∧ ∀ i : Fin r, t (b i) = a i
def A1 {n : ℕ} (x : Fin n → F) (a : MulAut F) : Prop := Continuous a ∧ ∀ c : Fin n, IsConj (a (x c)) (x c)
def ActsByScalarOnHoms (β : MulAut F) (u : ℤ_[l]) : Prop := ∀ lam : F → ℤ_[l], IsHom l ⊤ lam → ∀ y : F, lam (β y) = u * lam y
variable {G : Type} [Group G] [TopologicalSpace G]
def IsCuspScalingOuterAction (χ : G →* ℤ_[l]ˣ) {n : ℕ} (x : Fin n → F) (ρ : G → MulAut F) : Prop :=
  (∀ σ : G, Continuous (ρ σ)) ∧ (∀ σ τ : G, ∃ u : F, ∀ y : F, ρ σ (ρ τ y) = u * ρ (σ * τ) y * u⁻¹) ∧
  (∀ (σ₀ : G) (N : Subgroup F), N.Normal → IsOpen (N : Set F) →
    ∀ᶠ σ : G in 𝓝 σ₀, ∃ u : F, ∀ y : F, ρ σ y * (u * ρ σ₀ y * u⁻¹)⁻¹ ∈ N) ∧
  ∀ (σ : G) (c : Fin n), ∃ g : F, IsPadicPower₂ l (x c) (χ σ : ℤ_[l]) (g * ρ σ (x c) * g⁻¹)
def Cnj (D : Subgroup G) (a : MulAut F) (ρ ρ' : G → MulAut F) : Prop :=
  ∀ σ ∈ D, ∃ u : F, ∀ y : F, ρ σ (a y) = u * a (ρ' σ y) * u⁻¹
def Cov (χ : G →* ℤ_[l]ˣ) (G' : Subgroup G) (𝒟 : Set (Subgroup G)) : Prop :=
  G'.Normal ∧ (G' : Set G) ⊆ closure {σ : G | ∃ D ∈ 𝒟, ∃ τ : G, ∃ δ ∈ D, σ = τ * δ * τ⁻¹} ∧
  ∀ D ∈ 𝒟, ∃ σ ∈ D, σ ∈ G' ∧ ¬ IsOfFinOrder (χ σ)
end Gp

section Flt
def Filt {A : Type} [Group A] (w : A →* ℤ_[l]ˣ) (J : ℕ → Subgroup A) (I : ℕ → Type)
    (φ : ∀ m : ℕ, I m → A → ℤ_[l]) : Prop :=
  J 1 = w.ker ∧ (∀ m : ℕ, (J m).Normal) ∧ (∀ a : A, (∀ m : ℕ, 1 ≤ m → a ∈ J m) → a = 1) ∧
  ∀ m : ℕ, 1 ≤ m → (∀ a : A, a ∈ J (m + 1) ↔ a ∈ J m ∧ ∀ i : I m, φ m i a = 0) ∧
    (∀ (i : I m), ∀ a ∈ J m, ∀ a' ∈ J m, φ m i (a * a') = φ m i a + φ m i a') ∧
    ∀ (i : I m) (β : A), ∀ a ∈ J m, φ m i (β * a * β⁻¹) = (w β : ℤ_[l]) ^ m * φ m i a
def ScalarAutGroup (F : Type) [Group F] [TopologicalSpace F] [CompactSpace F] [T2Space F] : Subgroup (MulAut F × ℤ_[l]ˣ) where
  carrier := {q | Continuous q.1 ∧ ActsByScalarOnHoms l q.1 (q.2 : ℤ_[l])}
  one_mem' := ⟨continuous_id, fun lam _ y => by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨ha.1.comp hb.1, fun lam h y => by
    have h1 := ha.2 lam h (b.1 y)
    have h2 := hb.2 lam h y
    simp only [Prod.fst_mul, Prod.snd_mul, MulAut.mul_apply, Units.val_mul]
    rw [h1, h2, mul_assoc]⟩
  inv_mem' := fun {a} ha => ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := a.1.toEquiv) ha.1,
    fun lam h y => by
      have h1 := ha.2 lam h (a.1⁻¹ y)
      rw [MulAut.apply_inv_self] at h1
      simp only [Prod.fst_inv, Prod.snd_inv]
      rw [h1, ← mul_assoc, Units.inv_mul, one_mul]⟩
def wS (F : Type) [Group F] [TopologicalSpace F] [CompactSpace F] [T2Space F] : ScalarAutGroup l F →* ℤ_[l]ˣ :=
  (MonoidHom.snd (MulAut F) ℤ_[l]ˣ).comp (ScalarAutGroup l F).subtype
end Flt

section Ex
variable {G : Type} [Group G] [TopologicalSpace G] {E : Type} [Group E] [TopologicalSpace E]
  {E' : Type} [Group E'] [TopologicalSpace E']
def IsMarkedExtension₂ (χ : G →* ℤ_[l]ˣ) (pr : E →* G) {n : ℕ} (x : Fin n → pr.ker) : Prop :=
  Continuous pr ∧ Function.Surjective pr ∧ ∀ (e : E) (c : Fin n), ∃ g : pr.ker,
    IsPadicPower₂ l (x c) (χ (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)
def Eqv (D : Subgroup G) (pr : E →* G) (pr' : E' →* G) (θ : pr'.ker ≃* pr.ker) : Prop :=
  ∀ e' : E', pr' e' ∈ D → ∃ e : E, pr e = pr' e' ∧
    ∀ f : pr'.ker, θ (MulAut.conjNormal e' f) = MulAut.conjNormal e (θ f)
def Iso (D : Subgroup G) (pr : E →* G) (pr' : E' →* G) {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (θ : pr'.ker ≃* pr.ker) : Prop :=
  Continuous θ ∧ (∀ c : Fin n, IsConj (θ (x' c)) (x c)) ∧ Eqv D pr pr' θ
def IsMarkedExtensionIso (pr : E →* G) (pr' : E' →* G) {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker) (Φ : E' ≃* E) : Prop :=
  Continuous Φ ∧ (∀ e' : E', pr (Φ e') = pr' e') ∧
    ∀ c : Fin n, ∃ g ∈ pr.ker, Φ (x' c : E') = g * (x c : E) * g⁻¹
omit [Fact l.Prime] in
def ProLResidual (F : Subgroup E) : Subgroup E :=
  (⨅ V : {V : Subgroup F // V.Normal ∧ IsOpen (V : Set F) ∧ ∃ a : ℕ, V.index = l ^ a}, V.1).map F.subtype
end Ex

section Ar
def chi (k : Type) [Field k] : AbsGaloisGroup₂ k →* ℤ_[l]ˣ :=
  (cyclotomicCharacter (Kb k) l).comp (MulSemiringAction.toRingAut (AbsGaloisGroup₂ k) (Kb k))
def EmbeddingDecompositionGroup {k : Type} [Field k] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] (ι : Kb k →+* Ω) :
    Subgroup (AbsGaloisGroup₂ k) where
  carrier := {σ | ∀ (z : Kb k) (c : K), ι z = algebraMap K Ω c → σ z = z}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {a b} ha hb z c h => by rw [AlgEquiv.mul_apply, hb z c h, ha z c h]
  inv_mem' := fun {a} ha z c h => by
    have h1 : a⁻¹ (a z) = z := a.symm_apply_apply z
    rwa [ha z c h] at h1
def IsEmbeddingOverBase {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {Ω : Type} [Field Ω] [Algebra K Ω]
    (ι : Kb k →+* Ω) : Prop := ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c)
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
def Can (ζ : ℕ+ → Ω) (a : Ω) (ν : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O a ∧ Ine K O ν ∧
  ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r
def Out {n : ℕ} (y : Fin n → K) (γ : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ (O : ValuationSubring Ω) (a : Ω),
  IsPlaceOverPoint K O a ∧ (∀ c : Fin n, a ≠ algebraMap K Ω (y c)) ∧ Ine K O γ
omit [Fact l.Prime] in
def InL {n : ℕ} (y : Fin n → K) (γ : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ h : γ ∈ Geo K Ω,
  ∀ V : Subgroup (Geo K Ω), V.Normal → IsOpen (V : Set (Geo K Ω)) → (∃ a : ℕ, V.index = l ^ a) →
    (∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → δ ∈ V) → (⟨γ, h⟩ : Geo K Ω) ∈ V
end Ar

section Top
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsProLLineGroup (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E) (p : Fin (m + 2) → k)
    {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] (ι : Kb k →+* Ω) : Prop :=
  ∃ (_ : (ProLResidual l pr.ker).Normal) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E ⧸ ProLResidual l pr.ker),
    Continuous π ∧ Function.Surjective π ∧
    (∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (e : E), π γ = (e : E ⧸ ProLResidual l pr.ker) → ∀ z : Kb k, ι (pr e z) = γ (ι z)) ∧
    (∀ γ : Ω ≃ₐ[RatFunc k] Ω, π γ = 1 ↔ InL l k p γ) ∧
    ∀ c : Fin (m + 2), (∃ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω (p c)) ν) ∧
      ∀ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (algebraMap k Ω (p c)) ν →
        ∃ f ∈ pr.ker, π ν = ((f * x c.castSucc * f⁻¹ : E) : E ⧸ ProLResidual l pr.ker)
end Top

end
end AbsoluteGrothendieck.GenusZeroProLGluing
