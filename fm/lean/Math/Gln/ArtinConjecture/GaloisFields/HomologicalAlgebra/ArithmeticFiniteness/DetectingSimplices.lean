import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.PoincareDuality
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteTestDetection
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinSoluble.Z.K (cob)

def FinTest : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (E : Type) [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ : Finset E) (𝒱 : ArtinSoluble.L.Loc.Weight N) (k : E → ℤ)
  (eq : X.δ ≃ (E → 𝒱.d)), Match X e Φ 𝒱 k X.U eq → X.Std →
  ∃ T : Finset (List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N), ∀ θ, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U θ →
    cob θ = 0 → (∀ s, s.length ≠ X.q + 1 → θ s = 0) → (∀ p ∈ T, θ p.1 p.2 = 0) →
      ∃ β, ArtinSoluble.L.Op.IsComplexCochain (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U β ∧ θ = cob β

theorem lin_key {C W : Type*} [AddCommGroup C] [Module ℂ C] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (Z : Submodule ℂ C) (ev : C →ₗ[ℂ] W) : ∃ (m : ℕ) (b : Fin m → C), (∀ i, b i ∈ Z) ∧
      ∀ θ ∈ Z, ∃ c : Fin m → ℂ, θ - ∑ i, c i • b i ∈ Z ∧ ev (θ - ∑ i, c i • b i) = 0 := by
  let f : Z →ₗ[ℂ] W := ev.comp Z.subtype
  let bs := Module.finBasis ℂ (LinearMap.range f)
  have hpre : ∀ i, ∃ z : Z, f z = (bs i : W) := fun i => (bs i).2
  choose z hz using hpre
  refine ⟨_, fun i => (z i : C), fun i => (z i).2, fun θ hθ => ?_⟩
  let c := bs.repr ⟨f ⟨θ, hθ⟩, LinearMap.mem_range_self f _⟩
  refine ⟨c, Z.sub_mem hθ (Z.sum_mem fun i _ => Z.smul_mem _ (z i).2), ?_⟩
  have hs := congrArg Subtype.val (bs.sum_repr ⟨f ⟨θ, hθ⟩, LinearMap.mem_range_self f _⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
  rw [map_sub, map_sum]
  simp only [map_smul]
  have h2 : ∀ i, ev (z i : C) = (bs i : W) := fun i => hz i
  simp only [h2]
  rw [hs]
  simp [f]

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N))

def invariantCocyclesInDegree (q : ℕ) : Submodule ℂ (ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) where
  carrier := {θ | ArtinSoluble.L.Op.IsComplexCochain V U θ ∧ cob θ = 0 ∧ ∀ s, s.length ≠ q + 1 → θ s = 0}
  zero_mem' := by
    refine ⟨⟨rfl, fun γ s a => by simp, fun u _ s a => rfl⟩, ?_, fun s _ => rfl⟩
    funext s; exact ArtinSoluble.Z.K.cob_zero
  add_mem' := by
    rintro a b ⟨ha, ha2, ha3⟩ ⟨hb, hb2, hb3⟩
    refine ⟨⟨?_, fun γ s x => ?_, fun u hu s x => ?_⟩, ?_, fun s hs => ?_⟩
    · show a [] + b [] = 0; rw [ha.nil, hb.nil, add_zero]
    · show (a _ _ + b _ _) ᵥ* V γ = a s x + b s x
      rw [Matrix.add_vecMul, ha.left, hb.left]
    · show a s (x * u) + b s (x * u) = a s x + b s x
      rw [ha.right u hu, hb.right u hu]
    · funext s; show cob (fun t => a t + b t) s = 0
      rw [ArtinSoluble.Z.K.cob_add, ha2, hb2]; simp
    · show a s + b s = 0; rw [ha3 s hs, hb3 s hs, add_zero]
  smul_mem' := by
    rintro c a ⟨ha, ha2, ha3⟩
    refine ⟨⟨?_, fun γ s x => ?_, fun u hu s x => ?_⟩, ?_, fun s hs => ?_⟩
    · show c • a [] = 0; rw [ha.nil, smul_zero]
    · show (c • a _ _) ᵥ* V γ = c • a s x
      rw [Matrix.smul_vecMul, ha.left]
    · show c • a s (x * u) = c • a s x
      rw [ha.right u hu]
    · funext s; show cob (fun t => c • a t) s = 0
      rw [ArtinSoluble.Z.K.cob_smul, ha2]; simp
    · show c • a s = 0; rw [ha3 s hs, smul_zero]

def evT (T : Finset (List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N)) : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ →ₗ[ℂ] (T → δ → ℂ) where
  toFun θ p := θ p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

theorem finDimH_of (h : FinTest) : ArtinGalois.PoincareDualCycles.FinDimH := by
  unfold ArtinGalois.PoincareDualCycles.FinDimH
  intro K _ _ N X E _ _ e Φ 𝒱 k eq hM hS
  obtain ⟨T, hT⟩ := h K N X E e Φ 𝒱 k eq hM hS
  obtain ⟨m, b, hb, hc⟩ := lin_key (invariantCocyclesInDegree (ArtinSoluble.L.Op.complexTwistedRep e 𝒱 k) X.U X.q) (evT T)
  refine ⟨m, b, fun θ h1 h2 h3 => ?_⟩
  obtain ⟨c, hmem, hev⟩ := hc θ ⟨h1, h2, h3⟩
  obtain ⟨h1', h2', h3'⟩ := hmem
  obtain ⟨β, hβ, hβe⟩ := hT _ h1' h2' h3' fun p hp => congrFun hev ⟨p, hp⟩
  refine ⟨c, β, hβ, ?_⟩
  rw [← hβe]; abel
end ArtinGaloisProofs.FiniteTestDetection
