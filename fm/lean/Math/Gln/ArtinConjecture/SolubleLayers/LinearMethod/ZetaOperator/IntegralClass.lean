import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination.IntegralLattice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.FarTwists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.RationalCoefficients
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
open Fam (Source Coef)
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem exists_lattice (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (𝒱 : Weight N) : ∃ T : (𝒱.End 𝒦 ℂ_[p])ˣ,
    ∀ g ∈ Vec.cpt 𝒦 N, ∀ i j, (T.val * 𝒱.loc (1 : 𝒦ˣ →ₜ* ℂ_[p]ˣ) g * T⁻¹.val) i j ∈ Witt p := by
  obtain ⟨T, h⟩ := FiniteDomination.tensor_lattice p 𝒦 𝒱.d
  refine ⟨GeneralLinearGroup.map (algebraMap _ ℂ_[p]) T, fun g hg i j => ?_⟩
  have rep {E : Type} [Field E] (g : GL (Fin N) E) (i j) : 𝒱.rep g i j = (g.det : E) ^ 𝒱.shift * 𝒱.ρ g.1 i j := by simp [Weight.rep]
  have map {E F : Type} [Field E] [Field F] (f : E →+* F) (g : GL (Fin N) E) (i j) : 𝒱.rep (g.map f) i j = f (𝒱.rep g i j) := by
    rw [rep, rep, map_mul, map_zpow₀, GeneralLinearGroup.map_det]; exact congrArg _ (congrFun₂ (𝒱.map_ρ f g.1) i j).symm
  obtain ⟨r, e⟩ := h (𝒱.rep g) (fun σ i j => by
    rw [← norm_algebraMap' ℂ_[p], show ‖algebraMap _ ℂ_[p] (σ _)‖ = _ from C.Rec.norm_emb (cEmb σ) _, rep, norm_mul, norm_zpow, hg.2, _root_.one_zpow, one_mul]
    let a : Matrix (Fin N) (Fin N) (NormedField.valuation (K := 𝒦)).integer := fun r c => ⟨g r c, hg.1 r c⟩
    rw [show g.1 = a.map (Subring.subtype _) from rfl, ← 𝒱.map_ρ]; exact (𝒱.ρ a i j).2) i j
  have : 𝒱.loc (1 : 𝒦ˣ →ₜ* ℂ_[p]ˣ) g = (of fun u v : Emb p 𝒦 → 𝒱.d => ∏ σ : Emb p 𝒦, σ (𝒱.rep g (u σ) (v σ))).map (algebraMap _ ℂ_[p]) := by
    ext u v
    rw [map_apply, of_apply, map_prod]
    exact (one_mul (M := ℂ_[p]) _).trans (Finset.prod_congr rfl fun σ _ => map (embIn ℂ_[p] σ) g _ _)
  rw [this, ← map_inv, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_map_apply, ← Matrix.map_mul, ← Matrix.map_mul, map_apply, ← e,
    ← IsScalarTower.algebraMap_apply]
  exact Z.algebraMap_mem_wittSubring r

theorem witt_le (C : Coef p) : Witt p ≤ C.Br := Coef.Wr_le_unramifiedCompositumRing

section
variable {K δ E : Type} [Field K] [NumberField K] [Fintype δ] [DecidableEq δ] [Field E] (R : Subring E) {L : Level K N E δ} (int : ∀ u i j, L.σ u i j ∈ R)

def FiniteDomination.lin (ξ : AdelicCochain K N E δ) : (List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × δ →₀ R) →ₗ[R] E := Finsupp.linearCombination R fun x => ξ x.1 x.2.1 x.2.2

theorem FiniteDomination.retract {G A : Type} [Group G] [Group A] (ι : G →* A) {U : Subgroup A} (τ : U →* Matrix δ δ E) (int : ∀ u i j, τ u i j ∈ R) :
    letI C (η : List G → A → δ → E) := η [] = 0 ∧ (∀ γ s a, η (s.map (γ * ·)) (ι γ * a) = η s a) ∧ ∀ (u : U) s a, η s (a * u) = η s a ᵥ* τ u
    ∃ π : List G → A → δ → List G × A × δ →₀ R, (∀ ζ : _ →ₗ[R] E, C fun s a i => ζ (π s a i)) ∧
      ∀ ξ, C ξ → ∀ s a i, Finsupp.linearCombination R (fun x : List G × A × δ => ξ x.1 x.2.1 x.2.2) (π s a i) = ξ s a i := by
  obtain ⟨r, u, e, h⟩ : ∃ (r : A → A) (u : A → U), (∀ b, r b * u b = b) ∧ ∀ b (v : U), r (b * v) = r b ∧ u (b * v) = u b * v :=
    ⟨fun b => (b : _ ⧸ U).out, fun b => ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (b : _ ⧸ U))⟩, by simp, fun b v => by
      simp [Subtype.ext_iff, mul_assoc]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : U → δ → δ → R, ∀ v i (f : δ → E), ∑ j, σ v j i • f j = (f ᵥ* τ v) i :=
    ⟨fun v j i => ⟨_, int v j i⟩, fun v i f => Finset.sum_congr rfl fun j _ => mul_comm (τ v j i) (f j)⟩
  refine ⟨fun s a i => s.head?.elim 0 fun g => ∑ j, σ (u (ι g⁻¹ * a)) j i • .single (s.map (g⁻¹ * ·), r (ι g⁻¹ * a), j) 1,
    fun ζ => ⟨by ext; simp, fun γ s a => ?_, fun v s a => funext fun i => ?_⟩, fun ξ c s a i => ?_⟩ <;> rcases s with _ | ⟨g, s⟩
  · rfl
  · simp [mul_assoc]
  · simp [vecMul]
  · simp only [List.head?_cons, Option.elim, map_sum, map_smul, hσ, ← mul_assoc, h, map_mul, vecMul_vecMul]
  · simp [c.1]
  · simp only [List.head?_cons, Option.elim, map_sum, map_smul, hσ, Finsupp.linearCombination_single, one_smul]
    rw [← c.2.2, e, c.2.1]

include int

theorem FiniteDomination.exists_retract : ∃ π : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → δ → List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × δ →₀ R,
    (∀ ζ : _ →ₗ[R] E, L.IsCo fun s a i => ζ (π s a i)) ∧ ∀ ξ, L.IsCo ξ → ∀ s a i, lin R ξ (π s a i) = ξ s a i :=
  (retract R (iK K N) L.σ int).imp fun _ h => ⟨fun ζ => ⟨(h.1 ζ).1, (h.1 ζ).2.1, (h.1 ζ).2.2⟩, fun ξ c => h.2 ξ ⟨c.1, c.2, c.3⟩⟩

theorem integral_aux [IsTotallyComplex K] [IsPrincipalIdealRing R] {η} (hη : L.IsCo η) (closed : cob η = 0) (ne : ¬ Exact L.IsCo η) :
    ∃ (ℓ : E →ₗ[R] E) (θ : AdelicCochain K N E δ) (z : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × δ →₀ R),
      (∀ s a i, θ s a i ∈ R) ∧ Exact L.IsCo (θ - fun s a i => ℓ (η s a i)) ∧ (z.sum fun x c => c * θ x.1 x.2.1 x.2.2) = 1 ∧
      ∀ ξ, Exact L.IsCo ξ → (z.sum fun x c => c * ξ x.1 x.2.1 x.2.2) = 0 := by
  have ev (ξ : AdelicCochain K N E δ) (s a i) : FiniteDomination.lin R ξ (.single (s, a, i) 1) = ξ s a i := by simp [FiniteDomination.lin]
  have inv (f : _ →ₗ[R] E) : FiniteDomination.lin R (fun s (a : FiniteAdelicGeneralLinear₂ K N) (i : δ) => f (Finsupp.single (s, a, i) (1 : R))) = f := by ext x; simp [FiniteDomination.lin]
  obtain ⟨π, co, fix⟩ := FiniteDomination.exists_retract R int
  obtain ⟨D, hD⟩ : ∃ D : Module.End R (List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × δ →₀ R),
      ∀ ζ : _ →ₗ[R] E, cob (fun s a i => ζ (π s a i)) = fun s a i => ζ (D (.single (s, a, i) 1)) :=
    ⟨Finsupp.linearCombination R fun x => cob (π · x.2.1 x.2.2) x.1, fun ζ => by ext; simp [Z.K.cob_apply, Z.K.map_cob]⟩
  have kill {z} (hz : D z = 0) {ξ} (c : L.IsCo ξ) : FiniteDomination.lin R (cob ξ) z = 0 := by
    have := hD (FiniteDomination.lin R ξ)
    simp only [fix ξ c] at this
    rw [this]; exact (LinearMap.congr_fun (inv (FiniteDomination.lin R ξ ∘ₗ D)) z).trans (by simp [hz])
  obtain ⟨T, P, H, H0, -, He, fin, eq⟩ := L.neat.exists_dominate
  have mv (γ s a) (u : L.U) : integ (H (List.map (γ * ·) s) (iK K N γ * a * u)) η = integ (H s a) η ᵥ* L.σ u := by
    rw [He γ s a u u.2, integ, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
    simp only [hη.right, hη.left, integ, Finsupp.sum, sum_vecMul, smul_vecMul]
  have hH : L.IsCo fun s a => integ (H s a) η := ⟨by rw [H0]; rfl, fun γ s a => by simpa using mv γ s a 1, fun u s a => by simpa using mv 1 s a u⟩
  obtain ⟨l, ζ, z, hz, one, h⟩ := FiniteDomination.periods (R := R) Subtype.val_injective D (FiniteDomination.lin R η) (Set.finite_range fun y : T × δ => η y.1.1.1 y.1.1.2 y.2) (fun z hz => by
    rw [← sub_zero (FiniteDomination.lin R η z), ← kill hz hH]
    simp only [FiniteDomination.lin, Finsupp.linearCombination_apply, ← Finsupp.sum_sub, ← smul_sub]
    refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
    rw [eq _ η hη.nil x.1 x.2.1, Pi.add_apply, add_sub_cancel_right, show integ _ (cob η) = 0 by simp [closed, integ], add_zero, integ, Finsupp.sum, Finset.sum_apply]
    refine sum_mem fun w m => ?_
    obtain ⟨y, hy, γ, u, hu, rfl⟩ := fin _ _ w m
    rw [Pi.smul_apply, hη.right ⟨u, hu⟩, hη.left, vecMul, dotProduct_comm]
    exact zsmul_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨_, int ⟨u, hu⟩ j x.2.2⟩ : R) (x := η y.1 y.2 j) (Submodule.subset_span (by exact ⟨(⟨y, hy⟩, j), rfl⟩))) _)
    fun ⟨ζ, e⟩ => ne ⟨_, co ζ, by simp only [hD, e, ev]⟩
  refine ⟨l, fun s a i => (ζ ∘ₗ D + l ∘ₗ FiniteDomination.lin R η) (.single (s, a, i) 1), z, fun s a i => ?_, ⟨_, co ζ, by rw [hD]; ext; simp [ev]⟩,
    (LinearMap.congr_fun (inv (ζ ∘ₗ D + l ∘ₗ FiniteDomination.lin R η)) z).trans (by simp [hz, one]), by rintro _ ⟨ξ, c, rfl⟩; exact kill hz c⟩
  obtain ⟨r, e⟩ := h (.single (s, a, i) 1)
  exact (congrArg (· ∈ R) e).mp r.2

end

theorem exists_integral {K δ : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Fintype δ] [DecidableEq δ] (C : Coef p) {L : Level K N ℂ_[p] δ}
    (int : ∀ u i j, L.σ u i j ∈ C.Br) {η} (hη : L.IsCo η) (closed : cob η = 0) (ne : ¬ Exact L.IsCo η) :
    ∃ (ℓ : ℂ_[p] →ₗ[C.Br] ℂ_[p]) (θ : AdelicCochain K N ℂ_[p] δ) (z : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × δ →₀ C.Br),
      (∀ s a i, θ s a i ∈ C.Br) ∧ Exact L.IsCo (θ - fun s a i => ℓ (η s a i)) ∧ (z.sum fun x c => c * θ x.1 x.2.1 x.2.2) = 1 ∧
      ∀ ξ, Exact L.IsCo ξ → (z.sum fun x c => c * ξ x.1 x.2.1 x.2.2) = 0 := integral_aux C.Br int hη closed ne

end ArtinSoluble.L.Op
