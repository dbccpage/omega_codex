import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneBoundStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.AdaptedRows

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AdaptedBasisExists : Prop :=
  ∀ (h : ℕ) (v : Lat p (Fin h)) (Ω : Matrix (Fin h) (Fin h) ℤ_[p]), AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.Prim p v →
    (Ω = 0 ∨ (3 ≤ h ∧ Ω.transpose = -Ω ∧ IsUnit Ω.det)) →
    ∃ (A : Matrix (Fin h) (Fin h) ℤ_[p]) (l' : Fin h → Fin h → ℤ_[p]) (i₀ : Fin h),
      IsUnit A.det ∧ A i₀ ⬝ᵥ v = 1 ∧ (∀ i, i ≠ i₀ → A i ⬝ᵥ v = 0) ∧
      ∀ i, i ≠ i₀ → l' i ⬝ᵥ v = 1 ∧ l' i ⬝ᵥ (Ω *ᵥ A i) = 0

theorem basis_of (hM2 : AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.AdaptedFormMatrix p) : AdaptedBasisExists p := by
  intro h v Ω hv hΩ
  classical
  obtain ⟨i, hi⟩ := hv
  rcases Nat.lt_or_ge h 2 with hh | hh
  ·
    have h1 : h = 1 := by have := i.2; omega
    subst h1
    have hu : IsUnit (v i) := PadicInt.isUnit_iff.mpr hi
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    refine ⟨Matrix.of fun _ _ => ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), fun _ _ => 0, 0, ?_, ?_,
      fun i hi => absurd (Subsingleton.elim i 0) hi, fun i hi => absurd (Subsingleton.elim i 0) hi⟩
    · rw [Matrix.det_unique, Matrix.of_apply]; exact Units.isUnit _
    · simp only [dotProduct, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact hu.unit.inv_mul
  · obtain ⟨A, hA, hA0, hAo, -, hl⟩ := hM2 h hh v v Ω ⟨i, hi⟩ hΩ
    choose! l' hl' using hl
    exact ⟨A, l', ⟨0, by omega⟩, hA, hA0, hAo, hl'⟩

def sOf {h' : ℕ} (c : Fin h' → ℤ_[p]) : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p] where
  toFun x := ∑ i, c i * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def ChartSubgroupConstruction : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F) (h : ℕ)
    (π : Fin h → F → ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (i₀ : Fin h) (k : ℕ) (z : F),
    IsOpen (V : Set F) → (∀ U : Subgroup F, IsOpen (U : Set F) → HasAbelianisationCoordinates p U) → Chart p V h π →
    z ∈ V → IsUnit A.det → A i₀ ⬝ᵥ (fun j => π j z) = 1 →
    (∀ i, i ≠ i₀ → A i ⬝ᵥ (fun j => π j z) = 0) →
    ∃ (Vk : Subgroup F) (hVk : IsOpen (Vk : Set F)) (h' : ℕ) (ρ : Fin h' → F → ℤ_[p])
      (hJ : ContinuousOn (fun y i => ρ i y) Vk) (c : Fin h' → ℤ_[p]),
      (∀ y, y ∈ Vk ↔ y ∈ V ∧ ∀ i, i ≠ i₀ → PadicInt.toZModPow k (A i ⬝ᵥ fun j => π j y) = 0) ∧
      Chart p Vk h' ρ ∧
      (∀ y ∈ Vk, A i₀ ⬝ᵥ (fun j => π j y) = ∑ i, c i * ρ i y) ∧
      ∀ y, (y ∈ Vk ∧ ‖A i₀ ⬝ᵥ (fun j => π j y) - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))) ↔
        z⁻¹ * y ∈ NN p k V

def FreeCellOrbitBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (Q : Dist p F) (j : ℕ),
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasCosetGrowthOrder p Q j V ∧ HasIntegralCharacterTransform p Q V) →
    (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ (V Vk : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) (Ω A : Matrix (Fin h) (Fin h) ℤ_[p])
      (l' : Fin h → Fin h → ℤ_[p]) (i₀ : Fin h) (k : ℕ) (z : F) (hVk : IsOpen (Vk : Set F))
      (h' : ℕ) (ρ : Fin h' → F → ℤ_[p]) (hJ : ContinuousOn (fun y i => ρ i y) Vk)
      (c : Fin h' → ℤ_[p]),
    IsOpen (V : Set F) → Chart p V h π → (Ω = 0 ∨ (3 ≤ h ∧ Ω.transpose = -Ω ∧ IsUnit Ω.det)) →
    (∀ c c' : Fin h → ℤ_[p], c ⬝ᵥ Ω.mulVec c' = 0 → ∀ n : ℕ, ∃ T : F → ZMod (p ^ n),
      IsLocallyConstant (fun y : V => T y) ∧ ∀ y ∈ V, ∀ y' ∈ V, T (y * y') = T y + T y' +
        PadicInt.toZModPow n ((∑ i, c i * π i y) * ∑ i, c' i * π i y')) →
    1 ≤ k → z ∈ V → IsUnit A.det →
    A i₀ ⬝ᵥ (fun i => π i z) = 1 → (∀ i, i ≠ i₀ → A i ⬝ᵥ (fun j => π j z) = 0) →
    (∀ i, i ≠ i₀ → l' i ⬝ᵥ (fun j => π j z) = 1 ∧ l' i ⬝ᵥ (Ω *ᵥ A i) = 0) →
    (∀ y, y ∈ Vk ↔ y ∈ V ∧ ∀ i, i ≠ i₀ → PadicInt.toZModPow k (A i ⬝ᵥ fun j => π j y) = 0) →
    Chart p Vk h' ρ → (∀ y ∈ Vk, A i₀ ⬝ᵥ (fun j => π j y) = ∑ i, c i * ρ i y) →
    (∀ y, (y ∈ Vk ∧ ‖A i₀ ⬝ᵥ (fun j => π j y) - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))) ↔
      z⁻¹ * y ∈ NN p k V) →
    ∀ B : ℝ, (∀ x g, IsInd p g (FormCongruentOneSet p (sOf p c) k ∩ cell p 1 x) →
        ‖latticePushforward p Q Vk hVk (fun y i => ρ i y) hJ g‖ ≤ B) →
      ∀ f, IsInd p f {x | z⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ B

theorem primitive_chart_of_not_mem {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ}
    {π : Fin h → F → ℤ_[p]} (hch : Chart p V h π) {z : F} (hz : z ∈ V) (hprim : z ∉ NN p 1 V) :
    AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.Prim p (fun j => π j z) := by
  by_contra hP
  apply hprim
  refine ⟨hz, fun lam hlam => ?_⟩
  obtain ⟨c, hc⟩ := hch.2.2 lam hlam
  rw [hc z hz]
  have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by positivity
  refine AbsoluteGrothendieck.SecondMomentDistributions.MM.padicInt_norm_sum_le p _ _ hr fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
  have h1 : ‖π i z‖ ≠ 1 := fun h1 => hP ⟨i, h1⟩
  have h2 : ‖π i z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) h1
  have h3 := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one (π i z) (-1)).mpr (by simpa using h2)
  simpa using h3

theorem groupOrbitBound_of_adaptedBasis (hB : AdaptedBasisExists p) (hC : ChartSubgroupConstruction p) (hO : FreeCellOrbitBound p) : GroupOrbitBound p := by
  intro F _ _ _ _ _ _ Q j hV hconj V z hVo hz hprim k hk
  obtain ⟨h, π, Ω, hch, hΩ, hT⟩ := (hV V hVo).2.1
  obtain ⟨A, l', i₀, hA, hA0, hAo, hl'⟩ :=
    hB h (fun j => π j z) Ω (primitive_chart_of_not_mem p hch hz hprim) hΩ
  obtain ⟨Vk, hVk, h', ρ, hJ, c, hmem, hchk, hc, hUU⟩ :=
    hC F V h π A i₀ k z hVo (fun U hU => (hV U hU).1) hch hz hA hA0 hAo
  refine ⟨Vk, hVk, h', fun y i => ρ i y, hJ, sOf p c, fun x hx y hy => ?_, ?_⟩
  · funext i
    exact (hchk.1 i).2 x hx y hy
  · exact hO F Q j hV hconj V Vk h π Ω A l' i₀ k z hVk h' ρ hJ c hVo hch hΩ hT hk hz hA hA0 hAo
      hl' hmem hchk hc hUU

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
