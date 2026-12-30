import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Interpolation
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  (𝒱 : Weight N)

theorem exists_subgroup_cpt : ∃ U : Subgroup (GL (Fin N) K), U = cpt K N ∧ IsOpen (cpt K N) ∧ IsCompact (cpt K N) := RationalInterpolation.exists_subgroup

theorem coef_injective {Φ Φ' : GL (Fin N) K → 𝒱.End K ℂ_[p]} (h : IsLocallyConstant Φ) (h' : IsLocallyConstant Φ')
    (e : coef 𝒱 Φ = coef 𝒱 Φ') : Φ = Φ' := funext fun k =>
  RationalInterpolation.ext 𝒱 ((h.isOpen_fiber (Φ k)).inter (h'.isOpen_fiber (Φ' k))) ⟨k, rfl, rfl⟩ fun x ⟨(a : _ = _), (b : _ = _)⟩ => a ▸ b ▸ congrFun e x

def IsRat (C : 𝒱.End K ℂ_[p]) : Prop := ∀ k, coef 𝒱 (fun _ => C) k ∈ Set.range (unramifiedQuadraticInclusion (p := p))

theorem isRat_loc (g : GL (Fin N) K) : IsRat 𝒱 (𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) g) := RationalInterpolation.loc_mem 𝒱 g

theorem exists_lagrange {U : Set (GL (Fin N) K)} (ho : IsOpen U) (hc : IsCompact U) (hne : U.Nonempty) :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (C : Fin n → 𝒱.End K ℂ_[p]), (∀ i, g i ∈ U ∧ IsRat 𝒱 (C i)) ∧
      (∀ i, ∀ k ∈ U, coef 𝒱 (fun _ => C i) k ∈ W2 p) ∧ (∀ i j, coef 𝒱 (fun _ => C i) (g j) = if i = j then 1 else 0) ∧
      ∀ A, A = ∑ i, coef 𝒱 (fun _ => A) (g i) • C i := 
  RationalInterpolation.exists_basis 𝒱 le_rfl (RationalInterpolation.loc_mem 𝒱) ho hc hne

theorem IsRat.exists_conj {𝒱 : Weight N} {A A' : 𝒱.End K ℂ_[p]} (h : IsRat 𝒱 A) (h' : IsRat 𝒱 A') :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (C : Fin n → 𝒱.End K ℂ_[p]), (∀ i, g i ∈ cpt K N ∧ IsRat 𝒱 (C i)) ∧
      ∀ k k', coef 𝒱 (fun _ => A) k * coef 𝒱 (fun _ => A') k' = ∑ i, coef 𝒱 (fun _ => C i) (k * (g i * k' * (g i)⁻¹)) := 
  RationalInterpolation.exists_conj 𝒱 h h'

theorem exists_interpolation {I : Type} [Finite I] {f : I → GL (Fin N) K → ℂ_[p]} (hf : ∀ i, IsCoef 𝒱 (f i)) :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (e : Fin n → GL (Fin N) K → Z2 p), (∀ j, IsCoef 𝒱 fun k => inc (e j k)) ∧
      ∀ i k, f i k = ∑ j, f i (g j) * inc (e j k) := RationalInterpolation.exists_interpolation 𝒱 hf

theorem mem_lat {Λ R I : Type} [CommRing Λ] [Algebra (Z2 p) Λ] [CommRing R] [Algebra ℂ_[p] R] [Fintype I] (ι : Λ →+* R)
    (hι : Injective ι) (hz : ∀ z : Z2 p, ι (algebraMap _ Λ z) = algebraMap ℂ_[p] R (inc z)) {f : GL (Fin N) K → Λ}
    (hf : support f ⊆ cpt K N) (c : I → R) {Φ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]} (hΦ : ∀ i, IsLocallyConstant (Φ i))
    (e : ∀ k ∈ cpt K N, ι (f k) = ∑ i, coef 𝒱 (Φ i) k • c i) : f ∈ lat K Λ 𝒱 := by
  obtain ⟨n, g, b, hb, H⟩ := exists_interpolation 𝒱 fun i => RationalInterpolation.isCoef_indicator 𝒱 RationalInterpolation.isClopen_cpt le_rfl (hΦ i)
  have e' k : ι (f k) = ∑ i, (cpt K N).indicator (coef 𝒱 (Φ i)) k • c i := by
    by_cases h : k ∈ cpt K N
    · simp [h, e]
    · simp [h, support_subset_iff'.1 hf k h]
  rw [show f = ∑ j, f (g j) • (algebraMap (Z2 p) Λ ∘ b j) from funext fun k => hι ?_]
  · exact Submodule.sum_smul_mem _ _ fun j _ => Submodule.subset_span ⟨_, hb j, rfl⟩
  simp only [Finset.sum_apply, Pi.smul_apply, comp, smul_eq_mul, map_sum, map_mul, hz, e', H _ k, Finset.sum_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def, map_mul]; ring

end ArtinSoluble.L.Vec
