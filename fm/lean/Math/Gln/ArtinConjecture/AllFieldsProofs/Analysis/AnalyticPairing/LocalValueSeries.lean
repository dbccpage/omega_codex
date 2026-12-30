import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValueMahlerMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}

variable {F} in
theorem isVecA_series {𝔉 : Vec.Frame N F} {j : ℕ}
    {A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)} (h : IsVecA F S 𝔉 j A) :
    ∃ (M : ℕ) (ε : ℝ) (u : Vec.Two N F → Kˣ) (R : Type) (_ : NormedCommRing R) (_ : IsUltrametricDist R) (_ : CompleteSpace R)
      (_ : NormOneClass R) (ι : NormalClosureIntegers K →+* R) (ψ : G →* R) (T : Rˣ) (t : ℝ) (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → R),
      p ^ 3 * (Fintype.card (Vec.Two N F) + 1) < M ∧ Vec.OverconvergentProduct.Small 𝔉 j ((p : ℝ)⁻¹ ^ (M * 2)) ε u ∧
      T.1 = ψ (S.π (u (.inl 𝔉.o))) - 1 ∧ 0 < t ∧ t < 1 ∧ ‖T.1‖ ≤ t ∧ ‖T⁻¹.1‖ ≤ t⁻¹ ∧ ‖(p : R)‖ ≤ t ^ (M * 2) ∧
      (∀ z, ‖ι z‖ ≤ 1) ∧ (∀ g, ‖ψ g‖ ≤ 1) ∧
      (∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖(E.ℓ (S.π (u (.inl 𝔉.o)))).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ (M * 2)) ∧
      (∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (Vec.Two N F) + m.degree)) ∧
      (∀ (φ : R →+* ℂ_[p]) (s : ℝ), 0 < s → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) → φ.comp (ι.comp (algebraMap (Z2 p) (NormalClosureIntegers K))) = Vec.inc →
        Vec.IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ (φ T) (𝔉.g j) fun m a => φ (κ m a)) ∧
      ∀ᶠ χ in E.near ℂ_[p], ∃ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ ∧ 0 < s ∧ (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) ∧
        (∀ z, φ (ι z) = algebraMap (NormalClosureIntegers K) ℂ_[p] z) ∧ (∀ g, φ (ψ g) = χ g) ∧
        ∀ (g : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) (a : Pole p (Vec.Two N F)) (r : R),
          HasSum (fun m => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
            (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a) r →
          HasSum (fun m => φ (Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
            (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m) * φ (κ m a))
            (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A g a) χ) := by
  obtain ⟨M, ε, u, R, i1, i2, i3, i4, ι, ψ, T, t, c, out, κ, hM, hSm, hι, hψ, hT, ht0, ht1, hTt, hTi, hp, hψ1, hout,
    hnear, hnull, hκ, hW, hA⟩ := h
  refine ⟨M, ε, u, R, i1, i2, i3, i4, ι, ψ, T, t, κ, hM, hSm, hT, ht0, ht1, hTt, hTi, hp, hι, hψ, hψ1, hκ, hW, ?_⟩
  filter_upwards [hnear] with χ ⟨φ, s, hφ, hs, hφs, hφι, hφψ, hval⟩
  refine ⟨φ, s, hφ, hs, hφs, hφι, hφψ, fun g a r hr => ?_⟩
  have e : ∑' m, Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
      (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a = r := hr.tsum_eq
  rw [hA, e, hval]
  convert hr.map φ hφ using 1
  funext m
  exact (map_mul φ _ _).symm

variable {F} in
theorem isVecA_series_far {𝔉 : Vec.Frame N F} {j : ℕ}
    {A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K)} (h : IsVecA F S 𝔉 j A) :
    ∃ (M : ℕ) (ε : ℝ) (u : Vec.Two N F → Kˣ) (R : Type) (_ : NormedCommRing R) (_ : IsUltrametricDist R) (_ : CompleteSpace R)
      (_ : NormOneClass R) (ι : NormalClosureIntegers K →+* R) (ψ : G →* R) (T : Rˣ) (t : ℝ) (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → R),
      p ^ 3 * (Fintype.card (Vec.Two N F) + 1) < M ∧ Vec.OverconvergentProduct.Small 𝔉 j ((p : ℝ)⁻¹ ^ (M * 2)) ε u ∧
      T.1 = ψ (S.π (u (.inl 𝔉.o))) - 1 ∧ 0 < t ∧ t < 1 ∧ ‖T.1‖ ≤ t ∧ ‖T⁻¹.1‖ ≤ t⁻¹ ∧ ‖(p : R)‖ ≤ t ^ (M * 2) ∧
      (∀ z, ‖ι z‖ ≤ 1) ∧ (∀ g, ‖ψ g‖ ≤ 1) ∧
      (∀ g, ‖(E.ℓ g).toAdd‖ ≤ (p : ℝ)⁻¹ ^ (M * 2) * ‖(E.ℓ (S.π (u (.inl 𝔉.o)))).toAdd‖ → ‖ψ g - 1‖ ≤ t ^ (M * 2)) ∧
      (∀ m a, ‖κ m a‖ ≤ (t ^ p ^ 3)⁻¹ ^ (Fintype.card (Vec.Two N F) + m.degree)) ∧
      (∀ (φ : R →+* ℂ_[p]) (s : ℝ), 0 < s → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) → φ.comp (ι.comp (algebraMap (Z2 p) (NormalClosureIntegers K))) = Vec.inc →
        Vec.IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ (φ T) (𝔉.g j) fun m a => φ (κ m a)) ∧
      ∀ᶠ y in S.far 𝔈 ℂ_[p], ∃ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ ∧ 0 < s ∧ (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) ∧
        (∀ z, φ (ι z) = algebraMap (NormalClosureIntegers K) ℂ_[p] z) ∧ (∀ g, φ (ψ g) = y.2 g) ∧
        (∀ u : Kˣ, ‖(u : K)‖ = 1 → φ (ψ (S.π u)) = y.1.χ u) ∧
        ∀ (g : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) (a : Pole p (Vec.Two N F)) (r : R),
          HasSum (fun m => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
            (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a) r →
          HasSum (fun m => Vec.mahlerCoefficient (Vec.centre 𝔉.o (φ T.1))
            (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (g k) * φ (ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det)) m *
              φ (κ m a))
            (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A g a) y.2) := by
  obtain ⟨M, ε, u, R, i1, i2, i3, i4, ι, ψ, T, t, κ, hM, hSm, hT, ht0, ht1, hTt, hTi, hp, hι, hψ, hψ1, hκ, hW, hnear⟩ :=
    isVecA_series h
  refine ⟨M, ε, u, R, i1, i2, i3, i4, ι, ψ, T, t, κ, hM, hSm, hT, ht0, ht1, hTt, hTi, hp, hι, hψ, hψ1, hκ, hW, ?_⟩
  have hy : ∀ᶠ y in S.far 𝔈 ℂ_[p], y ∈ (Set.univ ×ˢ {χ | ∃ (φ : R →+* ℂ_[p]) (s : ℝ), Continuous φ ∧ 0 < s ∧
      (∀ r, ‖φ r‖ ≤ ‖r‖ ^ s) ∧ (∀ z, φ (ι z) = algebraMap (NormalClosureIntegers K) ℂ_[p] z) ∧ (∀ g, φ (ψ g) = χ g) ∧
      ∀ (g : (Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) (a : Pole p (Vec.Two N F)) (r : R),
        HasSum (fun m => Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
          (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m * κ m a) r →
        HasSum (fun m => φ (Vec.mahlerCoefficient (Vec.centre 𝔉.o T.1)
          (fun k => ι (g k) * ext0 (fun v => ψ (S.π v)) (Vec.latPt (𝔉.b j) k).det) m) * φ (κ m a))
          (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A g a) χ)}) ∧ S.Lifts y.2 y.1.χ :=
    Filter.inter_mem (Filter.mem_inf_of_left (Filter.prod_mem_prod Filter.univ_mem hnear))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  filter_upwards [hy] with y ⟨⟨_, φ, s, hφ, hs, hφs, hφι, hφψ, hval⟩, hl⟩
  refine ⟨φ, s, hφ, hs, hφs, hφι, hφψ, fun u hu => ?_, fun g a r hr => ?_⟩
  · rw [hφψ, hl u hu, Algebra.algebraMap_self, RingHom.id_apply]
  · convert hval g a r hr using 1
    funext m
    rw [map_mahlerCoeff_comp, map_centre']
    congr 2
    funext k
    simp only [Function.comp_apply, map_mul, hφι]

end ArtinAllFieldsProofs.AnalyticPairing
