import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ScalarFunctoriality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA ArtinAllFields.EF ArtinAllFields.EF.Companions₂ Filter Topology
open An (HolOn IsPt)

section Hol
variable {G C V W : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAddCommGroup V] [NormedSpace C V]
  [NormedAddCommGroup W] [NormedSpace C W] {X : Set (Chars G C)} {f g : Chars G C → V}

omit [NormedAddCommGroup W] [NormedSpace C W] in
theorem holOn_congr (h : HolOn X f) (e : Set.EqOn f g X) : HolOn X g := fun U hU aff ε hε => by
  obtain ⟨a, ha⟩ := h U hU aff ε hε
  exact ⟨a, fun χ hχ => by rw [← e (hU hχ)]; exact ha χ hχ⟩

theorem holOn_clm (L : V →ₗ[C] W) (K : ℝ) (hK : 0 ≤ K) (hL : ∀ v, ‖L v‖ ≤ K * ‖v‖) (h : HolOn X f) :
    HolOn X fun χ => L (f χ) := fun U hU aff ε hε => by
  obtain ⟨a, ha⟩ := h U hU aff (ε / (K + 1)) (by positivity)
  refine ⟨a.mapRange L (map_zero L), fun χ hχ => ?_⟩
  have e : Chars.poly (a.mapRange L (map_zero L)) χ = L (Chars.poly a χ) := by
    simp only [Chars.poly]
    rw [Finsupp.sum_mapRange_index (fun _ => smul_zero _), map_finsuppSum]
    simp [map_smul]
  rw [e, ← map_sub]
  have h1 := ha χ hχ
  have h2 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc ‖L (f χ - Chars.poly a χ)‖ ≤ K * ‖f χ - Chars.poly a χ‖ := hL _
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ ≤ ε := h2
end Hol

@[reducible] def nontriv {p : ℕ} [Fact p.Prime] (C : CompleteFieldOverPadicComplex p) : NontriviallyNormedField C.C :=
  { (inferInstance : NormedField C.C) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm ℂ_[p]
      exact ⟨algebraMap ℂ_[p] C.C x, by rwa [norm_algebraMap']⟩ }

theorem exists_bound_linearMap_of_finiteAlgebra {p : ℕ} [Fact p.Prime] {C : CompleteFieldOverPadicComplex p} {A : FiniteBanachAlgebra C} {W : Type} [NormedAddCommGroup W] [NormedSpace C.C W]
    (r : A.A →ₗ[C.C] W) : ∃ K, 0 ≤ K ∧ ∀ v, ‖r v‖ ≤ K * ‖v‖ := by
  letI := nontriv C
  have hc : Continuous r := LinearMap.continuous_of_finiteDimensional r
  let L : A.A →L[C.C] W := ⟨r, hc⟩
  exact ⟨‖L‖, norm_nonneg _, fun v => L.le_opNorm v⟩

theorem continuous_linearMap_of_finiteAlgebra {p : ℕ} [Fact p.Prime] {C : CompleteFieldOverPadicComplex p} {A : FiniteBanachAlgebra C} {W : Type} [NormedAddCommGroup W] [NormedSpace C.C W]
    (r : A.A →ₗ[C.C] W) : Continuous r := by
  letI := nontriv C
  exact LinearMap.continuous_of_finiteDimensional r

theorem isPoint_comp {Λ A A' C : Type} [CommRing Λ] [IsLocalRing Λ] [NormedField C] [NormedCommRing A] [NormedAlgebra C A]
    [NormedCommRing A'] [NormedAlgebra C A'] {ι : Λ →+* A} (hι : IsPoint ι) (r : A →ₐ[C] A') (K : ℝ) (hK : 0 ≤ K)
    (hr : ∀ v, ‖r v‖ ≤ K * ‖v‖) : IsPoint (r.toRingHom.comp ι) := by
  obtain ⟨M, ρ, h0, h1, hk⟩ := hι
  refine ⟨K * M, ρ, h0, h1, fun k a ha => ?_⟩
  calc ‖r (ι a)‖ ≤ K * ‖ι a‖ := hr _
    _ ≤ K * (M * ρ ^ k) := by gcongr; exact hk k a ha
    _ = K * M * ρ ^ k := by ring

theorem val_comp {p : ℕ} [Fact p.Prime] {G Λ C A A' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ]
    [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
    [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] [NormedCommRing A'] [NormedAlgebra C A']
    [CompleteSpace A'] [IsUltrametricDist A'] {E : Edge p G} {ι : Λ →+* A} (hι : IsPoint ι) (r : A →ₐ[C] A')
    (hr : Continuous r) (K : ℝ) (hK : 0 ≤ K) (hrK : ∀ v, ‖r v‖ ≤ K * ‖v‖) {x : E.𝔸 Λ} (hx : x.IsOver) :
    ∀ᶠ χ in E.near C, E.val (r.toRingHom.comp ι) x χ = r (E.val ι x χ) := by
  obtain ⟨c, m, b, hb⟩ := hx
  filter_upwards [E.eventually_conv hι c, E.eventually_conv (isPoint_comp hι r K hK hrK) c] with χ k k'
  refine ((k'.hasSum hb)).unique (((k.hasSum hb).map r hr).congr_fun fun i => ?_)
  simp only [Function.comp_apply, map_smul]
  exact congrArg _ (hι.map_ev r hr _ _).symm

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Loc.Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p} {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
  [Algebra (Loc.Z2 p) Λ] {M : Loc.Model 𝔈 K} {w : Fin N → ℤ} {ω : Λ} {θ : 𝒯.E.𝔸 Λ}

theorem exists_level (anti : StrictAnti w) (hi : High t m w) (b : ℤ) (hb : ∀ σ ∈ cmType K t, b ≤ m σ) :
    ∃ b', b ≤ b' ∧ (∀ σ ∈ cmType K t, b' ≤ m σ) ∧ ∀ i, 1 ≤ w i + b' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let i0 : Fin N := ⟨N - 1, by omega⟩
  have wle : ∀ i, w i0 ≤ w i := fun i => anti.antitone (Fin.le_def.2 (by have := i.isLt; simp only [i0]; omega))
  refine ⟨max b (1 - w i0), le_max_left _ _, fun σ hσ => max_le (hb σ hσ) (by linarith [hi σ hσ i0]), fun i => ?_⟩
  linarith [wle i, le_max_right b (1 - w i0)]

theorem ext_comp {A A' : FiniteBanachAlgebra C} (r : A.A →ₐ[C.C] A'.A) {ι : Λ →+* A.A} (pt : IsPt p ι) (anti : StrictAnti w)
    (hi : High t m w) {g : Chars 𝒯.G C.C → C.C} {f : Chars 𝒯.G C.C → A.A} (h : Ext t m M w ω θ ι g f) :
    Ext t m M w ω θ (r.toRingHom.comp ι) g fun χ => r (f χ) := by
  letI : NormedAlgebra ℚ_[p] C.C := .restrictScalars ℚ_[p] ℂ_[p] C.C
  have hr : Continuous r := continuous_linearMap_of_finiteAlgebra r.toLinearMap
  obtain ⟨K, hK, hrK⟩ := exists_bound_linearMap_of_finiteAlgebra r.toLinearMap
  obtain ⟨hg, hf, b, l, c, hb, sc, ov, ev⟩ := h
  obtain ⟨b', hbb', hb', hwb⟩ := exists_level anti hi b hb
  refine ⟨hg, holOn_clm r.toLinearMap K hK hrK hf, b', l, r ∘ c, hb', isScal_comp r pt anti hwb (sc.mono hbb'), ov, ?_⟩
  filter_upwards [ev, Torus.far_near.eventually (val_comp pt.point r hr K hK hrK ov)] with y hy hv
  rw [hy, hv]
  simp [map_mul, map_smul, map_pow]

end ArtinAllFieldsProofs.OverconvergentValueMap
