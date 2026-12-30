import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.Main
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)

theorem Zeta.ramified {𝒱 : Weight N} (A : Aux p K) {S₀ : Set (RamanujanSelberg.Pl K)} (fin : S₀.Finite) (sub : A.S ⊆ S₀) (hq : A.q' ∉ S₀)
    {U₀ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {h₀ : IsNeat U₀} (std : (X.level 𝒱 h₀ 1).IsStd p S₀ 1)
    (free : ∃ w ∉ tame p K, ∀ u ∈ U₀, IsOfFinOrder (cpt w u) → cpt w u = 1) {f : ArtinSoluble.Z.Form} (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt)
    {e : ℕ} (toral : ∀ v, Fam.ToralAt f v e)
    {η₀} (cl : IsClass (X.level 𝒱 h₀ 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η₀) (ne : ¬ Exact (X.level 𝒱 h₀ 1).IsCo η₀) :
    ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (φ : AdelicMatrix K N → Witt p), (X.level 𝒱 hU 1).IsStd p S₀ 1 ∧
      (∀ a, part (tame p K)ᶜ a ∈ U ↔ part (tame p K)ᶜ a ∈ U₀) ∧ IsReg A.cut A.S φ ∧
      (∀ χ (t : Pole p (Idx F N) → _), IsTwist p A.S χ → X.IsVec (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) χ t →
        X.IsTest (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) A.cut A.S χ (Subtype.val ∘ φ) t) ∧
      (∃ η, IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η ∧ ¬ Exact (X.level 𝒱 hU 1).IsCo η) ∧
      ∀ s χ f', IsTwist p A.S (toChar χ) → X.IsCrit s 𝒱 χ f f' → (∀ w ∈ tame p K \ A.S, ∀ ϖ, RamanujanSelberg.Unif w ϖ →
        (eulerAt K f' w).map Q.ι = ((eulerAt K f w).map Q.ι).comp (.C (χ (idele w ϖ) : ℂ_[p]) * .X)) →
      ∀ Φ, (∀ v, IsCc (Φ v)) → IsCor (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) (X.cor 𝒱 (U := U) 1 Φ) →
      ∀ η, IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η → Exact (X.level 𝒱 hU 1).IsCo
        (Z.op A.cut A.S (toChar χ) (Subtype.val ∘ φ) (X.t F s 𝒱 χ Φ) U η - ((Z.sign s : ℤ) * 𝔭.value s A f') • hecke U (X.cor 𝒱 (U := U) 1 Φ) η) := by
  have := X.totallyComplex
  obtain ⟨D, 𝔫, tm, cond, out, x, x0, fix⟩ := MirabolicTest.exists_conductor A std wt toral cl ne
  obtain ⟨hU, std'⟩ := MirabolicTest.lev_std std free fin sub out
  obtain ⟨U', _, big⟩ := MirabolicTest.lev_big (A := A) (𝔫 := 𝔫) std free
  have new := MirabolicTest.lev_new std tm (out _ hq)
  refine ⟨_, hU, _, std', fun _ => MirabolicTest.lev_wild std, big.isReg new fin out _, ?_⟩
  rw [MirabolicTest.val_test]
  exact ⟨fun _ _ => big.isTest new fin out, D.exists_class (Cl.fits_one X 𝒱 hU) (Cl.twists_one X 𝒱 _) x0 fix,
    fun s χ f' tw crit eu Φ cc cor η cl => MirabolicTest.values new cond cl tw eu Z std' fin sub out big crit cc cor⟩

end ArtinSoluble.L.Op
