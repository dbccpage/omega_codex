import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace AutomorphyLifting.X
namespace SphericalBoxOccurrence
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open AutomorphyLifting.E.UnitaryLevelSystemAllRanks (isAttachedHalfExponent_of_iso_of_unitary inDefiniteUnitaryRange_of_conjSelfDualSphericalInert)
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}

theorem forms_congr_on_level {Γ A n : Type} [Group Γ] [CommRing A] [Fintype n] (Δ U : Subgroup Γ)
    {τ τ' : Γ → Matrix n n A} (h : ∀ u ∈ U, τ u = τ' u) : AlgebraicForms₃ Δ U τ = AlgebraicForms₃ Δ U τ' := by
  ext f
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu x => by rw [← h u hu]; exact h2 u hu x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu x => by rw [h u hu]; exact h2 u hu x⟩

section ad
variable {wt : (K →+* ℂ) → Fin a → ℤ} (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (Q : Finset (Pl K))
  (J : ∀ w : Pl K, Subgroup (Gv w a)) {E : Cf l} (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J))

structure AutomorphicModuleDataAnyWeight (η : ∀ w : Pl K, Gv w a → OE E) : Type 1 where
  τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)
  𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ
  e : 𝒜.X ≃ 𝒟.X
  hτ : ∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j
  hV : ∀ x, 𝒜.V x = 𝒟.V (e x)
  hr : ∀ x, 𝒜.r x = 𝒟.r (e x)

variable {𝒢 𝒟 Q J D'} {η : ∀ w : Pl K, Gv w a → OE E}

theorem τ_map (A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {g : 𝒢.Γ} (hg : g ∈ 𝒢.U) : (A.τ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g := by
  ext i j
  simp [A.hτ g hg]

theorem mem_level_of_mem_auxiliaryLevel {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) : u ∈ 𝒢.U := by
  simp only [Fac.levelAtPlaces, Subgroup.mem_inf] at hu
  exact hu.1

theorem anyWeight_occurs_iff (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η)
    {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ} {χ : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) (x : A.𝒜.X) : A.𝒜.OccursAtLevel Q' b χ x ↔
      𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q J b)
        (S1.ec Q (fun w g => (η w g : Ql l)) b χ) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV, ← S1.S_eq hT 𝒢.D D' hp J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ)
    (fun g => (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g) (fun _ => rfl) hB]
  have : D'.S 𝒢.Δ (fun g => (A.τ g).map ((↑) : OE E → Ql l)) Q' b χ =
      D'.S 𝒢.Δ (fun g => (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g) Q' b χ := by
    unfold Fac.S
    refine forms_congr_on_level _ _ fun u hu => ?_
    have hu' : u ∈ 𝒢.D.levelAtPlaces Q J := by
      simp only [Fac.lev, Subgroup.mem_inf] at hu
      exact hu.1
    beta_reduce
    rw [τ_map A (mem_level_of_mem_auxiliaryLevel hu')]
  rw [this]

theorem anyWeight_occurs_empty_iff (hp : D'.p = 𝒢.D.p) (A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η) (x : A.𝒜.X) : A.𝒜.OccursAtLevel ∅ 0 1 x ↔
    𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV]
  have : D'.S 𝒢.Δ (fun g => (A.τ g).map ((↑) : OE E → Ql l)) ∅ 0 1 =
      𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) := by
    unfold Fac.S Fac.CharacterIsotypicForms
    have hl : D'.lev ∅ (0 : Pl K → Fin a → ℕ) = 𝒢.D.levelAtPlaces Q J := by simp [Fac.lev]
    rw [hl]
    refine forms_congr_on_level _ _ fun u hu => ?_
    simp only [Finset.prod_empty, one_smul]
    exact τ_map A (mem_level_of_mem_auxiliaryLevel hu)
  rw [this]

theorem anyWeight_good_of_irreducible_reduction (A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} {σ : Rep a (Ol l)} (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) : 𝒟.gd (A.e x) :=
  𝒟.up _ (by rw [← A.hr]; exact AutomorphicRepresentationsGL.irr_iso hi (TensorProductLifting.irr_gen hI))

theorem anyWeight_spherical_of_occurs (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hg : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal)
    (hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P') : PolarisedDeformation.Sph (𝒟.π (A.e x)) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨w, hw⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have same : ∀ P'', Ov w P'' → Same K P P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov h
    have hgd : Gd (PolarisedDeformation.kp K) ∅ w := fun P'' h => by
      obtain ⟨g, hg, rfl⟩ := same P'' h
      exact ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), UnitaryFormTowers.spl_conj hs hg⟩
    have hap' : ∀ w' ∈ Q ∪ Q', Apart (PolarisedDeformation.kp K) w w' := fun w' hw' P1 P2 h1 h2 s =>
      hap w' hw' P2 h2 (UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same P1 h1)) s)
    exact (hO l a K ι 𝒢 wt 𝒟 (Q ∪ Q') (S1.CombinedLevel Q J b) (S1.ec Q (fun w g => (η w g : Ql l)) b χ) (A.e x) w hg
      (S1.isAdmissibleOpenLevel_combinedLevel hF hT hQ hB) ((anyWeight_occurs_iff hT hp A hB x).1 hx)).1 P hgd hap' hov
  · exact (𝒟.mem _ hg).inert P hP hs

theorem isCrystallineWeightsIn_of_occurs (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hAt : AutomorphyLifting.E.At) (hb : IsDefiniteUnitaryBaseField l a K) (ha1 : 1 < a)
    {ρb : Rep a (kl l)} {T₁ : Finset (Ideal Zb)} {lo hi : ℤ} (hH : CongruentFormsCrystallineInBox K ι wt ρb T₁ lo hi)
    (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P')
    (A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hx : A.𝒜.OccursAtLevel Q' b χ x) {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal K) ρb) (hI : Irr (Gal K) (red σ))
    (hiso : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) {P : Ideal Zb} (hP : P ∈ T₁) (hl : (l : Zb) ∈ P) :
    IsCrystallineWeightsIn a lo hi K P σ := by
  have hg := anyWeight_good_of_irreducible_reduction A hI hiso
  have hm' := 𝒟.mem _ hg
  have h2 : AutomorphyLiftingStatement.Iso (Gal K) (gen (𝒟.r (A.e x))) (gen σ) := HeckeEigensystems.iso_symm (A.hr x ▸ hiso)
  refine hH (𝒟.π (A.e x)) σ (inDefiniteUnitaryRange_of_conjSelfDualSphericalInert hm' ha1 hb.fd) hm'.wt
    (isAttachedHalfExponent_of_iso_of_unitary hAt (lt_trans zero_lt_one ha1) hm'.conjSelfDual₂.1 (𝒟.att _ hg) hσ.1 h2) hσ (fun P' hP' hl' => ?_) P hP hl
  refine anyWeight_spherical_of_occurs hF hO hT hp hQ A hB hg hx hP' fun w hw P'' hov s => ?_
  rcases Finset.mem_union.1 hw with h | h
  · exact hQl w h P'' hov ((UnitaryFormTowers.same_nat s l).1 hl')
  · exact (hT P'' hov.1 ((hB.1 w h).1 P'' hov).1).2.1 ((UnitaryFormTowers.same_nat s l).1 hl')
end ad

end SphericalBoxOccurrence
end AutomorphyLifting.X
