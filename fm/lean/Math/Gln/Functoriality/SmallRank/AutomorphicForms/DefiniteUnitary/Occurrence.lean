import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.FixedVectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace AutomorphyLifting
namespace MinimalSystemOccurrence
open _root_.TameTaylorWilesSystems hiding Aut
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}

theorem regular_of_isConjSelfDualSphericalInert {wt : (K →+* ℂ) → Fin a → ℤ} {π : Cusp K (Fin a)} (h : IsConjSelfDualSphericalInert wt π) (ha : Odd a) (ha1 : 1 < a)
    (hFd : PolarisedDeformation.Fd K) : PolarisedDeformation.Rg π :=
  ⟨ha, ha1, hFd, h.conjSelfDual₂, ⟨wt, h.wt⟩, fun P hP => by
    by_cases hs : PolarisedDeformation.Spl K P
    · exact Or.inl hs
    · exact Or.inr (h.inert P hP hs)⟩

theorem irr_lift {H : Subgroup G} {ρb : Rep a (kl l)} (h : Irr H ρb) {σ : Rep a (Ol l)}
    (hσ : σ ∈ Lifts H ρb) : Irr H (red σ) := fun V hV =>
  h V fun g hg v hv => by rw [← hσ.2 g hg]; exact hV g hg v hv

section ad
variable (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
  {E : Cf l} (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J))

structure AutomorphicModuleData (η : ∀ w : Pl K, Gv w a → OE E) : Type 1 where
  τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)
  𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ
  e : 𝒜.X ≃ 𝒟.X
  hτ : ∀ g i j, (τ g i j : Ql l) = (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j
  hV : ∀ x, 𝒜.V x = 𝒟.V (e x)
  hr : ∀ x, 𝒜.r x = 𝒟.r (e x)

variable {𝒢 𝒟 Q J D'} {η : ∀ w : Pl K, Gv w a → OE E}

theorem τ_map (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η) (g : 𝒢.Γ) : (A.τ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g := by
  ext i j
  simp [A.hτ]

theorem occurs_iff_inf_levelForms_ne_bot (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η)
    {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ} {χ : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) (x : A.𝒜.X) : A.𝒜.OccursAtLevel Q' b χ x ↔
      𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q J b)
        (S1.ec Q (fun w g => (η w g : Ql l)) b χ) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV, S1.S_eq hT 𝒢.D D' hp J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ) _ (τ_map A) hB]

theorem occurs_empty_iff_inf_levelForms_ne_bot (hp : D'.p = 𝒢.D.p) (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η) (x : A.𝒜.X) : A.𝒜.OccursAtLevel ∅ 0 1 x ↔
    𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV]
  have : D'.S 𝒢.Δ (fun g => (A.τ g).map ((↑) : OE E → Ql l)) ∅ 0 1 =
      𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) := by
    unfold Fac.S Fac.CharacterIsotypicForms
    have hl : D'.lev ∅ (0 : Pl K → Fin a → ℕ) = 𝒢.D.levelAtPlaces Q J := by simp [Fac.lev]
    rw [hl]
    congr 1
    funext g
    simp only [Finset.prod_empty, one_smul]
    exact τ_map A g
  rw [this]

theorem good_constituent_of_irreducible_reduction (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} {σ : Rep a (Ol l)} (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) : 𝒟.gd (A.e x) :=
  𝒟.up _ (by rw [← A.hr]; exact AutomorphicRepresentationsGL.irr_iso hi (TensorProductLifting.irr_gen hI))

theorem spherical_of_occurs_of_apart (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.T.Out0) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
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
    exact (hO l a K ι 𝒢 0 𝒟 (Q ∪ Q') (S1.CombinedLevel Q J b) (S1.ec Q (fun w g => (η w g : Ql l)) b χ) (A.e x) w hg
      (S1.isAdmissibleOpenLevel_combinedLevel hF hT hQ hB) ((occurs_iff_inf_levelForms_ne_bot hT hp A hB x).1 hx)).1 P hgd hap' hov
  · exact (𝒟.mem _ hg).inert P hP hs

theorem out_mk (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.T.Out0) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} (hg : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel ∅ 0 1 x) {r : Rep a (Ol l)}
    (hrep : IsRep (Gal K) r) (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen r) (gen (A.𝒜.r x))) {π' : Cusp K (Fin a)}
    {U : Set (Ideal Zb)} (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → ∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P') :
    PolarisedDeformation.Out ι π' (𝒟.π (A.e x)) r ∅ U ∅ := by
  have hm' := 𝒟.mem _ hg
  have h2 : AutomorphyLiftingStatement.Iso (Gal K) (gen (𝒟.r (A.e x))) (gen r) := HeckeEigensystems.iso_symm (A.hr x ▸ hi)
  refine ⟨⟨hm'.conjSelfDual₂, hm'.wt⟩, PolarisedDeformation.IsAttachedIntegerExponent.iso (𝒟.att _ hg) hrep h2, fun P hP _ h => ?_, fun P h => absurd h (by simp)⟩
  exact spherical_of_occurs_of_apart hF hO hT hp hQ A HeckeEigensystems.adm_nil hg hx hP fun w hw => hs P hP h w (by simpa using hw)

theorem box_of_occurs (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.T.Out0) (hC : CrystallineWeightZeroOddRank) (hb : IsDefiniteUnitaryBaseField l a K) (ha : Odd a) (ha1 : 1 < a)
    (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P')
    (A : AutomorphicModuleData 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hx : A.𝒜.OccursAtLevel Q' b χ x) {σ : Rep a (Ol l)} (hσ : IsRep (Gal K) σ) (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    TameTaylorWilesSystems.Box a (a - 1) K P σ := by
  have hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P' := fun w hw P' hov s => by
    rcases Finset.mem_union.1 hw with h | h
    · exact hQl w h P' hov ((UnitaryFormTowers.same_nat s l).1 hl)
    · exact (hT P' hov.1 ((hB.1 w h).1 P' hov).1).2.1 ((UnitaryFormTowers.same_nat s l).1 hl)
  have hg := good_constituent_of_irreducible_reduction A hI hi
  have hm' := 𝒟.mem _ hg
  have h2 : AutomorphyLiftingStatement.Iso (Gal K) (gen (𝒟.r (A.e x))) (gen σ) := HeckeEigensystems.iso_symm (A.hr x ▸ hi)
  exact hC l a K ι (𝒟.π (A.e x)) σ (regular_of_isConjSelfDualSphericalInert hm' ha ha1 hb.fd) hm'.wt hb (PolarisedDeformation.IsAttachedIntegerExponent.iso (𝒟.att _ hg) hσ h2) hI P hP hl
    (spherical_of_occurs_of_apart hF hO hT hp hQ A hB hg hx hP hap)
end ad

end MinimalSystemOccurrence
end AutomorphyLifting
