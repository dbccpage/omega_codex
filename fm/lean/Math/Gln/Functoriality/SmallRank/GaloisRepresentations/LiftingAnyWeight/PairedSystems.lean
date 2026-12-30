import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Sphericity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.TaylorWilesPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualMain
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace AutomorphyLifting.X
namespace IharaSystemAnyWeightLocal
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open AutomorphyLifting.E.UnitaryLevelSystemAllRanks (isAttachedHalfExponent_of_iso_of_unitary inDefiniteUnitaryRange_of_conjSelfDualSphericalInert)
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}

theorem forms_eq_of_eqOn_level {Γ A n : Type} [Group Γ] [CommRing A] [Fintype n] (Δ U : Subgroup Γ)
    {τ τ' : Γ → Matrix n n A} (h : ∀ u ∈ U, τ u = τ' u) : AlgebraicForms₃ Δ U τ = AlgebraicForms₃ Δ U τ' := by
  ext f
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu x => by rw [← h u hu]; exact h2 u hu x⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun u hu x => by rw [h u hu]; exact h2 u hu x⟩

theorem loc_tr {wt : (K →+* ℂ) → Fin a → ℤ} (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (x : 𝒟.X) (hx : 𝒟.gd x)
    {w : Pl K} (hw : Gd (PolarisedDeformation.kp K) ∅ w) (hl : (l : 𝓞 K) ∉ w.asIdeal) : 𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), (∀ y, φ y ∈ 𝒟.V x) ∧
        (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (φ y)) ∧ ∃ y, f = φ y} := by
  have e : ∀ h, 𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h := fun h => by
    ext f x i
    simp [Fac.act, sh, Fac.tr, 𝒟.ξ1 w hw hl h]
  have := 𝒟.loc x w hx hw
  simpa only [e] using this

theorem irr_r (hAt : AutomorphyLifting.E.At) (ha : 0 < a) {wt : (K →+* ℂ) → Fin a → ℤ} {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt}
    {y : 𝒟.X} (hy : 𝒟.gd y) {σ : Rep a (Ol l)} (hI : Irr (Gal K) (red σ)) (hs : IsAttachedHalfExponent (𝒟.π y) ι (hf a) σ) :
    Irr (Gal K) (red (𝒟.r y)) := by
  obtain ⟨X, hX⟩ := (((hAt l a K ι (𝒟.π y) (hf a) σ).2 ha (𝒟.mem y hy).conjSelfDual₂.1 hs).2.2.2.1 _
    (𝒟.att y hy)).2.2 hI
  refine hI.iso ⟨Matrix.GeneralLinearGroup.map (residue (Ol l)) X, fun g hg => ?_⟩
  simp only [red, hX g hg, cj, map_mul, map_inv]

section ad
variable {wt : (K →+* ℂ) → Fin a → ℤ} (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt) (Q : Finset (Pl K))
  (J : ∀ w : Pl K, Subgroup (Gv w a)) {E : Cf l} (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J))

structure PairedModuleDataAnyWeight (η : ∀ w : Pl K, Gv w a → OE E) : Type 1 where
  τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)
  𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ
  e : 𝒜.X ≃ 𝒟.X
  hτ : ∀ g ∈ 𝒢.U, ∀ i j, (τ g i j : Ql l) = (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j
  hV : ∀ x, 𝒜.V x = 𝒟.V (e x)
  hr : ∀ x, 𝒜.r x = 𝒟.r (e x)

variable {𝒢 𝒟 Q J D'} {η : ∀ w : Pl K, Gv w a → OE E}

theorem τ_map (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {g : 𝒢.Γ} (hg : g ∈ 𝒢.U) : (A.τ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g := by
  ext i j
  simp [A.hτ g hg]

theorem paired_mem_level_of_mem_auxiliaryLevel {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) : u ∈ 𝒢.U := by
  simp only [Fac.levelAtPlaces, Subgroup.mem_inf] at hu
  exact hu.1

theorem pairedModule_occurs_iff (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η)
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
    refine forms_eq_of_eqOn_level _ _ fun u hu => ?_
    have hu' : u ∈ 𝒢.D.levelAtPlaces Q J := by
      simp only [Fac.lev, Subgroup.mem_inf] at hu
      exact hu.1
    beta_reduce
    rw [τ_map A (paired_mem_level_of_mem_auxiliaryLevel hu')]
  rw [this]

theorem pairedModule_occurs_empty_iff (hp : D'.p = 𝒢.D.p) (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) (x : A.𝒜.X) : A.𝒜.OccursAtLevel ∅ 0 1 x ↔
    𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV]
  have : D'.S 𝒢.Δ (fun g => (A.τ g).map ((↑) : OE E → Ql l)) ∅ 0 1 =
      𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) := by
    unfold Fac.S Fac.CharacterIsotypicForms
    have hl : D'.lev ∅ (0 : Pl K → Fin a → ℕ) = 𝒢.D.levelAtPlaces Q J := by simp [Fac.lev]
    rw [hl]
    refine forms_eq_of_eqOn_level _ _ fun u hu => ?_
    simp only [Finset.prod_empty, one_smul]
    exact τ_map A (paired_mem_level_of_mem_auxiliaryLevel hu)
  rw [this]

theorem pairedModule_good_of_irreducible_reduction (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} {σ : Rep a (Ol l)} (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x))) : 𝒟.gd (A.e x) :=
  𝒟.up _ (by rw [← A.hr]; exact AutomorphicRepresentationsGL.irr_iso hi (TensorProductLifting.irr_gen hI))

theorem pairedModule_spherical_of_occurs (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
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
      (S1.isAdmissibleOpenLevel_combinedLevel hF hT hQ hB) ((pairedModule_occurs_iff hT hp A hB x).1 hx)).1 P hgd hap' hov
  · exact (𝒟.mem _ hg).inert P hP hs

theorem sph_ell (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P')
    (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X} (hg : 𝒟.gd (A.e x))
    (hx : A.𝒜.OccursAtLevel Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    PolarisedDeformation.Sph (𝒟.π (A.e x)) P := by
  refine pairedModule_spherical_of_occurs hF hO hT hp hQ A hB hg hx hP fun w hw P' hov s => ?_
  rcases Finset.mem_union.1 hw with h | h
  · exact hQl w h P' hov ((UnitaryFormTowers.same_nat s l).1 hl)
  · exact (hT P' hov.1 ((hB.1 w h).1 P' hov).1).2.1 ((UnitaryFormTowers.same_nat s l).1 hl)

theorem V_inf_Iso_Par_ne_bot_of_Occ (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hx : A.𝒜.OccursAtLevel Q' b χ x) {w : Pl K} (hw : w ∈ Q') :
    A.𝒜.V x ⊓ Iso (D'.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w (b w)) (chB w (b w) (χ w)) ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hx
  exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, HeckeOperatorCongruence.S_le_Iso_at D' (by simp [A.𝒜.rep.1])
    (fun w hw g h => by simp only [A.𝒜.inv w hw g h]) hB hw hf.2⟩, hf0⟩

theorem spherical_or_principalSeries_at_auxiliary_place (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac) (hPs : _root_.TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : _root_.TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (ha : 0 < a)
    (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hi : D'.i = 𝒢.D.i) (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)}
    {b : Pl K → Fin a → ℕ} {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hg : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel Q' b χ x) {w : Pl K} (hw : w ∈ Q')
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1) (hn : ∀ j y, ‖χ w j y - 1‖ < 1)
    (hc : A.𝒜.V x ⊓ Iso (D'.tr w _ _) (Kx w a) 1 ≠ ⊥ ∨
      ∀ (i j i' j' : Fin a), b w i ≠ b w j → i'.val = b w i → j'.val = b w j →
        ∃ y : Fv w, Valued.v y = 1 ∧ χ w i' y ≠ χ w j' y) {P : Ideal Zb} (hov : Ov w P) :
    PolarisedDeformation.Sph (𝒟.π (A.e x)) P ∨ ∃ X, PolarisedDeformation.IsUnlinkedPrincipalSeries (𝒟.π (A.e x)) P X := by
  obtain ⟨g1, g2, g3, g4⟩ := hB.1 w hw
  have hgd : Gd (PolarisedDeformation.kp K) ∅ w := fun P' h => ⟨fun P'' hP'' => absurd hP'' (Finset.notMem_empty _), (g1 P' h).2⟩
  have hl : (l : 𝓞 K) ∉ w.asIdeal := fun h => (hT P hov.1 (g1 P hov).1).2.1 ((UnitaryFormTowers.natCast_mem_iff_of_liesOver hov l).2 h)
  have ht := HeckeEigensystems.tr_eq D' 𝒢.D hi w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)
  have hW := loc_tr 𝒢 𝒟 (A.e x) hg hgd hl
  rw [← ht, ← A.hV] at hW
  rcases hc with hc | hc
  · obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hc
    have := HeckeEigensystems.sph_of_vec hG ha (𝒟.π (A.e x)) w _ _ hW hf.1 hf.2 hf0
    exact Or.inl ⟨hov.1, by rw [S1.place_eq_of_over hov hov.1]; exact this⟩
  · obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w
    obtain ⟨f, hfV, hf0, hfI, u, hu⟩ := AutomorphyLifting.IharaSystemOccurrence.exists_iwahori_hecke_eigenvalues D' hFm hH1 hBlk A.𝒜 hB hw g3 (fun j y _ => hn j y) hq hϖ x hx
    exact Or.inr ⟨_, HeckeEigensystems.principalSeries_of_iwahori_eigenvector hF hU hJ hPs hSg hG ι ha (𝒟.π (A.e x)) (𝒟.mem _ hg).conjSelfDual₂.1 w P hov _ _ hW ϖ (b w) g3
      (χ w) u hϖ g2 g4 (fun i j h => hc i j _ _ h rfl rfl) (V_inf_Iso_Par_ne_bot_of_Occ A hB hx hw) f ⟨hfV, hfI⟩ hf0 hu id
      (fun i g => ι (χ w ⟨b w i, g3 i⟩ (rc w P g))) (fun _ _ _ => rfl) _ (fun _ => rfl)⟩
end ad

end IharaSystemAnyWeightLocal
end AutomorphyLifting.X
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
namespace IharaSystemAnyWeightLocal
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
open AutomorphyLifting.IharaSystemOccurrence (exists_iwahori_hecke_eigenvalues out_nil)
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {Y : PolarisedDeformation.TameTypeData l a}
  {T : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

structure P2 (ι : Ql l ≃+* ℂ) (wt : (K →+* ℂ) → Fin a → ℤ) (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (Y : PolarisedDeformation.TameTypeData l a)
    (T : Finset (Ideal Zb)) (Q : Finset (Pl K)) (β : ∀ w : Pl K, SymplecticTransfer.Blocks a)
    (χ : ∀ w : Pl K, Fin a → Fv w → Ql l) : Prop where
  hk : IsParahoricFormOfWeight K ι wt π' R' Y
  ok : Y.Ok K ∅ (red R')
  sub : Y.T ⊆ T
  cov : PolarisedDeformation.Cov l K T (Y.U K)
  qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P
  qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P
  tame : ∀ w j, IsTameChar w (χ w j)
  near : ∀ w j y, ‖χ w j y - 1‖ < 1
  pw : ∀ w j y, ∃ N : ℕ, χ w j y ^ l ^ N = 1
  blk : ∀ w, ∀ P ∈ Y.T, Ov w P → (β w).r = Y.s P ∧ (∀ j : Fin (Y.s P), AutomorphicTensorProduct.sz (β w) j = Y.n P j) ∧
    ∀ (j : Fin (Y.s P)) (h : (j : ℕ) < a), χ w ⟨j, h⟩ (rc w P (Y.τ P)) = Y.c P j
  Trp : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T

namespace P2
variable (h : P2 ι wt π' R' Y T Q β χ)
include h

theorem gdY {w : Pl K} {P : Ideal Zb} (hP : P ∈ Y.T) (hov : Ov w P) : Gd (PolarisedDeformation.kp K) ∅ w := fun P'' h' => by
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver hov h'
  exact ⟨out_nil _ _, UnitaryFormTowers.spl_conj (h.ok.dv.spl P (inU hP)) hg⟩

theorem gdQ {w : Pl K} (hw : w ∈ Q) : Gd (PolarisedDeformation.kp K) ∅ w := by
  obtain ⟨P, hP, hov⟩ := h.qo w hw
  exact h.gdY hP hov

theorem w_eq {w w' : Pl K} {P : Ideal Zb} (hov : Ov w P) (hov' : Ov w' P) : w = w' :=
  HeightOneSpectrum.ext (hov.2.symm.trans hov'.2)

theorem apQ {w w' : Pl K} (hw : w ∈ Q) (hw' : w' ∈ Q) (hne : w ≠ w') : Apart (PolarisedDeformation.kp K) w w' := by
  obtain ⟨P, hP, hov⟩ := h.qo w hw
  obtain ⟨P', hP', hov'⟩ := h.qo w' hw'
  intro P1 P2 h1 h2 s
  have s1 : Same (PolarisedDeformation.kp K) P P1 := UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov h1)
  have s2 : Same (PolarisedDeformation.kp K) P' P2 := UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov' h2)
  have e := h.ok.reps.2 P hP P' hP' (UnitaryFormTowers.same_trans s1 (UnitaryFormTowers.same_trans s (UnitaryFormTowers.same_symm s2)))
  exact hne (h.w_eq hov (e ▸ hov'))

theorem anyWeight_mem_conjugatePrimes_of_over_same_place {w : Pl K} {P₁ P : Ideal Zb} (hw : P₁ ∈ Y.T) (hov : Ov w P₁) (hov' : Ov w P) : P ∈ Y.U K :=
  fun o => o P₁ hw (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov hov'))

theorem placesHypothesis_anyWeight : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho => by
  obtain ⟨h1, h2⟩ := (h.cov P hP).1 ho
  refine ⟨out_nil _ _, h2, fun w hw hov => ?_⟩
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h1 (h.anyWeight_mem_conjugatePrimes_of_over_same_place hP₁ hov₁ hov)

theorem place_hypotheses_erase_anyWeight {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) :
    S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ (T.erase P₀) (Q.erase w₀) := fun P hP ho => by
  by_cases s : Same (PolarisedDeformation.kp K) P₀ P
  · refine ⟨out_nil _ _, ?_, fun w hw hov' => ?_⟩
    · exact fun hl => h.ok.dv.ne P₀ (inU h₀) ((UnitaryFormTowers.same_nat s l).2 hl)
    · obtain ⟨hne, hwQ⟩ := Finset.mem_erase.1 hw
      obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hwQ
      have s1 : Same (PolarisedDeformation.kp K) P₁ P := UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov₁ hov')
      have e := h.ok.reps.2 P₀ h₀ P₁ hP₁ (UnitaryFormTowers.same_trans s (UnitaryFormTowers.same_symm s1))
      exact hne (h.w_eq (e ▸ hov₁) hov)
  · have ho' : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P := fun P' hP' s' => by
      by_cases e : P' = P₀
      · exact s (e ▸ s')
      · exact ho P' (Finset.mem_erase.2 ⟨e, hP'⟩) s'
    obtain ⟨h1, h2, h3⟩ := h.placesHypothesis_anyWeight P hP ho'
    exact ⟨h1, h2, fun w hw => h3 w (Finset.mem_of_mem_erase hw)⟩

theorem gd1 {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) :
    Gd (PolarisedDeformation.kp K) (T.erase P₀) w₀ := fun P'' h' => by
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver hov h'
  refine ⟨fun P' hP' s => ?_, UnitaryFormTowers.spl_conj (h.ok.dv.spl P₀ (inU h₀)) hg⟩
  have s1 : Same (PolarisedDeformation.kp K) P₀ P' := UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) ⟨g, hg, rfl⟩) (UnitaryFormTowers.same_symm s)
  obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hP'
  exact hne (h.Trp.2 P₀ (h.sub h₀) P' hT s1).symm

theorem anyWeight_isTameChar_switched (k : Bool) (w : Pl K) (j : Fin a) : IsTameChar w (χk χ k w j) := by
  cases k
  · exact h.tame w j
  · exact UnitaryFormTowers.isTameChar_one

theorem anyWeight_admissible_parahoricLevel (hF : TameTaylorWilesSystems.T.FinIdx) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (k : Bool) {Q₂ : Finset (Pl K)}
    (hQ₂ : Q₂ ⊆ Q) : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q₂ (BlockParahoricSubgroup β) (fun w g => (ηk β χ E k w g : Ql l)) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' hne => h.apQ (hQ₂ hw) (hQ₂ hw') hne⟩
  have e : (fun g => (ηk β χ E k w g : Ql l)) = chB w (bl β w) (χk χ k w) :=
    funext fun g => ηk_val (hm w (hQ₂ hw)) k g
  obtain ⟨c1, cm, -⟩ := (hF K w a (bl β w) (bl β w) 1).2.2 (Ql l) a (χk χ k w) (h.anyWeight_isTameChar_switched k w)
  obtain ⟨k1, k2⟩ := S1.principalCongruence_le_parahoric_and_char_eq_one hF (bl β w) (χk χ k w) (h.anyWeight_isTameChar_switched k w)
  refine ⟨h.gdQ (hQ₂ hw), S1.parahoric_le_maximalCompact_of_finiteIndex hF _, ?_, fun x hx y hy => ?_, 1, k1, fun x hx => ?_⟩
  · exact (congrFun e 1).trans c1
  · exact (congrFun e (x * y)).trans ((cm x hx y hy).trans (by rw [← congrFun e x, ← congrFun e y]))
  · exact (congrFun e x).trans (k2 x hx)

theorem anyWeight_principalCongruence_le_parahoricLevel (hF : TameTaylorWilesSystems.T.FinIdx) (w : Pl K) : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) 1 ≤ BlockParahoricSubgroup β w :=
  S1.principalCongruenceGL_one_le.trans (S1.principalCongruence_le_parahoric_and_char_eq_one hF (bl β w) (χk χ false w) (h.anyWeight_isTameChar_switched false w)).1

theorem core (hAO : AutOfW) (hF : TameTaylorWilesSystems.T.FinIdx) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter)
    {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (hq : (Ideal.absNorm w₀.asIdeal : kl l) = 1) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) {ϖ : (Fv w₀)ˣ} (hϖ : Unif ϖ) :
    Irr (Gal K) (red (𝒟.r y)) → (∀ i j, bl β w₀ i ≠ bl β w₀ j → ∃ y, Valued.v y = 1 ∧
      χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ y ≠ χ w₀ ⟨bl β w₀ j, bl_lt_rank β w₀ j⟩ y) →
      ∃ c, PSg w₀ P₀ (𝒟.r y) ϖ (fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) c := by
  set T₁ := T.erase P₀ with hT₁
  set Q₁ := Q.erase w₀ with hQ₁
  have hQ₁Q : Q₁ ⊆ Q := Finset.erase_subset _ _
  have hHT1 := h.place_hypotheses_erase_anyWeight h₀ hov
  have hT₁m : ∀ P ∈ T₁, P.IsMaximal := fun P hP => h.Trp.1 P (Finset.mem_of_mem_erase hP)
  have hQgd : ∀ w ∈ Q₁, Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => h.gdQ (hQ₁Q hw)
  have hsm := small_par 𝒢 E Q₁ hQgd (BlockParahoricSubgroup β) (fun w _ => h.anyWeight_principalCongruence_le_parahoricLevel hF w) h.hk.idx
  obtain ⟨D₁, hDi, hDp, hη⟩ := hAO l a K ι T₁ 𝒢 wt 𝒟 Q₁ (BlockParahoricSubgroup β) E h.hk.rg.one h.hk.bf.fd
    (fun P hP ho => (hHT1 P hP ho).2) hT₁m hfE hρE hξE hsm hQgd
  set η := ηk β χ E false with hηdef
  have hadm := h.anyWeight_admissible_parahoricLevel hF hm false hQ₁Q
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hadm
  let A : PairedModuleDataAnyWeight 𝒢 𝒟 Q₁ (BlockParahoricSubgroup β) D₁ η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩
  set x₁ := A.e.symm y
  have hex : A.e x₁ = y := A.e.apply_symm_apply y
  set b₁ := Function.update b' w₀ (bl β w₀)
  set χ₁ := Function.update χ' w₀ (χ w₀)
  have hb₁ : b₁ w₀ = bl β w₀ := Function.update_self _ _ _
  have hχ₁ : χ₁ w₀ = χ w₀ := Function.update_self _ _ _
  have hgd₁ := h.gd1 h₀ hov
  have hne' : ∀ w ∈ Q', w ≠ w₀ := fun w hw e => by
    subst e
    exact (hB.1 w hw).1 P₀ hov |>.1 P₀ (h.sub h₀) (Same.refl _ _)
  have hout : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) T₁ w := fun w hw P hP =>
    ⟨fun P' hP' s => (hw P hP).1 P' (Finset.mem_of_mem_erase hP') s, (hw P hP).2⟩
  have hap₀ : ∀ w ∈ Q', Apart (PolarisedDeformation.kp K) w₀ w := fun w hw P1 P2 h1 h2 s =>
    ((hB.1 w hw).1 P2 h2).1 P₀ (h.sub h₀) (UnitaryFormTowers.same_trans
      (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov h1)) s)
  have hB₁ : Adm (PolarisedDeformation.kp K) T₁ (insert w₀ Q') b₁ χ₁ := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [hb₁, hχ₁]
        exact ⟨hgd₁, blockIndex_monotone₂ β w, bl_lt_rank β w, h.tame w⟩
      · have e : w ≠ w₀ := hne' w hw
        rw [show b₁ w = b' w from Function.update_of_ne e _ _, show χ₁ w = χ' w from Function.update_of_ne e _ _]
        obtain ⟨g1, g2, g3, g4⟩ := hB.1 w hw
        exact ⟨hout w g1, g2, g3, g4⟩
    · rcases Finset.mem_insert.1 hw with rfl | h1 <;> rcases Finset.mem_insert.1 hw' with rfl | h2
      · exact absurd rfl hne
      · exact hap₀ w' h2
      · exact UnitaryFormTowers.apart_symm (hap₀ w h1)
      · exact hB.2 w h1 w' h2 hne
  have e1 : Q₁ ∪ insert w₀ Q' = Q ∪ Q' := by
    ext w
    simp only [hQ₁, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases e : w = w₀
    · subst e; simp [hw₀]
    · simp [e]
  have e2 : S1.CombinedLevel Q₁ (BlockParahoricSubgroup β) b₁ = S1.CombinedLevel Q (BlockParahoricSubgroup β) b' := by
    funext w
    unfold S1.CombinedLevel
    by_cases e : w = w₀
    · subst e
      rw [if_neg (Finset.notMem_erase w Q), if_pos hw₀, hb₁]; rfl
    · by_cases hw : w ∈ Q
      · rw [if_pos (Finset.mem_erase.2 ⟨e, hw⟩), if_pos hw]
      · rw [if_neg fun h' => hw (hQ₁Q h'), if_neg hw, show b₁ w = b' w from Function.update_of_ne e _ _]
  have e3 : S1.ec Q₁ (fun w g => (η w g : Ql l)) b₁ χ₁ = S1.ec Q (fun w g => (η w g : Ql l)) b' χ' := by
    funext w g
    unfold S1.ec
    by_cases e : w = w₀
    · subst e
      rw [if_neg (Finset.notMem_erase w Q), if_pos hw₀, hb₁, hχ₁]
      exact (ηk_val (hm w hw₀) false g).symm
    · by_cases hw : w ∈ Q
      · rw [if_pos (Finset.mem_erase.2 ⟨e, hw⟩), if_pos hw]
      · rw [if_neg fun h' => hw (hQ₁Q h'), if_neg hw, show b₁ w = b' w from Function.update_of_ne e _ _,
          show χ₁ w = χ' w from Function.update_of_ne e _ _]
  have hocc : A.𝒜.OccursAtLevel (insert w₀ Q') b₁ χ₁ x₁ := (pairedModule_occurs_iff hHT1 hDp A hB₁ x₁).2 (by
    rw [hex, e1, e2, e3]; exact hy)
  have hbb : ∀ i, b₁ w₀ i < a := fun i => by rw [hb₁]; exact bl_lt_rank β w₀ i
  obtain ⟨f, hfV, hf0, hfI, u, hu⟩ := exists_iwahori_hecke_eigenvalues D₁ hFm hH1 hBlk A.𝒜 hB₁ (Finset.mem_insert_self w₀ Q') hbb
    (fun j y _ => by rw [hχ₁]; exact h.near w₀ j y) hq hϖ x₁ hocc
  simp only [hb₁, hχ₁] at hfI hu
  have hr := A.hr x₁
  rw [hex] at hr
  have hpar := V_inf_Iso_Par_ne_bot_of_Occ A hB₁ hocc (Finset.mem_insert_self w₀ Q')
  rw [hb₁, hχ₁] at hpar
  intro h1 h2
  rw [← hr] at h1 ⊢
  exact ⟨_, A.𝒜.ps x₁ w₀ P₀ ϖ (bl β w₀) (bl_lt_rank β w₀) (χ w₀) u h1 hgd₁ hov hϖ (blockIndex_monotone₂ β w₀)
    (h.tame w₀) h2 hpar f ⟨hfV, hfI⟩ hf0 hu⟩

end P2

end
end IharaSystemAnyWeightLocal
end AutomorphyLifting.X
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphyLifting.X.IharaSystemAnyWeightLocal
open scoped Matrix Classical NumberField Pointwise TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
variable {l : ℕ} [Fact l.Prime] {a : ℕ}
def OccursAtAuxiliaryLevel {Γ : Type} [Group Γ] {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {U : Subgroup Γ}
    {D : Fac F L T a Γ U} {Δ : Subgroup Γ} {E : Cf l} {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : Γ → Matrix ι ι (OE E)} (𝒜 : AutomorphyLifting.LR.Aut D Δ E τ) (σ : Rep a (Ol l)) : Prop :=
  ∃ x Q b χ, Adm F T Q b χ ∧ 𝒜.OccursAtLevel Q b χ x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x)) ∧ ∀ w ∈ Q,
    (Ideal.absNorm w.asIdeal : kl l) = 1 ∧ (∀ j y, ‖χ w j y - 1‖ < 1) ∧ (𝒜.V x ⊓ Iso (D.tr w _ _) (Kx w a) 1 ≠ ⊥ ∨
      ∀ (i j i' j' : Fin a), b w i ≠ b w j → i'.val = b w i → j'.val = b w j →
        ∃ y : Fv w, Valued.v y = 1 ∧ χ w i' y ≠ χ w j' y)
def TaylorWilesSystemPointOrigin : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, AutomorphyLifting.LR.Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb (fun k P σ => S k P σ ∧ OccursAtAuxiliaryLevel (𝒜 k) σ) M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
end AutomorphyLifting.X.IharaSystemAnyWeightLocal
end
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
def _root_.AutomorphyLifting.X.IharaSystemAnyWeightLocal.TaylorWilesLevelSystemExt (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop :=
  ∃ (M : c.κ → PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (τ : Fin d.q → G),
    (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L) ∧
    (∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P ((M k).r x) ∧
      (∀ P ∈ c.T, c.S k P ((M k).r x) ∧ AutomorphyLifting.X.IharaSystemAnyWeightLocal.OccursAtAuxiliaryLevel (c.𝒜 k) ((M k).r x)) ∧ ∀ i, ∃ cst,
      PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) ((M k).r x) (τ i) cst ∧
      ∀ w ∈ (M k).W x, (PolarisedDeformation.diamondGenerator c.E d.q d.N c.dd i).baseChange (Ql c.l) w = cst • w) ∧
    (∀ k, ∀ g ∈ Gal c.L, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N ((M k).t g m j)) =
      (c.M0 k).t g fun j => PolarisedDeformation.aug c.E d.q d.N (m j)) ∧
    ∀ k k', ∀ g ∈ Gal c.L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d) {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X}
theorem _root_.AutomorphyLifting.X.IharaSystemAnyWeightLocal.occursAtAuxiliaryLevel_conj (hne : B.ResidualCharacterEigenPiece k t x ≠ ⊥) (X : GL (Fin c.a) (Ol c.l)) :
    AutomorphyLifting.X.IharaSystemAnyWeightLocal.OccursAtAuxiliaryLevel (c.𝒜 k) (cj X ((c.𝒜 k).r x)) := by
  obtain ⟨z, hz, h0, hV⟩ := B.common hne
  have hf0 : B.residualCharacterCombination k t z ≠ 0 := fun e => h0 (B.characterCombination_injective₂ k t (by rw [e, map_zero]))
  refine ⟨x, d.TaylorWilesPlaceSet, d.bQ, fun v j y => groupRingCharacterToField c.E t (d.χA v j y), d.q2_adm (groupRingCharacterToField c.E t),
    (Submodule.ne_bot_iff _).2 ⟨_, characterCombination_mem_of_mem_localisedPiece₂ hz, hf0⟩, iso_generic_conj₂ X _, fun w hw => ?_⟩
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceSet_iff.1 hw
  refine ⟨d.norm_one i, fun j y => d.chi_close (groupRingCharacterToField_comp_algebraMap c.E t) _ j y, ?_⟩
  by_cases h : groupRingCharacterToField c.E t (d.cyclicFactorGenerator i) = 1
  · refine Or.inl (AutomorphyLifting.X.TaylorWilesPointsOccurrence.fix_true d (groupRingCharacterToField_comp_algebraMap c.E t) hf0 ?_ (fun j => close_T hz h0 j) ?_ i h)
    · refine ⟨(characterCombination_mem_of_mem_localisedPiece₂ hz).1, ?_⟩
      show _ ∈ d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)
      rw [← B.range_characterCombination_eq₂]; exact ⟨z, rfl⟩
    · intro i
      obtain ⟨μ, hμ⟩ := hV i
      refine ⟨μ, B.eig_close k t z (B.mem_localisedPiece_iff₂.1 hz).1 h0 (.inr i) μ hμ, 1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 := B.characterCombination_taylorWilesOperatorMatrix_mulVec k t (.inr i) z
      rw [hμ, map_smul] at h1
      exact h1.symm
  · exact Or.inr fun j j' s s' hb hs hs' => AutomorphyLifting.X.TaylorWilesPointsOccurrence.reg_false d _ i h j j' s s' hb hs hs'
end Lat
theorem _root_.AutomorphyLifting.X.IharaSystemAnyWeightLocal.taylorWilesLevelSystemExt_of {c : Ctx} {d : ResidualTaylorWilesLevelData c} (hTW : ResidualTaylorWilesLevelData.TaylorWilesForPiece c d) (hT : ResidualTaylorWilesLevelData.TauEx c d) (hL : ResidualTaylorWilesLevelData.HasTaylorWilesFormsLattice c d) :
    AutomorphyLifting.X.IharaSystemAnyWeightLocal.TaylorWilesLevelSystemExt c d := by
  obtain ⟨B⟩ := lat_of hL
  obtain ⟨τ, hτ⟩ := hT
  choose W t htop hne hact hDn hcont hdia using fun k => B.hm k
  let M : ∀ k, PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := fun k =>
    { X := B.TaylorWilesModulePoints k, fin := inferInstance, r := fun p => B.rrQ p, W := W k, top := htop k, ne := hne k,
      t := t k, act := hact k }
  refine ⟨M, τ, fun i => (hτ i).1, fun k x => ?_, fun k g hg m => ?_, fun k k' g hg m j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Lat.piece hTW hτ x.2.2 (B.XlQ x) (B.conj_taylorWilesModulePoint_mem_lifts x)
    exact ⟨h1, fun P hP => ⟨h2 P hP, AutomorphyLifting.X.IharaSystemAnyWeightLocal.occursAtAuxiliaryLevel_conj B x.2.2 (B.XlQ x)⟩,
      fun i => ⟨_, h3 i, fun w hw => hdia k x _ w hw⟩⟩
  · exact aug_ext k (t k) (fun g hg m => by rw [hDn k g hg]; exact B.aug_Dn k hg m) (hcont k) hg m
  · exact cong_ext (t k) (t k') (fun g hg m i => by
      rw [hDn k g hg, hDn k' g hg]; exact B.cong_Dn k k' hg m i) (hcont k) (hcont k') hg m j
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem _root_.AutomorphyLifting.X.IharaSystemAnyWeightLocal.taylorWilesSystemWithOrigin_of (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (hQ : ∀ (c : ResidualHeckeModules.Ctx) (d : ResidualHeckeModules.ResidualTaylorWilesLevelData c), AutomorphyLifting.X.IharaSystemAnyWeightLocal.TaylorWilesLevelSystemExt c d) : AutomorphyLifting.X.IharaSystemAnyWeightLocal.TaylorWilesSystemPointOrigin := by
  intro l a _ E F L _ T ρb Γ _ U Δ' D ι _ _ κ _ τ 𝒜 S hres heig hcard hcong hS hex
  let c : ResidualHeckeModules.Ctx := ⟨l, a, E, F, L, T, ρb, Γ, U, Δ', D, ι, κ, τ, 𝒜, S, hres, heig, hcard, hcong, hS, hex, hFm, hLoc,
    ParahoricHeckeTheory.finIdx, hH1, hH2, hTW, hRc, hHM, TaylorWilesLevels.splitDense, TaylorWilesLevels.lift, TaylorWilesLevels.jointTri, TaylorWilesLevels.hkS, TaylorWilesLevels.hkC, TaylorWilesLevels.groupRingCompleteLocal_restated,
    TaylorWilesLevels.commonEig, TaylorWilesLevels.nilRed, TaylorWilesLevels.hyp, TaylorWilesLevels.tameLog, TaylorWilesLevels.tW0unr, TaylorWilesLevels.tW0ram, TaylorWilesLevels.irrGen, TaylorWilesLevels.galConj⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨c.dd, c.M0, ⟨ResidualHeckeModules.baseModuleRankPos₂ c, ResidualHeckeModules.m0Base c, ⟨a, fun N hN q Q hOk => ?_⟩⟩, fun k => ResidualHeckeModules.baseLevelOccurrence₄ c k⟩
  exact hQ c ⟨q, N, Q, hOk, ResidualHeckeModules.galQ, (Nat.lt_pow_self hl).le.trans (Nat.pow_le_pow_right (by omega) hN)⟩
end
end LR
end
end AutomorphyLifting.E
theorem AutomorphyLifting.X.IharaSystemAnyWeightLocal.sysTy : AutomorphyLifting.X.IharaSystemAnyWeightLocal.TaylorWilesSystemPointOrigin :=
  AutomorphyLifting.X.IharaSystemAnyWeightLocal.taylorWilesSystemWithOrigin_of _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds _root_.TameTaylorWilesSystems.T.localisationIdempotentBaseChange₂ _root_.TameTaylorWilesSystems.h1 _root_.TameTaylorWilesSystems.h2 _root_.TameTaylorWilesSystems.tW _root_.TameTaylorWilesSystems.T.rc
    _root_.PolarisedDeformation.D.hMext fun c d => AutomorphyLifting.X.IharaSystemAnyWeightLocal.taylorWilesLevelSystemExt_of (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.taylorWilesForPiece_holds₂ c d) (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.tauEx c d)
      (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.qLoc c d (AutomorphyLifting.E.LR.ResidualHeckeModules.ResidualTaylorWilesLevelData.trsBij c d))
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
namespace IharaSystemAnyWeightLocal
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
open AutomorphyLifting.E.UnitaryLevelSystemAllRanks (isAttachedHalfExponent_of_iso_of_unitary inDefiniteUnitaryRange_of_conjSelfDualSphericalInert)
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {Y : PolarisedDeformation.TameTypeData l a}
  {T : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

namespace P2
variable (h : P2 ι wt π' R' Y T Q β χ)
include h

theorem hq₀ {P : Ideal Zb} {w : Pl K} (hP : P ∈ Y.T) (hov : Ov w P) : (Ideal.absNorm w.asIdeal : kl l) = 1 := by
  have hm := PolarisedDeformation.th3.q_mod (inferInstance : FiniteDimensional ℚ K) hov.1 (h.ok.dv.ne P (inU hP)) (h.ok.q P hP)
  rw [residueCard_eq_absNorm₆ hov] at hm
  have := (CharP.natCast_eq_natCast (kl l) l).2 hm
  simpa using this

theorem anyWeight_char_reciprocity_generator_eq_eigenvalue {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) (hr : (β w₀).r = Y.s P₀) (i : Fin a) :
    χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ (rc w₀ P₀ (Y.τ P₀)) = Y.c P₀ (blockIndexCast (β w₀) hr i) :=
  (h.blk w₀ P₀ h₀ hov).2.2 (blockIndexCast (β w₀) hr i) (bl_lt_rank β w₀ i)

theorem dist {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) (i j : Fin a)
    (hne : bl β w₀ i ≠ bl β w₀ j) : ∃ y, Valued.v y = 1 ∧
      χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ y ≠ χ w₀ ⟨bl β w₀ j, bl_lt_rank β w₀ j⟩ y := by
  have hr := (h.blk w₀ P₀ h₀ hov).1
  refine ⟨rc w₀ P₀ (Y.τ P₀), (TameTaylorWilesSystems.T.rc K w₀ P₀ hov).1 _ (h.ok.gen P₀ h₀).1, fun e => hne ?_⟩
  rw [h.anyWeight_char_reciprocity_generator_eq_eigenvalue h₀ hov hr, h.anyWeight_char_reciprocity_generator_eq_eigenvalue h₀ hov hr] at e
  have := h.ok.inj P₀ h₀ e
  show ((β w₀).blk i : ℕ) = ((β w₀).blk j : ℕ)
  rw [← blockIndexCast_val (β w₀) hr i, ← blockIndexCast_val (β w₀) hr j, this]

theorem type_false (hAO : AutOfW) (hF : TameTaylorWilesSystems.T.FinIdx)
    (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) {σ : Rep a (Ol l)}
    (hI : Irr (Gal K) (red (𝒟.r y)))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒟.r y))) : TameTaylorWilesSystems.JordanTypeEquations (Y.n P₀) (Y.c P₀) (gen σ (Y.τ P₀)).val := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.rg.one
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w₀
  obtain ⟨c, X, hX, -⟩ := h.core hAO hF hFm hH1 hBlk hfE hρE hξE hm h₀ hw₀ hov (h.hq₀ h₀ hov) y hB hy hϖ hI
    (h.dist h₀ hov)
  obtain ⟨hr, hsz, -⟩ := h.blk w₀ P₀ h₀ hov
  have hτ := (h.ok.gen P₀ h₀).1
  obtain ⟨Z, hZ⟩ := hi
  have hd := hX _ hτ
  have e : cj X (gen (𝒟.r y)) (Y.τ P₀) = (X * Z) * gen σ (Y.τ P₀) * (X * Z)⁻¹ := by
    simp only [cj, hZ _ hτ.2]; group
  refine jordanTypeEquations_conj₃ (blockIndexCast (β w₀) hr) (Y.c P₀) (Y.n P₀) (size_eq_card_filter_blockIndexCast (β w₀) hr hsz) _ (X * Z) ?_
  have e2 : ((X * Z : GL (Fin a) (Ql l)) * gen σ (Y.τ P₀) * (X * Z)⁻¹).val = Matrix.diagonal fun i => Y.c P₀ (blockIndexCast (β w₀) hr i) := by
    rw [← e, hd]
    congr 1
    funext i
    exact h.anyWeight_char_reciprocity_generator_eq_eigenvalue h₀ hov hr i
  exact e2

theorem ell_not_mem_over_auxiliary_anyWeight : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' hov => by
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h.ok.dv.ne P' (h.anyWeight_mem_conjugatePrimes_of_over_same_place hP₁ hov₁ hov)

variable {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt} {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))}

theorem parahoricFixed_of_occurs (hF : TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p)
    (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E true)) {x : A.𝒜.X} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ}
    {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') (hx : A.𝒜.OccursAtLevel Q' b' χ' x)
    (hg : 𝒟.gd (A.e x)) {P : Ideal Zb} (hP : P ∈ Y.T) : PolarisedDeformation.HasParahoricFixedVector (𝒟.π (A.e x)) P (Y.n P) := by
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hP
  have e1 : S1.CombinedLevel Q (BlockParahoricSubgroup β) b' w₀ = Par w₀ (bl β w₀) := by simp only [S1.CombinedLevel, if_pos hw₀]; rfl
  obtain ⟨z, hz, hz'⟩ := (hO l a K ι 𝒢 wt 𝒟 _ _ _ (A.e x) w₀ hg
    (S1.isAdmissibleOpenLevel_combinedLevel hF h.placesHypothesis_anyWeight (h.anyWeight_admissible_parahoricLevel hF hm true subset_rfl) hB) ((pairedModule_occurs_iff h.placesHypothesis_anyWeight hp A hB x).1 hx)).2
    (Finset.mem_union_left _ hw₀) (by rw [e1]; exact A2.par_compact _)
  obtain ⟨hr, hsz, -⟩ := h.blk w₀ P hP hov
  refine ⟨hov.1, β w₀, hr, hsz, ?_⟩
  rw [S1.place_eq_of_over hov hov.1, UnitaryFormTowers.parahoric_blocks_eq]
  refine ⟨z, hz, fun g hg' => ?_⟩
  rw [hz' g (e1 ▸ hg')]
  simp [S1.ec, hw₀, ηk_true]

theorem localProperty_of_occurs (hG4 : ∀ (π : Cusp K (Fin a)) (R : Rep a (Ol l)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G),
      Rg π → IsAttachedHalfExponent π ι (hf a) R → Irr (Gal K) (red R) → (l : Zb) ∉ P → PolarisedDeformation.Spl K P →
      loc K P ≤ Gal (AutomorphyLiftingStatement.cyc l) → (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → PolarisedDeformation.HasParahoricFixedVector π P b →
      TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val) {lo hi : ℤ} (hH : CongruentFormsCrystallineInBox K ι wt (red R') T lo hi) (hAt : AutomorphyLifting.E.At)
    (hAO : AutOfW) (hF : TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ}
    {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') (hx : A.𝒜.OccursAtLevel Q' b' χ' x)
    {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal K) (red R')) (hi' : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x)))
    {P : Ideal Zb} (hPT : P ∈ T) : ((l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) ∧
      (P ∈ Y.T → TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (if k then fun _ => 1 else Y.c P) (gen σ (Y.τ P)).val) := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.rg.one
  have hadm := h.anyWeight_admissible_parahoricLevel hF hm k (Finset.Subset.refl Q)
  have hIrr : Irr (Gal K) (red σ) := MinimalSystemOccurrence.irr_lift (h.hk.big.1.mono inf_le_left) hσ
  have hgd := pairedModule_good_of_irreducible_reduction A hIrr hi'
  rw [A.hr] at hi'
  have hm' := 𝒟.mem _ hgd
  have hatt := isAttachedHalfExponent_of_iso_of_unitary hAt ha hm'.conjSelfDual₂.1 (𝒟.att _ hgd) hσ.1 (iso_symm hi')
  have hrg := inDefiniteUnitaryRange_of_conjSelfDualSphericalInert hm' h.hk.rg.one h.hk.bf.fd
  refine ⟨fun hl => hH _ σ hrg hm'.wt hatt hσ
    (fun P₁ hP₁ hl₁ => sph_ell hF hO h.placesHypothesis_anyWeight hp hadm h.ell_not_mem_over_auxiliary_anyWeight A hB hgd hx hP₁ hl₁) P hPT hl, fun hPY => ?_⟩
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · have := h.type_false hAO hF hFm hH1 hBlk hfE hρE hξE hm hPY hw₀ hov (A.e x) hB ((pairedModule_occurs_iff h.placesHypothesis_anyWeight hp A hB x).1 hx)
      (irr_r hAt ha hgd hIrr hatt) hi'
    simpa using this
  · have := hG4 (𝒟.π (A.e x)) σ P (Y.s P) (Y.n P) (Y.τ P) hrg hatt hIrr
      (h.ok.dv.ne P (inU hPY)) (h.ok.dv.spl P (inU hPY)) (h.ok.q P hPY)
      (fun g hg => by rw [hσ.2 g hg.2]; exact h.ok.triv P hPY g hg) (h.ok.gen P hPY)
      (h.parahoricFixed_of_occurs hF hO hm hp A hB hx hgd hPY)
    simpa using this

theorem lv (hF : TameTaylorWilesSystems.T.FinIdx) (hO : AutomorphyLifting.E.T.Out0) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hAt : AutomorphyLifting.E.At)
    (hLo : PolarisedDeformation.K.Lo) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hi : D'.i = 𝒢.D.i) (hp : D'.p = 𝒢.D.p)
    (A : PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E true)) {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal K) (red R'))
    (hE : OccursAtAuxiliaryLevel A.𝒜 σ) : ∃ π : Cusp K (Fin a), Rg π ∧ π.Wt wt ∧ IsAttachedHalfExponent π ι (hf a) σ ∧ HasSphericalParahoricLevel π Y := by
  obtain ⟨x, Q', b', χ', hB, hx, hi', hc⟩ := hE
  have ha : 0 < a := lt_trans zero_lt_one h.hk.rg.one
  have hadm := h.anyWeight_admissible_parahoricLevel hF hm true (Finset.Subset.refl Q)
  have hIrr : Irr (Gal K) (red σ) := MinimalSystemOccurrence.irr_lift (h.hk.big.1.mono inf_le_left) hσ
  have hgd := pairedModule_good_of_irreducible_reduction A hIrr hi'
  rw [A.hr] at hi'
  have hm' := 𝒟.mem _ hgd
  refine ⟨𝒟.π (A.e x), inDefiniteUnitaryRange_of_conjSelfDualSphericalInert hm' h.hk.rg.one h.hk.bf.fd, hm'.wt,
    isAttachedHalfExponent_of_iso_of_unitary hAt ha hm'.conjSelfDual₂.1 (𝒟.att _ hgd) hσ.1 (iso_symm hi'),
    fun P hP hl => sph_ell hF hO h.placesHypothesis_anyWeight hp hadm h.ell_not_mem_over_auxiliary_anyWeight A hB hgd hx hP hl,
    fun P hP => h.parahoricFixed_of_occurs hF hO hm hp A hB hx hgd hP, fun P hP hU' _ => ?_⟩
  by_cases hq : ∃ w ∈ Q', ∃ P', Ov w P' ∧ Same (PolarisedDeformation.kp K) P' P
  · obtain ⟨w, hw, P', hov, g, hg, rfl⟩ := hq
    obtain ⟨c1, c2, c3⟩ := hc w hw
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hcj⟩ := hLo a K (𝒟.π (A.e x)) P' ha h.hk.bf.fd hm'.conjSelfDual₂.1
    obtain ⟨s1, s2, -, -, -, s3, -⟩ := hcj g hg hm'.conjSelfDual₂
    rcases spherical_or_principalSeries_at_auxiliary_place hF hU hJ hPs hSg hG hFm hH1 hBlk ha h.placesHypothesis_anyWeight hi A hB hgd hx hw c1 c2 c3 hov with h1 | ⟨X, h1⟩
    · exact Or.inl (s2 h1)
    · exact Or.inr ⟨s1 ((hB.1 w hw).1 P' hov).2, s3 X h1⟩
  · refine Or.inl (pairedModule_spherical_of_occurs hF hO h.placesHypothesis_anyWeight hp hadm A hB hgd hx hP fun w hw P' hov s => ?_)
    rcases Finset.mem_union.1 hw with h1 | h1
    · obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w h1
      exact hU' fun o => h.anyWeight_mem_conjugatePrimes_of_over_same_place hP₁ hov₁ hov (S1.out_same o s)
    · exact hq ⟨w, h1, P', hov, UnitaryFormTowers.same_symm s⟩

end P2

theorem cong_k (h : P2 ι wt π' R' Y T Q β χ)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : AutomorphyLifting.E.UD0 𝒢 ι wt}
    {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))} (A : ∀ k, PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) (k k' : Bool)
    {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) (i j : Fin 𝒢.n × Fin 𝒟.d) :
    (A k).τ u i j - (A k').τ u i j ∈ maximalIdeal (OE E) := by
  let c : Bool → Ql l := fun k => ∏ w ∈ Q, (ηk β χ E k w (𝒢.D.p w u⁻¹) : Ql l)
  have hct : c true = 1 := Finset.prod_eq_one fun w _ => by rw [ηk_true]; rfl
  have hpar : ∀ w ∈ Q, 𝒢.D.p w u⁻¹ ∈ Par w (bl β w) := fun w hw => by
    rw [map_inv]
    exact inv_mem (((UnitaryFormTowers.mem_levelAtPlaces _ _ _ u).1 hu).2 w hw)
  have hcf : ‖c false - 1‖ < 1 := by
    have := (CgF.prod_congr_norm Q (fun w => (ηk β χ E false w (𝒢.D.p w u⁻¹) : Ql l)) (fun _ => 1) fun w hw => by
      rw [ηk_val (hm w hw)]
      exact ⟨(CgF.norm_blockChar_eq_one (h.anyWeight_isTameChar_switched false w) (hpar w hw)).le, by simp,
        ReductionIsomorphism.norm_blockChar_sub_one_lt_one (h.anyWeight_isTameChar_switched false w) (fun j y _ => h.near w j y) (hpar w hw)⟩).2.2
    rw [Finset.prod_const_one] at this
    exact this
  have hτ : ∀ k, ((A k).τ u i j : Ql l) = c k * 𝒢.τ 𝒟.ξ u i j := fun k => (A k).hτ u (paired_mem_level_of_mem_auxiliaryLevel hu) i j
  have ht : ‖𝒢.τ 𝒟.ξ u i j‖ ≤ 1 := by
    have h1 := hτ true
    rw [hct, one_mul] at h1
    rw [← h1]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (LocalLiftingRing.mem_coefficientRing_iff.1 ((A true).τ u i j).2).2
  have hd : ‖c k - c k'‖ < 1 := by
    cases k <;> cases k'
    · simp
    · rw [hct]; exact hcf
    · rw [hct, norm_sub_rev]; exact hcf
    · simp
  rw [mem_lam]
  have e : (((A k).τ u i j - (A k').τ u i j : OE E) : Ql l) = (c k - c k') * 𝒢.τ 𝒟.ξ u i j := by
    rw [sub_mul, ← hτ, ← hτ]; rfl
  rw [e, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht) hd



end
end IharaSystemAnyWeightLocal
end AutomorphyLifting.X
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
namespace IharaSystemAnyWeightLocal
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
open AutomorphyLifting.E.UnitaryLevelSystemAllRanks (isAttachedHalfExponent_of_iso_of_unitary inDefiniteUnitaryRange_of_conjSelfDualSphericalInert)
noncomputable section

theorem sys_mono {l a : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)}
    {κ : Type} {S S' : κ → Ideal Zb → Rep a (Ol l) → Prop} {d : ℕ} {M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)}
    (h : PolarisedDeformation.Sys F L T ρb S M₀) (hS : ∀ k P σ, σ ∈ Lifts (Gal L) ρb → S k P σ → S' k P σ) :
    PolarisedDeformation.Sys F L T ρb S' M₀ := by
  obtain ⟨N₀, hN⟩ := h.tw
  refine ⟨h.pos, h.base, N₀, fun N hN' q Q hQ => ?_⟩
  obtain ⟨M, τ, h1, h2, h3⟩ := hN N hN' q Q hQ
  exact ⟨M, τ, h1, fun k x => ⟨(h2 k x).1, fun P hP => hS k P _ (h2 k x).1.lift ((h2 k x).2.1 P hP),
    (h2 k x).2.2⟩, h3⟩

theorem loc_data' {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι wt} {π' : Cusp K (Fin a)} {R'}
    {Y : PolarisedDeformation.TameTypeData l a} (hk : IsParahoricFormOfWeight K ι wt π' R' Y) (w : Pl K) :
    ∃ (β : SymplecticTransfer.Blocks a) (χ : Fin a → Fv w → Ql l) (ζ : Ql l) (N : ℕ), ζ ^ l ^ N = 1 ∧
      (∀ j, IsTameChar w (χ j)) ∧ (∀ j y, ∃ n : ℕ, χ j y = ζ ^ n) ∧ (∀ P ∈ Y.T, Ov w P → β.r = Y.s P ∧
        (∀ j : Fin (Y.s P), AutomorphicTensorProduct.sz β j = Y.n P j) ∧
        ∀ (j : Fin (Y.s P)) (h : (j : ℕ) < a), χ ⟨j, h⟩ (rc w P (Y.τ P)) = Y.c P j) ∧
      ((∃ P ∈ Y.T, Ov w P) → AutomorphicRepresentationsGL.Fixes (π'.loc w) (Par w fun i => (β.blk i : ℕ))) := by
  obtain ⟨β, χ, ζ, N, h1, h2, h3, h4⟩ := loc_data (lt_trans zero_lt_one hk.rg.one) hk.ok w
  by_cases hw : ∃ P ∈ Y.T, Ov w P
  · obtain ⟨P, hP, hov⟩ := hw
    obtain ⟨hm, β', e1, e2, e3⟩ := hk.par P hP
    rw [S1.place_eq_of_over hov hm, UnitaryFormTowers.parahoric_blocks_eq] at e3
    refine ⟨β', χ, ζ, N, h1, h2, h3, fun P' hP' hov' => ?_, fun _ => e3⟩
    obtain rfl := hk.ok.reps.2 P hP P' hP' (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov hov'))
    exact ⟨e1, e2, (h4 P hP hov).2.2⟩
  · exact ⟨β, χ, ζ, N, h1, h2, h3, h4, fun h => absurd h hw⟩

theorem iharaSystemAnyWeight_of_freeBaseChange (hUD : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hAO : AutOfW) (hO : AutomorphyLifting.E.T.Out0) (hG4 : G4W)
    (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi) (hAt : AutomorphyLifting.E.At) (hG : BaseChangeAndInduction.Glob)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hLo : PolarisedDeformation.K.Lo) : IharaSystemAnyWeight := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hG4 a
  refine ⟨C₁, ?_⟩
  intro l _ K _ ι wt π' R' Y T lo hi hLg hk hYT hCov hH
  have hBf := hk.bf
  have hOk := hk.ok
  have ha : 0 < a := lt_trans zero_lt_one hk.rg.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.rg.conjSelfDual₂.1
  let Q : Finset (Pl K) := Y.T.attach.image fun P => (PolarisedDeformation.pt K P.1 (hOk.reps.1 P.1 P.2)).v
  have qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P := fun P hP =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨P, hP⟩), UnitaryFormTowers.liesOver_place₂ _⟩
  have qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P := fun w hw => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨P.1, P.2, UnitaryFormTowers.liesOver_place₂ _⟩
  choose β χ ζ N hζ ht hv hb hfx using fun w : Pl K => loc_data' hk w
  obtain ⟨𝒢, -, -, h𝒢⟩ := hUD l a K ι hk.rg.one hBf
  obtain ⟨𝒟⟩ := h𝒢 wt (AutomorphyLifting.AdmissibleWeightFixedVector.wtOk_of_conjSelfDual hk.rg.conjSelfDual₂ hk.wt)
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₂, hE₂, hξ₂⟩ := 𝒟.int
  have hE₃ : FiniteDimensional ℚ_[l] (E₁ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₁ E₂
  obtain ⟨E₀, hE₃₀, hE₀, hζE, hE₀'⟩ := exists_field K hfk hk.att.1 (E₁ ⊔ E₂) hE₃ (Q.image ζ) (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have up : ∀ {E' : Cf l} {x : Ql l}, E' ≤ E₁ ⊔ E₂ → x ∈ OE E' → x ∈ OE E := fun h hx => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 hx
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₃₀ (h this.1)), this.2⟩
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => up le_sup_left (hρ₁ g i j)
  have hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E := fun u hu i j => up le_sup_right (hξ₂ u hu i j)
  have hpw : ∀ w j y, (χ w j y) ^ l ^ N w = 1 := fun w j y => by
    obtain ⟨n, e⟩ := hv w j y
    rw [e, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h : P2 ι wt π' R' Y T Q β χ := ⟨hk, hOk, hYT, hCov, qm, qo, ht,
    fun w j y => RootOfUnityCharacter₂.close_one (hpw w j y), fun w j y => ⟨_, hpw w j y⟩, hb, hRes.reps⟩
  have hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E := fun w hw j y => by
    obtain ⟨n, e⟩ := hv w j y
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, (RootOfUnityCharacter₂.norm_root (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (hpw w j y)).le⟩
    rw [e]
    exact pow_mem (hE (hζE _ (Finset.mem_image_of_mem _ hw))) n
  have hsm := small_par 𝒢 E Q (fun w hw => h.gdQ hw) (BlockParahoricSubgroup β) (fun w _ => h.anyWeight_principalCongruence_le_parahoricLevel hF w) hk.idx
  obtain ⟨D', hDi, hDp, hη⟩ := hAO l a K ι T 𝒢 wt 𝒟 Q (BlockParahoricSubgroup β) E hk.rg.one hk.bf.fd
    (fun P hP ho => (h.placesHypothesis_anyWeight P hP ho).2) hRes.reps.1 hfE hρE hξE hsm fun w hw => h.gdQ hw
  have hAd : ∀ k, Nonempty (PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) := fun k => by
    obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (ηk β χ E k) (h.anyWeight_admissible_parahoricLevel hF hm k (Finset.Subset.refl Q))
    exact ⟨⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩⟩
  let A : ∀ k, PairedModuleDataAnyWeight 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k) := fun k => (hAd k).some
  obtain ⟨y₀, hg₀, hy₀⟩ := 𝒟.desc π' ⟨hk.rg.conjSelfDual₂, hk.wt, fun P hP hn => hk.sph P hP fun e => hn (hOk.dv.spl P e)⟩
  have hglob := 𝒟.glob y₀ Q (BlockParahoricSubgroup β) (fun w g => (ηk β χ E true w g : Ql l)) hg₀ (h.anyWeight_admissible_parahoricLevel hF hm true (Finset.Subset.refl Q))
    (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hy₀]
    obtain ⟨v, hv0, hvf⟩ := hfx w (qo w hw)
    refine UnitaryFormTowers.iso_ne_bot hv0 hvf _ fun g => ?_
    rw [ηk_true]; simp
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hk.sph P hP.1 fun e => e fun P₁ hP₁ s => by
      obtain ⟨w₁, hw₁, o₁⟩ := qm P₁ hP₁
      exact hap w₁ hw₁ P P₁ hP o₁ (UnitaryFormTowers.same_symm s)
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := (A true).e.symm y₀
  have hex : (A true).e x₀ = y₀ := (A true).e.apply_symm_apply y₀
  have hocc : (A true).𝒜.OccursAtLevel ∅ 0 1 x₀ := (pairedModule_occurs_empty_iff hDp (A true) x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.big.1.mono inf_le_left
  have hAx : IsAttachedHalfExponent π' ι (hf a) ((A true).𝒜.r x₀) := by
    have := 𝒟.att y₀ hg₀; rw [(A true).hr, hex]; rwa [hy₀] at this
  obtain ⟨-, hgi, hri⟩ := ((hAt l a K ι π' (hf a) R').2 ha hu hk.att).2.2.2.1 _ hAx
  have hIso₀ := hgi (TensorProductLifting.irr_gen hIrrK)
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') ((A true).𝒜.r x₀) := cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  obtain ⟨d, M₀, hSys, hM⟩ := sysTy l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) 𝒢.Δ D' _ Bool
    (fun k => (A k).τ) (fun k => (A k).𝒜) (fun k P σ => ((l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) ∧
      (P ∈ Y.T → TameTaylorWilesSystems.JordanTypeEquations (Y.n P) (if k then fun _ => 1 else Y.c P) (gen σ (Y.τ P)).val)) hRes hE₀a hE₀b
    (fun k k' u hu' i j => cong_k h hm A k k' hu' i j)
    (fun k x Q' b' χ' hB hocc' σ hσ hi' P hPT =>
      h.localProperty_of_occurs (fun π R P s b τ r1 r2 r3 => hC₁ l K ι π R P s b τ r1 r2 hBf hLg r3)
        hH hAt hAO hF hO hFm hH1 hBlk hfE hρE hξE hm hDp k (A k) hB hocc' hσ hi' hPT)
    ⟨true, x₀, hocc, hCg⟩
  obtain ⟨h1, h2⟩ := hM true
  refine ⟨d, M₀, sys_mono hSys fun k P σ hσ hS => ⟨hS.1.1, hS.1.2, fun e => ?_⟩, ?_, fun z => ?_⟩
  · subst e
    exact h.lv hF hO hU hJ hPs hSg hG hFm hH1 hBlk hAt hLo hm hDi hDp (A true) hσ hS.2
  · obtain ⟨z, hz⟩ := h2 x₀ hocc hCg
    exact ⟨z, iso_trans hIso₀ (iso_symm hz)⟩
  · obtain ⟨x, -, hxi⟩ := h1 z
    have hbs := hSys.base true z
    have hg := pairedModule_good_of_irreducible_reduction (A true) (MinimalSystemOccurrence.irr_lift hIrrK hbs.lift) hxi
    have hm' := 𝒟.mem _ hg
    exact ⟨𝒟.π ((A true).e x), hm'.conjSelfDual₂, hm'.wt, isAttachedHalfExponent_of_iso_of_unitary hAt ha hm'.conjSelfDual₂.1 (𝒟.att _ hg) hbs.lift.1
      (iso_symm ((A true).hr x ▸ hxi))⟩

end
end IharaSystemAnyWeightLocal

theorem iharaSystemAnyWeight_of_iwahoriBlockCharacter (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutOfW) (_hS : TaylorWilesSystemWithOrigin) (hO : AutomorphyLifting.E.T.Out0) (h4 : G4W)
    (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hU' : _root_.TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : _root_.TameTaylorWilesSystems.T.Jac) (hPs : _root_.TameTaylorWilesSystems.T.Psi)
    (hAt : AutomorphyLifting.E.At) (hG : BaseChangeAndInduction.Glob) (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hFm : _root_.TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : _root_.TameTaylorWilesSystems.T.H1)
    (hBlk : _root_.TameTaylorWilesSystems.ParahoricCharacters.IwahoriBlockCharacter) (hLo : PolarisedDeformation.K.Lo) : IharaSystemAnyWeight :=
  IharaSystemAnyWeightLocal.iharaSystemAnyWeight_of_freeBaseChange hU hA hO h4 hF hU' hJ hPs hAt hG hSg hFm hH1 hBlk hLo
end AutomorphyLifting.X

end
