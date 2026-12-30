import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace IharaSystemOccurrence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}
  {π' : Cusp K (Fin a)}

theorem act_tr (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0) (w : Pl K) (h : Gv w a) :
    𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h := by
  ext f x i
  have e := (𝒟.zero rfl).2
  simp [Fac.act, sh, Fac.tr, e]

theorem loc_tr (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0) (x : 𝒟.X) (hx : 𝒟.gd x) {w : Pl K} (hw : Gd (PolarisedDeformation.kp K) ∅ w) :
    𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), (∀ y, φ y ∈ 𝒟.V x) ∧
        (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (φ y)) ∧ ∃ y, f = φ y} := by
  have := 𝒟.loc x w hx hw
  simpa only [act_tr] using this

theorem regular_of_conjSelfDualSphericalInert_weightZero {π : Cusp K (Fin a)} (h : IsConjSelfDualSphericalInert 0 π) (ha : Odd a) (ha1 : 1 < a) (hFd : PolarisedDeformation.Fd K) : PolarisedDeformation.Rg π :=
  ⟨ha, ha1, hFd, h.conjSelfDual₂, ⟨0, h.wt⟩, fun P hP => by
    by_cases hs : PolarisedDeformation.Spl K P
    · exact Or.inl hs
    · exact Or.inr (h.inert P hP hs)⟩

theorem good_form_of_irreducible_reduction {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} {y : 𝒟.X} {σ : Rep a (Ol l)} (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒟.r y))) : 𝒟.gd y := 𝒟.up y ((TensorProductLifting.irr_gen hI).iso hi)

theorem attached_of_good_of_iso {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} {y : 𝒟.X} (hy : 𝒟.gd y) {σ : Rep a (Ol l)}
    (hσ : IsRep (Gal K) σ) (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒟.r y))) : PolarisedDeformation.IsAttachedIntegerExponent (𝒟.π y) ι (PolarisedDeformation.hf a) σ := by
  refine PolarisedDeformation.ka.att_of_charpoly_eq₂ (𝒟.att y hy) σ hσ (fun g hg => (charpoly_iso hi hg).symm) ?_
  obtain ⟨-, B, hB'⟩ := 𝒟.att y hy
  exact ⟨B, fun P₁ hP₁ ho => unram_iso hi (hB' P₁ hP₁ ho).2.1⟩

theorem irr_r (hAt : PolarisedDeformation.K.At) (ha : 0 < a) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} {y : 𝒟.X} {σ : Rep a (Ol l)}
    (hσ : IsRep (Gal K) σ) (hI : Irr (Gal K) (red σ))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒟.r y))) : Irr (Gal K) (red (𝒟.r y)) := by
  have hy := good_form_of_irreducible_reduction hI hi
  obtain ⟨X, hX⟩ := ((hAt l a K ι (𝒟.π y) (PolarisedDeformation.hf a) σ ha (𝒟.mem y hy).conjSelfDual₂.1 (attached_of_good_of_iso hy hσ hi)).2.2.2.1 _
    (𝒟.att y hy)).2.2 hI
  refine hI.iso ⟨Matrix.GeneralLinearGroup.map (residue (Ol l)) X, fun g hg => ?_⟩
  simp only [red, hX g hg, cj, map_mul, map_inv]

theorem out_nil (F : Fld) (P : Ideal Zb) : PolarisedDeformation.GreenbergWilesCohomology.Out F ∅ P := fun _ h => absurd h (Finset.notMem_empty _)

section ad
variable (𝒢 : DefiniteUnitaryGroupDatum l a K ∅) (𝒟 : UD0 𝒢 ι 0) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
  {E : Cf l} (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J))

structure SphericityModuleData (η : ∀ w : Pl K, Gv w a → OE E) : Type 1 where
  τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)
  𝒜 : AutomorphyLifting.LR.Aut D' 𝒢.Δ E τ
  e : 𝒜.X ≃ 𝒟.X
  hτ : ∀ g i j, (τ g i j : Ql l) = (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j
  hV : ∀ x, 𝒜.V x = 𝒟.V (e x)
  hr : ∀ x, 𝒜.r x = 𝒟.r (e x)

variable {𝒢 𝒟 Q J D'} {η : ∀ w : Pl K, Gv w a → OE E}

theorem τ_one : 𝒢.τ 𝒟.ξ 1 = 1 := by
  show Matrix.kroneckerMap (· * ·) (𝒢.ρ 1) (𝒟.ξ 1) = 1
  rw [𝒢.rep.1, map_one]
  exact Matrix.kroneckerMap_one_one _ zero_mul mul_zero (one_mul 1)

theorem τ_inv (w : Pl K) (hw : Gd (PolarisedDeformation.kp K) ∅ w) (g : 𝒢.Γ) (h : Gv w a) :
    𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = 𝒢.τ 𝒟.ξ g := by
  have e := (𝒟.zero rfl).2
  simp [DefiniteUnitaryGroupDatum.τ, 𝒢.inv w hw, e]

theorem τ_map (A : SphericityModuleData 𝒢 𝒟 Q J D' η) (g : 𝒢.Γ) : (A.τ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g := by
  ext i j
  simp [A.hτ]

theorem sphericityModule_occurs_iff (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q) (hp : D'.p = 𝒢.D.p) (A : SphericityModuleData 𝒢 𝒟 Q J D' η)
    {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ} {χ : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) (x : A.𝒜.X) : A.𝒜.OccursAtLevel Q' b χ x ↔
      𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q J b)
        (S1.ec Q (fun w g => (η w g : Ql l)) b χ) ≠ ⊥ := by
  unfold AutomorphyLifting.LR.Aut.OccursAtLevel
  rw [A.hV, S1.S_eq hT 𝒢.D D' hp J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ) _ (τ_map A) hB]

theorem sphericityModule_occurs_empty_iff (hp : D'.p = 𝒢.D.p) (A : SphericityModuleData 𝒢 𝒟 Q J D' η) (x : A.𝒜.X) : A.𝒜.OccursAtLevel ∅ 0 1 x ↔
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

theorem sphericityModule_spherical_of_occurs (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (ha : 0 < a) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (A : SphericityModuleData 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hg : 𝒟.gd (A.e x)) (hx : A.𝒜.OccursAtLevel Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal)
    (hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P') : PolarisedDeformation.Sph (𝒟.π (A.e x)) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨w, hw⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have same : ∀ P'', Ov w P'' → Same K P P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov h
    have hgd : Gd (PolarisedDeformation.kp K) ∅ w := fun P'' h => by
      obtain ⟨g, hg', rfl⟩ := same P'' h
      exact ⟨out_nil _ _, UnitaryFormTowers.spl_conj hs hg'⟩
    have hwQ : w ∉ Q ∪ Q' := fun h => hap w h P hov (Same.refl _ _)
    have hap' : ∀ w' ∈ Q ∪ Q', Apart (PolarisedDeformation.kp K) w w' := fun w' hw' P1 P2 h1 h2 s =>
      hap w' hw' P2 h2 (UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same P1 h1)) s)
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((sphericityModule_occurs_iff hT hp A hB x).1 hx)
    have hfx := fix_out 𝒢.D (τ_one (𝒟 := 𝒟)) (fun w hw => τ_inv w hw) (S1.isAdmissibleOpenLevel_combinedLevel hF hT hQ hB) hgd hwQ hap'
      (Submodule.mem_inf.1 hf).2
    have := sph_of_vec hG ha (𝒟.π (A.e x)) w (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (𝒟.V (A.e x))
      (loc_tr 𝒢 𝒟 (A.e x) hg hgd) (Submodule.mem_inf.1 hf).1 hfx hf0
    exact ⟨hP, by rw [hw]; exact this⟩
  · exact (𝒟.mem (A.e x) hg).inert P hP hs


theorem sph_ell (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (ha : 0 < a) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)))
    (hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P')
    (A : SphericityModuleData 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X} (hg : 𝒟.gd (A.e x))
    (hx : A.𝒜.OccursAtLevel Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    PolarisedDeformation.Sph (𝒟.π (A.e x)) P := by
  refine sphericityModule_spherical_of_occurs hF hG ha hT hp hQ A hB hg hx hP fun w hw P' hov s => ?_
  rcases Finset.mem_union.1 hw with h | h
  · exact hQl w h P' hov ((UnitaryFormTowers.same_nat s l).1 hl)
  · exact (hT P' hov.1 ((hB.1 w h).1 P' hov).1).2.1 ((UnitaryFormTowers.same_nat s l).1 hl)
end ad

section eig
open _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.IwahoriLevelPoints₂
variable {E : Cf l} {F L : Fld} [NumberField L]
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_iwahori_hecke_eigenvalues (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {τ : Γ → Matrix ι ι (OE E)}
    (𝒜 : AutomorphyLifting.LR.Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : ∀ i, b w i < a)
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) (hq : (Ideal.absNorm w.asIdeal : kl l) = 1)
    {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X) (hocc : 𝒜.OccursAtLevel Q b χ x) :
    ∃ f ∈ 𝒜.V x, f ≠ 0 ∧
      f ∈ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩) ∧
      ∃ u : ℕ → Ql l, ∀ j ≤ a, u j ≠ 0 ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩)
          (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f := by
  obtain ⟨hgd, hmono, -, hχ⟩ := hQ.1 w hwQ
  set b' := Function.update b w fun i : Fin a => i.val with hb'
  set χ' := Function.update χ w fun i : Fin a => χ w ⟨b w i, hb i⟩ with hχ'
  have hbw : b' w = fun i => i.val := Function.update_self _ _ _
  have hχw : χ' w = fun i : Fin a => χ w ⟨b w i, hb i⟩ := Function.update_self _ _ _
  have hQ' : Adm F T Q b' χ' := ⟨fun w' hw' => by
      by_cases e : w' = w
      · subst e
        rw [hbw, hχw]
        exact ⟨hgd, fun i j h => h, fun i => i.2, fun _ => hχ _⟩
      · rw [show b' w' = b w' from Function.update_of_ne e _ _,
          show χ' w' = χ w' from Function.update_of_ne e _ _]
        exact hQ.1 w' hw', hQ.2⟩
  have hle := S_le_Iw' D (Δ := Δ) (τ := fun g => (τ g).map ((↑) : OE E → Ql l)) hBlk hwQ hb hmono hχ
  have hocc' : 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b' χ' ≠ ⊥ := by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hocc
    exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, hle hf.2⟩, hf0⟩
  obtain ⟨f, hf, hf0, u, hu⟩ := AutomorphyLifting.LR.CongruenceEigenvectors.exists_iwahori_hecke_eigenvector D hFm hH1 𝒜 hQ' hwQ hbw
    (fun j y hy => by rw [hχw]; exact hχ1 _ y hy) hq hϖ x hocc'
  rw [hχw] at hu
  have h1τ : ((τ 1).map ((↑) : OE E → Ql l)) = 1 := by simp [𝒜.rep.1]
  have hinvτ : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map ((↑) : OE E → Ql l) = (τ g).map (↑) :=
    fun w hw g h => by simp only [𝒜.inv w hw g h]
  have hfI := S_le_Iso_at D h1τ hinvτ hQ' hwQ hf.2
  rw [hbw, hχw] at hfI
  exact ⟨f, hf.1, hf0, hfI, u, hu⟩
end eig

end
end IharaSystemOccurrence
end AutomorphyLifting
