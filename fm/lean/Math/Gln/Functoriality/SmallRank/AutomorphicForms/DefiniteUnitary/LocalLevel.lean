import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Eigenvectors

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
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {Y : PolarisedDeformation.TameTypeData l a}
  {T : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

namespace P2
variable (h : P2 ι π' R' Y T Q β χ)
include h

theorem hq₀ {P : Ideal Zb} {w : Pl K} (hP : P ∈ Y.T) (hov : Ov w P) : (Ideal.absNorm w.asIdeal : kl l) = 1 := by
  have hm := PolarisedDeformation.th3.q_mod (inferInstance : FiniteDimensional ℚ K) hov.1 (h.ok.dv.ne P (inU hP)) (h.ok.q P hP)
  rw [residueCard_eq_absNorm₆ hov] at hm
  have := (CharP.natCast_eq_natCast (kl l) l).2 hm
  simpa using this

theorem mem_parahoric_isotypic_of_mem_levelForms (hF : TameTaylorWilesSystems.T.FinIdx) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (k : Bool) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅}
    {𝒟 : UD0 𝒢 ι 0} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l}
    (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E k w g : Ql l)) b' χ')) {w₀ : Pl K} (hw₀ : w₀ ∈ Q) :
    f ∈ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χk χ k w₀)) := by
  have := fix_in 𝒢.D (τ_one (𝒟 := 𝒟)) (fun w hw => τ_inv w hw)
    (S1.isAdmissibleOpenLevel_combinedLevel hF h.placesHypothesis_definiteUnitary (h.admissible_parahoricLevel hF hm k subset_rfl) hB) (Finset.mem_union_left _ hw₀) hf
  have e1 : S1.CombinedLevel Q (BlockParahoricSubgroup β) b' w₀ = Par w₀ (bl β w₀) := by simp only [S1.CombinedLevel, if_pos hw₀]; rfl
  have e2 : S1.ec Q (fun w g => (ηk β χ E k w g : Ql l)) b' χ' w₀ = chB w₀ (bl β w₀) (χk χ k w₀) := by
    funext g
    simp only [S1.ec, if_pos hw₀]
    exact ηk_val (hm w₀ hw₀) k g
  rwa [e1, e2] at this

theorem parahoricFixed_of_isotypic (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} (y : 𝒟.X) (hgy : 𝒟.gd y)
    {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l} (hfV : f ∈ 𝒟.V y) (hf0 : f ≠ 0) {w₀ : Pl K} (hw₀ : w₀ ∈ Q)
    (hf : f ∈ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χk χ true w₀)))
    {P : Ideal Zb} (hP : P ∈ Y.T) (hov : Ov w₀ P) : PolarisedDeformation.HasParahoricFixedVector (𝒟.π y) P (Y.n P) := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  have hg := (hG K a (𝒟.π y) w₀ ha).1
  obtain ⟨n, φ, v, -, hv, hs⟩ := S1.par_vec hF ι ((𝒟.π y).loc w₀) hg (𝒢.D.tr w₀ (Ql l) _) (𝒟.V y)
    (loc_tr 𝒢 𝒟 y hgy (h.gdQ hw₀)) (bl β w₀) (χk χ true w₀) (h.isTameChar_switched true w₀) ⟨hfV, hf⟩
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc
    exact hf0 (by rw [hs]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  obtain ⟨hr, hsz, -⟩ := h.blk w₀ P hP hov
  refine ⟨hov.1, β w₀, hr, hsz, ?_⟩
  rw [S1.place_eq_of_over hov hov.1, UnitaryFormTowers.parahoric_blocks_eq]
  refine ⟨v i0, hi0, fun g hg' => ?_⟩
  have := S1.mem_Iso.1 (hv i0) g hg'
  rw [this]
  simp [chB, χk]

theorem char_reciprocity_generator_eq_eigenvalue {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) (hr : (β w₀).r = Y.s P₀) (i : Fin a) :
    χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ (rc w₀ P₀ (Y.τ P₀)) = Y.c P₀ (blockIndexCast (β w₀) hr i) :=
  (h.blk w₀ P₀ h₀ hov).2.2 (blockIndexCast (β w₀) hr i) (bl_lt_rank β w₀ i)

theorem dist {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) (i j : Fin a)
    (hne : bl β w₀ i ≠ bl β w₀ j) : ∃ y, Valued.v y = 1 ∧
      χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ y ≠ χ w₀ ⟨bl β w₀ j, bl_lt_rank β w₀ j⟩ y := by
  have hr := (h.blk w₀ P₀ h₀ hov).1
  refine ⟨rc w₀ P₀ (Y.τ P₀), (TameTaylorWilesSystems.T.rc K w₀ P₀ hov).1 _ (h.ok.gen P₀ h₀).1, fun e => hne ?_⟩
  rw [h.char_reciprocity_generator_eq_eigenvalue h₀ hov hr, h.char_reciprocity_generator_eq_eigenvalue h₀ hov hr] at e
  have := h.ok.inj P₀ h₀ e
  show ((β w₀).blk i : ℕ) = ((β w₀).blk j : ℕ)
  rw [← blockIndexCast_val (β w₀) hr i, ← blockIndexCast_val (β w₀) hr j, this]

theorem eig (hAO : AutomorphyLifting.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter)
    {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) :
    ∃ (ϖ : (Fv w₀)ˣ) (f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l) (u : ℕ → Ql l), Unif ϖ ∧
      f ∈ 𝒟.V y ⊓ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a)
        (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) ∧ f ≠ 0 ∧
      (∀ j ≤ a, u j ≠ 0 ∧ hkR (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a) (IwahoriSubgroup₃ w₀ a)
          (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) ∧
      𝒟.V y ⊓ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χ w₀)) ≠ ⊥ ∧
      (Irr (Gal K) (red (𝒟.r y)) → ∃ c, PSg w₀ P₀ (𝒟.r y) ϖ (fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) c) := by
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w₀
  obtain ⟨f, hfV, hf0, hfI, u, hu, hps⟩ := h.core hAO hF hFm hH1 hBlk hfE hρE hidx hm h₀ hw₀ hov (h.hq₀ h₀ hov) y hB hy hϖ
  obtain ⟨f₀, hf₀, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
  have := h.mem_parahoric_isotypic_of_mem_levelForms hF hm false hB (Submodule.mem_inf.1 hf₀).2 hw₀
  have hpar : 𝒟.V y ⊓ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χ w₀)) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨f₀, ⟨(Submodule.mem_inf.1 hf₀).1, this⟩, hf₀0⟩
  exact ⟨ϖ, f, u, hϖ, ⟨hfV, hfI⟩, hf0, hu, hpar, fun h1 => hps h1 (h.dist h₀ hov) hpar⟩

theorem type_false (hAO : AutomorphyLifting.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx)
    (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) {σ : Rep a (Ol l)}
    (hI : Irr (Gal K) (red (𝒟.r y)))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (𝒟.r y))) : TameTaylorWilesSystems.JordanTypeEquations (Y.n P₀) (Y.c P₀) (gen σ (Y.τ P₀)).val := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  obtain ⟨ϖ, f, u, hϖ, hfI, hf0, hu, hpar, hps⟩ := h.eig hAO hF hFm hH1 hBlk hfE hρE hidx hm h₀ hw₀ hov y hB hy
  obtain ⟨c, X, hX, -⟩ := hps hI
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
    exact h.char_reciprocity_generator_eq_eigenvalue h₀ hov hr i
  exact e2

theorem principalSeries_characters_false (hAO : AutomorphyLifting.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) (hgy : 𝒟.gd y) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) :
    ∃ ξ : Fin (Y.s P₀) → G → ℂ, (∀ j, ξ j (Y.τ P₀) = ι (Y.c P₀ j) ∧
      ∀ g ∈ Ine P₀ ⊓ Gal K, ∃ i : ℕ, ξ j g ^ l ^ i = 1) ∧
      PolarisedDeformation.IsUnlinkedPrincipalSeries (𝒟.π y) P₀ (∑ j, Y.n P₀ j • ({ξ j} : Multiset (G → ℂ))) := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  obtain ⟨ϖ, f, u, hϖ, hfI, hf0, hu, hpar, -⟩ := h.eig hAO hF hFm hH1 hBlk hfE hρE hidx hm h₀ hw₀ hov y hB hy
  obtain ⟨hr, hsz, hc⟩ := h.blk w₀ P₀ h₀ hov
  let ξ : Fin (Y.s P₀) → G → ℂ := fun j g => ι (χ w₀ ⟨j, blk_lt' (β w₀) hr j⟩ (rc w₀ P₀ g))
  refine ⟨ξ, fun j => ⟨?_, fun g _ => ?_⟩, ?_⟩
  · exact congrArg ι (hc j _)
  · obtain ⟨N, hN⟩ := h.pw w₀ ⟨j, blk_lt' (β w₀) hr j⟩ (rc w₀ P₀ g)
    exact ⟨N, by simp only [ξ]; rw [← map_pow, hN, map_one]⟩
  · exact principalSeries_of_iwahori_eigenvector hF hU hJ hPs hSg hG ι ha (𝒟.π y) (𝒟.mem y hgy).conjSelfDual₂.1 w₀ P₀ hov
      (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (𝒟.V y) (loc_tr 𝒢 𝒟 y hgy (h.gdQ hw₀)) ϖ (bl β w₀) (bl_lt_rank β w₀) (χ w₀) u hϖ
      (blockIndex_monotone₂ β w₀) (h.tame w₀) (h.dist h₀ hov) hpar f hfI hf0 hu (blockIndexCast (β w₀) hr) ξ (fun i g _ => rfl) (Y.n P₀)
      (size_eq_card_filter_blockIndexCast (β w₀) hr hsz)

end P2

end
end IharaSystemOccurrence
end AutomorphyLifting
