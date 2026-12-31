import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Sphericity

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
namespace E
namespace SystemTransportLargePrime
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
open AutomorphyLifting.IharaSystemOccurrence (exists_iwahori_hecke_eigenvalues out_nil)
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {Y : PolarisedDeformation.TameTypeData l a}
  {T : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

structure P2 (ι : Ql l ≃+* ℂ) (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (Y : PolarisedDeformation.TameTypeData l a)
    (T : Finset (Ideal Zb)) (Q : Finset (Pl K)) (β : ∀ w : Pl K, SymplecticTransfer.Blocks a)
    (χ : ∀ w : Pl K, Fin a → Fv w → Ql l) : Prop where
  hk : Known K ι π' R'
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
variable (h : P2 ι π' R' Y T Q β χ)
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

theorem mem_U_of_over_same_place {w : Pl K} {P₁ P : Ideal Zb} (hw : P₁ ∈ Y.T) (hov : Ov w P₁) (hov' : Ov w P) : P ∈ Y.U K :=
  fun o => o P₁ hw (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov hov'))

theorem placesHypothesis_everyRank : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho => by
  obtain ⟨h1, h2⟩ := (h.cov P hP).1 ho
  refine ⟨out_nil _ _, h2, fun w hw hov => ?_⟩
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h1 (h.mem_U_of_over_same_place hP₁ hov₁ hov)

theorem place_hypotheses_erase_everyRank {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) :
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
    obtain ⟨h1, h2, h3⟩ := h.placesHypothesis_everyRank P hP ho'
    exact ⟨h1, h2, fun w hw => h3 w (Finset.mem_of_mem_erase hw)⟩

theorem gd1 {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) :
    Gd (PolarisedDeformation.kp K) (T.erase P₀) w₀ := fun P'' h' => by
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver hov h'
  refine ⟨fun P' hP' s => ?_, UnitaryFormTowers.spl_conj (h.ok.dv.spl P₀ (inU h₀)) hg⟩
  have s1 : Same (PolarisedDeformation.kp K) P₀ P' := UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) ⟨g, hg, rfl⟩) (UnitaryFormTowers.same_symm s)
  obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hP'
  exact hne (h.Trp.2 P₀ (h.sub h₀) P' hT s1).symm

theorem isTameChar_chiK (k : Bool) (w : Pl K) (j : Fin a) : IsTameChar w (χk χ k w j) := by
  cases k
  · exact h.tame w j
  · exact UnitaryFormTowers.isTameChar_one

theorem admJ_parahoric_of_subset (hF : TameTaylorWilesSystems.T.FinIdx) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (k : Bool) {Q₂ : Finset (Pl K)}
    (hQ₂ : Q₂ ⊆ Q) : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q₂ (BlockParahoricSubgroup β) (fun w g => (ηk β χ E k w g : Ql l)) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' hne => h.apQ (hQ₂ hw) (hQ₂ hw') hne⟩
  have e : (fun g => (ηk β χ E k w g : Ql l)) = chB w (bl β w) (χk χ k w) :=
    funext fun g => ηk_val (hm w (hQ₂ hw)) k g
  obtain ⟨c1, cm, -⟩ := (hF K w a (bl β w) (bl β w) 1).2.2 (Ql l) a (χk χ k w) (h.isTameChar_chiK k w)
  obtain ⟨k1, k2⟩ := S1.principalCongruence_le_parahoric_and_char_eq_one hF (bl β w) (χk χ k w) (h.isTameChar_chiK k w)
  refine ⟨h.gdQ (hQ₂ hw), S1.parahoric_le_maximalCompact_of_finiteIndex hF _, ?_, fun x hx y hy => ?_, 1, k1, fun x hx => ?_⟩
  · exact (congrFun e 1).trans c1
  · exact (congrFun e (x * y)).trans ((cm x hx y hy).trans (by rw [← congrFun e x, ← congrFun e y]))
  · exact (congrFun e x).trans (k2 x hx)

theorem principalCongruenceSubgroupGL_le_JP (hF : TameTaylorWilesSystems.T.FinIdx) (w : Pl K) : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) 1 ≤ BlockParahoricSubgroup β w :=
  S1.principalCongruenceGL_one_le.trans (S1.principalCongruence_le_parahoric_and_char_eq_one hF (bl β w) (χk χ false w) (h.isTameChar_chiK false w)).1

theorem core (hAO : AutomorphyLifting.E.T.AutOf0) (hF : TameTaylorWilesSystems.T.FinIdx) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter)
    {𝒢 : DefiniteUnitaryGroupDatum l a K ∅} {𝒟 : UD0 𝒢 ι 0} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (hq : (Ideal.absNorm w₀.asIdeal : kl l) = 1) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) {ϖ : (Fv w₀)ˣ} (hϖ : Unif ϖ) :
    ∃ f ∈ 𝒟.V y, f ≠ 0 ∧ f ∈ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a)
        (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) ∧
      ∃ u : ℕ → Ql l, (∀ j ≤ a, u j ≠ 0 ∧
        hkR (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a) (IwahoriSubgroup₃ w₀ a)
          (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) ∧
        (Irr (Gal K) (red (𝒟.r y)) → (∀ i j, bl β w₀ i ≠ bl β w₀ j → ∃ y, Valued.v y = 1 ∧
          χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ y ≠ χ w₀ ⟨bl β w₀ j, bl_lt_rank β w₀ j⟩ y) →
          𝒟.V y ⊓ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χ w₀)) ≠ ⊥ →
          ∃ c, PSg w₀ P₀ (𝒟.r y) ϖ (fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) c) := by
  set T₁ := T.erase P₀ with hT₁
  set Q₁ := Q.erase w₀ with hQ₁
  have hQ₁Q : Q₁ ⊆ Q := Finset.erase_subset _ _
  have hHT1 := h.place_hypotheses_erase_everyRank h₀ hov
  have hT₁m : ∀ P ∈ T₁, P.IsMaximal := fun P hP => h.Trp.1 P (Finset.mem_of_mem_erase hP)
  have hQgd : ∀ w ∈ Q₁, Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => h.gdQ (hQ₁Q hw)
  have hsm := small_par 𝒢 E Q₁ hQgd (BlockParahoricSubgroup β) (fun w _ => h.principalCongruenceSubgroupGL_le_JP hF w) hidx
  obtain ⟨D₁, hDi, hDp, hη⟩ := hAO l a K ι T₁ 𝒢 𝒟 Q₁ (BlockParahoricSubgroup β) E h.hk.one h.hk.bf.fd
    (fun P hP ho => (hHT1 P hP ho).2) hT₁m hfE hρE hsm hQgd
  set η := ηk β χ E false with hηdef
  have hadm := h.admJ_parahoric_of_subset hF hm false hQ₁Q
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hadm
  let A : SphericityModuleDataEveryRank 𝒢 𝒟 Q₁ (BlockParahoricSubgroup β) D₁ η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩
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
  have hocc : A.𝒜.OccursAtLevel (insert w₀ Q') b₁ χ₁ x₁ := (sphericity_occ_iff_inf_SJ_ne_bot hHT1 hDp A hB₁ x₁).2 (by
    rw [hex, e1, e2, e3]; exact hy)
  have hbb : ∀ i, b₁ w₀ i < a := fun i => by rw [hb₁]; exact bl_lt_rank β w₀ i
  obtain ⟨f, hfV, hf0, hfI, u, hu⟩ := exists_iwahori_hecke_eigenvalues D₁ hFm hH1 hBlk A.𝒜 hB₁ (Finset.mem_insert_self w₀ Q') hbb
    (fun j y _ => by rw [hχ₁]; exact h.near w₀ j y) hq hϖ x₁ hocc
  simp only [hb₁, hχ₁] at hfI hu
  have ht := tr_eq D₁ 𝒢.D (funext fun w => congrFun hDi w) w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)
  have hV := A.hV x₁
  have hr := A.hr x₁
  rw [hex] at hV hr
  have hps := fun h1 h2 h3 => A.𝒜.ps x₁ w₀ P₀ ϖ (bl β w₀) (bl_lt_rank β w₀) (χ w₀) u h1 hgd₁ hov hϖ (blockIndex_monotone₂ β w₀)
    (h.tame w₀) h2 h3 f ⟨hfV, hfI⟩ hf0 hu
  rw [ht] at hfI
  simp only [ht] at hu
  refine ⟨f, hV ▸ hfV, hf0, hfI, u, hu, fun h1 h2 h3 => ?_⟩
  rw [← hr] at h1 ⊢
  rw [← hV, ← ht] at h3
  exact ⟨_, hps h1 h2 h3⟩

end P2

end
end SystemTransportLargePrime
end E
end AutomorphyLifting
