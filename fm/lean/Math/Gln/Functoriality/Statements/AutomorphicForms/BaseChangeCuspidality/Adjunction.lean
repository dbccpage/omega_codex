import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace BaseChangeInductionAdjunction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem automorphic_induction_of_cuspidal (k : CuspidalityInputs) (h : C1 F K) (b : Fam K) (hb : IsCuspidalFamily b) : Aut (automorphicInductionSatake F b) := by
  obtain ⟨f, hf⟩ := hb
  obtain ⟨S, -, hU, hS, -⟩ := h f
  refine ⟨S, hU, ?_⟩
  have l1 := k.l1 F K
  filter_upwards [l1.down (fun w => Sat w f.φ (b w)) hf, l1.unr] with v h1 h2
  exact hS v b fun w hw => ⟨h2 w hw, h1 w hw⟩

theorem automorphic_induction_of_automorphic (k : CuspidalityInputs) (h : C1 F K) (b : Fam K) (hb : Aut b) : Aut (automorphicInductionSatake F b) := by
  have dK := k.dec K
  have dF := k.dec F
  have l1 := k.l1 F K
  obtain ⟨l, hl, hi⟩ := dK.list b hb
  refine dF.isoA _ _ (l1.aiI _ _ ((k.l0 K).symm _ _ hi)) ?_
  clear hi
  induction l with
  | nil => rw [List.sum_nil, l1.inductionSatake_zero]; exact dF.zero
  | cons e l ih =>
    rw [List.sum_cons, l1.aiAdd]
    exact dF.add _ _ (automorphic_induction_of_cuspidal k h e (hl e (by simp))) (ih fun x hx => hl x (by simp [hx]))

theorem automorphic_baseChange_of_cuspidal (k : CuspidalityInputs) (h : BaseChangeExists F K) (a : Fam F) (ha : IsCuspidalFamily a) : Aut (bc K a) := by
  obtain ⟨f, hf⟩ := ha
  obtain ⟨S, -, hU, hS, -⟩ := h f
  refine ⟨S, hU, ?_⟩
  have l1 := k.l1 F K
  filter_upwards [l1.up (fun v => Sat v f.φ (a v)) hf] with w h1
  exact hS w _ h1

theorem automorphic_baseChange (k : CuspidalityInputs) (h : BaseChangeExists F K) (a : Fam F) (ha : Aut a) : Aut (bc K a) := by
  have dK := k.dec K
  have dF := k.dec F
  have l1 := k.l1 F K
  obtain ⟨l, hl, hi⟩ := dF.list a ha
  refine dK.isoA _ _ (l1.bcI _ _ ((k.l0 F).symm _ _ hi)) ?_
  clear hi
  induction l with
  | nil => rw [List.sum_nil, l1.baseChangeSatake_zero]; exact dK.zero
  | cons e l ih =>
    rw [List.sum_cons, l1.bcAdd]
    exact dK.add _ _ (automorphic_baseChange_of_cuspidal k h e (hl e (by simp))) (ih fun x hx => hl x (by simp [hx]))

theorem conjCusp (k : CuspidalityInputs) (σ : Gal(K/F)) (b b' : Fam K) (h : IsGaloisConjugate σ b b') (hb : IsCuspidalFamily b) : IsCuspidalFamily b' := by
  obtain ⟨c, hc, hcc⟩ := k.conjugation₂ F K σ b hb
  exact (k.dec K).isoC _ _ (((k.l2 F K).uniq σ b c b' hcc).1 h) hc

theorem conjAut (k : CuspidalityInputs) (σ : Gal(K/F)) (b b' : Fam K) (h : IsGaloisConjugate σ b b') (hb : Aut b) : Aut b' := by
  have dK := k.dec K
  have l2 := k.l2 F K
  obtain ⟨l, hl, hi⟩ := dK.list b hb
  have key : ∃ c, IsGaloisConjugate σ l.sum c ∧ Aut c := by
    clear hi
    induction l with
    | nil => exact ⟨0, l2.zero σ, dK.zero⟩
    | cons e l ih =>
      obtain ⟨c, hc, hca⟩ := ih fun x hx => hl x (by simp [hx])
      obtain ⟨e', he, hec⟩ := k.conjugation₂ F K σ e (hl e (by simp))
      rw [List.sum_cons]
      exact ⟨e' + c, l2.add σ _ _ _ _ hec hc, dK.add _ _ (dK.ofCusp _ he) hca⟩
  obtain ⟨c, hc, hca⟩ := key
  have hbc : IsGaloisConjugate σ b c := l2.isoL σ _ _ _ ((k.l0 K).symm _ _ hi) hc
  exact dK.isoA _ _ ((l2.uniq σ b c b' hbc).1 h) hca

theorem automorphic_sum_and_iprod_sum (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (b : Fam K) (c : ι → Fam K) (hb : Aut b)
    (hc : ∀ i, Aut (c i)) : Aut (∑ i ∈ s, c i) ∧ homPoleOrder b (∑ i ∈ s, c i) = ∑ i ∈ s, homPoleOrder b (c i) := by
  have dK := k.dec K
  have pK := k.pr K
  induction s using Finset.induction_on with
  | empty => simpa using And.intro dK.zero (pK.zeroR b)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨dK.add _ _ (hc i) ih.1, by rw [pK.addR _ _ _ hb (hc i) ih.1, ih.2]⟩

theorem poleOrder_induction_eq (k : CuspidalityInputs) (x : Fam K) (m : ℕ) (h : Pole x m) : pord (automorphicInductionSatake F x) = m :=
  (k.poleOrderCalculus₂ F).2.2.2.2.1 _ _ (k.grp F K x m h)

theorem homPoleOrder_induction_left (k : CuspidalityInputs) (a : Fam F) (b : Fam K) (hb : Aut b) (ha : Aut (bc K a)) :
    homPoleOrder (automorphicInductionSatake F b) a = homPoleOrder b (bc K a) := by
  unfold homPoleOrder
  rw [(k.l1 F K).homL]
  exact poleOrder_induction_eq k _ _ ((k.pr K).pole _ _ hb ha)

theorem homPoleOrder_induction_right (k : CuspidalityInputs) (a : Fam F) (b : Fam K) (hb : Aut b) (ha : Aut (bc K a)) :
    homPoleOrder a (automorphicInductionSatake F b) = homPoleOrder (bc K a) b := by
  unfold homPoleOrder
  rw [(k.l1 F K).homR]
  exact poleOrder_induction_eq k _ _ ((k.pr K).pole _ _ ha hb)

theorem tensor_zeta_eq_induction_baseChange (k : CuspidalityInputs) (x : Fam F) : tensorSatake x (zeta F K) = automorphicInductionSatake F (bc K x) := by
  have l1 := k.l1 F K
  rw [(k.l0 F).comm, l1.zetaE, l1.proj, (k.l0 K).oneL]

theorem pole_tensorSatake_hom_zeta (k : CuspidalityInputs) (a a' : Fam F) (h : Aut (bc K a)) (h' : Aut (bc K a')) :
    Pole (tensorSatake (hom a a') (zeta F K)) (homPoleOrder (bc K a) (bc K a')) := by
  rw [tensor_zeta_eq_induction_baseChange k, (k.l1 F K).bcHom]
  exact k.grp F K _ _ ((k.pr K).pole _ _ h h')

theorem galois_homPoleOrder_induction_induction_eq_sum (k : CuspidalityInputs) (hG : IsGalois F K) (b d : Fam K) (c : Gal(K/F) → Fam K) (hb : Aut b) (hd : Aut d)
    (hc : ∀ σ, IsGaloisConjugate σ d (c σ)) : homPoleOrder (automorphicInductionSatake F b) (automorphicInductionSatake F d) = ∑ σ, homPoleOrder b (c σ) := by
  have hca : ∀ σ, Aut (c σ) := fun σ => conjAut k σ d _ (hc σ) hd
  have hm := (k.l2 F K).mackey hG d c hc
  obtain ⟨hs, hi⟩ := automorphic_sum_and_iprod_sum k Finset.univ b c hb hca
  have hA : Aut (bc K (automorphicInductionSatake F d)) := (k.dec K).isoA _ _ ((k.l0 K).symm _ _ hm) hs
  rw [homPoleOrder_induction_left k _ b hb hA, (k.pr K).iso _ _ _ _ ((k.l0 K).refl b) hm, hi]

theorem pole_twistSatakeFamily_zeta (k : CuspidalityInputs) (c : Pl F → ℂ) (h : Aut (bc K (sing c))) :
    Pole (tw c (zeta F K)) (if Iso (bc K (sing c)) triv then 1 else 0) := by
  have l0 := k.l0 K
  have l0F := k.l0 F
  have dK := k.dec K
  have hr : Rank (bc K (sing c)) 1 := (k.l1 F K).rank_baseChangeSatake _ _ (l0F.rankS c)
  obtain ⟨c', hc', hi⟩ := dK.rank1 _ h hr
  have hx : IsCuspidalFamily (bc K (sing c)) := dK.isoC _ _ (l0.symm _ _ hi) hc'
  have ht : IsCuspidalFamily (triv : Fam K) := (k.ops K).1
  have hp := (k.pr K).pole _ _ h (dK.ofCusp _ ht)
  rw [(k.pr K).cusp _ _ hx ht, l0.homE, l0.dual1, l0.comm, l0.oneL] at hp
  rw [l0F.twE, tensor_zeta_eq_induction_baseChange k]
  exact k.grp F K _ _ hp

end BaseChangeInductionAdjunction

theorem baseChange_induction_adjunction : CuspidalityInputs → AdjunctionInExtensions := fun k _ _ _ _ _ _ _ =>
  { ai := BaseChangeInductionAdjunction.automorphic_induction_of_automorphic k
    bc := BaseChangeInductionAdjunction.automorphic_baseChange k
    left := fun a b hb ha => ⟨BaseChangeInductionAdjunction.homPoleOrder_induction_left k a b hb ha, BaseChangeInductionAdjunction.homPoleOrder_induction_right k a b hb ha⟩
    norm := fun a a' h h' => BaseChangeInductionAdjunction.pole_tensorSatake_hom_zeta k a a' h h'
    conj := fun σ b b' h => ⟨BaseChangeInductionAdjunction.conjAut k σ b b' h, BaseChangeInductionAdjunction.conjCusp k σ b b' h⟩
    gal := fun hG b d c hb hd hc => BaseChangeInductionAdjunction.galois_homPoleOrder_induction_induction_eq_sum k hG b d c hb hd hc
    zeta1 := fun c _ h => BaseChangeInductionAdjunction.pole_twistSatakeFamily_zeta k c h }

end TransferCuspidality
