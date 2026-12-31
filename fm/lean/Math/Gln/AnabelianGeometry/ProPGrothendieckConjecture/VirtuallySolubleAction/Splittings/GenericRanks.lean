import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.InverseCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.BoundedSections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Filter
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem i3_gen : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∃ f : ℕ, ∀ U : Subgroup Q, IsOpen (U : Set Q) → HasFreeFiniteRankHomology p U ∧ ∃ r : Fa p U → ℕ, (∀ M n, HoldsOffThinSet (fun ψ => finrank ℂ_[p] (M ψ) = n) → r M = n) ∧ r (sat TwistedCoboundaries) = 1 ∧
    ∀ M, sat M = M → sat TwistedCoboundaries ≤ M ∧ (∀ M', sat M' = M' → M ≤ M' → r M' ≤ r M → M = M') ∧ (r M ≤ 1 → M = sat TwistedCoboundaries) ∧ (M ≠ sat ContinuousTwistedCocycles → r M < f * U.index + 1) ∧ r ContinuousTwistedCocycles = f * U.index + 1 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5
  refine ⟨2 * (g - 1), fun U o => ?_⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  have fv := fv_holds₂ (ub_of_uv h2 u)
  obtain ⟨ψ, gp⟩ := exists_general_point_univ fv
  obtain ⟨n, fd⟩ := h3_fd fv
  have := (fd ψ).1
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) M o fun _ _ => rfl
  have bl : ∀ {M : Fa p U}, sat M = M → ∀ χ, TwistedCoboundaries χ ≤ M χ := fun r χ => r ▸ le_sup_left
  have zl : ∀ {M : Fa p U}, sat M = M → M ψ ≤ ContinuousTwistedCocycles ψ := fun r => r ▸ h3_sz gp.2.1
  have le : ∀ {M M' : Fa p U}, sat M = M → sat M' = M' → M ψ ≤ M' ψ → M ≤ M' := fun r r' => ((ks _ fun χ _ => bl r χ).2.2.2 _ r r').1 ψ gp
  have b1 := finrank_coboundaries_of_ne_one (gp.2.2 _ (th_ne u.2.1))
  have z1 := gp.2.2 _ (th_rk h1 h2 h3 u)
  have sb := (ks TwistedCoboundaries fun _ _ => le_rfl).1
  have sz := (ks ContinuousTwistedCocycles fun χ c => le_sup_left.trans (h3_sz (M := TwistedCoboundaries) c)).1
  refine ⟨fv, fun M => finrank ℂ_[p] (M ψ), fun M n t => gp.2.2 _ t, by beta_reduce; rw [gp.2.2 _ ((ks TwistedCoboundaries fun _ _ => le_rfl).2.2.1 ⊥ bot_le fun Ψ => by
    rw [Submodule.bot_coe, Set.image_singleton, show vl Ψ ∘ (0 : U → Br p U) = 0 from funext fun _ => map_zero _, Submodule.span_zero_singleton, sup_bot_eq]), b1], fun M r => ?_⟩
  have := Submodule.finiteDimensional_of_le (zl r)
  have l0 : sat TwistedCoboundaries ≤ M := (i1_sat fun χ _ _ o => bl r χ o).trans r.le
  refine ⟨l0, fun M' r' l k => ?_, fun k => (le r sb ((Submodule.eq_of_le_of_finrank_le (bl r ψ) (k.trans b1.ge)).ge.trans le_sup_left)).antisymm l0, fun n => lt_of_not_ge fun k => n ?_, z1⟩
  · have := Submodule.finiteDimensional_of_le (zl r')
    exact l.antisymm (le r' r (Submodule.eq_of_le_of_finrank_le (l ψ) k).ge)
  · exact (r.ge.trans (i1_sat fun _ _ o _ => o)).antisymm (le sz r ((h3_sz gp.2.1).trans (Submodule.eq_of_le_of_finrank_le (zl r) (z1.le.trans k)).ge))
theorem i3_main (i1 : I1) (i4 : I4) : I3 := by
  classical
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 h10 H
  replace i1 := i1 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10
  replace i4 := i4 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 h10
  obtain ⟨f, gn⟩ := i3_gen p Q g a b G₀ h1 h2 h3 h4 h5
  choose fv r r1 r2 r3 using gn
  generalize κ.range = G at *
  let T (O : Subgroup Q) (m : ℕ) (M : ∀ U : Subgroup Q, Fa p U) : Prop := IsSpecialisingIdealTower G U₀ O M ∧ ∀ U ≤ U₀, O ≤ U → HoldsOffThinSet fun ψ => finrank ℂ_[p] (M U ψ) = m * U.relIndex U₀ + 1
  have tw {O O' M} (l : O' ≤ O) (t : IsSpecialisingIdealTower (p := p) G U₀ O' M) : IsSpecialisingIdealTower G U₀ O M := fun U u k => ⟨(t U u (l.trans k)).1, (t U u (l.trans k)).2.1, fun U' h k' => (t U u (l.trans k)).2.2 U' h (l.trans k')⟩
  have mo {O O' m M} (l : O' ≤ O) (t : T O' m M) : T O m M := ⟨tw l t.1, fun U u k => t.2 U u (l.trans k)⟩
  have rt {O m M} (l : O ≤ U₀) (c : IsOpenCharacteristicSubgroup O) (t : T O m M) : r O c.1 (M O) = m * O.relIndex U₀ + 1 := r1 O c.1 _ _ (t.2 O l le_rfl)
  have ex O (l : O ≤ U₀) (c : IsOpenCharacteristicSubgroup O) (I : Fa p O) (i : IsIdealFamily G I) (n : I ≠ sat TwistedCoboundaries) (s : ∀ k : O →* O, ⇑k ∈ rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ I ψ, c ∘ k ∈ I (ψ.comp k)) : ∃ m ≠ 0, ∃ M, T O m M ∧ M O = I := by
    obtain ⟨M, e, t⟩ := (i4 O l c).1 I i s
    obtain ⟨m, k⟩ := ((i4 O l c).2 M M t).2
    exact ⟨m, fun z => n ((r3 O c.1 I i.1.1).2.2.1 (by rw [← e, rt l c ⟨t, k⟩, z, zero_mul])), M, ⟨t, k⟩, e⟩
  let μ (O : Subgroup Q) : ℕ := sInf {m | m ≠ 0 ∧ ∃ M, T O m M}
  have μ1 O (l : O ≤ U₀) (c : IsOpenCharacteristicSubgroup O) : (μ O ≠ 0 ∧ ∃ M, T O (μ O) M) ∧ μ O < f * U₀.index := by
    obtain ⟨I, i, n, n', s⟩ := H O l c
    obtain ⟨m, z, M, t, rfl⟩ := ex O l c I i n s
    have k : m ∈ {m | m ≠ 0 ∧ ∃ M, T O m M} := ⟨z, M, t⟩
    refine ⟨Nat.sInf_mem ⟨m, k⟩, (Nat.sInf_le k).trans_lt ?_⟩
    have := (r3 O c.1 _ i.1.1).2.2.2.1 n'
    rw [rt l c t, ← Subgroup.relIndex_mul_index l, mul_left_comm, mul_comm m] at this
    exact lt_of_mul_lt_mul_left (Nat.lt_of_succ_lt_succ this) (Nat.zero_le _)
  obtain ⟨O₀, ⟨l₀, c₀⟩, mx⟩ : ∃ O, (O ≤ U₀ ∧ IsOpenCharacteristicSubgroup O) ∧ ∀ O', O' ≤ U₀ ∧ IsOpenCharacteristicSubgroup O' → μ O' ≤ μ O := by
    have bd : BddAbove (μ '' {O | O ≤ U₀ ∧ IsOpenCharacteristicSubgroup O}) := ⟨_, by rintro _ ⟨O, k, rfl⟩; exact (μ1 O k.1 k.2).2.le⟩
    obtain ⟨O, k, e⟩ := Nat.sSup_mem (s := μ '' {O | O ≤ U₀ ∧ IsOpenCharacteristicSubgroup O}) ⟨_, U₀, ⟨le_rfl, h9⟩, rfl⟩ bd
    exact ⟨O, k, fun O' k' => e ▸ le_csSup bd ⟨O', k', rfl⟩⟩
  have μ2 O (l : O ≤ O₀) (c : IsOpenCharacteristicSubgroup O) : μ O = μ O₀ := (mx O ⟨l.trans l₀, c⟩).antisymm (Nat.sInf_le ((μ1 O (l.trans l₀) c).1.imp_right fun ⟨M, t⟩ => ⟨M, mo l t⟩))
  obtain ⟨⟨m0, -⟩, mf⟩ := μ1 O₀ l₀ c₀
  have fin O (l : O ≤ O₀) (c : IsOpenCharacteristicSubgroup O) : {I | ∃ M, T O (μ O₀) M ∧ M O = I}.Finite := by
    have l' := l.trans l₀
    refine ((i1 O l' c.1).2.biUnion (t := fun J => {I | (∃ M, T O (μ O₀) M ∧ M O = I) ∧ J ≤ I}) fun J j => Set.Subsingleton.finite ?_).subset ?_
    · rintro _ ⟨⟨M, t, rfl⟩, k⟩ _ ⟨⟨M', t', rfl⟩, k'⟩
      obtain ⟨i, s, -⟩ := t.1 O l' le_rfl
      obtain ⟨i', s', -⟩ := t'.1 O l' le_rfl
      have iK := ((i1 O l' c.1).1 _ _ i i').2.2
      have jK : J ≤ sat (M O ⊓ M' O) := j.1.1.1.1.ge.trans (i1_sat fun ψ _ _ o => ⟨k ψ o, k' ψ o⟩)
      obtain ⟨m, z, N, t'', e⟩ := ex O l' c _ iK (fun e => j.1.2 ((e ▸ jK).antisymm (r3 O c.1 J j.1.1.1.1).1)) (by
        rintro k ⟨_, ⟨q, mq, rfl⟩, e⟩ ψ _
        have nm : O.Normal := ⟨fun y m q => c.2 (MulAut.conj q) (IsTopologicalGroup.continuous_conj q) y m⟩
        have cc (q : Q) : Continuous (MulAut.conjNormal (H := O) q) := ((IsTopologicalGroup.continuous_conj q).comp continuous_subtype_val).subtype_mk _
        obtain rfl : k = (MulAut.conjNormal q : O ≃* O) := MonoidHom.ext fun y => Subtype.ext (e y)
        exact h3_sat (M := M O ⊓ M' O) (M' := M O ⊓ M' O) (fv O c.1) _ (cc q) (by simpa using cc q⁻¹) (Th_of_forall_continuous fun χ d c o => ⟨s _ ⟨_, ⟨q, mq, rfl⟩, e⟩ χ d c o.1, s' _ ⟨_, ⟨q, mq, rfl⟩, e⟩ χ d c o.2⟩) ψ)
      have ml : μ O₀ * O.relIndex U₀ + 1 ≤ r O c.1 (sat (M O ⊓ M' O)) := by
        rw [← e, rt l' c t'', ← μ2 O l c]
        exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.sInf_le ⟨z, N, t''⟩))
      exact ((r3 O c.1 _ iK.1.1).2.1 _ i.1.1 ((i1_sat (M := M O ⊓ M' O) fun _ _ _ o => o.1).trans i.1.1.le) ((rt l' c t).le.trans ml)).symm.trans
        ((r3 O c.1 _ iK.1.1).2.1 _ i'.1.1 ((i1_sat (M := M O ⊓ M' O) fun _ _ _ o => o.2).trans i'.1.1.le) ((rt l' c t').le.trans ml))
    · rintro _ ⟨M, t, rfl⟩
      obtain ⟨J, ⟨j, k⟩, mn⟩ := (measure (r O c.1)).wf.has_min {J | (IsIdealFamily G J ∧ J ≠ sat TwistedCoboundaries) ∧ J ≤ M O} ⟨_, ⟨(t.1 O l' le_rfl).1, fun e => by
        have := rt l' c t
        rw [e, r2] at this
        exact mul_ne_zero m0 (relIndex_ne_zero_of_isOpen₃ (U := U₀) c.1) (by omega)⟩, le_rfl⟩
      exact Set.mem_biUnion ⟨j, fun J' j' l => ((r3 O c.1 J' j'.1.1.1).2.1 J j.1.1.1 l (le_of_not_gt (mn J' ⟨j', l.trans k⟩))).ge⟩ ⟨⟨M, t, rfl⟩, k⟩
  let ι := {O : Subgroup Q // O ≤ O₀ ∧ IsOpenCharacteristicSubgroup O}
  have : Nonempty ι := ⟨⟨O₀, le_rfl, c₀⟩⟩
  have : IsCodirectedOrder ι := ⟨fun x y => ⟨⟨x.1 ⊓ y.1, inf_le_left.trans x.2.1, cr_inf₂ x.2.2 y.2.2⟩, (inf_le_left : x.1 ⊓ y.1 ≤ _), (inf_le_right : x.1 ⊓ y.1 ≤ _)⟩⟩
  let 𝓤 := Ultrafilter.of (atBot : Filter ι)
  have ev (x : ι) : ∀ᶠ y : ι in 𝓤, y.1 ≤ x.1 := Ultrafilter.of_le _ (eventually_le_atBot x)
  choose M hM using fun x : ι => μ2 x.1 x.2.1 x.2.2 ▸ (μ1 x.1 (x.2.1.trans l₀) x.2.2).1.2
  have lim (U : Subgroup Q) : ∃ L, U ≤ U₀ → IsOpen (U : Set Q) → ∀ᶠ y : ι in 𝓤, y.1 ≤ U ∧ M y U = L := by
    by_cases o : U ≤ U₀ ∧ IsOpen (U : Set Q)
    swap
    · exact ⟨⊥, fun a b => (o ⟨a, b⟩).elim⟩
    obtain ⟨N, n1, n2⟩ := exists_cr_le_of_sf h2 h3 o.2
    let x : ι := ⟨O₀ ⊓ N, inf_le_left, cr_inf₂ c₀ n2⟩
    have xU : x.1 ≤ U := inf_le_right.trans n1
    obtain ⟨I, -, e⟩ := Ultrafilter.eq_pure_of_finite_mem (f := 𝓤.map fun y => M y x.1) (fin x.1 x.2.1 x.2.2) ((ev x).mono fun y l => ⟨_, mo l (hM y), rfl⟩)
    have k : ∀ᶠ y : ι in 𝓤, y.1 ≤ x.1 ∧ M y x.1 = I := (ev x).and (show {I} ∈ 𝓤.map fun y => M y x.1 from e ▸ Ultrafilter.mem_pure.2 rfl)
    obtain ⟨z, z1, z2⟩ := k.exists
    exact ⟨M z U, fun _ _ => k.mono fun y t => ⟨t.1.trans xU, ((i4 x.1 (x.2.1.trans l₀) x.2.2).2 _ _ (tw t.1 (hM y).1)).1 (tw z1 (hM z).1) (t.2.trans z2.symm) U o.1 xU⟩⟩
  choose L hL using lim
  refine ⟨U₀, le_rfl, L, μ O₀, h9, ⟨⟨fun U u o => ?_, fun U u o => ⟨?_, fun O h => ?_⟩⟩, fun U u o => ?_⟩, m0, fun t => ?_⟩
  · obtain ⟨y, l, e⟩ := (hL U u o).exists
    exact e ▸ ((hM y).1 U u l).2.1
  · obtain ⟨y, l, e⟩ := (hL U u o).exists
    exact e ▸ ((hM y).1 U u l).1.1
  · obtain ⟨y, ⟨l, e⟩, l', e'⟩ := ((hL U u o).and (hL O (h.2.1.trans u) h.1)).exists
    rw [← e, ← e']
    exact holdsOffThinSubset_mono (((hM y).1 U u l).2.2 O h l') fun ψ _ _ k => le_sup_right.trans (k _ rfl).1.le
  · obtain ⟨y, l, e⟩ := (hL U u o).exists
    exact e ▸ (hM y).2 U u l
  · obtain ⟨y, l, e⟩ := (hL U₀ le_rfl h9.1).exists
    have := h3_dom (fv U₀ h9.1)
    have := (r1 U₀ h9.1 ContinuousTwistedCocycles _ (holdsOffThinSubset_mono (Th_and_of_isDomain t (e ▸ (hM y).2 U₀ le_rfl l)) fun ψ _ _ k => k.1 ▸ k.2)).symm.trans (r3 U₀ h9.1 _ ((hM y).1 U₀ le_rfl l).1.1.1).2.2.2.2
    rw [Subgroup.relIndex_self, mul_one] at this
    omega
theorem i3_of (_ : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ GenericSplittingDichotomy ∧ StableFamilyInclusion) (i1 : I1) (i4 : I4) : I3 := i3_main i1 i4
end ProPGrothendieck.VirtuallySolubleAction
