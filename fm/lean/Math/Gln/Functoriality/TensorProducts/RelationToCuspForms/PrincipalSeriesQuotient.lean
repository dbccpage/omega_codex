import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.ConeSections
open Matrix MeasureTheory Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FontaineMazurTheory.Z.PrincipalSeriesQuotient₂
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {n : ℕ} {p : Adj n} {e e' : Fin n → ℕ} {u u' : Fin n → ℂ} {M : Submodule ℂ (D.Fn n)} {D : Set (Adj n)} {κ : Adj n → ℕ}
theorem maps_of_insert_swap (se : Sw p e e') (su : Sw p u u') (g : Good e u (insert p D) κ) (g' : Good e' u' D κ) (cm : ∀ q ∈ D, RotationsCommute q p)
    (H : Maps (MonoidHom.id _) (PD e u (insert p D) κ) M) : Maps (MonoidHom.id _) (PD e' u' D κ) M := by
  obtain ⟨T, hT, f, hf, f0⟩ := H
  obtain ⟨s, o⟩ := g p (.inl rfl)
  have s' : u' p.a - u' p.b = -κ p := by rw [su.neg, s]
  have ε : e p.b + e' p.b = e p.a + e p.b := by rw [se.b, add_comm]
  have dn : ∀ j, DD (u' p.a - u' p.b) j ≠ 0 := fun j => stepTwoProduct_ne_zero (ε := j) (fun j _ => asc_ne s' j) _ ⟨_, rfl⟩
  let d (j : ℕ) : ℂ := if j ≤ κ p then 0 else (DD (u' p.a - u' p.b) j)⁻¹
  have hd (m : ℤ) (h : Even (m + (e p.a + e p.b : ℕ))) := cc_d1 (d := d) (s := u p.a - u p.b) h fun j q => by
    simp only [d]
    split_ifs with a b b
    · simp
    · omega
    · have : κ p = j + 1 := by grind
      simp [s, this]
    · have r := asc_rel s' (j := j) (by omega)
      have n1 := dn j
      have n2 := dn (j + 2)
      rw [s'] at r
      rw [s]
      rw [s'] at n1 n2 ⊢
      field_simp
      linear_combination -r
  obtain ⟨T', t, -, s2, -⟩ := move LocalHarmonicAnalysis.Lr.ext (se.sy d) su.su (P := PD e u (insert p D) κ) (P' := PD e' u' D κ) (fun _ a => a.1)
    (fun _ a => a.1) (isGK_PD g) (isGK_PD g')
    (fun f' a f b G => ⟨b, fun q x m y => x.elim (by
      rintro rfl k hk; rw [G m k hk]; simp [LocalHarmonicAnalysis.Lr.D.cc, d, show m.natAbs ≤ κ q by grind])
      fun x => gr_van LocalHarmonicAnalysis.Lr.ext (se.sy d) a.1 b G (cm q x) (a.2 q x m y)⟩)
    (fun f a f' b G => ⟨b, fun q x m y => gr_van LocalHarmonicAnalysis.Lr.ext (se.sy d).inv a.1 b G (cm q x) (a.2 q (.inr x) m y)⟩) hT
    fun f' _ h hh v => by
      rw [van_zero (p := p) hh.1 fun m => van_par hh.1 fun q => v m (.inl ?_) (.inl ?_), map_zero]
      · rw [su.neg, ε, hd m q]
      · rw [su.neg, ε, d2_d1, hd _ (by grind)]
  obtain ⟨f', a', b'⟩ := s2 f hf fun m z => van_par hf.1 fun q => hf.2 p (.inl rfl) m (by_contra fun w =>
    cc_ne q (by simp only [d]; rw [if_neg (by grind)]; exact inv_ne_zero (dn _)) (ε ▸ z))
  exact ⟨T', t, f', a', b' ▸ f0⟩
theorem maps_principalSeries_of_standard (D : Set (Adj n)) (fin : D.Finite) : ∀ (e : Fin n → ℕ) (u : Fin n → ℂ), Good e u D κ →
    (∀ p ∈ D, ∀ q ∈ D, p ≠ q → AdjacentPairsDisjoint p q) → Maps (MonoidHom.id _) (PD e u D κ) M → ∀ (e' : Fin n → ℕ) (u' : Fin n → ℂ),
    (∀ p ∈ D, e' p.a = e p.b ∧ e' p.b = e p.a ∧ u' p.a = u p.b ∧ u' p.b = u p.a) →
    (∀ c, (∀ p ∈ D, c ≠ p.a ∧ c ≠ p.b) → e' c = e c ∧ u' c = u c) → Maps (MonoidHom.id _) (PrincipalSeriesSubmodule₂ (ch e' u')) M := by
  induction D, fin using Set.Finite.induction_on with
  | empty =>
    rintro e u - - ⟨T, t, f, hf, f0⟩ e' u' - h
    obtain rfl : e' = e := funext fun c => (h c (by simp)).1
    obtain rfl : u' = u := funext fun c => (h c (by simp)).2
    exact ⟨T, fun f a => t f ⟨a, by simp⟩, f, hf.1, f0⟩
  | @insert p D np _ ih =>
    intro e u g dj H e' u' h1 h2
    have dq : ∀ q ∈ D, AdjacentPairsDisjoint q p := fun q a => dj q (.inr a) p (.inl rfl) fun z => np (z ▸ a)
    have sw : ∀ {α : Type} (v : Fin n → α), Sw p v (v ∘ Equiv.swap p.a p.b) := fun v =>
      ⟨fun c a b => by simp [Equiv.swap_apply_of_ne_of_ne a b], by simp, by simp⟩
    have fx : ∀ q ∈ D, Equiv.swap p.a p.b q.a = q.a ∧ Equiv.swap p.a p.b q.b = q.b := fun q a =>
      ⟨Equiv.swap_apply_of_ne_of_ne (dq q a).1 (dq q a).2.1, Equiv.swap_apply_of_ne_of_ne (dq q a).2.2.1 (dq q a).2.2.2⟩
    have g' : Good (e ∘ Equiv.swap p.a p.b) (u ∘ Equiv.swap p.a p.b) D κ := fun q a => by
      simp only [Function.comp, fx q a]
      exact g q (.inr a)
    refine ih _ _ g' (fun a x b y => dj a (.inr x) b (.inr y)) (maps_of_insert_swap (sw e) (sw u) g g' (fun q a => (dq q a).cm) H) e' u'
      (fun q a => ?_) fun c hc => ?_
    · simp only [Function.comp, fx q a]
      exact h1 q (.inr a)
    · have hp := h1 p (.inl rfl)
      by_cases a : c = p.a
      · subst a; simp [hp.1, hp.2.2.1]
      by_cases b : c = p.b
      · subst b; simp [hp.2.1, hp.2.2.2]
      simp only [Function.comp, Equiv.swap_apply_of_ne_of_ne a b]
      exact h2 c fun q x => x.elim (fun z => z ▸ ⟨a, b⟩) (hc q)
end FontaineMazurTheory.Z.PrincipalSeriesQuotient₂
namespace FontaineMazurTheory.Z
def StandardQuotientOfPrincipalSeries : Prop := ∀ (m : ℕ) (β : SymplecticTransfer.Blocks m) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (M : Submodule ℂ (LocalHarmonicAnalysis.Lr.G ℝ m → ℂ)),
  (∀ i, Fintype.card (β.B i) = (a i).1.dim) → AutomorphicRepresentationsGL.Maps (MonoidHom.id _) (AutomorphicRepresentationsGL.realStandardModule β a ε) M →
  AutomorphicRepresentationsGL.Maps (MonoidHom.id _) (AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ fun i => AutomorphicRepresentationsGL.chR (wr (UnitaryWhittaker.BlockParameterCone.eB β a ε) (UnitaryWhittaker.BlockParameterCone.kB β a) (CyclicBaseChange.C.BlockParameterFamily.cB β a) i).1
    (wr (UnitaryWhittaker.BlockParameterCone.eB β a ε) (UnitaryWhittaker.BlockParameterCone.kB β a) (CyclicBaseChange.C.BlockParameterFamily.cB β a) i).2) M
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc UnitaryWhittaker.BlockParameterCone CyclicBaseChange.C.BlockParameterFamily ArchimedeanWhittakerTheory.R in
theorem standardQuotientOfPrincipalSeries_holds : StandardQuotientOfPrincipalSeries := by
  intro m β a ε M hc H
  set k := kB β a with hk
  have bd : ∀ i, 0 < k i → ∃ j : Fin m, j.val = i.val + 1 ∧ k j = 0 := fun i h => exists_succ_kB_eq_zero hc h
  have sp : ∀ q : Adj m, 0 < k q.a → st k q.a = q.a ∧ st k q.b = q.a ∧ k q.b = 0 := fun q h => UnitaryWhittaker.SectionKernelFamily.st_pos bd h q.h
  have oa : ∀ q : Adj m, 0 < k q.a → off k q.a = (k q.a : ℂ) / 2 := fun q h => UnitaryWhittaker.SectionKernelFamily.off_of (sp q h).1
  have ob : ∀ q : Adj m, 0 < k q.a → off k q.b = -(k q.a : ℂ) / 2 := fun q h => by
    rw [UnitaryWhittaker.SectionKernelFamily.off_ne (by rw [(sp q h).2.1]; exact q.ne), (sp q h).2.1]
  have ext : ∀ p q : Adj m, p.a = q.a → p = q := fun p q h => by
    obtain ⟨a, b, x⟩ := p
    obtain ⟨a', b', y⟩ := q
    obtain rfl : a = a' := h
    obtain rfl : b = b' := Fin.ext (x.trans y.symm)
    rfl
  have fin : ({q | 0 < k q.a} : Set (Adj m)).Finite := by
    have : Finite (Adj m) := Finite.of_injective (fun q : Adj m => q.a) ext
    exact Set.toFinite _
  have gd : Good (eB β a ε) (fun i => cB β a (st k i) + off k i) {q | 0 < k q.a} fun q => k q.a := fun q h => by
    refine ⟨?_, ?_⟩
    · simp only [(sp q h).1, (sp q h).2.1, oa q h, ob q h]; ring
    · have := eB_add_kB_parity (ε := ε) hc h q.h
      rw [← hk] at this
      rw [Nat.odd_iff]; simp only; omega
  have chq : realInducingCharacter β a ε = ch (eB β a ε) fun i => cB β a (st k i) + off k i := funext fun i => stdCharReal_eq_block hc i
  have E : realStandardModule β a ε = PD (eB β a ε) (fun i => cB β a (st k i) + off k i) {q | 0 < k q.a} fun q => k q.a := by
    refine le_antisymm (fun f hf => (mem_PD_iff gd).2 ⟨?_, fun q h => four_std hc hf h q.h⟩) fun f hf => ?_
    · rw [← chq, ← span_principalSeriesKFinite]
      exact Submodule.span_mono (fun f h => h.1) hf
    · rw [realStandardModule_eq_span]
      obtain ⟨h1, h2⟩ := (mem_PD_iff gd).1 hf
      refine Submodule.subset_span ⟨by rw [chq]; exact h1, fun i j κ l ⟨q1, c, x, q2, q3⟩ => ?_⟩
      have hx : (a (β.blk i)).1 = .inr c := by rw [q2]
      have e1 : k i = c.1 := kB_eq_of_inr_of_fst hx ⟨j, l, q1.symm⟩
      have := h2 ⟨i, j, next hc l q1.symm⟩ (show 0 < k i by rw [e1]; exact c.1.pos)
      simpa only [e1, q3] using this
  refine PrincipalSeriesQuotient₂.maps_principalSeries_of_standard _ fin _ _ gd (fun p hp q hq ne => ?_) (E ▸ H) _ _ (fun p hp => ?_) fun c h => ?_
  · have hp' : 0 < k p.a := hp
    have hq' : 0 < k q.a := hq
    refine ⟨fun z => ne (ext _ _ z), fun z => ?_, fun z => ?_, fun z => ne (ext _ _ (Fin.ext ?_))⟩
    · rw [z, (sp q hq).2.2] at hp'; omega
    · rw [← z, (sp p hp).2.2] at hq'; omega
    · have := p.h; have := q.h; have := congrArg Fin.val z; omega
  · have hp' : 0 < k p.a := hp
    have o1 : oth k p.a = p.b := by
      rw [oth, dif_pos ⟨hp', by rw [← p.h]; exact p.b.2⟩]; exact Fin.ext p.h.symm
    have o2 : oth k p.b = p.a := by rw [oth, dif_neg (by rw [(sp p hp).2.2]; simp), (sp p hp).2.1]
    simp only [wr, o1, o2, (sp p hp).1, (sp p hp).2.1, oa p hp, ob p hp, true_and]
    constructor <;> ring
  · have k0 : k c = 0 := by
      by_contra z
      obtain ⟨j, hj, -⟩ := bd c (Nat.pos_of_ne_zero z)
      exact (h ⟨c, j, hj⟩ (Nat.pos_of_ne_zero z)).1 rfl
    have s0 : st k c = c := by
      rcases UnitaryWhittaker.SectionKernelFamily.st_spec k c with x | ⟨x, y⟩
      · exact x.1
      · exact absurd rfl (h ⟨st k c, c, x.symm⟩ y).2
    have o0 : oth k c = c := by rw [oth, dif_neg (by rw [k0]; simp), s0]
    simp [wr, o0, s0, UnitaryWhittaker.SectionKernelFamily.off_of s0, k0]
end FontaineMazurTheory.Z
