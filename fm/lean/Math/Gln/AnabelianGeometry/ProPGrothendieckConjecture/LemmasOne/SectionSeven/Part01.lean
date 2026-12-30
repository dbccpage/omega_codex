import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSeven.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSeven.Part05

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (M : GaussModel b F)
def SkG (Xs : Set κ) (T : Set M.SpecialFibrePlace) (v : ∀ i, PtL a (M.Fb i)) : Prop := ∃ T' : Set M.SpecialFibrePlace, T'.Finite ∧ Disjoint T T' ∧
  ∀ t h, (∀ w ∈ T', M.red w.1 t ∉ w.2.1) → GaussModel.IsModelMapAvoiding {M with t := t, ff := h} a v Xs
theorem sk_fin [IsAlgClosed κ] (hS : IsSupersingularParameter l ε a) {Xs : Set κ} (hXs : Xs.Finite) {T : Set M.SpecialFibrePlace} (hT : T.Finite) (i : Fin M.n) (w : PtL a (M.Fb i)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ c ∈ skC (M.rd i).1 hS.1, ∃ c' : Pt a, SkG M Xs T (skV M i (N • w + c) c') := by
  obtain ⟨N, hN, c, T', f, d, h⟩ := hU6 l Ω κ F b M a ε (Pi.single i w) Xs T hS hXs hT
  refine ⟨N, hN, ct a c, const_mem_constantPoints _ _ c, c, T', f, d, fun t h' hw => ?_⟩
  have e : skV M i (N • w + ct a c) c = fun j => N • (Pi.single i w : ∀ j, PtL a (M.Fb j)) j + ct a c := funext fun j => by
    obtain rfl | hj := eq_or_ne j i
    · rw [singleTuple_apply_same, Pi.single_eq_same]
    · rw [singleTuple_apply_of_ne M hj, Pi.single_eq_of_ne hj, smul_zero, zero_add]
  rw [e]
  exact h t h' hw
def componentwiseBasis {m : Fin M.n → ℕ} (vv : ∀ i, Fin (m i) → PtL a (M.Fb i)) (cc : ∀ i, Fin (m i) → Pt a) (x : Σ i, Fin (m i)) : ∀ j, PtL a (M.Fb j) :=
  skV M x.1 (vv x.1 x.2) (cc x.1 x.2)
theorem sk_fam (hS : IsSupersingularParameter l ε a) (hD : ∀ i, ∃ (n : ℕ) (u u' : Fin n → PtL a (M.Fb i)) (N : ℕ), IsDualBasisOfMaps a Set.univ Set.univ u u' N) {Xs : Set κ} (hXs : Xs.Finite)
    {T : Set M.SpecialFibrePlace} (hT : T.Finite) : ∃ (n : ℕ) (p : Fin n → Fin M.n) (v : Fin n → ∀ i, PtL a (M.Fb i)), Sk a M p v ∧ ∀ s, SkG M Xs T (v s) := by
  haveI : IsAlgClosed κ := b.ok.1.2.1
  have ha := hS.1
  obtain ⟨hch, hfb, -⟩ := (hM0 l Ω F).2 κ b
  have hX : ∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) κ (M.Fb i) := fun i => ⟨Fact.out, hch, inferInstance, hfb, inferInstance, (M.rd i).1, (M.rd i).1, ⟨by
    rw [eq_top_iff]
    intro x _
    exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩, fun s hs => hs⟩, fun c => rfl⟩
  obtain ⟨ch, h1⟩ := exists_addMonoidHom_rat_apply_eq_one (AddMonoidHom.id (Pt a)) (sk_nz ha)
  have bc := fun i => pushforwardPairingHom_constant_eq_zero (M.rd i).1 ha ch
  have bp := fun i => pushforwardPairingHom_self_ne_zero (M.rd i).1 ha ch h1
  have gr : ∀ i, ∃ (m : ℕ) (v : Fin m → PtL a (M.Fb i)), SkT (skC (M.rd i).1 ha) (pushforwardPairingHom (M.rd i).1 ha ch) v ∧ (∀ s, ∃ c', SkG M Xs T (skV M i (v s) c')) ∧
      ∀ u, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : Fin m → ℤ, ∑ s, n s • v s - N • u ∈ skC (M.rd i).1 ha := fun i => by
    obtain ⟨n, u, u', N, hd⟩ := hD i
    exact sk_greedy (fun x => ∃ c', SkG M Xs T (skV M i x c')) _ (bc i) (bp i) (sk_rk (M.rd i).1 ha (hX i) hS hd) (sk_fin M hS hXs hT i)
  choose m vv hT' hGood hSpan using gr
  choose cc hcc using hGood
  obtain ⟨m₀, n₀, hb⟩ : ∃ (m₀ : ℕ) (n₀ : Fin m₀ → (Σ i, Fin (m i)) → ℤ), (∃ (m' : ℕ) (n' : Fin m' → (Σ i, Fin (m i)) → ℤ), n' ≠ 0 ∧
      ∑ s, FormOfMaps a M Sigma.fst (componentwiseBasis M vv cc) (n' s) (n' s) = 0) → n₀ ≠ 0 ∧ ∑ s, FormOfMaps a M Sigma.fst (componentwiseBasis M vv cc) (n₀ s) (n₀ s) = 0 := by
    by_cases h : ∃ (m' : ℕ) (n' : Fin m' → (Σ i, Fin (m i)) → ℤ), n' ≠ 0 ∧ ∑ s, FormOfMaps a M Sigma.fst (componentwiseBasis M vv cc) (n' s) (n' s) = 0
    · obtain ⟨m', n', q⟩ := h
      exact ⟨m', n', fun _ => q⟩
    · exact ⟨0, fun s => s.elim0, fun k => (h k).elim⟩
  have fe := fun x : {x : Fin m₀ × Fin M.n // IsNonconstantPoint a (∑ t, n₀ x.1 t • componentwiseBasis M vv cc t x.2)} => sk_fin M hS hXs hT x.1.2 (∑ t, n₀ x.1.1 t • componentwiseBasis M vv cc t x.1.2)
  choose NE hNE cE hcE c2 hG2 using fe
  have hon : ∀ z : (Σ i, Fin (m i)) ⊕ {x : Fin m₀ × Fin M.n // IsNonconstantPoint a (∑ t, n₀ x.1 t • componentwiseBasis M vv cc t x.2)}, MovesOnlyOnPart a M (Sum.elim Sigma.fst (fun x => x.1.2) z)
      (Sum.elim (componentwiseBasis M vv cc) (fun x => skV M x.1.2 (NE x • (∑ t, n₀ x.1.1 t • componentwiseBasis M vv cc t x.1.2) + cE x) (c2 x)) z) := by
    rintro (⟨i, s⟩ | x)
    · exact skV_on M _ ((notMem_constantPoints_iff _ ha).1 ((hT' i).1 s))
    · exact skV_on M _ ((notMem_constantPoints_iff _ ha).1 fun k => zsmul_notMem_of_anisotropic (bc _) (bp _) ((notMem_constantPoints_iff _ ha).2 x.2) (hNE x) (((skC _ ha).add_mem_cancel_right (hcE x)).1 k))
  have gD : ∀ n n' : (Σ i, Fin (m i)) → ℤ, FormOfMaps a M (Sum.elim Sigma.fst fun x : {x : Fin m₀ × Fin M.n // IsNonconstantPoint a (∑ t, n₀ x.1 t • componentwiseBasis M vv cc t x.2)} => x.1.2)
      (Sum.elim (componentwiseBasis M vv cc) (fun x => skV M x.1.2 (NE x • (∑ t, n₀ x.1.1 t • componentwiseBasis M vv cc t x.1.2) + cE x) (c2 x))) (skP Sum.inl n) (skP Sum.inl n') =
      FormOfMaps a M Sigma.fst (componentwiseBasis M vv cc) n n' := fun n n' => formOfMaps_pushforward_eq_formOfMaps_comp Sum.inl _ _ n n'
  have key : Sk a M (Sum.elim Sigma.fst fun x : {x : Fin m₀ × Fin M.n // IsNonconstantPoint a (∑ t, n₀ x.1 t • componentwiseBasis M vv cc t x.2)} => x.1.2)
      (Sum.elim (componentwiseBasis M vv cc) (fun x => skV M x.1.2 (NE x • (∑ t, n₀ x.1.1 t • componentwiseBasis M vv cc t x.1.2) + cE x) (c2 x))) := by
    refine ⟨hon, Set.range Sum.inl, fun i u => ?_, fun n hn h => eq_zero_of_formOfMaps_eq_zero_of_triangular ha ch h1 hon (Set.range Sum.inl) (Sum.elim (fun x => x.2.1) fun _ => 0) ?_ ?_ n hn h,
      fun Q hQ hex => ?_⟩
    · obtain ⟨N, hN, nn, hm⟩ := hSpan i u
      refine ⟨N, hN, skP (fun s => Sum.inl ⟨i, s⟩) nn, (support_fiberSum_subset_range _ _).trans (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩), fun j => ?_⟩
      rw [sum_fiberSum_smul]
      refine (mem_constantPoints_iff (M.rd j).1 ha).1 ?_
      obtain rfl | hj := eq_or_ne j i
      · simp only [Sum.elim_inl, componentwiseBasis, singleTuple_apply_same, Pi.single_eq_same]
        exact hm
      · simp only [Sum.elim_inl, componentwiseBasis, singleTuple_apply_of_ne M hj, Pi.single_eq_of_ne hj, smul_zero, sub_zero]
        exact sum_mem fun s _ => zsmul_mem (const_mem_constantPoints _ ha _) _
    · rintro _ ⟨⟨i, s⟩, rfl⟩ _ ⟨⟨i', t⟩, rfl⟩ hp hr
      obtain rfl : i = i' := hp
      show ch ((pu a (skV M i (vv i s) (cc i s) i)).comp (pl a (skV M i (vv i t) (cc i t) i))) = 0
      rw [singleTuple_apply_same, singleTuple_apply_same]
      exact (hT' i).2 s t hr
    · rintro _ ⟨⟨i, s⟩, rfl⟩ _ ⟨⟨i', t⟩, rfl⟩ hp hr
      obtain rfl : i = i' := hp
      rw [Fin.ext (show s.1 = t.1 from hr)]
    · have hbad := hb (by
        obtain ⟨m', n', q⟩ := hex
        obtain ⟨s1, s2, s3⟩ := (hQ m' n').1 q
        refine ⟨m', fun s => n' s ∘ Sum.inl, fun k => s2 (funext fun s => ?_), ?_⟩
        · rw [← fiberSum_comp_of_injective Sum.inl_injective (n' s) (s1 s), congrFun k s]
          exact funext fun z => Finset.sum_eq_zero fun t _ => by simp
        · rw [← s3]
          exact Finset.sum_congr rfl fun s _ => by rw [← gD, fiberSum_comp_of_injective Sum.inl_injective (n' s) (s1 s)])
      refine ⟨m₀, fun s => skP Sum.inl (n₀ s), (hQ _ _).2 ⟨fun s => support_fiberSum_subset_range _ _, fun k => hbad.1 (funext fun s => funext fun x => ?_), ?_⟩, fun s j hN => ?_⟩
      · have := congrFun (congrFun k s) (Sum.inl x)
        rwa [fiberSum_apply_of_injective Sum.inl_injective] at this
      · simp only [gD]
        exact hbad.2
      · rw [sum_fiberSum_smul] at hN
        refine ⟨Sum.inr ⟨(s, j), hN⟩, NE ⟨(s, j), hN⟩, hNE _, rfl, ?_⟩
        rw [sum_fiberSum_smul]
        show ¬ IsNonconstantPoint a (skV M j (NE ⟨(s, j), hN⟩ • (∑ t, n₀ s t • componentwiseBasis M vv cc t j) + cE ⟨(s, j), hN⟩) (c2 ⟨(s, j), hN⟩) j -
          NE ⟨(s, j), hN⟩ • ∑ t, n₀ s t • componentwiseBasis M vv cc t j)
        rw [singleTuple_apply_same]
        exact (mem_constantPoints_iff (M.rd j).1 ha).1 ((congrArg (fun y => y ∈ skC (M.rd j).1 ha) (add_sub_cancel_left _ _)).mpr (hcE ⟨(s, j), hN⟩))
  refine ⟨_, _, _, sk_eqv (Fintype.equivFin _) key, fun s => ?_⟩
  simp only [Function.comp_apply]
  generalize (Fintype.equivFin _).symm s = z
  rcases z with ⟨i, t⟩ | x
  · exact hcc i t
  · exact hG2 x
end
theorem sk_holds : LargerChartWithMaps := by
  intro l _ Ω κ F _ _ _ _ b a ε k τ T₀ hl hS hAc M Xs hXs hτ hG
  obtain ⟨T, hT, hc⟩ := sk_chart M hτ hG
  obtain ⟨k₀, hk⟩ := hG.2
  obtain ⟨nn, u, u', N, hB⟩ := (hk k₀ le_rfl).2
  obtain ⟨n, p, v, hSk, hg⟩ := sk_fam M hS (fun i => ⟨nn i, u i, u' i, N, (hB i).1⟩) hXs hT
  choose T' f d hm using hg
  obtain ⟨t, h, c1, c2, c3, c4, c5⟩ := hc (⋃ s, T' s) (Set.finite_iUnion f) (Set.disjoint_iUnion_right.2 d)
  exact ⟨t, h, c1, c2, c3, c4, n, p, v, hSk, fun s => hm s t h fun w hw => c5 w (Set.mem_iUnion.2 ⟨s, hw⟩)⟩
end ProPGrothendieck.ProPGrothendieckLemmas
