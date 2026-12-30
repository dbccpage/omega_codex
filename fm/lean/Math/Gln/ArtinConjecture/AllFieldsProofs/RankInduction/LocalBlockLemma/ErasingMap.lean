import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockStatement.Statement
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.Erasing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalErasing.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.LocalErasingSmoothness
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

omit [IsScal p O] in
theorem erase_eq (Z : WildPrime D.K → Set ℕ) : erase O n Z = (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O := rfl

theorem wt_none {v : WildPrime D.K} {i k : ℕ} (a : Across (Zer D b v) i k) :
    (blk D b).wt v i = none ∨ (blk D b).wt v k = none := by
  simp only [ArtinAllFields.EF.RankInduction₂.blk]
  by_cases hv : v ∈ DistinguishedWildPrimes D
  · simp only [Zer, if_pos hv] at a
    obtain ⟨j, hj, e⟩ := a
    simp only [Set.mem_ofPred_eq] at hj
    by_cases hi : b ≤ i ∧ i < b + D.N
    · right
      rw [if_neg]
      rintro ⟨-, hk1, hk2⟩
      simp only [Const.N] at hi hk2
      rcases hj with hj | hj
      · have := e.2 (by omega); omega
      · have := e.1 (by omega); omega
    · left; rw [if_neg]; rintro ⟨-, h1, h2⟩; exact hi ⟨h1, h2⟩
  · left; rw [if_neg]; rintro ⟨h, -⟩; exact hv h

theorem univLocal_map_eraseLoc (Z : WildPrime D.K → Set ℕ) :
    (uL O D.K n).map ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O) = eraseP Z (uL O D.K n) :=
  ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_map_hom Z

theorem blockDiagonal_le_comap_eraseLoc (h : b + 2 * D.b ≤ n) (Zt : Set ℕ) :
    ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt ≤
      (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O) := by
  set T := locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt with hT
  set g := (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O with hg
  have mg : (uL O D.K n).map g = eraseP (Zer D b) (uL O D.K n) := univLocal_map_eraseLoc _
  have ent (v : WildPrime D.K) (g' : Dec v.1) (i k : Fin (n + 1)) :
      g (((uL O D.K n).c v g').y i k) = eraseEntriesAcross (Zer D b v) ((uL O D.K n).c v g').y i k := by
    have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => (P.c v g').y i k) mg
    simpa [eraseP] using this
  have bT : blockTriIdeal O D n b ≤ T := le_sup_left.trans (le_sup_left.trans le_sup_right)
  have tri_mem {v : WildPrime D.K} {g' : Dec v.1} {i k : Fin (n + 1)} (o : Out (up v.1) i k) (a : Across (Zer D b v) i k) :
      ((uL O D.K n).c v g').y i k ∈ T :=
    bT (Ideal.subset_span (BlockTri.tri v g' i k o (wt_none a)))
  refine sup_le (sup_le ?_ ?_) ?_
  ·
    by_cases htop : T = ⊤
    · rw [htop, Ideal.comap_top]; exact le_top
    obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal T htop
    have : IsCNL (𝕃 O D.K n ⧸ T) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left hle hm.isPrime
    let m := Ideal.Quotient.mkₐ O T
    have : IsLocalHom (Ideal.Quotient.mk T) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have : IsLocalHom m := ⟨fun x hx => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk T) x hx⟩
    have : IsLocalHom (m.comp g) := Rep.local_comp m g
    have km : ∀ x, m x = 0 ↔ x ∈ T := fun x => Ideal.Quotient.eq_zero_iff_mem
    have mapf : (uL O D.K n).map (m.comp g) = eraseP (Zer D b) ((uL O D.K n).map (Ideal.Quotient.mk T)) := by
      rw [← eraseP_map, ← eraseLoc_eq, ← ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_map_hom (Zer D b)]
      rfl
    have hl : locs O D.K n ≤ RingHom.ker (m.comp g) := (locs_le_ker_iff_isLoc _).2 (by
      rw [mapf]
      refine isLoc_erase_b ?_ (Zer D b) (fun v g' i k o a => ?_)
      · exact (locs_le_ker_iff_isLoc m).1 fun x hx => (km x).2 (Ideal.mem_sup_left hx)
      · show Ideal.Quotient.mk T (((uL O D.K n).c v g').y i k) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 (tri_mem o a))
    exact fun x hx => (km _).1 (hl hx)
  ·
    refine sup_le (sup_le ?_ ?_) ?_
    · refine Ideal.span_le.2 fun r hr => ?_
      show g r ∈ T
      cases hr with
      | tri v g' i k o w =>
        rw [ent]
        simp only [eraseEntriesAcross, Matrix.of_apply]
        split_ifs
        exacts [T.zero_mem, bT (Ideal.subset_span (BlockTri.tri v g' i k o w))]
      | chr v g' i w =>
        have e1 := ent v g' i i
        rw [eraseMat_apply_self] at e1
        have e2 : g ((uL O D.K n).δ v g' i) = (uL O D.K n).δ v g' i := by
          have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => P.δ v g' i) mg
          simpa [eraseP] using this
        rw [map_sub, e1, e2]
        exact bT (Ideal.subset_span (BlockTri.chr v g' i w))
      | tors v g' j hg' w =>
        have e1 : g (((uL O D.K n).c v g').e j) = ((uL O D.K n).c v g').e j := by
          have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => (P.c v g').e j) mg
          simpa [eraseP] using this
        rw [e1]
        exact bT (Ideal.subset_span (BlockTri.tors v g' j hg' w))
    · refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      show g (gL O D n b x) ∈ T
      have e : g (gL O D n b x) = gL O D n b x := by
        have := DFunLike.congr_fun (erase_gL (O := O) h) x
        rw [AlgHom.comp_apply, erase_eq] at this
        exact this
      rw [e]
      exact (le_sup_right.trans (le_sup_left.trans le_sup_right) : (blks O D).map (gL O D n b) ≤ T)
        (Ideal.mem_map_of_mem _ hx)
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      show g ((uL O D.K n).t j) ∈ T
      have : g ((uL O D.K n).t j) = (uL O D.K n).t j := by
        have := congrArg (fun P : Loc D.K n (𝕃 O D.K n) => P.t j) mg
        simpa [eraseP] using this
      rw [this]
      exact (le_sup_right : ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt ≤ T)
        ((le_sup_right : localParameterIdeal O D n Zt ≤ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) (Ideal.subset_span ⟨j, hj, rfl⟩))
  ·
    refine Ideal.span_le.2 ?_
    rintro _ ⟨v, g', i, k, a, rfl⟩
    show g _ ∈ T
    rw [ent]
    simp [eraseEntriesAcross, a]

end ArtinAllFieldsProofs.BlockCountTangentBound

namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.LocalErasingSmoothness
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

theorem gen_cases_blk (L : ∀ v : WildPrime D.K, LocBasis v.1) (Zt : Set ℕ) (a : LCo D.K n) (ha : ArtinAllFieldsProofs.ErasingSubstitution.IsGen L a) :
    a ∈ erasedVars L (blk D b) (Zer D b) ∨ (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (Zer D b)).co a = Ser.X O a ∨
      Ser.X O a ∈ locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt := by
  by_cases ha' : a ∈ erasedVars L (blk D b) (Zer D b)
  · exact .inl ha'
  right
  rcases a with a | j | ⟨v, g, (⟨i, k⟩ | j)⟩
  · exact .inl (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_of_ne _ _ fun _ _ _ _ h => by cases h)
  · exact .inl (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_of_ne _ _ fun _ _ _ _ h => by cases h)
  · rw [ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_y]
    by_cases c : Across (Zer D b v) i k
    · rw [if_pos c]
      right
      have ne : i ≠ k := fun e => not_across_self' (Zer D b v) i (by rw [e] at c ⊢; exact c)
      have gen : g = (L v).s ∨ ∃ j, g = (L v).g j := ha
      have o : Out (up v.1) i k := by
        by_contra o
        refine ha' ⟨v, g, i, k, rfl, ⟨ne, c, fun ⟨j, hj, _⟩ => ?_, o, fun ht => ?_⟩, gen⟩
        · simp [ArtinAllFields.EF.RankInduction₂.blk] at hj
        · simp [ArtinAllFields.EF.RankInduction₂.blk] at ht
      rw [← univLocal_entry_eq_X_of_ne ne]
      exact (le_sup_left.trans (le_sup_left.trans le_sup_right) : blockTriIdeal O D n b ≤ locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)
        (Ideal.subset_span (BlockTri.tri v g i k o (wt_none c)))
    · rw [if_neg c]; exact .inl rfl
  · exact .inl (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc_co_of_ne _ _ fun _ _ _ _ h => by cases h)

open scoped ArtinAllFields.EF.Smo in
theorem blockTriangularSmooth_of_blockGoal (h : b + 2 * D.b ≤ n) (hB : ArtinAllFieldsProofs.LocalBlockLemma.BlockGoal) : ArtinAllFieldsProofs.LocalBlockTriangular.BlockTriangularSmooth O D n b := by
  intro Zt 𝔮 P
  let L : ∀ v : WildPrime D.K, LocBasis v.1 := fun v => Classical.choice (nonempty_locBasis (Setting.f1 D) v.2)
  rw [erase_eq]
  set T := locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt with hT
  set B0 := ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt with hB0
  set g := (ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (Zer D b)).hom O with hg
  have hle : B0 ≤ T.comap g := blockDiagonal_le_comap_eraseLoc h Zt
  have : IsCNL (𝕃 O D.K n ⧸ T) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left P.le P.prime
  have cnl' : IsCNL (𝕃 O D.K n ⧸ B0) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans le_sup_left) (hle.trans (Ideal.comap_mono P.le)) (P.prime.comap g)
  have fin : (erasedVars (n := n) L (blk D b) (Zer D b)).Finite :=
    (ArtinAllFieldsProofs.ErasingSubstitution.finite_gen L).subset (by rintro _ ⟨v, g', i, k, rfl, -, h⟩; exact h)
  have := fin.to_subtype
  let var : Fin (Nat.card (erasedVars (n := n) L (blk D b) (Zer D b))) ≃ erasedVars (n := n) L (blk D b) (Zer D b) :=
    (Finite.equivFin _).symm
  have : IsLocalHom (Ideal.Quotient.mk T) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk B0) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨π, hC, hX⟩ := Smo.ev (Ideal.quotientMap T g.toRingHom hle) (maximalIdeal _)
    (fun i => Ideal.Quotient.mk T (Ser.X O (var i).1)) fun i => map_nonunit _ _ (Ser.X_mem _)
  have key (a : {a : LCo D.K n // ArtinAllFieldsProofs.ErasingSubstitution.IsGen L a}) : ∃ y ∈ maximalIdeal (Smo.PS
      (Nat.card (erasedVars (n := n) L (blk D b) (Zer D b))) (𝕃 O D.K n ⧸ B0)),
      π y = Ideal.Quotient.mk T (Ser.X O a.1) := by
    rcases gen_cases_blk (O := O) L Zt a.1 a.2 with c | c | c
    · refine ⟨MvPowerSeries.X (var.symm ⟨_, c⟩), ps_mem (by rw [MvPowerSeries.constantCoeff_X]; exact zero_mem _), ?_⟩
      rw [hX, Equiv.apply_symm_apply]
    · refine ⟨MvPowerSeries.C (Ideal.Quotient.mk _ (Ser.X O a.1)),
        ps_mem (by rw [MvPowerSeries.constantCoeff_C]; exact map_nonunit _ _ (Ser.X_mem _)), ?_⟩
      rw [hC]
      show Ideal.Quotient.mk _ (g (Ser.X O a.1)) = _
      rw [hg, ArtinAllFieldsProofs.ErasingSubstitution.erase_X, c]
    · exact ⟨0, zero_mem _, by rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact c⟩
  choose G hG hπG using key
  have := alg_local_ps (O := O) B0 (Nat.card (erasedVars (n := n) L (blk D b) (Zer D b)))
  have := alg_local (O := O) T
  have com : ∀ r : O, π (algebraMap O (Smo.PS (Nat.card (erasedVars (n := n) L (blk D b) (Zer D b)))
      (𝕃 O D.K n ⧸ B0)) r) = algebraMap O (𝕃 O D.K n ⧸ T) r := fun r => by
    rw [MvPowerSeries.algebraMap_apply, hC, ← Ideal.Quotient.mk_algebraMap]
    show Ideal.Quotient.mk T (g (algebraMap O _ r)) = _
    rw [g.commutes, Ideal.Quotient.mk_algebraMap]
  let π' : Smo.PS (Nat.card (erasedVars (n := n) L (blk D b) (Zer D b))) (𝕃 O D.K n ⧸ B0) →ₐ[O] 𝕃 O D.K n ⧸ T :=
    { π with commutes' := com }
  let S := {a : LCo D.K n | ArtinAllFieldsProofs.ErasingSubstitution.IsGen L a}
  have : Finite S := (ArtinAllFieldsProofs.ErasingSubstitution.finite_gen L).to_subtype
  have sT := ArtinAllFieldsProofs.ErasingSubstitution.surjective_of_set (O := O) L (le_sup_left : locs O D.K n ≤ T) S fun a ha => .inl ha
  have : IsLocalHom (Ideal.Quotient.mkₐ O T) :=
    ⟨fun x hx => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk T) x hx⟩
  have : IsLocalHom ((Ideal.Quotient.mkₐ O T).comp (ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion O S)) := Rep.local_comp _ _
  have eq : (Ideal.Quotient.mkₐ O T).comp (ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion O S) = π'.comp (Ser.ev O G) := by
    refine Ser.hom_ext _ _ fun a => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion_X, Ser.ev_X hG]
    exact (hπG a).symm
  have surj : Function.Surjective π := fun u => by
    obtain ⟨x, rfl⟩ := sT u
    exact ⟨Ser.ev O G x, (congrArg (fun φ => φ x) eq).symm⟩
  obtain ⟨c, e, d, he, hk, hdet⟩ := hB p O D n b h L Zt 𝔮 P hle _ var π hC hX
  exact ⟨cnl', P.prime, P.le, hle, _, c, π, e, d, surj, RingHom.ext hC, he, hk, hdet⟩

end ArtinAllFieldsProofs.BlockCountTangentBound
