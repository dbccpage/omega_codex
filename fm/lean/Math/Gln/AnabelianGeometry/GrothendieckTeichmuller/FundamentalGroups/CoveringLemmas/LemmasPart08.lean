import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.LemmasPart10

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

theorem free_and_cl_range_eq_pointPushingSubgroup (braidFactB : BrF) (hFrB : FrB) (hFrP : FrP) (hEx : FibreSequence) (hRk : BraidGroupFact1) (hFrD : FreenessFact2)
    {I : Type} {n : ℕ} (e : Fin (n + 1) ≃ I) (o : I ↪ ℝ) (hn : 2 ≤ n) (h : StrictMono (o ∘ e))
    (a : M I) (p : G (M I)) (hp : p ∈ P (mk (rc o)) a) (x : Fin n → G (M I))
    (hx : ∀ i : Fin n, ∀ X ∈ DiscretePathClasses (rc o) (rc o), br e.symm X = xl n i →
      x i = p * profinitePathMap mk (Hat.of X) * p⁻¹) :
    Free x ∧ cl (range x) = PointPushingSubgroup (e (Fin.last n)) a := by
  classical
  let J := {i // i ≠ e (Fin.last n)}
  let sb : J ↪ I := Function.Embedding.subtype _
  let ε : Option J ≃ I := Equiv.optionSubtypeNe _
  let eJ : Fin n ≃ J := Equiv.ofBijective
    (fun i => ⟨e i.castSucc, e.injective.ne (Fin.castSucc_ne_last i)⟩)
    ⟨fun i k hh => Fin.castSucc_injective _ (e.injective (congrArg Subtype.val hh)), fun j => by
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2
        (show e.symm j.1 ≠ Fin.last n from fun hh => j.2 (e.symm_apply_eq.1 hh))
      exact ⟨i, Subtype.ext (by simp [hi])⟩⟩
  have : Finite J := Finite.of_equiv _ eJ
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : Nontrivial J := eJ.symm.nontrivial
  let a1 : PlaneConfiguration J := rc (sb.trans o)
  let u : PuncturedLine a1 := ⟨(rc o).1 (e (Fin.last n)), fun ⟨j, hj⟩ => j.2 ((rc o).2 hj)⟩
  have i1 : lineToConf a1 u = rc (ε.toEmbedding.trans o) := Subtype.ext (funext fun j => by
    cases j <;> rfl)
  have i2 : forgetConfiguration ε.symm.toEmbedding (lineToConf a1 u) = rc o := by
    rw [i1]; exact Subtype.ext (funext fun j => by simp [forgetConfiguration, rc])
  have i3 : fg ε.symm.toEmbedding (inc a1 u) = mk (rc o) := congrArg mk i2
  have i4 : fg ε.toEmbedding (mk (rc o)) = inc a1 u := congrArg mk i1.symm
  have r1 : rk eJ.symm a1 = eJ.symm := ((hRk _ _ _ _).2 _ (isRank_of_strictMono eJ _
    fun i k hh => h (show i.castSucc < k.castSucc from hh))).symm
  have r2 : n = rk (e.trans ε.symm).symm (lineToConf a1 u) none := by
    rw [i1, ← (hRk _ _ _ _).2 _ (isRank_of_strictMono (e.trans ε.symm) (ε.toEmbedding.trans o)
      fun i k hh => by simpa using h hh)]
    exact (congrArg Fin.val (e.symm_apply_apply (Fin.last n))).symm
  have f1 : ∀ g, profinitePathMap (fg ε.toEmbedding) (profinitePathMap (fg ε.symm.toEmbedding) g) = g := fun g => by
    rw [← profinitePathMap_comp]
    convert gmap_id_apply g
    ext ⟨b⟩
    exact congrArg mk (Subtype.ext (funext fun j => congrArg b.1 (ε.symm_apply_apply j)))
  have f2 : ∀ g, profinitePathMap (fg ε.symm.toEmbedding) (profinitePathMap (fg ε.toEmbedding) g) = g := fun g => by
    rw [← profinitePathMap_comp]
    convert gmap_id_apply g
    ext ⟨b⟩
    exact congrArg mk (Subtype.ext (funext fun j => congrArg b.1 (ε.apply_symm_apply j)))
  have f3 : ∀ g, profinitePathMap (fg Function.Embedding.some) (profinitePathMap (fg ε.toEmbedding) g) = profinitePathMap (fg sb) g :=
    fun g => by rw [← profinitePathMap_comp, ← fg_trans]; rfl
  choose c hc hc' using fun i : Fin n => (hFrD J a1 u u).surjOn (mem_univ (FreeGroup.of (eJ i)))
  let ψ : G (PuncturedLine a1) →* G (M I) := (MulAut.conj p).toMonoidHom.comp
    ((profinitePathMap (fg ε.symm.toEmbedding)).toMonoidHom.comp (profinitePathMap (inc a1)).toMonoidHom)
  have hψ : ∀ g, ψ g = p * profinitePathMap (fg ε.symm.toEmbedding) (profinitePathMap (inc a1) g) * p⁻¹ := fun _ => rfl
  have E := hEx J a1 u u
  obtain ⟨k1, k2⟩ := free_and_cl_range_eq_image eJ (fun i => Hat.of (c i)) (ProfiniteFundamentalGroup u)
    (Subgroup.isClosed_topologicalClosure _) (fun i => mem_Pi.2 (hat_of_mem_paths (hc i))) (Hat.map (fw a1))
    ((hFrP J a1 u u).injOn.mono fun _ => mem_Pi.1)
    (fun i => by rw [Hat.map, Hat.lift_of, MonoidHom.comp_apply, hc']) ψ
    ((continuous_const.mul ((profinitePathMap _).continuous.comp (profinitePathMap _).continuous)).mul continuous_const)
    (fun v hv w hw hh => by
      rw [hψ, hψ, mul_left_inj, mul_right_inj] at hh
      refine E.injOn (mem_Pi.1 hv) (mem_Pi.1 hw) ?_
      rw [← f1 (profinitePathMap _ v), hh, f1]) x fun i => by
      rw [hx i (umap (forgetConfiguration ε.symm.toEmbedding) (umap (lineToConf a1) (c i)))
        (i2 ▸ discretePathMap_mem_discretePathClasses _ (discretePathMap_mem_discretePathClasses _ (hc i))), hψ, ← gmap_hat_of_eq_umap, ← gmap_hat_of_eq_umap, ← profinitePathMap_comp, ← profinitePathMap_comp,
        ← profinitePathMap_comp]
      · rfl
      · have := DFunLike.congr_fun ((braidFactB I n e.symm).1 _ (e.trans ε.symm).symm ε.symm.toEmbedding)
          (umap (lineToConf a1) (c i))
        rw [MonoidHom.comp_apply] at this
        rw [this, hFrB J n eJ.symm _ a1 u u _ (hc i) n n r2 r2, hc', r1]
        simp [dn]
  refine ⟨k1, SetLike.coe_injective (k2.trans (Subset.antisymm ?_ ?_))⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨m1, m2⟩ := E.mapsTo (mem_Pi.1 hg)
    refine ⟨mem_Pi.2 (P.mul (P.mul hp (i3 ▸ P.map _ m1)) (P.inv hp)), ?_⟩
    change profinitePathMap (fg sb) (ψ g) = 1
    rw [hψ, map_mul, map_mul, ← f3 (profinitePathMap _ _), f1, m2, map_inv]; simp
  · rintro g ⟨m1, m2⟩
    have m2 : profinitePathMap (fg sb) g = 1 := m2
    obtain ⟨v, hv, hv'⟩ := E.surjOn (a := profinitePathMap (fg ε.toEmbedding) (p⁻¹ * g * p))
      ⟨i4 ▸ P.map _ (P.mul (P.mul (P.inv hp) (mem_Pi.1 m1)) hp), by
        rw [f3, map_mul, map_mul, m2, map_inv]; simp⟩
    exact ⟨v, mem_Pi.2 hv, by rw [hψ, hv', f2]; group⟩

theorem standard_braid_of (braidThirdLemma : BraidGroupFact3) (braidSixthLemma : BrT) (braidFactB : BrF) (braidFactA : OmC) (hFrB : FrB) (hFrP : FrP) (hEx : FibreSequence) (hTurnC : ClusterTurnsExistAndConjugate) (hRk : BraidGroupFact1) (braidFirstLemma : BraidGroupFact2) (hHol : Hol) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) (hUBas : UBas) (hPiHat : PiHat) (hMkK : MkK) (hFrD : FreenessFact2) :
    ModuliFrameLemmas.BraidRelationsLastPoint := by
  rintro I n e o a g hn h ⟨p, hp, hg⟩ t y x
  have hU : ∀ v, v ∈ DiscreteFundamentalGroup (rc o) ↔ v ∈ DiscretePathClasses (rc o) (rc o) := fun v => by
    rw [← (hUBas _).1]; rfl
  let β : DiscreteFundamentalGroup (rc o) →* Br n := (br e.symm).comp (DiscreteFundamentalGroup _).subtype
  have hβ : Function.Injective β := fun v w hh =>
    Subtype.ext ((braidThirdLemma I n e.symm _ _).injOn ((hU _).1 v.2) ((hU _).1 w.2) hh)
  let Φ : DiscreteFundamentalGroup (rc o) →* G (M I) := (MulAut.conj p).toMonoidHom.comp
    ((profinitePathMap mk).toMonoidHom.comp (Hat.of.comp (DiscreteFundamentalGroup _).subtype))
  have : ∀ b c, ∃ v : DiscreteFundamentalGroup (rc o), c ≤ n + 1 → β v = IntervalTwist n b c ∧ t b c = Φ v := fun b c => by
    by_cases hc : c ≤ n + 1
    · obtain ⟨γ, h1, h2⟩ := exists_turn_br_eq_om braidSixthLemma hTurnC hRk e.symm e o h b c hc
      exact ⟨⟨_, (hU _).2 ⟨γ, rfl⟩⟩, fun _ => ⟨h2, hg _ γ h1⟩⟩
    · exact ⟨1, fun a => (hc a).elim⟩
  choose τ hτ using this
  let Y : ℕ → DiscreteFundamentalGroup (rc o) := fun i => τ i (n + 1) * (τ i n)⁻¹
  have y1 : ∀ i, β (Y i) = InitialLoopBraid n i := fun i => by
    rw [map_mul, map_inv, (hτ _ _ le_rfl).1, (hτ _ _ n.le_succ).1]; rfl
  have y2 : ∀ i, y i = Φ (Y i) := fun i => by
    rw [map_mul, map_inv, ← (hτ _ _ le_rfl).2, ← (hτ _ _ n.le_succ).2]
  have x2 : ∀ i, x i = Φ (Y i * (Y (i + 1))⁻¹) := fun i => by rw [map_mul, map_inv, ← y2, ← y2]
  have x3 : ∀ i, ∀ X ∈ DiscretePathClasses (rc o) (rc o), br e.symm X = InitialLoopBraid n i * (InitialLoopBraid n (i + 1))⁻¹ →
      x i = p * profinitePathMap mk (Hat.of X) * p⁻¹ := fun i X hX hh => by
    rw [x2, hβ (a₁ := Y i * (Y (i + 1))⁻¹) (a₂ := ⟨X, (hU _).2 hX⟩)
      (by rw [map_mul, map_inv, y1, y1]; exact hh.symm)]; rfl
  obtain ⟨k1, k2⟩ := free_and_cl_range_eq_pointPushingSubgroup braidFactB hFrB hFrP hEx hRk hFrD e o hn h a p hp (fun i => x i)
    fun i X hX hh => x3 i X hX (hh.trans (initialLoopBraid_mul_inv_eq_xl i.2).symm)
  refine ⟨fun A B hA hB hC => ?_, k1, ?_, fun b c i h1 h2 h3 => ?_, fun i => ?_⟩
  · obtain ⟨b, c, hc, rfl⟩ := interval_eq_image_range e o h A hA
    obtain ⟨b', c', hc', rfl⟩ := interval_eq_image_range e o h B hB
    change Commute (t b c) (t b' c')
    rw [(hτ _ _ hc).2, (hτ _ _ hc').2]
    refine (Commute.of_map hβ ?_).map Φ
    rw [(hτ _ _ hc).1, (hτ _ _ hc').1]
    by_cases hb : b < c
    swap
    · rw [IntervalTwist, show c - b - 1 = 0 by omega]; exact Commute.one_left _
    by_cases hb' : b' < c'
    swap
    · rw [IntervalTwist.eq_1 n b', show c' - b' - 1 = 0 by omega]; exact Commute.one_right _
    rw [AreCompatibleSets, image_subset_image_iff e.injective, image_subset_image_iff e.injective,
      disjoint_image_iff e.injective, disjoint_left] at hC
    rcases hC with hC | hC | hC
    · have q1 := hC (a := ⟨b, by omega⟩)
      have q2 := hC (a := ⟨c - 1, by omega⟩)
      simp only [mem_ofPred_eq] at q1 q2
      exact (commute_intervalTwist_of_nested_or_disjoint braidFactA hb' hc' (by omega)).symm
    · have q1 := hC (a := ⟨b', by omega⟩)
      have q2 := hC (a := ⟨c' - 1, by omega⟩)
      simp only [mem_ofPred_eq] at q1 q2
      exact commute_intervalTwist_of_nested_or_disjoint braidFactA hb hc (by omega)
    · have q1 := hC (a := ⟨b', by omega⟩)
      have q2 := hC (a := ⟨b, by omega⟩)
      simp only [mem_ofPred_eq] at q1 q2
      exact commute_intervalTwist_of_nested_or_disjoint braidFactA hb hc (by omega)
  · rw [← k2]
    congr 1
    ext v
    exact ⟨fun ⟨i, hi, q⟩ => ⟨⟨i, hi⟩, q⟩, fun ⟨i, q⟩ => ⟨i, i.2, q⟩⟩
  · rw [show seg x b c = _ from seg_mul_inv_telescope y b c (by omega), x2, y2, y2, (hτ b c (by omega)).2,
      ← map_inv, ← map_mul, ← map_mul]
    refine (Commute.of_map hβ ?_).map Φ
    rw [map_mul, map_mul β (Y b), map_mul β (Y i), map_inv, map_inv, y1, y1, y1, y1,
      (hτ b c (by omega)).1]
    exact commute_intervalTwist_mul_loop braidFactA h1 h2 h3
  · have hi := i.2
    have hπ := prm_dn_apply braidPermutation₂ (n := n) (k := i + 1) (n - (i + 1)) (by omega)
    have hx := initialLoopBraid_mul_inv_eq_conj_intervalTwist i.2
    generalize dn n (i + 1) (n - (i + 1)) = T at hπ hx
    let e2 : Fin (n + 1) ≃ I := (braidPermutation n T).trans e
    let o2 : I ↪ ℝ := (e2.symm.trans e).toEmbedding.trans o
    have h2 : StrictMono (o2 ∘ e2) := fun j k hh => by simpa [o2] using h hh
    obtain ⟨γ, g1, g2⟩ := exists_turn_br_eq_om braidSixthLemma hTurnC hRk e.symm e2 o2 h2 i (i + 2) (by omega)
    obtain ⟨w, w1, w2⟩ := (braidThirdLemma I n e.symm (rc o2) (rc o)).surjOn (a := T) (by
      change _ = mo _ _ _
      rw [mo, ← (hRk _ _ _ _).2 _ (isRank_of_strictMono e o h), ← (hRk _ _ _ _).2 _ (isRank_of_strictMono e2 o2 h2)]
      ext k; simp [e2])
    refine ⟨_, γ, ?_, p * profinitePathMap mk (Hat.of w), P.mul hp (P.map _ (hat_of_mem_paths w1)), ?_⟩
    · convert g1 using 1
      have : {k : Fin (n + 1) | i.1 ≤ k.1 ∧ k.1 < i + 2} = {i.succ, i.castSucc} := by
        ext k
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Fin.ext_iff, Fin.val_succ,
          Fin.val_castSucc]
        omega
      rw [this, image_pair]
      have q1 : braidPermutation n T i.succ = Fin.last n := Fin.ext (by
        rw [(hπ _).2 rfl, Fin.val_last]; omega)
      have q2 := (hπ i.castSucc).1 (Nat.lt_succ_self _)
      simp only [e2, Equiv.trans_apply, q1, q2]
    · rw [x3 i (w * discretePathClass γ * w⁻¹) (mul_mem_discretePathClasses₂ (mul_mem_discretePathClasses₂ w1 ⟨γ, rfl⟩) (inv_mem_discretePathClasses₂ w1))
        (by rw [hx, map_mul, map_mul, map_inv, w2, g2]; rfl)]
      simp only [map_mul, map_inv, cls]
      group

end PadicSections.GrothendieckTeichmullerTheory.T
