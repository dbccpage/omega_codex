import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one continuous_hom_padicInt_ext_one)

theorem map_rel_eq_prod_of_commGroup {D R : Type} [Group D] [CommGroup R] {g n : ℕ} (κ : D →* R) (a b : Fin g → D) (c : Fin n → D) : κ (CuspidalExtension.rel a b c) = ∏ i, κ (c i) := by
  rw [CuspidalExtension.map_rel]; simp [CuspidalExtension.rel, List.prod_ofFn]

theorem isProPSurfaceGroup_genus_le {p : ℕ} [Fact p.Prime] {g h n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p g n P) (T : CuspidalExtension.ProPSurfaceGroup p h n P) : h ≤ g := by
  by_contra! H
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt H
  obtain ⟨U, ha, -, -⟩ := changeOfSurfaceGenerators_holds p (g + (d + 1)) n P T (Fin.append S.a fun _ => 1) (Fin.append S.b fun _ => 1) S.c (by rw [relator_append_one]; exact S.one)
    (S.dense.mono (SetLike.coe_subset_coe.2 (Subgroup.closure_mono (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | h)
      · exact .inl (.inl ⟨Fin.castAdd _ i, Fin.append_left ..⟩)
      · exact .inl (.inr ⟨Fin.castAdd _ i, Fin.append_left ..⟩)
      · exact .inr h))))
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨l, l1, -⟩ := (surfaceUniversalProperty_holds p _ n P U _ (padicPowersInProPGroups_holds p).2.1 (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [CuspidalExtension.rel])).exists
  have := l1 (Fin.natAdd g 0)
  rw [ha, Fin.append_right, map_one] at this
  exact absurd (congrArg toAdd this) zero_ne_one

theorem surfaceMarkingGenusComparison_holds : SurfaceMarkingGenusComparison := by
  intro p _ g h n P _ _ _ S T
  refine ⟨(isProPSurfaceGroup_genus_le T S).antisymm (isProPSurfaceGroup_genus_le S T), fun u hu i i' => ?_⟩
  have := (padicPowersInProPGroups_holds p).1
  let w : Fin n → ℤ_[p] := Pi.single i 1 - Pi.single i' 1
  obtain ⟨l, -, -, l1⟩ := (surfaceUniversalProperty_holds p _ n P T _ (padicPowersInProPGroups_holds p).2.1 (fun _ => 1) (fun _ => 1) (fun j => ofAdd (w j)) (by
    refine (map_rel_eq_prod_of_commGroup (MonoidHom.id _) _ _ _).trans ?_
    simp only [MonoidHom.id_apply]
    rw [← ofAdd_sum]; simp [w])).exists
  have h1 : ∀ j, l.toMonoidHom (S.c j (ofAdd 1)) = ofAdd (w j * u j) := fun j => by
    rw [← isConj_iff_eq.1 (l.toMonoidHom.map_isConj (hu j))]
    simpa using map_apply_ofAdd_eq_conj_of_one (T.c j) (.id _) l.toMonoidHom l.continuous (w j) 1 (by simpa using l1 j) (u j)
  have h2 := map_rel_eq_prod_of_commGroup l.toMonoidHom S.a S.b fun j => S.c j (ofAdd 1)
  rw [S.one, map_one] at h2
  simp only [h1] at h2
  rw [← ofAdd_sum] at h2
  replace h2 := congrArg toAdd h2
  simp [w, sub_mul, Pi.single_apply] at h2
  exact sub_eq_zero.1 h2.symm

theorem exists_isConj_prod_eq_of_perm {D I : Type} [Group D] {l l' : List I} (h : l.Perm l') : l.Nodup → ∀ x : I → D,
    ∃ y : I → D, (∀ i, IsConj (y i) (x i)) ∧ (l'.map y).prod = (l.map x).prod := by
  classical
  induction h with
  | nil => exact fun _ x => ⟨x, fun _ => .refl _, rfl⟩
  | @cons a l l' h ih =>
    intro hn x
    obtain ⟨y, y1, y2⟩ := ih hn.of_cons x
    refine ⟨Function.update y a (x a), fun i => ?_, ?_⟩
    · rcases eq_or_ne i a with rfl | o
      · rw [Function.update_self]
      · rw [Function.update_of_ne o]; exact y1 i
    · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← y2, Function.update_self,
        List.map_congr_left (l := l') (f := Function.update y a _) (g := y) fun i hi => Function.update_of_ne (by rintro rfl; exact hn.notMem (h.mem_iff.2 hi)) ..]
  | swap a b l =>
    intro hn x
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨Function.update x a (x b * x a * (x b)⁻¹), fun i => ?_, ?_⟩
    · rcases eq_or_ne i a with rfl | o
      · rw [Function.update_self]; exact (isConj_iff.2 ⟨_, rfl⟩).symm
      · rw [Function.update_of_ne o]
    · simp only [List.map_cons, List.prod_cons]
      rw [Function.update_self, Function.update_of_ne hn.1.1,
        List.map_congr_left (l := l) (f := Function.update x a _) (g := x) fun i hi => Function.update_of_ne (by rintro rfl; exact hn.2.1 hi) ..]
      group
  | trans h1 h2 i1 i2 =>
    intro hn x
    obtain ⟨y, y1, y2⟩ := i1 hn x
    obtain ⟨z, z1, z2⟩ := i2 (h1.nodup_iff.1 hn) y
    exact ⟨z, fun i => (z1 i).trans (y1 i), z2.trans y2⟩

theorem braid_exists_isProPSurfaceGroup_perm_cusps {p : ℕ} [Fact p.Prime] {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p g n P) (σ : Equiv.Perm (Fin n)) :
    ∃ T : CuspidalExtension.ProPSurfaceGroup p g n P, T.a = S.a ∧ T.b = S.b ∧ ∀ i, IsConj (T.c i (ofAdd 1)) (S.c (σ i) (ofAdd 1)) := by
  obtain ⟨y, y1, y2⟩ := exists_isConj_prod_eq_of_perm (Equiv.Perm.ofFn_comp_perm σ id).symm (List.nodup_ofFn.2 Function.injective_id) fun i => S.c i (ofAdd 1)
  choose c hc using fun i => ((padicPowersInProPGroups_holds p).2.2 P S.pro (y (σ i))).exists
  obtain ⟨T, h1, h2, h3⟩ := changeOfSurfaceGenerators_holds p g n P S S.a S.b c (by
      rw [← S.one]
      simp only [CuspidalExtension.rel, hc]
      rw [List.map_ofFn, List.map_ofFn] at y2
      exact congrArg _ y2)
    ((finite_quotients_auxiliary_lemma_holds p P S.pro _).1 fun l hl h => locallyConstant_hom_ext_of_dense_closure S.dense l 1 hl (IsLocallyConstant.const _) (by
      rintro x (o | ⟨i, rfl⟩)
      · exact h x (Subgroup.subset_closure (.inl o))
      · obtain ⟨i, rfl⟩ := σ.surjective i
        exact (isConj_iff_eq.1 (l.map_isConj (y1 _))).symm.trans (h _ (Subgroup.subset_closure (.inr ⟨i, hc i⟩)))))
  exact ⟨T, h1, h2, fun i => by rw [h3, hc]; exact y1 _⟩

theorem rel_eq_rel_comp_of_strictMono {D : Type} [Group D] {g n k : ℕ} (s : Fin k → Fin n) (hs : StrictMono s) (a b : Fin g → D) (w : Fin n → D) (h : ∀ i ∉ Set.range s, w i = 1) :
    CuspidalExtension.rel a b w = CuspidalExtension.rel a b fun i => w (s i) := by
  classical
  have e : List.ofFn s = (List.finRange n).filter (· ∈ Set.range s) :=
    List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_ofFn.2 fun _ _ h => hs h) ((List.pairwise_lt_finRange n).filter _) (by simp)
  have k : ∀ l : List (Fin n), ((l.filter (· ∈ Set.range s)).map w).prod = (l.map w).prod := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases o : x ∈ Set.range s
      · rw [List.filter_cons_of_pos (by simpa using o), List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using o), List.map_cons, List.prod_cons, ih, h x o, one_mul]
  rw [CuspidalExtension.rel, CuspidalExtension.rel, List.ofFn_eq_map (f := w), ← k, ← e, List.map_ofFn]; rfl

theorem orbifoldQuotientLemma1_holds : OrbifoldQuotientLemma1 := by
  intro p _ g n P F _ _ _ _ _ _ S φ a k s ⟨onto, ker⟩ h0 c1
  let σ := Tuple.sort s
  let r : Fin k → Fin n := s ∘ σ
  have hr : StrictMono r := (Tuple.monotone_sort s).strictMono_of_injective (s.injective.comp σ.injective)
  have e0 : Set.range r = Set.range s := σ.surjective.range_comp s
  rw [← e0] at c1
  replace h0 : ∀ i, a (r i) = 0 := fun i => h0 _
  have hq : Topology.IsQuotientMap φ := φ.continuous_toFun.isClosedMap.isQuotientMap φ.continuous_toFun onto
  suffices ∃ T : CuspidalExtension.ProPSurfaceGroup p g k F, T.a = φ ∘ S.a ∧ T.b = φ ∘ S.b ∧ T.c = fun i => φ.comp (S.c (r i)) by
    obtain ⟨T, h1, h2, h3⟩ := this
    obtain ⟨U, u1, u2, u3⟩ := braid_exists_isProPSurfaceGroup_perm_cusps T σ.symm
    exact ⟨U, u1.trans h1, u2.trans h2, fun i => by simpa [h3, r] using u3 i⟩
  refine ⟨⟨_, _, _, fun U => ?_, ?_, fun D _ _ hD u v w h => ?_⟩, rfl, rfl, rfl⟩
  · obtain ⟨e, he⟩ := S.pro (U.comap φ.toMonoidHom φ.continuous_toFun)
    exact ⟨e, (Subgroup.index_comap_of_surjective _ onto).symm.trans he⟩
  · have := congrArg φ.toMonoidHom S.one
    rw [map_one φ.toMonoidHom, CuspidalExtension.map_rel] at this
    exact (rel_eq_rel_comp_of_strictMono r hr _ _ _ c1).symm.trans this
  · have w1 : ∀ i, Function.extend r w 1 (r i) = w i := hr.injective.extend_apply _ _
    have w2 : ∀ i ∉ Set.range r, Function.extend r w 1 i = 1 := fun i o => Function.extend_apply' _ _ _ o
    have H := S.univ D hD u v (Function.extend r w 1) (by rw [rel_eq_rel_comp_of_strictMono r hr _ _ _ w2]; simpa only [w1] using h)
    obtain ⟨t, h1, h2, h3, h4⟩ := H.exists
    have hk : φ.toMonoidHom.ker ≤ t.ker := fun x hx => closure_minimal (t := (t.ker : Set P))
      (Subgroup.normalClosure_le_normal (by
        rintro _ ⟨i, rfl⟩
        by_cases o : i ∈ Set.range r
        · obtain ⟨i, rfl⟩ := o
          simp [h0]
        · let _ : TopologicalSpace D := ⊥
          have : DiscreteTopology D := ⟨rfl⟩
          exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one (t.comp (S.c i).toMonoidHom) 1 (h1.continuous.comp (S.c i).continuous) continuous_const
            ((h4 i).trans (w2 i o))) _)) (h1.isClosed_fiber 1) (ker.le hx)
    let f := φ.toMonoidHom.liftOfSurjective onto ⟨t, hk⟩
    have e : ∀ x, f (φ x) = t x := fun x => φ.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
    refine ⟨f, ⟨fun O => hq.isOpen_preimage.1 ?_, fun i => (e _).trans (h2 i), fun i => (e _).trans (h3 i), fun i => (e _).trans ((h4 _).trans (w1 i))⟩, ?_⟩
    · convert h1 O using 1
      ext x; simp [e]
    · rintro s' ⟨g1, g2, g3, g4⟩
      have := H.unique (y₁ := s'.comp φ.toMonoidHom) (y₂ := t) ⟨g1.comp_continuous φ.continuous_toFun, g2, g3, fun i => by
        by_cases o : i ∈ Set.range r
        · obtain ⟨i, rfl⟩ := o
          rw [w1]; exact g4 i
        · change s' (φ _) = _
          rw [c1 i o, w2 i o, map_one]⟩ ⟨h1, h2, h3, h4⟩
      ext y
      obtain ⟨x, rfl⟩ := onto y
      rw [e, ← this]; rfl
end ProPGrothendieck.OrbifoldSurfaceGroup
