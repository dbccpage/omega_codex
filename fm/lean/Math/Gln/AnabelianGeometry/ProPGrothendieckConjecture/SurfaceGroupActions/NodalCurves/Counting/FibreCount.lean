import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.GenusFormulas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem ncard_eq_sum_ncard_fibre_preimage {α V : Type} [Fintype V] {β : V → Type} (f : α → V) (g : ∀ v, β v → α) (gi : ∀ v, (g v).Injective) (h : ∀ v a, f a = v ↔ ∃ b, g v b = a) {s : Set α} (hs : s.Finite) :
    s.ncard = ∑ v, {b | g v b ∈ s}.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (gi v)]
  congr 1
  ext a
  simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h, Set.mem_image]
  exact ⟨fun ⟨m, b, e⟩ => ⟨b, e ▸ m, e⟩, fun ⟨b, m, e⟩ => ⟨e ▸ m, b, e⟩⟩
theorem ncard_option_eq_ncard_some_add_one {α : Type} {s : Set (Option α)} (hs : s.Finite) (n : none ∈ s) : s.ncard = {a | some a ∈ s}.ncard + 1 := by
  have e : s = insert none (some '' {a | some a ∈ s}) := by ext (_ | a) <;> simp [n]
  have f : {a | some a ∈ s}.Finite := hs.preimage (Option.some_injective _).injOn
  conv_lhs => rw [e]
  rw [Set.ncard_insert_of_notMem (by simp) (f.image _), Set.ncard_image_of_injective _ (Option.some_injective _)]
theorem sum_ncard_directions_sub_two {K k : Type} [Field K] [Field k] {π : K → k} {T : DiscTree₂ K} (sb : ∀ j l, rd π T j none = rd π T l none → j = l) {L : Set (Option (T.I × k))} (hL : L.Finite)
    (a : ∀ w ∈ L, ¬ IsAnnulusDirection π T w) (n : none ∈ L) : (∀ j, {ξ | rd π T j ξ ∈ L ∨ IsAnnulusDirection π T (rd π T j ξ)}.Finite) ∧
    ∑ j, (({ξ | rd π T j ξ ∈ L ∨ IsAnnulusDirection π T (rd π T j ξ)}.ncard : ℤ) - 2) = L.ncard - 2 := by
  have hA : {w | IsAnnulusDirection π T w}.Finite := finite_setOf_An
  have hW := hL.union hA
  have hQ : {q | some q ∈ L ∪ {w | IsAnnulusDirection π T w}}.Finite := hW.preimage (Option.some_injective _).injOn
  have f : ∀ j, {ξ | rd π T j ξ ∈ L ∨ IsAnnulusDirection π T (rd π T j ξ)}.Finite := fun j =>
    (((hQ.image Prod.snd).image some).insert none).subset (by rintro (_ | ξ) h; exacts [.inl rfl, .inr ⟨ξ, ⟨(j, ξ), h, rfl⟩, rfl⟩])
  have c1 := ncard_eq_sum_ncard_fibre_preimage (β := fun _ => k) Prod.fst Prod.mk (fun _ => Prod.mk_right_injective _) (fun v a => ⟨fun e => ⟨a.2, e ▸ rfl⟩, fun ⟨_, e⟩ => e ▸ rfl⟩) hQ
  have c2 := ncard_option_eq_ncard_some_add_one hW (.inl n)
  have c3 := Set.ncard_union_eq (t := {w | IsAnnulusDirection π T w}) (Set.disjoint_left.2 a) hL hA
  have c4 : {w | IsAnnulusDirection π T w}.ncard + 1 = Fintype.card T.I := by
    have : {w | IsAnnulusDirection π T w} = (rd π T · none) '' {T.o}ᶜ := Set.ext fun w => ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
    rw [this, Set.ncard_image_of_injective _ fun j l => sb j l, ← Set.ncard_singleton T.o, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have c5 : ∀ j, {ξ | rd π T j ξ ∈ L ∨ IsAnnulusDirection π T (rd π T j ξ)}.ncard = {b | (j, b) ∈ {q | some q ∈ L ∪ {w | IsAnnulusDirection π T w}}}.ncard + 1 := fun j => ncard_option_eq_ncard_some_add_one (f j) (by
    by_cases e : j = T.o
    · exact .inl (by simpa [rd, e] using n)
    · exact .inr ⟨j, e, rfl⟩)
  refine ⟨f, ?_⟩
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, Finset.sum_congr rfl fun j _ => c5 j, Finset.sum_add_distrib, ← c1]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul]
  omega
theorem cne_of_nrm_ga2_reg_cna : FunctionAndNormValues₂ → GaussValuationsDefectless → RegionValuesAndResidues → CNa → CNe := by
  intro nr ga rg ca K _ _ _ k _ _ _ O π hπ T B M Φ tk et L x hL ce n hB hδ
  obtain ⟨f, c⟩ := sum_ncard_directions_sub_two tk.sb hL (fun w m => (ce w m).1) n
  have u := (rg K k O π hπ T B tk).1
  have xi : Set.InjOn x L := fun w m w' m' e => (u (x w)).unique (ce w m).2.1 (e ▸ (ce w' m').2.1)
  have a := (ca K M).2 (hL.image x).toFinset fun P h => et P <| by
    rw [Set.Finite.mem_toFinset] at h
    have m : M.x ∈ P.1 := by_contra fun m => h ⟨none, n, by rw [(ce _ n).2.2.1 rfl, CoordinatisedFunctionField.xp, if_neg m]⟩
    refine ⟨m, fun b => h ?_⟩
    obtain ⟨w, i, -⟩ := u (some (CoordinatisedFunctionField.ev P M.x))
    exact ⟨w, hB _ b w i, by rw [(ce _ (hB _ b w i)).2.2.2 _ b i, CoordinatisedFunctionField.xp, if_pos m]⟩
  have b := fun v => (ca k (Φ.F v)).2 (f (Φ.i v)).toFinset fun P h => by_contra fun e => h ((Set.Finite.mem_toFinset _).2 (hδ ⟨v, P⟩ e))
  simp only [Set.Finite.mem_toFinset, ← Set.ncard_eq_toFinset_card] at a b
  have s := ncard_eq_sum_ncard_fibre_preimage (s := {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)}) Sigma.fst Sigma.mk (fun _ => sigma_mk_injective) (fun v a => ⟨fun e => e ▸ ⟨a.2, rfl⟩, fun ⟨_, e⟩ => e ▸ rfl⟩)
    (finite_setOf_dw_mem Φ nr (hL.union finite_setOf_An))
  rw [a, s, Nat.cast_sum, ← Finset.sum_add_distrib, xi.ncard_image, ← c, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun v _ => b v).trans ?_
  rw [← Finset.sum_fiberwise Finset.univ Φ.i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (ga K k O π hπ M _ _ _ Φ (fun j => (tk.ne j).1) j).1, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr (by congr) fun v m => by rw [(Finset.mem_filter.1 m).2]
end ProPGrothendieck.NodalCurveReduction
