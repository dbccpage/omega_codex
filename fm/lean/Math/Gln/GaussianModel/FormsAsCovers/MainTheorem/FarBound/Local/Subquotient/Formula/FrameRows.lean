import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.GenericWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.KernelFormula

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Seeds FormsAsCovers.Summit.Diagonal.Pairing Filter Topology Set
open GaussianFoundations.TestsBoundedBy (even odd)

variable {P P' ι α : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} (ℓ : Link X X') (S : Pairing X')

abbrev Index := ℕ × ℕ × ℕ

variable (X X') in
abbrev Terms := List ((Index → X.self.Fn) × (Index → X'.self.Fn))

abbrev Terms.at (L : Terms X X') (j : Index) := L.map (Prod.map (· j) (· j))

def Terms.value (L : Terms X X') (j : Index) : S.E := total S ((L.at j).map (Prod.map ℓ.fn id))

structure IsShape (q : Index → S.Rule) (list : Option α → Terms X X') (Z U : Set Site) : Prop where
  countable : U.Countable
  subset : Z ⊆ range odd ∧ U ⊆ range odd \ Z
  large : ¬Z.Countable ∧ ¬(range odd \ Z).Countable
  eq (j : Index) : (q j).den = (list none).value ℓ S j ∧ (q j).B = range fun a => (list (some a)).value ℓ S j
  mem (o : Option α) : ∀ p ∈ list o, p.1 ∈ fixedElements X Z ∧ p.2 ∈ boundedDegreeSequences X' ∧ ∀ j, Lies (range odd) (p.1 j) ∧ Lies U (p.2 j)

theorem range_large (J : Site ↪ Site) {C : Set Site} (c : C.Countable) : ¬(range J \ C).Countable := fun k =>
  sites_large (((k.union c).preimage J.injective).mono fun t _ => by simp)

variable {S} (f : Lined ι X X')

set_option maxHeartbeats 800000 in
theorem exists_shape (agree : ∀ w, S.x (X'.self.embed (f.x w)) = S.y (X'.self.embed (f.x w))) {T q}
    (h : f.alphabet.Shaped (S := S) T q) (sub : T ⊆ range odd) : ∃ (α : Type) (_ : Finite α) (list : Option α → _) (Z U : _), IsShape f.link S q list Z U := by
  obtain ⟨count, on, Z, spells⟩ := h
  obtain ⟨B, fin, eq, mem⟩ := f.exists_spelling agree (spells Z fun _ _ => .rfl)
  choose L good sum using fun o : Option B => @mem (o.elim (q · |>.den.1) (·.1)) (o.rec (.inl rfl) (.inr ·.2))
  have each o : ∀ p ∈ L o, ∃ C : Set Site, C.Countable ∧ (∀ Y, (∀ t ∈ C, t ∈ Y ↔ t ∈ Z) → p.1 ∈ fixedElements X Y) ∧ Lies C p.1 ∧ Lies (C \ Z) p.2 := fun p m => by
    obtain ⟨⟨A, a, x⟩, ⟨B, b, y⟩, C, l, c, z⟩ := And.intro (eventually_fixedElements (good o p m).1)
      (And.intro (exists_lies p.1) (lies_pi.2 fun j => (good o p m).2.2 j trivial : Lies Zᶜ p.2).exists_countable)
    exact ⟨_, a.union (b.union c), fun Y k => x Y (k · <| .inl ·), y.mono fun _ m => .inr (.inl m), z.mono fun _ m => ⟨.inr (.inr m), l m⟩⟩
  choose! C small near first second using each
  obtain ⟨U, few, all⟩ : ∃ U : Set Site, U.Countable ∧ ∀ o, ∀ p ∈ L o, C o p ⊆ U := have := fin.to_subtype
    ⟨_, countable_iUnion fun o => (L o).finite_toSet.countable.biUnion (small o), fun o _ m => subset_iUnion_of_subset o (subset_biUnion_of_mem m)⟩
  obtain ⟨γ, fix, into⟩ := Grand.Transport.exists_perm_into count few (O := range odd) (by simpa using range_large odd countable_empty)
  replace into : γ '' U ⊆ range odd := by rintro _ ⟨t, m, rfl⟩; by_cases k : t ∈ T; exacts [(fix t k).symm ▸ sub k, (into ⟨t, ⟨m, k⟩, rfl⟩).1]
  have large J := range_large (.trans J odd) (few.image γ)
  have same o j : Terms.value f.link S ((L o).map (γ • ·)) j = o.elim (q · |>.den.1) (·.1) j := by
    have lies : Lies T (o.elim (q · |>.den.1) (·.1) j) := o.rec (on j).den fun g => (on j).B _ (eq j ▸ mem_image_of_mem _ g.2)
    rw [← lies.fixed fix, ← sum]; simp [Terms.value, total, List.smul_sum, Function.comp_def]
  refine ⟨B, fin, fun o => (L o).map (γ • ·), γ '' (U ∩ Z) ∪ range (odd.trans odd) \ γ '' U, γ '' (U \ Z), (few.mono sdiff_subset).image _, ⟨?_, ?_⟩,
    ⟨fun k => large odd (k.mono subset_union_right), fun k => large even (k.mono ?_)⟩, fun j => ⟨(same none j).symm, by simp only [same, eq, image_eq_range]; rfl⟩,
    fun o => List.forall_mem_map.2 fun p m => ⟨?_, copy_boundedDegreeSequences γ (good o p m).2.1, fun j =>
      ⟨((lies_pi.1 (first o p m) j).image γ).mono ((image_mono (all o p m)).trans into), ((lies_pi.1 (second o p m) j).mono (sdiff_subset_sdiff_left (all o p m))).image γ⟩⟩⟩
  · exact union_subset ((image_mono inter_subset_left).trans into) fun _ ⟨⟨_, e⟩, _⟩ => ⟨_, e⟩
  · rintro _ ⟨t, m, rfl⟩; exact ⟨into ⟨t, m.1, rfl⟩, by simp [m.1, m.2]⟩
  · rintro _ ⟨⟨t, rfl⟩, n⟩
    exact ⟨⟨_, rfl⟩, (·.elim (n <| image_mono inter_subset_left ·) fun ⟨⟨_, e⟩, _⟩ => TestsBoundedBy.even_ne_odd _ _ (odd.injective e).symm)⟩
  rw [← γ.image_preimage (_ ∪ _)]
  exact copy_fixedElements γ (near o p m _ fun t i => by simp [all o p m i])

variable {K Ψ V : Type} [OpField K] [OpField Ψ] [Consts K Ψ] {Λ : Degrees K Ψ} {C : S.Contacts} [Fintype V]

theorem exists_close {r : V → ℝ → ENNReal} {p : V → ℝ → Prop} (mono : ∀ v, Monotone (r v)) (fin : ∀ v, ∀ t ≥ 0, r v t ≠ ⊤) (few : ∀ v, {t | 0 ≤ t ∧ ¬p v t}.Countable) {ε : ℝ}
    (pos : 0 < ε) : ∃ s : Bool → ℝ, s false < s true ∧ (∀ c, s c ∈ Icc 0 1 ∧ ∀ v, p v (s c)) ∧ ∀ v, (r v (s true)).toReal < (r v (s false)).toReal + ε := by
  have dense {a b : ℝ} (l : a < b) : ∃ t ∈ Ioo a b, ∀ v, (0 ≤ t → p v t) ∧ ContinuousAt (r v) t :=
    (((countable_iUnion fun v => (few v).union (mono v).countable_not_continuousAt).dense_compl ℝ).exists_between l).imp fun _ h => ⟨h.2, by simpa using h.1⟩
  obtain ⟨s, ⟨p, l⟩, good⟩ := dense one_pos
  obtain ⟨a, lt, near⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (nhdsWithin_le_nhds ((eventually_gt_nhds p).and (eventually_all.2 fun v =>
    (((ENNReal.tendsto_toReal (fin v s p.le)).comp (good v).2).add_const ε).eventually_const_lt (lt_add_of_pos_right _ pos))))
  obtain ⟨t, m, fine⟩ := dense lt
  exact ⟨Bool.rec t s, m.2, Bool.rec ⟨⟨(near m).1.le, m.2.le.trans l.le⟩, fun v => (fine v).1 (near m).1.le⟩ ⟨⟨p.le, l.le⟩, fun v => (good v).1 p.le⟩, (near m).2⟩

theorem exists_offsets (agree : ∀ w, S.x (X'.self.embed (f.x w)) = S.y (X'.self.embed (f.x w))) (δ : f.link.Lowering S Λ) (Θ : Thaws C) (free : S.IsFree)
    {A : V → P → ℝ} (cv : ∀ v, IsConvex (A v)) {ε : ℝ} (pos : 0 < ε) : letI r v (s : ℝ) := Rk.real ((f.link.under S).gen (A v + s • majorant)) ⊥
    ∃ s : Bool → ℝ, s false < s true ∧ (∀ c, s c ∈ Icc 0 1 ∧ ∀ v, f.IsFull S (A v + s c • majorant)) ∧ ∀ v, r v (s true) < r v (s false) + ε := by
  have large : IsLarge (majorant : P → ℝ) := ⟨1, one_pos, (one_smul ..).ge⟩
  have convex v {s : ℝ} (p : 0 ≤ s) : IsConvex (A v + s • majorant) := Divisors.add_mem (cv v) (Divisors.smul_mem p Divisors.majorant_mem)
  exact exists_close (r := fun v t => Rk ((f.link.under S).gen (A v + t • majorant)) ⊥) (p := fun v t => f.IsFull S (A v + t • majorant))
    (fun _ _ _ l => Rk.mono_left (gen_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right l large.nonneg)))) (fun v _ p => δ.finite (convex v p))
    (fun v => (f.countable_not_full agree δ Θ free large (A v)).mono fun _ m => And.intro (convex v m.1) m.2) pos

end FormsAsCovers.Summit.Far.Subquotient₃
