import Gln.ForMathlib.Compatibility02.Lemmas

open Function

namespace Discrete

abbrev Site : Type := ℕ+ × ℕ

abbrev Symbol (n : Site) : Type := ZMod n.1

abbrev SampleSpace : Type := ∀ n : Site, Symbol n

abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n

def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n

variable {α β γ : Type*}

def IsLocal (X : SampleSpace → α) : Prop := ∃ I : Finset Site, DependsOn X (I : Set Site)

abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {Z : SampleSpace → γ} {I J : Finset Site}

theorem pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w

theorem eq_updateFinset_pattern {ω ω' : SampleSpace} (h : ∀ n ∉ I, ω' n = ω n) :
    ω' = updateFinset ω I (pattern I ω') := by
  funext n
  grind [updateFinset, pattern]

theorem pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩

theorem dependsOn_iff_factorsThrough : DependsOn X (I : Set Site) ↔ X.FactorsThrough (pattern I) :=
  _root_.dependsOn_iff_factorsThrough

theorem exists_eq_comp_pattern (hX : DependsOn X (I : Set Site)) : ∃ f, X = f ∘ pattern I :=
  have : Nonempty α := ⟨X 0⟩
  dependsOn_iff_exists_comp.1 hX

theorem dependsOn_pattern (I : Finset Site) : DependsOn (pattern I) (I : Set Site) :=
  fun _ _ h => funext fun n => h n n.2

def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I

theorem comp_ofPattern_comp_pattern (hX : DependsOn X (I : Set Site)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX fun _ mem => dif_pos mem

protected theorem IsLocal.exists_eq_comp_pattern (hX : IsLocal X) : ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ => exists_eq_comp_pattern

theorem IsLocal.eventually_comp_pattern (hX : IsLocal X) :
    ∀ᶠ I in Filter.atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  let ⟨I, hI⟩ := hX
  (Filter.eventually_ge_atTop I).mono fun _ le => comp_ofPattern_comp_pattern (hI.mono le)

theorem isLocal_pattern (I : Finset Site) : IsLocal (pattern I) := ⟨I, dependsOn_pattern I⟩

theorem IsLocal.const (a : α) : IsLocal fun _ => a := ⟨∅, fun _ _ _ => rfl⟩

theorem IsLocal.of_factorsThrough (hX : IsLocal X) (h : Y.FactorsThrough X) : IsLocal Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩

theorem IsLocal.comp (hX : IsLocal X) (f : α → β) : IsLocal (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f

theorem IsLocal.exists_dependsOn_and (hX : IsLocal X) (hY : IsLocal Y) :
    ∃ I : Finset Site, DependsOn X (I : Set Site) ∧ DependsOn Y (I : Set Site) := by
  obtain ⟨I, hI⟩ := hX
  obtain ⟨J, hJ⟩ := hY
  exact ⟨I ∪ J, hI.mono (by simp), hJ.mono (by simp)⟩

theorem IsLocal.prodMk (hX : IsLocal X) (hY : IsLocal Y) : IsLocal (pair X Y) := by
  obtain ⟨I, hI, hJ⟩ := hX.exists_dependsOn_and hY
  exact ⟨I, fun _ _ agree => Prod.ext (hI agree) (hJ agree)⟩

theorem IsLocal.add [Add α] (hX : IsLocal X) (hX' : IsLocal X') : IsLocal (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2

theorem IsLocal.sub [Sub α] (hX : IsLocal X) (hX' : IsLocal X') : IsLocal (X - X') :=
  (hX.prodMk hX').comp fun p => p.1 - p.2

theorem IsLocal.finite_range (hX : IsLocal X) : (Set.range X).Finite := by
  obtain ⟨I, hI⟩ := hX
  obtain ⟨f, rfl⟩ := exists_eq_comp_pattern hI
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)

theorem exists_disjoint_pattern_equiv (α : Type*) [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ Nonempty (Pattern J ≃ α) := by
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  exact ⟨{(⟨Nat.card α, Nat.card_pos⟩, l)}, by grind [Finset.disjoint_left],
    Finite.card_eq.1 (by simp)⟩

structure IsLocalPermOn (g : Equiv.Perm SampleSpace) (I : Finset Site) : Prop where
  apply_of_notMem : ∀ ω, ∀ n ∉ I, g ω n = ω n
  dependsOn : DependsOn (pattern I ∘ g) (I : Set Site)

namespace IsLocalPermOn

variable {g k : Equiv.Perm SampleSpace} (hg : IsLocalPermOn g I)
include hg

theorem exists_perm : ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, he⟩ := exists_eq_comp_pattern hg.dependsOn
  have surjective : Surjective (e ∘ pattern I) := he ▸ (pattern_surjective I).comp g.surjective
  exact ⟨.ofBijective e surjective.of_comp.bijective_of_finite, congrFun he⟩

theorem mul (hk : IsLocalPermOn k I) : IsLocalPermOn (g * k) I where
  apply_of_notMem ω n hn := (hg.apply_of_notMem _ n hn).trans (hk.apply_of_notMem ω n hn)
  dependsOn _ _ agree := hg.dependsOn fun n hn => congrFun (hk.dependsOn agree) ⟨n, hn⟩

theorem inv : IsLocalPermOn g⁻¹ I where
  apply_of_notMem ω n hn :=
    (hg.apply_of_notMem _ n hn).symm.trans (congrFun (g.apply_symm_apply ω) n)
  dependsOn ω ω' agree := by
    obtain ⟨e, he⟩ := hg.exists_perm
    have back (ω) : e (pattern I (g⁻¹ ω)) = pattern I ω := by simp [← he]
    exact e.injective (by rw [comp_apply, comp_apply, back, back, dependsOn_pattern I agree])

theorem mono (hIJ : I ⊆ J) : IsLocalPermOn g J where
  apply_of_notMem ω n hn := hg.apply_of_notMem ω n fun hI => hn (hIJ hI)
  dependsOn ω ω' hω := by
    funext n
    by_cases hn : n.1 ∈ I
    · exact congrFun (hg.dependsOn fun m hm => hω m (hIJ hm)) ⟨n, hn⟩
    · simpa [pattern, hg.apply_of_notMem _ n hn] using hω n n.2

end IsLocalPermOn

def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∃ I, IsLocalPermOn g I}
  one_mem' := ⟨∅, by simp, dependsOn_pattern ∅⟩
  mul_mem' := fun ⟨I, hI⟩ ⟨J, hJ⟩ => ⟨I ∪ J, (hI.mono (by simp)).mul (hJ.mono (by simp))⟩
  inv_mem' := .imp fun _ => .inv

abbrev LocalPerm : Type := localPerms

def localPermsOn (I : Finset Site) : Subgroup LocalPerm where
  carrier := {g | IsLocalPermOn g I}
  one_mem' := ⟨by simp, dependsOn_pattern I⟩
  mul_mem' := .mul
  inv_mem' := .inv

variable {g : LocalPerm}

theorem localPermsOn_mono (hIJ : I ⊆ J) : localPermsOn I ≤ localPermsOn J :=
  fun _ hg => IsLocalPermOn.mono hg hIJ

theorem LocalPerm.exists_mem_localPermsOn (g : LocalPerm) : ∃ I, g ∈ localPermsOn I := g.2

instance (I : Finset Site) : Finite (localPermsOn I) := by
  choose e he using fun g : localPermsOn I => IsLocalPermOn.exists_perm g.2
  refine Finite.of_injective e fun g h eq => ?_
  ext ω : 3
  rw [eq_updateFinset_pattern (g.2.apply_of_notMem ω),
    eq_updateFinset_pattern (h.2.apply_of_notMem ω), he, he, eq]

theorem exists_mem_localPermsOn_pattern (e : Equiv.Perm (Pattern I)) :
    ∃ g ∈ localPermsOn I, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) := by
  let g := (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongr (e.prodCongr 1)
  have word_eq (ω) : pattern I (g ω) = e (pattern I ω) := funext fun n => dif_pos n.2
  have hg : IsLocalPermOn g I :=
    ⟨fun _ _ hn => dif_neg hn, fun _ _ agree => by simp [word_eq, dependsOn_pattern I agree]⟩
  exact ⟨⟨g, I, hg⟩, hg, word_eq⟩

instance : MulAction LocalPerm (SampleSpace → α) where
  smul g X := X ∘ g.1.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : MulAction LocalPerm (Setoid SampleSpace) where
  smul g Y := Y.comap g.1.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem LocalPerm.smul_pair (g : LocalPerm) (X : SampleSpace → α) (Y : SampleSpace → β) :
    g • pair X Y = pair (g • X) (g • Y) := rfl

theorem LocalPerm.smul_pair_eq_iff {Y' : SampleSpace → β} :
    g • pair X Y = pair X' Y' ↔ g • X = X' ∧ g • Y = Y' := by
  simp [smul_pair, funext_iff, forall_and]

theorem smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)

theorem exists_perm_smul_pattern (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), g • pattern I = e ∘ pattern I :=
  (IsLocalPermOn.exists_perm (inv_mem hg)).imp fun _ => funext

theorem dependsOn_smul (hg : g ∈ localPermsOn I) (hX : DependsOn X (I : Set Site)) :
    DependsOn (g • X) (I : Set Site) := by
  intro ω ω' agree
  have word_eq : pattern I (g.1.symm ω) = pattern I (g.1.symm ω') :=
    (IsLocalPermOn.inv hg).dependsOn agree
  exact dependsOn_iff_factorsThrough.1 hX word_eq

theorem IsLocal.exists_dependsOn_mem_localPermsOn (hX : IsLocal X) (g : LocalPerm) :
    ∃ I : Finset Site, DependsOn X (I : Set Site) ∧ g ∈ localPermsOn I := by
  obtain ⟨I, hI⟩ := hX
  obtain ⟨J, hJ⟩ := g.exists_mem_localPermsOn
  exact ⟨I ∪ J, hI.mono (by simp), localPermsOn_mono Finset.subset_union_right hJ⟩

theorem IsLocal.smul (hX : IsLocal X) (g : LocalPerm) : IsLocal (g • X) := by
  obtain ⟨I, hI, hg⟩ := hX.exists_dependsOn_mem_localPermsOn g
  exact ⟨I, dependsOn_smul hg hI⟩

end Discrete
