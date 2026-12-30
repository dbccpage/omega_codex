import Gln.ForMathlib.Probability.SampleSpace
import Gln.ForMathlib.Probability.Balanced

open Function Filter

namespace Discrete

variable {α β γ δ σ τ : Type} {I J : Finset Site}

abbrev tuple {σ : Type} {α : σ → Type} (E : ∀ i, SampleSpace → α i) : SampleSpace → ∀ i, α i :=
  fun ω i => E i ω

theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h

theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h

theorem factorsThrough_tuple {σ : Type} {α : σ → Type} (E : ∀ i, SampleSpace → α i) (i : σ) :
    (E i).FactorsThrough (tuple E) := fun _ _ h => congrFun h i

def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I

variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}

theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩

namespace Uniform

theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩

section

variable (h : Uniform E)
include h

theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩

theorem isLocal : IsLocal E := h.elim fun I ⟨π, _, eq⟩ => eq ▸ (isLocal_pattern I).comp π

theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)

theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective

theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩

theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ

theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg⟩ := g.exists_mem_localPermsOn
  obtain ⟨J, le, π, hπ, rfl⟩ :=
    ((eventually_ge_atTop I).and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_perm_smul_pattern (localPermsOn_mono le hg)
  exact ⟨J, π ∘ e, hπ.comp (.of_bijective e.bijective), congrArg (π ∘ ·) he⟩

end

theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, -, word_eq⟩ := exists_mem_localPermsOn_pattern e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (word_eq ω)⟩

theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst

theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd

theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) := h.comp isBalanced_swap

theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective)

theorem add [AddGroup α] (h : Uniform (pair E₁ E₂)) : Uniform (E₁ + E₂) := (h.shear id).fst

variable {α : σ → Type} {E : ∀ i, SampleSpace → α i} (h : Uniform (tuple E))
include h

theorem subfamily {i : τ → σ} (hi : Injective i) : Uniform (tuple fun t => E (i t)) :=
  h.comp (isBalanced_restrict hi)

theorem apply (i : σ) : Uniform (E i) := h.comp (isBalanced_eval i)

theorem splitAt (i : σ) : Uniform (pair (E i) (tuple fun j : {j // j ≠ i} => E j)) := by
  classical exact h.comp (.of_bijective (Equiv.piSplitAt i α).bijective)

end Uniform

variable (α) in
theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = Setoid.ker (pattern J) :=
  (exists_disjoint_pattern_equiv α I).imp fun J ⟨fresh, ⟨e⟩⟩ =>
    ⟨fresh, _, ⟨J, e, .of_bijective e.bijective, rfl⟩, Setoid.ext fun _ _ => e.injective.eq_iff⟩

theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ),
    Uniform (pair E E') ∧ Z.FactorsThrough E ∧ Z'.FactorsThrough E'

theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', h, .rfl, .rfl⟩

theorem uniform_pair_iff : Uniform (pair E E') ↔ Uniform E ∧ Uniform E' ∧ Independent E E' := by
  refine ⟨fun h => ⟨h.fst, h.snd, h.independent⟩,
    fun ⟨hE, hE', _, _, A, A', both, left, right⟩ => ?_⟩
  obtain ⟨_, _⟩ := And.intro hE.nonempty hE'.nonempty
  obtain ⟨⟨f, rfl⟩, f', rfl⟩ :=
    And.intro ((factorsThrough_iff E).1 left) ((factorsThrough_iff E').1 right)
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))

theorem independent_of_dependsOn_of_disjoint (hZ : DependsOn Z (I : Set Site))
    (hZ' : DependsOn Z' (J : Set Site)) (hIJ : Disjoint I J) : Independent Z Z' :=
  ⟨_, _, pattern I, pattern J, (uniform_pattern _).comp
    (.of_bijective (Equiv.piFinsetUnion Symbol hIJ).symm.bijective),
    dependsOn_iff_factorsThrough.1 hZ, dependsOn_iff_factorsThrough.1 hZ'⟩

theorem IsLocal.independent_unit (hZ : IsLocal Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI => independent_of_dependsOn_of_disjoint hI (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right I)

variable (α) in
theorem IsLocal.exists_uniform_independent [Finite α] [Nonempty α] (hY : IsLocal Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, independent_of_dependsOn_of_disjoint (dependsOn_iff_factorsThrough.2 reads.ge) hI fresh⟩

namespace Independent

theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, both, left, right⟩ => ⟨_, _, _, _, both.swap, right, left⟩

theorem left : Independent Z Z' → IsLocal Z :=
  fun ⟨_, _, _, _, both, left, _⟩ => both.fst.isLocal.of_factorsThrough left

theorem right (h : Independent Z Z') : IsLocal Z' := h.symm.left

theorem mono : Independent Z Z' → Y.FactorsThrough Z → Y'.FactorsThrough Z' → Independent Y Y' :=
  fun ⟨_, _, _, _, both, left, right⟩ hY hY' =>
    ⟨_, _, _, _, both, fun _ _ eq => hY (left eq), fun _ _ eq => hY' (right eq)⟩

theorem comp (h : Independent Z Z') (f : α → γ) (g : β → δ) : Independent (f ∘ Z) (g ∘ Z') :=
  h.mono (.comp_left .rfl f) (.comp_left .rfl g)

theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id

theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y :=
  h.mono .rfl (factorsThrough_pair_left Y Y')

theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' :=
  h.mono .rfl (factorsThrough_pair_right Y Y')

theorem exists_eq_comp (h : Independent Z Y) :
    ∃ (J : Finset Site) (T : SampleSpace → Pattern J) (f : _ → γ), Uniform T ∧
      Independent Z T ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, E, both, left, right⟩ := h
  obtain ⟨_, _, _⟩ : Finite δ ∧ Nonempty δ ∧ Nonempty γ := ⟨both.snd.finite, ⟨E 0⟩, ⟨Y 0⟩⟩
  obtain ⟨J, -, ⟨e⟩⟩ := exists_disjoint_pattern_equiv δ ∅
  obtain ⟨f, rfl⟩ := (factorsThrough_iff Y).1 right
  exact ⟨J, e.symm ∘ E, f ∘ e, both.snd.comp (.of_bijective e.symm.bijective),
    both.independent.mono left (.comp_left .rfl _), by simp [comp_def]⟩

theorem exists_fixing_dependsOn (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J : Finset Site, Disjoint I J ∧ DependsOn (g • Z') (J : Set Site) := by
  obtain ⟨_, δ, E, E', both : Uniform (pair E E'), left : Z.FactorsThrough E,
    right : Z'.FactorsThrough E'⟩ := h
  obtain ⟨K, hK : DependsOn E (K : Set Site)⟩ := both.fst.isLocal
  have : Finite δ := both.snd.finite
  have : Nonempty δ := both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern δ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have hJ : DependsOn W (J : Set Site) := dependsOn_iff_factorsThrough.2 reads.ge
  have target : Uniform (pair E W) :=
    uniform_pair_iff.2 ⟨both.fst, hW, independent_of_dependsOn_of_disjoint hK hJ hJK.symm⟩
  obtain ⟨g, fixes, moves⟩ : ∃ g : LocalPerm, g • E = E ∧ g • E' = W := by
    simpa only [LocalPerm.smul_pair_eq_iff] using both.exists_smul_eq target
  have factors : (g • Z').FactorsThrough W := moves ▸ fun _ _ agree => right agree
  exact ⟨g, smul_eq_self_of_factorsThrough left fixes, J, hJI.symm,
    fun _ _ agree => factors (hJ agree)⟩

theorem exists_fixing_smul_left (h : Independent Y Z) (hZ' : IsLocal Z') :
    ∃ g : LocalPerm, g • Z = Z ∧ Independent (g • Y) (pair Z Z') := by
  obtain ⟨I, hI⟩ := h.right.prodMk hZ'
  obtain ⟨g, fixes, J, hIJ, hJ⟩ := h.symm.exists_fixing_dependsOn I
  exact ⟨g, fixes, independent_of_dependsOn_of_disjoint hJ hI hIJ.symm⟩

end Independent

namespace Uniform

theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (J : Finset Site) (T : SampleSpace → Pattern J) (f : _ → γ), Uniform (pair E T) ∧ Y = f ∘ T :=
  have ⟨J, T, f, hT, apart, eq⟩ := hY.exists_eq_comp
  ⟨J, T, f, uniform_pair_iff.2 ⟨h, hT, apart⟩, eq⟩

theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩

theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regroupRingHom : Uniform (pair E (pair E' T)) :=
    joint.comp (.of_bijective (Equiv.prodAssoc ..).bijective)
  exact regroupRingHom.independent.comp id fun p => (f p.2, p.1)

section Tuple

variable {α : σ → Type} {E : ∀ i, SampleSpace → α i} (h : Uniform (tuple E))
include h

theorem independent_parts (P : σ → Prop) :
    Independent (tuple fun i : {i // P i} => E i) (tuple fun i : {i // ¬P i} => E i) := by
  classical exact independent (h.comp (.of_bijective (Equiv.piEquivPiSubtypeProd P α).bijective))

theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E i) (tuple fun j : s => E j) :=
  (h.independent_parts (· ∈ s)).symm.comp_left (· ⟨i, hi⟩)

end Tuple

variable [AddCommGroup α] [AddCommGroup β] {φ : α →+ β}

theorem add_ker {U : SampleSpace → φ.ker} {T : SampleSpace → α} (h : Uniform U)
    (hT : Independent U T)
    (image : Uniform (φ ∘ T)) : Uniform (T + Subtype.val ∘ U) := by
  obtain ⟨_, W, t, joint, rfl⟩ := h.exists_eq_comp_of_independent hT
  obtain ⟨_, r, bijective⟩ := joint.snd.isBalanced_of_comp (f := φ ∘ t) image
  refine joint.comp (f := fun p => t p.2 + p.1) ⟨_, (r ·.2), ?injective, ?onto⟩
  case injective =>
    intro (⟨u, (hu : φ u = 0)⟩, w) (⟨u', (hu' : φ u' = 0)⟩, w') eq
    obtain ⟨sum, rest⟩ : t w + u = t w' + u' ∧ r w = r w' := Prod.mk.inj eq
    obtain rfl : w = w' := bijective.1 (Prod.ext (by simpa [hu, hu'] using congrArg φ sum) rest)
    simpa [Subtype.ext_iff] using sum
  case onto =>
    intro (v, c)
    obtain ⟨w, same, rfl⟩ : ∃ w, φ (t w) = φ v ∧ r w = c := by simpa using bijective.2 (φ v, c)
    exact ⟨(⟨v - t w, by simp [same]⟩, w), by simp⟩

open QuotientAddGroup in
theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  obtain ⟨τ, r, bijective⟩ := IsBalanced.of_surjective_addMonoidHom
    (map Λ (Λ ⊔ Λ') (.id α) le_sup_left) (.of_comp (g := mk) mk_surjective)
  let ψ (x : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left x), map _ Λ' (.id α) inf_le_right x)
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    have right : -x + y ∈ Λ' := QuotientAddGroup.eq.1 (congrArg Prod.snd same)
    have left : (x : α ⧸ Λ) = y := bijective.1 <|
      Prod.ext (QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right right)) (congrArg Prod.fst same :)
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, right⟩
  have onto : Surjective ψ := fun (u, y) => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum⟩ := AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    exact ⟨↑(x + v), Prod.ext (congrArg r (mk_add_of_mem x hv))
      (QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv'))⟩
  exact ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩),
    Setoid.ext fun _ _ => bijective.1.eq_iff (a := mk' Λ _) (b := mk' Λ _)⟩

end Uniform

end Discrete
