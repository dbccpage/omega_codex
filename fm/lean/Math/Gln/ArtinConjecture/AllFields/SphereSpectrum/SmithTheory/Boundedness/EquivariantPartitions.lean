import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.CochainDefs
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Bd
open Ch Topology Filter
open ArtinSoluble.Z.K hiding cob
variable {Γ I L Z : Type} [Group Γ] [MulAction Γ I] [AddCommGroup L] [DistribMulAction Γ L]

theorem cob_mv {γ : Γ} {c c' : List I → L} (h : ∀ s, s ≠ [] → c' (s.map (γ • ·)) = γ • c s) {s : List I} (l : 2 ≤ s.length) :
    cob c' (s.map (γ • ·)) = γ • cob c s := by
  rw [cob_map, ← cob_smul]
  exact cob_congr fun t _ e => h t (by rintro rfl; simp at e; omega)

def cob' (c : List I → L) (s : List I) : L := if 2 ≤ s.length then cob c s else 0

theorem cob'_eq {c : List I → L} {s : List I} (h : 2 ≤ s.length) : cob' c s = cob c s := if_pos h

theorem cob_cob' {c : List I → L} {s : List I} (h : 3 ≤ s.length) : cob (cob' c) s = 0 :=
  (cob_congr fun _ _ _ => cob'_eq (by omega)).trans cob_cob

theorem cob'_mv {γ : Γ} {c : List I → L} (h : ∀ s, s ≠ [] → c (s.map (γ • ·)) = γ • c s) (s : List I) : cob' c (s.map (γ • ·)) = γ • cob' c s := by
  by_cases l : 2 ≤ s.length <;> simp [cob', l, cob_mv h]

theorem shapiro {X : Type} [MulAction Γ X] (H : Subgroup Γ) {c : List I → L} {n : ℕ} (hc : ∀ γ ∈ H, ∀ s, s ≠ [] → c (s.map (γ • ·)) = γ • c s)
    (S N : X → List I → L → Prop) (hS : ∀ (γ : Γ) x s y, S x s y → S (γ • x) (s.map (γ • ·)) (γ • y))
    (hN : ∀ (γ : Γ) x s y, N x s y → N (γ • x) (s.map (γ • ·)) (γ • y))
    (h : ∀ x, ∃ e : List I → L, (∀ γ ∈ H, γ • x = x → ∀ s, s ≠ [] → e (s.map (γ • ·)) = γ • e s) ∧
      (∀ s, S x s (e s)) ∧ ∀ s, s.length = n + 2 → N x s (c s - cob e s)) :
    ∃ e : X → List I → L, (∀ γ ∈ H, ∀ x s, s ≠ [] → e (γ • x) (s.map (γ • ·)) = γ • e x s) ∧
      (∀ x s, S x s (e x s)) ∧ ∀ x s, s.length = n + 2 → N x s (c s - cob (e x) s) := by
  choose e eqv mem sol using h
  obtain ⟨r, inv, t⟩ : ∃ r : X → X, (∀ γ ∈ H, ∀ x, r (γ • x) = r x) ∧ ∀ x, ∃ t : H, t.1 • r x = x :=
    ⟨fun x => (Quotient.mk (MulAction.orbitRel H X) x).out, fun γ m x => congrArg _ (Quotient.sound ⟨⟨γ, m⟩, rfl⟩),
      fun x => (MulAction.orbitRel H X).symm (Quotient.mk_out x)⟩
  choose t ht using t
  refine ⟨fun x s => (t x).1 • e (r x) (s.map ((t x).1⁻¹ • ·)), fun γ m x s ne => ?_, fun x s => ?_, fun x s l => ?_⟩
  · have := eqv (r x) ((t (γ • x)).1⁻¹ * γ * t x) (mul_mem (mul_mem (inv_mem (t _).2) m) (t _).2)
      (by rw [mul_smul, mul_smul, ht, inv_smul_eq_iff, ← inv γ m, ht]) (s.map ((t x).1⁻¹ • ·)) (by simpa)
    simpa [inv γ m, Function.comp_def, mul_smul, eq_inv_smul_iff] using this
  · simpa [ht, Function.comp_def] using hS (t x) _ _ _ (mem (r x) (s.map ((t x).1⁻¹ • ·)))
  · have := hN (t x) _ _ _ (sol (r x) (s.map ((t x).1⁻¹ • ·)) (by simpa))
    rw [hc _ (inv_mem (t x).2) s (List.ne_nil_of_length_eq_add_one l)] at this
    simpa [ht, Function.comp_def, smul_sub, cob_smul, cob_map] using this

variable [TopologicalSpace Z] [MulAction Γ Z]

theorem exists_label [ContinuousConstSMul Γ Z] [TotallySeparatedSpace Z] [Finite Γ] {W : Set Z} (cp : IsCompact W)
    (h : ∀ z ∈ W, ∃ i : I, ∀ γ : Γ, γ • z = z → γ • i = i) :
    ∃ φ : Z → Option I, IsLocallyConstant φ ∧ (∀ (γ : Γ) z, φ (γ • z) = (φ z).map (γ • ·)) ∧ ∀ z ∈ W, (φ z).isSome := by
  refine cp.induction_on (p := fun W => ∃ φ : Z → Option I, IsLocallyConstant φ ∧ (∀ (γ : Γ) z, φ (γ • z) = (φ z).map (γ • ·)) ∧ ∀ z ∈ W, (φ z).isSome)
    ⟨fun _ => none, .const _, by simp⟩ (fun s t le ⟨φ, a, b, c⟩ => ⟨φ, a, b, fun z m => c z (le m)⟩) ?_ fun z m => ?_
  · rintro s t ⟨φ, a, b, c⟩ ⟨ψ, a', b', c'⟩
    exact ⟨_, a.comp₂ a' Option.or, by simp [b, b', Option.map_or], fun z m => by simpa using m.imp (c z) (c' z)⟩
  obtain ⟨i, hi⟩ := h z m
  have (γ : Γ) : ∃ O, IsClopen O ∧ z ∈ O ∧ ∀ y ∈ O, γ • y ∈ O → γ • i = i := by
    by_cases e : γ • z = z
    · exact ⟨_, isClopen_univ, trivial, fun _ _ _ => hi γ e⟩
    obtain ⟨O, o, a, b⟩ := exists_isClopen_of_totally_separated e
    exact ⟨_, (o.preimage (continuous_const_smul γ)).diff o, ⟨a, b⟩, fun y a b => (b.2 a.1).elim⟩
  choose O o mem sep using this
  have cl := isClopen_iInter_of_finite o
  let F (f : Γ → Prop) : Option I := if h : ∃ g, f g then some (h.choose • i) else none
  have key (y) (g : Γ) (m : g⁻¹ • y ∈ ⋂ γ, O γ) : F (fun g => g⁻¹ • y ∈ ⋂ γ, O γ) = some (g • i) := by
    have ex : ∃ g : Γ, g⁻¹ • y ∈ ⋂ γ, O γ := ⟨g, m⟩
    refine (dif_pos ex).trans (congrArg _ ?_)
    rw [← inv_smul_eq_iff, ← mul_smul]
    exact sep _ _ (Set.mem_iInter.1 ex.choose_spec _) (by rw [mul_smul, smul_inv_smul]; exact Set.mem_iInter.1 m _)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (cl.2.mem_nhds (Set.mem_iInter.2 mem)), fun y => F fun g => g⁻¹ • y ∈ ⋂ γ, O γ, ?_, fun γ y => ?_, fun y m => ?_⟩
  · refine IsLocallyConstant.comp ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_) F
    simp only [funext_iff, eventually_all, eq_iff_iff]
    intro g
    have := cl.preimage (continuous_const_smul g⁻¹)
    by_cases m : g⁻¹ • y ∈ ⋂ γ, O γ
    · exact (this.2.eventually_mem m).mono fun _ k => iff_of_true k m
    · exact (this.compl.2.eventually_mem m).mono fun _ k => iff_of_false k m
  · beta_reduce
    obtain ⟨g, m⟩ | k := em (∃ g : Γ, g⁻¹ • y ∈ ⋂ γ, O γ)
    · rw [key y g m, key _ (γ * g) (by simpa [mul_smul] using m), mul_smul]; rfl
    · simp only [F]
      rw [dif_neg k, dif_neg fun ⟨g, m⟩ => k ⟨γ⁻¹ * g, by simpa [mul_smul] using m⟩]; rfl
  · beta_reduce; rw [key y 1 (by simpa using m)]; rfl

variable (Γ L Z) in
structure Cut where
  cut : Set Z → L →+ L
  inter : ∀ {U V}, IsClopen U → IsClopen V → ∀ x, cut U (cut V x) = cut (U ∩ V) x
  union : ∀ {U V}, IsClopen U → IsClopen V → Disjoint U V → ∀ x, cut (U ∪ V) x = cut U x + cut V x
  smul : ∀ {U}, IsClopen U → ∀ (γ : Γ) x, γ • cut U x = cut (γ • U) (γ • x)

namespace Cut
variable (C : Cut Γ L Z) {U V O O' W : Set Z} {x : L}

@[simp] theorem empty : C.cut ∅ x = 0 := by simpa using C.union isClopen_empty isClopen_empty (by simp) x

theorem of_subset (u : IsClopen U) (v : IsClopen V) (le : U ⊆ V) (h : C.cut U x = x) : C.cut V x = x := by
  rw [← h, C.inter v u, Set.inter_eq_right.2 le]

theorem zero_of_subset (u : IsClopen U) (v : IsClopen V) (le : U ⊆ V) (h : C.cut V x = 0) : C.cut U x = 0 := by
  rw [← Set.inter_eq_left.2 le, ← C.inter u v, h, map_zero]

def SupportedInSet (O : Set Z) : AddSubgroup L where
  carrier := {x | ∃ U, IsClopen U ∧ U ⊆ O ∧ C.cut U x = x}
  zero_mem' := ⟨∅, isClopen_empty, by simp⟩
  neg_mem' := by simp
  add_mem' := fun ⟨U, u, a, b⟩ ⟨V, v, a', b'⟩ => ⟨_, u.union v, Set.union_subset a a', by
    rw [map_add, C.of_subset u (u.union v) (by simp) b, C.of_subset v (u.union v) (by simp) b']⟩

theorem on_mono (le : O ⊆ O') : C.SupportedInSet O ≤ C.SupportedInSet O' := fun _ ⟨U, u, a, b⟩ => ⟨U, u, a.trans le, b⟩
theorem cut_mem (u : IsClopen U) (le : U ⊆ O) : C.cut U x ∈ C.SupportedInSet O := ⟨U, u, le, by simp [C.inter u u]⟩
theorem cut_mem' (u : IsClopen U) : x ∈ C.SupportedInSet O → C.cut U x ∈ C.SupportedInSet O := fun ⟨V, v, a, b⟩ =>
  ⟨V, v, a, by rw [C.inter v u, Set.inter_comm, ← C.inter u v, b]⟩
theorem cut_eq (u : IsClopen U) : x ∈ C.SupportedInSet U → C.cut U x = x := fun ⟨_, v, a, b⟩ => C.of_subset v u a b

variable [ContinuousConstSMul Γ Z]

theorem _root_.ArtinAllFields.SphereSpectrum.SmithTheory.Bd.clopen_smul (u : IsClopen U) (γ : Γ) : IsClopen (γ • U) := ⟨u.1.smul γ, u.2.smul γ⟩

theorem smul_mem {γ : Γ} (h : ∀ z ∈ O, γ • z ∈ O') : x ∈ C.SupportedInSet O → γ • x ∈ C.SupportedInSet O' := fun ⟨U, u, a, b⟩ =>
  ⟨_, clopen_smul u γ, Set.smul_set_subset_iff.2 fun z m => h z (a m), by rw [← C.smul u, b]⟩

structure IsPart (H : Subgroup Γ) {J : Type} [MulAction H J] (W : Set Z) (F : Finset J) (P : J → Set Z) : Prop where
  clopen : ∀ i, IsClopen (P i)
  le : ∀ i, P i ⊆ W
  disj : ∀ {i j z}, z ∈ P i → z ∈ P j → i = j
  eqv : ∀ (γ : H) i, P (γ • i) = γ.1 • P i
  mem : ∀ i, i ∈ F ↔ (P i).Nonempty
  sum : ∀ x, ∑ i ∈ F, C.cut (P i) x = C.cut W x

variable [TotallySeparatedSpace Z]

theorem exists_part (H : Subgroup Γ) [Finite H] {J : Type} [MulAction H J] (cp : IsCompact W) (cl : IsClopen W) (st : ∀ γ ∈ H, ∀ z ∈ W, γ • z ∈ W)
    (h : ∀ z ∈ W, ∃ i : J, ∀ γ : H, γ.1 • z = z → γ • i = i) : ∃ (F : Finset J) (P : _), C.IsPart H W F P := by
  have : ContinuousConstSMul H Z := ⟨fun γ => continuous_const_smul γ.1⟩
  obtain ⟨φ, lc, eqv, so⟩ := exists_label (Γ := H) cp h
  have fin : (φ '' W).Finite := by
    let _ : TopologicalSpace (Option J) := ⊥
    have := discreteTopology_bot (Option J)
    exact (cp.image lc.continuous).finite_of_discrete
  have o (T : Set (Option J)) : IsClopen (W ∩ φ ⁻¹' T) := cl.inter ⟨⟨lc Tᶜ⟩, lc T⟩
  refine ⟨fin.toFinset.eraseNone, fun i => W ∩ φ ⁻¹' {some i}, fun _ => o _, by simp, fun a b => Option.some.inj (a.2.symm.trans b.2),
    fun γ i => ?_, by simp [Set.Nonempty], fun x => ?_⟩
  · ext z
    obtain ⟨z, rfl⟩ := MulAction.surjective γ.1 z
    rw [Set.smul_mem_smul_set_iff]
    exact and_congr ⟨fun m => by simpa using st _ (inv_mem γ.2) _ m, st _ γ.2 _⟩ (show φ (γ • z) = _ ↔ _ by simp [eqv])
  · have (F : Finset J) : ∑ i ∈ F, C.cut (W ∩ φ ⁻¹' {some i}) x = C.cut (W ∩ φ ⁻¹' (some '' F)) x := by
      induction F using Finset.induction with
      | empty => simp
      | insert i F n ih =>
        rw [Finset.sum_insert n, ih, ← C.union (o _) (o _) (by simp +contextual [Set.disjoint_left, n]), ← Set.inter_union_distrib_left,
          ← Set.preimage_union]
        simp [Set.image_insert_eq]
    rw [this, Set.inter_eq_left.2 fun z m => ?_]
    obtain ⟨i, e⟩ := Option.isSome_iff_exists.1 (so z m)
    exact ⟨i, by simpa using ⟨z, m, e⟩, e.symm⟩

theorem exists_norm (K : Subgroup Γ) [Finite K] (cp : IsCompact W) (le : O ⊆ W) (free : ∀ γ ∈ K, ∀ z ∈ O, γ • z = z → γ = 1) (m : x ∈ C.SupportedInSet O)
    (inv : ∀ γ ∈ K, γ • x = x) : ∃ y ∈ C.SupportedInSet O, ∑ᶠ γ : K, γ.1 • y = x := by
  obtain ⟨U, u, a, b⟩ := id m
  have cl := isClopen_iUnion_of_finite fun γ : K => clopen_smul u γ.1
  obtain ⟨F, P, h⟩ := C.exists_part K (J := K) (isCompact_iUnion fun γ : K => (cp.of_isClosed_subset u.1 (a.trans le)).smul γ.1) cl
    (by rintro γ k _ ⟨_, ⟨δ, rfl⟩, z, m, rfl⟩; exact Set.mem_iUnion.2 ⟨⟨γ, k⟩ * δ, z, m, mul_smul ..⟩) (by
      rintro _ ⟨_, ⟨δ, rfl⟩, z, m, rfl⟩
      refine ⟨δ, fun γ e => Subtype.ext (inv_mul_eq_one.1 (free _ (δ⁻¹ * (γ * δ)).2 z (a m) ?_)).symm⟩
      simpa [mul_smul, inv_smul_eq_iff] using e)
  refine ⟨_, C.cut_mem' (h.clopen 1) m, ?_⟩
  have (γ : K) : γ.1 • C.cut (P 1) x = C.cut (P γ) x := by rw [C.smul (h.clopen 1), inv _ γ.2, ← h.eqv, smul_eq_mul, mul_one]
  simp only [this]
  rw [finsum_eq_sum_of_support_subset (s := F), h.sum, C.of_subset u cl (Set.subset_iUnion_of_subset 1 (by simp)) b]
  exact fun γ n => (h.mem γ).2 (Set.nonempty_iff_ne_empty.2 fun e => n (by simp [e]))

end ArtinAllFields.SphereSpectrum.SmithTheory.Bd.Cut
