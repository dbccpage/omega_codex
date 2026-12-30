import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Combinatorics
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.ExtensionByZero
noncomputable section
open scoped Classical Pointwise
open Matrix Function Topology
namespace ArtinAllFields.Cx
open Ch Lc
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}
  {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types} {F : CoordSubspace K (n + 1)} {a g : GA K (n + 1)}

namespace End
open EndAndLeviPositions (lo lo_succ lo_of_subset lo_congr lo_ext pos_subset spec_iff sl)

theorem of_congr {Γ I : Type} {Φ : Sys R Γ I W} {s f f'} (h : f ∈ Φ.sub s) (h' : f' ∈ Φ.sub s) (e : f - f' ∈ Φ.null s) : Φ.of s f = Φ.of s f' := by
  have := (Φ.isCo_of.lin s).add _ (sub_mem h h') _ h'
  rwa [sub_add_cancel, Sys.of_null e, zero_add] at this

theorem allow_mono (le : E ⊆ E') : X.allow S (step n 𝓘 E) ⊆ X.allow S (step n 𝓘 E') :=
  fun _ h => ⟨h.1, fun T s => (h.2 T s).imp_right fun m => Set.image_mono le m⟩

theorem support_step_mono (le : E ⊆ E') {s : List (SubspaceFlagVertex K (n + 1))} : X.alive (X.allow S (step n 𝓘 E)) s ⊆ X.alive (X.allow S (step n 𝓘 E')) s :=
  fun _ h F sh => (h F sh).imp_right (.imp_right fun m => allow_mono le m)

theorem lo_le (I : Finset ℕ) (i j) : lo I j ≤ lo I i + (j - i) := by
  rw [← Nat.card_Ico]
  refine (Finset.card_le_card fun k => ?_).trans (Finset.card_union_le _ _)
  simp +contextual; omega

variable (X S 𝓘) in
def Keeps (g : GA K (n + 1)) : Prop := ∀ E F a, X.Allows (X.allow S (step n 𝓘 E)) F (a * g) ↔ X.Allows (X.allow S (step n 𝓘 E)) F a

theorem keeps_tri (h : ∀ v ∈ S, (evG v g).val.BlockTriangular id) : Keeps X S 𝓘 g := fun E F a => by
  have e (v) (hv : v ∈ S) : X.pos F (a * g) v = X.pos F a v := X.pos_tri F a fun i j l => h v hv l
  simp +contextual only [Side.Allows, Side.allow, Set.mem_setOf_eq, Side.HasType, Side.Spec, IsStd, e]

theorem keeps_part (h : g.val.BlockTriangular id) : Keeps X S 𝓘 (part S g) := keeps_tri fun v hv => by
  rw [evalGL_part, if_pos hv]; exact h.map (ev v)

theorem tri_of_isTri {g : GA K n} {t} (h : X.IsTri g t) : g.val.BlockTriangular id := fun i j l => by
  rw [h i j l.le, nat_diag, val_diag]; exact diagonal_apply_ne _ l.ne'

theorem tri_succ (h : ∀ i j : Fin n, j < i → g.val i.castSucc j.castSucc = 0) (k : ∀ j : Fin n, g.val (.last n) j.castSucc = 0) : g.val.BlockTriangular id := by
  intro i j l
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (a := j) l)
  induction i using Fin.lastCases
  exacts [k j, h _ _ l]

theorem keeps_levi (lev : IsLev p S) (e : 𝓘.all = ∅) (g : GA K n) : Keeps X S 𝓘 (levi (g, 1)) := by
  intro E F
  suffices ∀ g a, X.Allows (X.allow S (step n 𝓘 E)) F a → X.Allows (X.allow S (step n 𝓘 E)) F (a * levi (g, 1)) from fun a =>
    ⟨fun h => by simpa only [mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_one, Prod.mk_one_one, map_one] using this g⁻¹ _ h, this g a⟩
  intro g a
  have last (a v) : n ∈ X.pos F a v ↔ ((∃ x, (evG v a).val *ᵥ x ∈ X.loc F v ∧ x (.last n) ≠ 0) ↔ v ∉ X.P) :=
    (Finset.mem_map' Fin.valEmbedding (a := .last n)).trans (by simp [val_evalGL, (Fin.le_last _).not_gt])
  have same (v) : n ∈ X.pos F (a * levi (g, 1)) v ↔ n ∈ X.pos F a v := by
    rw [last, last, map_mul, evalGL_levi, map_one]
    have l (x) : ((levi (evG v g, 1)).val *ᵥ x) (.last n) = x (.last n) := by simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
    conv_rhs => rw [(mulVec_surjective_iff_isUnit.2 (levi (evG v g, 1)).isUnit).exists]
    simp only [l, mulVec_mulVec, Units.val_mul]
  generalize a * levi (g, 1) = a' at same
  refine .imp_right (.imp_right ?_)
  rintro ⟨⟨T, hT, t⟩, st⟩
  have ext : lo T n = 0 ∨ lo T n = n := by
    obtain h | h | h := hT
    · exact (e ▸ h : _ ∈ (∅ : Set _)).elim
    · exact .inl (congrArg Finset.card h)
    · exact .inr ((congrArg Finset.card h).trans (Finset.card_range n))
  have key (v) (hv : v ∈ S) (i) : sl X v T i ≤ sl X v (X.pos F a' v) i ∧
      (lo (X.pos F a' v) n = lo T n → lo (X.pos F a' v) i = lo T i → lo (X.pos F a v) i = lo T i) := by
    have top (i) (l : n + 1 ≤ i) : lo (X.pos F a' v) i = lo (X.pos F a v) i := by
      rw [lo_of_subset (pos_subset ..) l, lo_of_subset (pos_subset ..) l, X.card_pos, X.card_pos]
    have eq := top _ le_rfl
    simp only [lo_succ, same, add_left_inj] at eq
    have f (I) : lo I i ≤ i ∧ _ ∧ _ := ⟨by simpa [lo] using lo_le I 0 i, lo_le I i n, lo_le I n i⟩
    have h₁ := (spec_iff.1 t v hv).2 i
    have h₂ := (spec_iff.1 t v hv).2 n
    have := f T; have := f (X.pos F a v); have := f (X.pos F a' v); have := top i
    simp only [sl] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ <;> omega
  have t' : X.HasType S (X.pos F a') T := spec_iff.2 fun v hv => ⟨(t v hv).1.trans (by rw [X.card_pos, X.card_pos]), fun i => (key v hv i).1⟩
  refine ⟨⟨T, hT, t'⟩, fun T' s => ?_⟩
  obtain rfl := X.type_unique lev s t'
  exact st _ fun v hv => lo_ext fun i => (key v hv i).2 (by rw [s v hv]) (by rw [s v hv])

variable [Algebra ℤ_[p] R]

theorem ind_iff {f : GA K (n + 1) → W} : (∀ x, (fun a => f (x * part S a)) ∈ X.ind S π χ) ↔ f ∈ X.ind S π χ := by
  refine ⟨fun h x => ?_, fun h x a => ?_⟩
  · simpa only [one_mul, part_part, Set.inter_self, map_one, mul_one] using h x 1
  · simpa only [(part S).map_mul, part_part, Set.inter_self, mul_assoc] using h (x * part S a)

theorem isMap_ends : (X.endPart S b π χ 𝓘).IsMap (X.ends S π χ 𝓘 E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _ m => ⟨m.1, fun a ha => m.2 a (support_step_mono (Set.empty_subset _) (by rwa [List.map_id] at ha))⟩, fun _ _ _ _ m a ha => m a (support_step_mono (Set.subset_univ E) (by rwa [List.map_id] at ha))⟩

theorem isMap_high : (X.endPart S b π χ 𝓘).IsMap (X.high S π χ 𝓘 E) id id id :=
  ⟨fun _ _ => rfl, (isMap_ends (E := E)).lin, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, isMap_ends.null⟩

theorem isMap_res (le : E ⊆ E') : (X.ends S π χ 𝓘 E').IsMap (X.ends S π χ 𝓘 E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => by rwa [List.map_id],
    fun _ _ _ _ m a ha => m a (support_step_mono le (by rwa [List.map_id] at ha))⟩
end End

namespace Side.IsStep
open End
variable [Algebra ℤ_[p] R] (h : X.IsStep S π χ 𝓘)
include h

theorem allows_iff : X.Allows (X.allow S (step n 𝓘 E)) F a ↔
    X.Allows (X.allow S (step n 𝓘 ∅)) F a ∨ ∃ b ∈ E, IsStd S (X.pos F a) (endType n b) := by
  rw [← Set.union_diff_cancel (allow_mono E.empty_subset), X.allow_diff h.lev h.proper]
  simp only [Allows, Set.mem_union, or_assoc, Set.mem_setOf_eq]

theorem finrank_of_std {T} (s : IsStd S (X.pos F a) T) : Module.finrank K F = T.card := (EndAndLeviPositions.type_subset h.lev (EndAndLeviPositions.std_type s)).2.symm

theorem not_allows (s : IsStd S (X.pos F a) (endType n b)) : ¬ X.Allows (X.allow S (step n 𝓘 ∅)) F a := by
  have e := h.finrank_of_std s
  have := h.pos
  rintro (rfl | rfl | m)
  · cases b <;> simp [endType] at e; omega
  · cases b <;> simp [endType] at e; omega
  · exact ((X.allow_diff h.lev h.proper {b}).ge ⟨b, rfl, s⟩).2 m

theorem exists_std {s} (m : a ∈ X.alive (X.allow S (step n 𝓘 E)) s) (k : a ∉ X.alive (X.allow S (step n 𝓘 E')) s) :
    ∃ b ∈ E, b ∉ E' ∧ ∃ F, Shares s F ∧ IsStd S (X.pos F a) (endType n b) := by
  obtain ⟨F, sh, k⟩ := not_forall₂.1 k
  rw [h.allows_iff, not_or] at k
  obtain ⟨b, hb, st⟩ := (h.allows_iff.1 (m F sh)).resolve_left k.1
  exact ⟨b, hb, fun m => k.2 ⟨b, m, st⟩, F, sh, st⟩

theorem end_unique {s : List (SubspaceFlagVertex K (n + 1))} (ne : s ≠ []) {b'} : (∃ F, Shares s F ∧ IsStd S (X.pos F a) (endType n b)) →
    (∃ F, Shares s F ∧ IsStd S (X.pos F a) (endType n b')) → b = b' := by
  rintro ⟨F, sh, st⟩ ⟨F', sh', st'⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨v, hv, -⟩ := EndAndLeviPositions.sides X h.lev
  have := (x.chain.total (sh x hx) (sh' x hx)).imp (EndAndLeviPositions.pos_mono X · a v) (EndAndLeviPositions.pos_mono X · a v)
  rw [st v hv, st' v hv] at this
  cases b <;> cases b' <;> simp [endType, h.pos] at this ⊢ <;> simpa using congr(n ∈ $this)

theorem indicator_mem {f} (hf : f ∈ coef S (cong p K _) (X.ind S π χ)) {Y : Set (GA K (n + 1))} (r : ∀ g, Keeps X S 𝓘 g → ∀ a, a * g ∈ Y ↔ a ∈ Y)
    (l : ∀ᶠ x in 𝓝 1, ∀ a, x * a ∈ Y ↔ a ∈ Y) : Y.indicator f ∈ coef S (cong p K _) (X.ind S π χ) := by
  obtain ⟨i, u, sm, C, c, z⟩ := hf
  have tri {g : GA K n} (t : g.val.BlockTriangular id) (k) := r _ (keeps_part (g := levi (g, k)) (tri_succ (fun i j l => (levi_cc ..).trans (t l)) (by simp)))
  refine ⟨ind_iff.2 fun a => ?_, fun x hx a => ?_, (l.and sm).mono fun x m a => by simp only [Set.indicator, m.1, m.2], C, c, fun a m => by simp [z a m]⟩
  · obtain ⟨i₁, i₂, i₃⟩ := ind_iff.1 i a
    refine ⟨fun w => ?_, fun k => ?_, ?_⟩
    · simp only [Set.indicator, i₁, r _ (keeps_part (g := rad true w) (tri_succ (fun i j l => by simp [l.ne']) (by simp)))]
    · simp only [Set.indicator, i₂, tri (g := 1) blockTriangular_one, smul_ite, smul_zero]
    · obtain ⟨δ, rfl⟩ | e := h.cut
      · intro x t hx g
        have := tri (g := part S x) (fun i j l => by simp [val_part, tri_of_isTri hx l, one_apply_ne (ne_of_gt l : i ≠ j)]) 1 (a * part S (levi (g, 1)))
        rw [mul_assoc, ← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one] at this
        simp only [Set.indicator, this]
        split_ifs
        exacts [i₃ x t hx g, by simp only [smul_zero]]
      · have this (g) : a * part S (levi (g, 1)) ∈ Y ↔ a ∈ Y := by rw [part_levi, map_one]; exact r _ (keeps_levi h.lev e _) a
        by_cases m : a ∈ Y <;> simp only [Set.indicator, this, m, if_true, if_false, smul_zero]
        exacts [i₃, π.zero_mem]
  · simp only [Set.indicator, u x hx, r (part Sᶜ x) (keeps_tri fun v hv => by simpa [hv] using blockTriangular_one)]

theorem exists_cut (E E') (P P' : CoordSubspace K (n + 1) → Prop) {f} (hf : f ∈ coef S (cong p K _) (X.ind S π χ)) :
    let Z := {a | ∀ F, P F → X.Allows (X.allow S (step n 𝓘 E)) F a}
    let Z' := {a | ∀ F, P' F → X.Allows (X.allow S (step n 𝓘 E')) F a}
    (∀ a ∈ Z, a ∈ Z' → f a = 0) → ∃ f' ∈ coef S (cong p K _) (X.ind S π χ), (∀ a ∈ Z, f' a = 0) ∧ ∀ a ∈ Z', f' a = f a := by
  intro Z Z' z
  have cl (E) (P : CoordSubspace K (n + 1) → Prop) : IsClosed {a | ∀ F, P F → X.Allows (X.allow S (step n 𝓘 E)) F a} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun F => isClosed_iInter fun _ => X.isClosed_allows h.lev.finite (X.isSupp_allow h.lev) F
  have k {g} (k : Keeps X S 𝓘 g) (a) : a * g ∈ Z ↔ a ∈ Z := forall₂_congr fun F _ => k E F a
  have k' {g} (k : Keeps X S 𝓘 g) (a) : a * g ∈ Z' ↔ a ∈ Z' := forall₂_congr fun F _ => k E' F a
  obtain ⟨C, L, c, -, hL, dec, -⟩ := X.exists_chart (N := n + 1) h.lev
  obtain ⟨V, hV, o, one⟩ := eventually_nhds_iff.1 hf.2.2.1
  obtain ⟨V', nh, sep⟩ := compact_open_separated_mul_left ((c.inter_right (cl E' P')).diff (o.mul_right (t := Z ∩ Z'))) (cl E P).isOpen_compl
    fun a m m' => m.2 ⟨1, one, a, ⟨m', m.1.2⟩, one_mul a⟩
  obtain ⟨q, q0, le⟩ := hasBasis_cong.mem_iff.1 nh
  refine ⟨_, h.indicator_mem hf (Y := {a | ∀ x ∈ cong q K _, x * a ∉ Z}) (fun g m a => forall₂_congr fun x _ => by rw [← mul_assoc, k m])
    (Filter.mem_of_superset (hasBasis_cong.mem_of_mem q0) fun y hy a => (Equiv.mulRight y).forall_congr fun x => ?_),
    fun a m => Set.indicator_of_notMem (by exact fun e => e 1 (one_mem _) (by rwa [one_mul])) _, fun a m => Set.indicator_apply_eq_self.2 fun e => ?_⟩
  · simp only [Equiv.coe_mulRight, mul_assoc, mul_mem_cancel_right (H := cong q K _) hy]
  obtain ⟨c, hc, g, hg, rfl⟩ : ∃ c ∈ C, ∃ g, Keeps X S 𝓘 g ∧ c * g = a := by
    obtain ⟨⟨l, c⟩, ⟨x, t, tr, u, -, rfl⟩, -⟩ := dec a
    refine ⟨c, c.2, _, keeps_tri fun v hv => ?_, mul_inv_cancel_left _ _⟩
    have : evG v l.1 = 1 := by simpa [hv] using congrArg (evG v) (hL _ l.2)
    convert_to (evG v x).val.BlockTriangular id using 2
    · simp [hv, this]
    · exact (tri_of_isTri tr).map (ev v)
  obtain ⟨x, hx, c, hz, rfl⟩ : c ∈ V * (Z ∩ Z') := not_not.1 fun n => e fun x hx => by
    rw [← mul_assoc, k hg]; exact sep (Set.mul_mem_mul (le hx) ⟨⟨hc, (k' hg c).1 m⟩, n⟩)
  rw [mul_assoc, hV x hx]
  exact z _ ((k hg c).2 hz.1) ((k' hg c).2 hz.2)

theorem exists_endPart (b) {s f} (ne : s ≠ []) (hf : f ∈ (X.ends S π χ 𝓘 E).sub s) :
    ∃ f' ∈ (X.endPart S b π χ 𝓘).sub s, ∀ a ∈ X.alive (X.allow S (step n 𝓘 {b})) s, f' a = f a := by
  obtain ⟨f', m, z, e⟩ := h.exists_cut {!b} {b} (Shares s) (Shares s) hf.1 fun a m m' => hf.2 a <| not_not.1 fun k => by
    obtain ⟨_, rfl, -, x⟩ := h.exists_std m k
    obtain ⟨_, rfl, -, y⟩ := h.exists_std m' k
    simpa using h.end_unique ne x y
  exact ⟨f', ⟨m, z⟩, e⟩

theorem mem_support_step_or (b) {s} (ne : s ≠ []) (m : a ∈ X.alive (X.allow S (step n 𝓘 E)) s) :
    a ∈ X.alive (X.allow S (step n 𝓘 {b})) s ∨ a ∈ X.alive (X.allow S (step n 𝓘 {!b})) s := by
  by_contra! k
  obtain ⟨c, -, u, x⟩ := h.exists_std m k.1
  obtain ⟨_, -, v, y⟩ := h.exists_std m k.2
  obtain rfl := h.end_unique ne x y
  exact v (Bool.eq_not_iff.2 u)

theorem bijective_endPart (b) : Bijective ((X.endPart S b π χ 𝓘).map (X.ends S π χ 𝓘 {b}) id id) := by
  refine ⟨?_, fun x => LinearMap.mem_range.1 ?_⟩
  · rw [← LinearMap.ker_eq_bot, isMap_ends.ker X.valid_rel X.valid_rel, Submodule.span_eq_bot]
    rintro _ ⟨s, f, m, z, rfl⟩
    exact Sys.of_eq_zero (or_iff_not_imp_left.2 fun ne => .inr fun a ha => (h.mem_support_step_or b ne ha).elim (z a) (m.2 a))
  · refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
    obtain ⟨f', m, e⟩ := h.exists_endPart b ne hf
    have := (isMap_ends (E := {b})).sub s ne f' m
    refine ⟨_, (isMap_ends.map_of m).trans ?_⟩
    rw [List.map_id] at this ⊢
    exact of_congr this hf fun a ha => sub_eq_zero.2 (e a ha)

variable {Ψ Ψ' : OrdinaryCoefficientSystem (n + 1) K R W}

theorem endIn_map : ∀ x, X.endIn S b π χ 𝓘 Ψ ((X.endPart S b π χ 𝓘).map _ id id x) = (X.endPart S b π χ 𝓘).map Ψ id id x :=
  Classical.epsilon_spec (p := fun F : (X.ends S π χ 𝓘 {b}).Ch →ₗ[R] Ψ.Ch => ∀ x, F ((X.endPart S b π χ 𝓘).map _ id id x) = (X.endPart S b π χ 𝓘).map Ψ id id x)
    ⟨(X.endPart S b π χ 𝓘).map Ψ id id ∘ₗ (LinearEquiv.ofBijective _ (h.bijective_endPart b)).symm.toLinearMap,
      fun x => congrArg ((X.endPart S b π χ 𝓘).map Ψ id id) ((LinearEquiv.ofBijective _ (h.bijective_endPart b)).symm_apply_apply x)⟩

theorem endIn_of (m : (X.endPart S b π χ 𝓘).IsMap Ψ id id id) {s f} (hf : f ∈ (X.endPart S b π χ 𝓘).sub s) :
    X.endIn S b π χ 𝓘 Ψ (Sys.of _ s f) = Ψ.of s f := by
  simpa only [isMap_ends.map_of hf, m.map_of hf, List.map_id, id] using h.endIn_map (b := b) (Ψ := Ψ) (Sys.of _ s f)

theorem end_ext {M : Type} [AddCommGroup M] [Module R M] {F G : (X.ends S π χ 𝓘 {b}).Ch →ₗ[R] M}
    (e : ∀ s, s ≠ [] → ∀ f ∈ (X.endPart S b π χ 𝓘).sub s, F (Sys.of _ s f) = G (Sys.of _ s f)) : F = G :=
  (LinearMap.cancel_right (h.bijective_endPart b).2).1 <| Sys.hom_ext fun s ne f hf => by
    simpa only [LinearMap.comp_apply, isMap_ends.map_of hf, List.map_id, id] using e s ne f hf

theorem map_endIn (m : (X.endPart S b π χ 𝓘).IsMap Ψ id id id) (m' : (X.endPart S b π χ 𝓘).IsMap Ψ' id id id) (k : Ψ.IsMap Ψ' id id id) :
    Ψ.map Ψ' id id ∘ₗ X.endIn S b π χ 𝓘 Ψ = X.endIn S b π χ 𝓘 Ψ' := h.end_ext fun s ne f hf => by
  rw [LinearMap.comp_apply, h.endIn_of m hf, h.endIn_of m' hf, k.map_of (by simpa using m.sub s ne f hf), List.map_id, id]

theorem endIn_self : X.endIn S b π χ 𝓘 (X.ends S π χ 𝓘 {b}) = .id := h.end_ext fun _ _ _ => h.endIn_of isMap_ends

theorem endIn_eq_zero (hb : b ∉ E) : X.endIn S b π χ 𝓘 (X.ends S π χ 𝓘 E) = 0 ∧ X.endIn S b π χ 𝓘 (X.high S π χ 𝓘 E) = 0 :=
  have le : E ⊆ {!b} := fun _ m => Bool.eq_not_iff.2 (ne_of_mem_of_not_mem m hb)
  ⟨h.end_ext fun _ _ _ m => (h.endIn_of isMap_ends m).trans (Sys.of_null fun a ha => m.2 a (support_step_mono le ha)),
    h.end_ext fun _ _ _ m => (h.endIn_of isMap_high m).trans (Sys.of_null fun a ha => m.2 a (support_step_mono le ha))⟩

theorem isHom_endIn (m : (X.endPart S b π χ 𝓘).IsMap Ψ id id id) (v : Ψ.Valid) : IsHom 0 (X.endIn S b π χ 𝓘 Ψ) := by
  have i := m.isHom X.valid_rel v
  have j : IsHom 0 ((X.endPart S b π χ 𝓘).map (X.ends S π χ 𝓘 {b}) id id) := isMap_ends.isHom X.valid_rel X.valid_rel
  refine ⟨fun k x hx => ?_, fun x => ?_⟩ <;> obtain ⟨x, rfl⟩ := (h.bijective_endPart b).2 x
  · have e := j.deg.map_part X.valid_rel.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ k x
    rw [add_zero, IsDifferentialGraded.part_self _ hx] at e
    rw [← e, h.endIn_map]; exact i.deg (IsDifferentialGraded.part_mem ..)
  · rw [j.comm, h.endIn_map, h.endIn_map, i.comm]

theorem bijective_ends : Bijective ((X.endIn S true π χ 𝓘 (X.ends S π χ 𝓘 .univ)).coprod (X.endIn S false π χ 𝓘 _)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun x => LinearMap.mem_range.1 ?_⟩
  · have k (b) := congrArg ((X.ends S π χ 𝓘 .univ).map (X.ends S π χ 𝓘 {b}) id id) e
    have r (b E x) := LinearMap.congr_fun (h.map_endIn (b := b) isMap_ends isMap_ends (isMap_res (Set.subset_univ E))) x
    simp only [LinearMap.comp_apply] at r
    simp only [LinearMap.coprod_apply, map_add, r, map_zero] at k
    exact Prod.ext (by simpa [h.endIn_self, (h.endIn_eq_zero (b := false) (E := {true}) (by simp)).1] using k true)
      (by simpa [h.endIn_self, (h.endIn_eq_zero (b := true) (E := {false}) (by simp)).1] using k false)
  · refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
    choose g m e using fun b => h.exists_endPart b ne hf
    have k (b) : g b ∈ (X.ends S π χ 𝓘 .univ).sub s := by simpa only [List.map_id, id] using (isMap_ends (E := .univ)).sub s ne _ (m b)
    refine ⟨(Sys.of _ s (g true), Sys.of _ s (g false)), ?_⟩
    rw [LinearMap.coprod_apply, h.endIn_of isMap_ends (m _), h.endIn_of isMap_ends (m _), ← ((Sys.isCo_of _).lin s).add _ (k _) _ (k _)]
    refine of_congr (add_mem (k _) (k _)) hf fun a ha => ?_
    obtain ha | ha := h.mem_support_step_or true ne ha
    · simp [e true a ha, mem_vanish.1 (m false).2 a ha]
    · simp [e false a ha, mem_vanish.1 (m true).2 a ha]

theorem exact_end (b) : IsHom 0 (X.endIn S b π χ 𝓘 (X.high S π χ 𝓘 .univ)) ∧ Injective (X.endIn S b π χ 𝓘 (X.high S π χ 𝓘 .univ)) ∧
    Exact (X.endIn S b π χ 𝓘 (X.high S π χ 𝓘 .univ)) ((X.high S π χ 𝓘 .univ).map (X.high S π χ 𝓘 {!b}) id id) := by
  obtain ⟨-, -, i, e, -⟩ := X.exact_rel (S := S) (U := cong p K _) (π := X.ind S π χ) (allow_mono (X := X) (S := S) (n := n) (𝓘 := 𝓘) (Set.subset_univ {!b}))
  have su := (h.bijective_endPart b).2
  refine ⟨h.isHom_endIn isMap_high X.valid_sys, .of_comp_right (by rwa [comp_def, funext h.endIn_map]) su, fun y => (e y).trans ?_⟩
  rw [← su.range_comp, comp_def, funext h.endIn_map]

end Side.IsStep
end ArtinAllFields.Cx
