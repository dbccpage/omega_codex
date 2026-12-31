import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.RelativePositions
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
  {F : CoordSubspace K (n + n')} {a : GA K (n + n')}
open Cx.End (of_congr injective_map exists_move eq_of_shares shares_move)

theorem allow_mono (le : E ⊆ E') : X.allow S (types n n' E) ⊆ X.allow S (types n n' E') := fun _ h => ⟨h.1, fun T s => Set.image_mono le (h.2 T s)⟩

theorem survivingSet_mono (le : E ⊆ E') {s : List (SubspaceFlagVertex K (n + n'))} : X.alive (X.allow S (types n n' E)) s ⊆ X.alive (X.allow S (types n n' E')) s :=
  fun _ h F sh => (h F sh).imp_right (.imp_right fun m => allow_mono le m)

theorem ind_iff {f : GA K (n + n') → W} : (∀ x, (fun a => f (x * part S a)) ∈ ind X S σ) ↔ f ∈ ind X S σ := by
  refine ⟨fun h x => ?_, fun h x a => ?_⟩
  · simpa only [one_mul, part_part, Set.inter_self, map_one, mul_one] using h x 1
  · simpa only [(part S).map_mul, part_part, Set.inter_self, mul_assoc] using h (x * part S a)

theorem isMap_ends : (endPart X S b π).IsMap (ends X S π E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _ m => ⟨m.1, fun a ha => m.2 a (survivingSet_mono (Set.empty_subset _) (by rwa [List.map_id] at ha))⟩, fun _ _ _ _ m a ha => m a (survivingSet_mono (Set.subset_univ E) (by rwa [List.map_id] at ha))⟩

theorem isMap_high : (endPart X S b π).IsMap (high X S π E) id id id :=
  ⟨fun _ _ => rfl, (isMap_ends (E := E)).lin, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, isMap_ends.null⟩

theorem isMap_res (le : E ⊆ E') : (ends X S π E').IsMap (ends X S π E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => by rwa [List.map_id],
    fun _ _ _ _ m a ha => m a (survivingSet_mono le (by rwa [List.map_id] at ha))⟩

namespace IsStep
variable (h : IsStep X S π σ)
include h

theorem allows_iff : X.Allows (X.allow S (types n n' E)) F a ↔
    X.Allows (X.allow S (types n n' ∅)) F a ∨ ∃ b ∈ E, IsStd S (X.pos F a) (endType n n' b) := by
  rw [← Set.union_diff_cancel (allow_mono E.empty_subset), allow_diff (X := X) (n := n) (n' := n') h.lev]
  simp only [Side.Allows, Set.mem_union, or_assoc, Set.mem_setOf_eq]

theorem finrank_of_std {T} (s : IsStd S (X.pos F a) T) : Module.finrank K F = T.card := (EndAndLeviPositions.type_subset h.lev (EndAndLeviPositions.std_type s)).2.symm

theorem not_allows (s : IsStd S (X.pos F a) (endType n n' b)) : ¬ X.Allows (X.allow S (types n n' ∅)) F a := by
  have e := h.finrank_of_std s
  have := h.pos
  rintro (rfl | rfl | m)
  · have := h.pos'; cases b <;> simp [endType] at e <;> omega
  · have := h.pos'; cases b <;> simp [endType] at e <;> omega
  · exact ((allow_diff (X := X) (n := n) (n' := n') h.lev {b}).ge ⟨b, rfl, s⟩).2 m

theorem exists_std {s} (m : a ∈ X.alive (X.allow S (types n n' E)) s) (k : a ∉ X.alive (X.allow S (types n n' E')) s) :
    ∃ b ∈ E, b ∉ E' ∧ ∃ F, Shares s F ∧ IsStd S (X.pos F a) (endType n n' b) := by
  obtain ⟨F, sh, k⟩ := not_forall₂.1 k
  rw [h.allows_iff, not_or] at k
  obtain ⟨b, hb, st⟩ := (h.allows_iff.1 (m F sh)).resolve_left k.1
  exact ⟨b, hb, fun m => k.2 ⟨b, m, st⟩, F, sh, st⟩

theorem end_unique {s : List (SubspaceFlagVertex K (n + n'))} (ne : s ≠ []) {b'} : (∃ F, Shares s F ∧ IsStd S (X.pos F a) (endType n n' b)) →
    (∃ F, Shares s F ∧ IsStd S (X.pos F a) (endType n n' b')) → b = b' := by
  rintro ⟨F, sh, st⟩ ⟨F', sh', st'⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ ne
  exact (h.eq_of_std st (EndAndLeviPositions.std_type st') (x.chain.total (sh x hx) (sh' x hx))).1

theorem indicator_mem {f} (hf : f ∈ coef S (cong p K _) π) {Y : Set (GA K (n + n'))} (r : ∀ g, Keeps X S g → ∀ a, a * g ∈ Y ↔ a ∈ Y)
    (l : ∀ᶠ x in 𝓝 1, ∀ a, x * a ∈ Y ↔ a ∈ Y) : Y.indicator f ∈ coef S (cong p K _) π := by
  rw [h.eq] at hf ⊢
  obtain ⟨i, u, sm, C, c, z⟩ := hf
  refine ⟨ind_iff.2 fun a => ?_, fun x hx a => ?_, (l.and sm).mono fun x m a => by simp only [Set.indicator, m.1, m.2], C, c, fun a m => by simp [z a m]⟩
  · have r₁ (w) := r (part S (rad true w)) (keeps h.lev fun v hv => by simp [hv]) a
    have r₂ (m) := r (part S (levi m)) (keeps h.lev fun v hv => by simp [hv]) a
    simp only [Set.indicator, r₁, r₂]
    split_ifs
    exacts [ind_iff.1 i a, (ind X S σ).zero_mem a]
  · simp only [Set.indicator, u x hx, r (part Sᶜ x) (keeps h.lev fun v hv => (exists_rad_levi_iff (b := true)).1 ⟨0, 1, by simp [hv]⟩)]

theorem exists_cut (E E') (P P' : CoordSubspace K (n + n') → Prop) {f} (hf : f ∈ coef S (cong p K _) π) :
    let Z := {a | ∀ F, P F → X.Allows (X.allow S (types n n' E)) F a}
    let Z' := {a | ∀ F, P' F → X.Allows (X.allow S (types n n' E')) F a}
    (∀ a ∈ Z, a ∈ Z' → f a = 0) → ∃ f' ∈ coef S (cong p K _) π, (∀ a ∈ Z, f' a = 0) ∧ ∀ a ∈ Z', f' a = f a := by
  intro Z Z' z
  have cl (E) (P : CoordSubspace K (n + n') → Prop) : IsClosed {a | ∀ F, P F → X.Allows (X.allow S (types n n' E)) F a} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun F => isClosed_iInter fun _ => X.isClosed_allows h.lev.finite (X.isSupp_allow h.lev) F
  have k {g} (k : Keeps X S g) (a) : a * g ∈ Z ↔ a ∈ Z := forall₂_congr fun F _ => k E F a
  have k' {g} (k : Keeps X S g) (a) : a * g ∈ Z' ↔ a ∈ Z' := forall₂_congr fun F _ => k E' F a
  obtain ⟨C, L, c, -, hL, dec, -⟩ := X.exists_chart (N := n + n') h.lev
  obtain ⟨V, hV, o, one⟩ := eventually_nhds_iff.1 hf.2.2.1
  obtain ⟨V', nh, sep⟩ := compact_open_separated_mul_left ((c.inter_right (cl E' P')).diff (o.mul_right (t := Z ∩ Z'))) (cl E P).isOpen_compl
    fun a m m' => m.2 ⟨1, one, a, ⟨m', m.1.2⟩, one_mul a⟩
  obtain ⟨q, q0, le⟩ := hasBasis_cong.mem_iff.1 nh
  refine ⟨_, h.indicator_mem hf (Y := {a | ∀ x ∈ cong q K _, x * a ∉ Z}) (fun g m a => forall₂_congr fun x _ => by rw [← mul_assoc, k m])
    (Filter.mem_of_superset (hasBasis_cong.mem_of_mem q0) fun y hy a => (Equiv.mulRight y).forall_congr fun x => ?_),
    fun a m => Set.indicator_of_notMem (by exact fun e => e 1 (one_mem _) (by rwa [one_mul])) _, fun a m => Set.indicator_apply_eq_self.2 fun e => ?_⟩
  · simp only [Equiv.coe_mulRight, mul_assoc, mul_mem_cancel_right (H := cong q K _) hy]
  obtain ⟨c, hc, g, hg, rfl⟩ : ∃ c ∈ C, ∃ g, Keeps X S g ∧ c * g = a := by
    obtain ⟨⟨l, c⟩, ⟨x, t, tr, u, -, rfl⟩, -⟩ := dec a
    refine ⟨c, c.2, _, keeps h.lev fun v hv => ?_, mul_inv_cancel_left _ _⟩
    have : evG v l.1 = 1 := by simpa [hv] using congrArg (evG v) (hL _ l.2)
    convert_to (bl (evG v x)).toBlocks₂₁ = 0 using 3
    · simp [hv, this]
    · exact Matrix.ext fun i j => (Cx.End.tri_of_isTri tr).map (ev v) (i := .natAdd n i) (j := .castAdd n' j) (Nat.lt_add_right _ j.2)
  obtain ⟨x, hx, c, hz, rfl⟩ : c ∈ V * (Z ∩ Z') := not_not.1 fun n => e fun x hx => by
    rw [← mul_assoc, k hg]; exact sep (Set.mul_mem_mul (le hx) ⟨⟨hc, (k' hg c).1 m⟩, n⟩)
  rw [mul_assoc, hV x hx]
  exact z _ ((k hg c).2 hz.1) ((k' hg c).2 hz.2)

theorem exists_endPart (b) {s f} (ne : s ≠ []) (hf : f ∈ (ends X S π E).sub s) :
    ∃ f' ∈ (endPart X S b π).sub s, ∀ a ∈ X.alive (X.allow S (types n n' {b})) s, f' a = f a := by
  obtain ⟨f', m, z, e⟩ := h.exists_cut {!b} {b} (Shares s) (Shares s) hf.1 fun a m m' => hf.2 a <| not_not.1 fun k => by
    obtain ⟨_, rfl, -, x⟩ := h.exists_std m k
    obtain ⟨_, rfl, -, y⟩ := h.exists_std m' k
    simpa using h.end_unique ne x y
  exact ⟨f', ⟨m, z⟩, e⟩

theorem mem_alive_or_mem_alive_not (b) {s} (ne : s ≠ []) (m : a ∈ X.alive (X.allow S (types n n' E)) s) :
    a ∈ X.alive (X.allow S (types n n' {b})) s ∨ a ∈ X.alive (X.allow S (types n n' {!b})) s := by
  by_contra! k
  obtain ⟨c, -, u, x⟩ := h.exists_std m k.1
  obtain ⟨_, -, v, y⟩ := h.exists_std m k.2
  obtain rfl := h.end_unique ne x y
  exact v (Bool.eq_not_iff.2 u)

theorem bijective_endPart (b) : Bijective ((endPart X S b π).map (ends X S π {b}) id id) := by
  refine ⟨?_, fun x => LinearMap.mem_range.1 ?_⟩
  · rw [← LinearMap.ker_eq_bot, isMap_ends.ker X.valid_rel X.valid_rel, Submodule.span_eq_bot]
    rintro _ ⟨s, f, m, z, rfl⟩
    exact Sys.of_eq_zero (or_iff_not_imp_left.2 fun ne => .inr fun a ha => (h.mem_alive_or_mem_alive_not b ne ha).elim (z a) (m.2 a))
  · refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
    obtain ⟨f', m, e⟩ := h.exists_endPart b ne hf
    have := (isMap_ends (E := {b})).sub s ne f' m
    refine ⟨_, (isMap_ends.map_of m).trans ?_⟩
    rw [List.map_id] at this ⊢
    exact of_congr this hf fun a ha => sub_eq_zero.2 (e a ha)

variable {Ψ Ψ' : OrdinaryCoefficientSystem (n + n') K R W}

theorem endIn_map : ∀ x, endIn X S b π Ψ ((endPart X S b π).map _ id id x) = (endPart X S b π).map Ψ id id x :=
  Classical.epsilon_spec (p := fun F : (ends X S π {b}).Ch →ₗ[R] Ψ.Ch => ∀ x, F ((endPart X S b π).map _ id id x) = (endPart X S b π).map Ψ id id x)
    ⟨(endPart X S b π).map Ψ id id ∘ₗ (LinearEquiv.ofBijective _ (h.bijective_endPart b)).symm.toLinearMap,
      fun x => congrArg ((endPart X S b π).map Ψ id id) ((LinearEquiv.ofBijective _ (h.bijective_endPart b)).symm_apply_apply x)⟩

theorem endIn_of (m : (endPart X S b π).IsMap Ψ id id id) {s f} (hf : f ∈ (endPart X S b π).sub s) :
    endIn X S b π Ψ (Sys.of _ s f) = Ψ.of s f := by
  simpa only [isMap_ends.map_of hf, m.map_of hf, List.map_id, id] using h.endIn_map (b := b) (Ψ := Ψ) (Sys.of _ s f)

theorem end_ext {M : Type} [AddCommGroup M] [Module R M] {F G : (ends X S π {b}).Ch →ₗ[R] M}
    (e : ∀ s, s ≠ [] → ∀ f ∈ (endPart X S b π).sub s, F (Sys.of _ s f) = G (Sys.of _ s f)) : F = G :=
  (LinearMap.cancel_right (h.bijective_endPart b).2).1 <| Sys.hom_ext fun s ne f hf => by
    simpa only [LinearMap.comp_apply, isMap_ends.map_of hf, List.map_id, id] using e s ne f hf

theorem map_endIn (m : (endPart X S b π).IsMap Ψ id id id) (m' : (endPart X S b π).IsMap Ψ' id id id) (k : Ψ.IsMap Ψ' id id id) :
    Ψ.map Ψ' id id ∘ₗ endIn X S b π Ψ = endIn X S b π Ψ' := h.end_ext fun s ne f hf => by
  rw [LinearMap.comp_apply, h.endIn_of m hf, h.endIn_of m' hf, k.map_of (by simpa using m.sub s ne f hf), List.map_id, id]

theorem endIn_self : endIn X S b π (ends X S π {b}) = .id := h.end_ext fun _ _ _ => h.endIn_of isMap_ends

theorem endIn_eq_zero (hb : b ∉ E) : endIn X S b π (ends X S π E) = 0 ∧ endIn X S b π (high X S π E) = 0 :=
  have le : E ⊆ {!b} := fun _ m => Bool.eq_not_iff.2 (ne_of_mem_of_not_mem m hb)
  ⟨h.end_ext fun _ _ _ m => (h.endIn_of isMap_ends m).trans (Sys.of_null fun a ha => m.2 a (survivingSet_mono le ha)),
    h.end_ext fun _ _ _ m => (h.endIn_of isMap_high m).trans (Sys.of_null fun a ha => m.2 a (survivingSet_mono le ha))⟩

theorem isHom_endIn (m : (endPart X S b π).IsMap Ψ id id id) (v : Ψ.Valid) : IsHom 0 (endIn X S b π Ψ) := by
  have i := m.isHom X.valid_rel v
  have j : IsHom 0 ((endPart X S b π).map (ends X S π {b}) id id) := isMap_ends.isHom X.valid_rel X.valid_rel
  refine ⟨fun k x hx => ?_, fun x => ?_⟩ <;> obtain ⟨x, rfl⟩ := (h.bijective_endPart b).2 x
  · have e := j.deg.map_part X.valid_rel.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ k x
    rw [add_zero, IsDifferentialGraded.part_self _ hx] at e
    rw [← e, h.endIn_map]; exact i.deg (IsDifferentialGraded.part_mem ..)
  · rw [j.comm, h.endIn_map, h.endIn_map, i.comm]

theorem bijective_ends : Bijective ((endIn X S true π (ends X S π .univ)).coprod (endIn X S false π _)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun x => LinearMap.mem_range.1 ?_⟩
  · have k (b) := congrArg ((ends X S π .univ).map (ends X S π {b}) id id) e
    have r (b E x) := LinearMap.congr_fun (h.map_endIn (b := b) isMap_ends isMap_ends (isMap_res (Set.subset_univ E))) x
    simp only [LinearMap.comp_apply] at r
    simp only [LinearMap.coprod_apply, map_add, r, map_zero] at k
    exact Prod.ext (by simpa [h.endIn_self, (h.endIn_eq_zero (b := false) (E := {true}) (by simp)).1] using k true)
      (by simpa [h.endIn_self, (h.endIn_eq_zero (b := true) (E := {false}) (by simp)).1] using k false)
  · refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
    choose g m e using fun b => h.exists_endPart b ne hf
    have k (b) : g b ∈ (ends X S π .univ).sub s := by simpa only [List.map_id, id] using (isMap_ends (E := .univ)).sub s ne _ (m b)
    refine ⟨(Sys.of _ s (g true), Sys.of _ s (g false)), ?_⟩
    rw [LinearMap.coprod_apply, h.endIn_of isMap_ends (m _), h.endIn_of isMap_ends (m _), ← ((Sys.isCo_of _).lin s).add _ (k _) _ (k _)]
    refine of_congr (add_mem (k _) (k _)) hf fun a ha => ?_
    obtain ha | ha := h.mem_alive_or_mem_alive_not true ne ha
    · simp [e true a ha, mem_vanish.1 (m false).2 a ha]
    · simp [e false a ha, mem_vanish.1 (m true).2 a ha]

theorem exact_end (b) : IsHom 0 (endIn X S b π (high X S π .univ)) ∧ Injective (endIn X S b π (high X S π .univ)) ∧
    Exact (endIn X S b π (high X S π .univ)) ((high X S π .univ).map (high X S π {!b}) id id) := by
  obtain ⟨-, -, i, e, -⟩ := X.exact_rel (S := S) (U := cong p K _) (π := π) (allow_mono (X := X) (S := S) (n := n) (n' := n') (Set.subset_univ {!b}))
  have su := (h.bijective_endPart b).2
  refine ⟨h.isHom_endIn isMap_high X.valid_sys, .of_comp_right (by rwa [comp_def, funext h.endIn_map]) su, fun y => (e y).trans ?_⟩
  rw [← su.range_comp, comp_def, funext h.endIn_map]
end IsStep

theorem isStd_cell (lev : IsLev p S) {w} (hw : w ∈ supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) (m) : IsStd S (X.pos (endSub n n' K b) (cell X b w m)) (endType n n' b) :=
  (isStd_iff_cell (n := n) (n' := n') X lev b _).2 ⟨w, hw, m, 0, 1, one_mem _, by simp⟩

theorem parSys_sub {s} (h : Shares s (endSub n n' K b)) : (parSys X S b π).sub s = parCoef X S b π := if_pos h

theorem parSys_bot {s} (h : ¬ Shares s (endSub n n' K b)) : (parSys X S b π).sub s = ⊥ := if_neg h

theorem parSys_cases {s f} (m : f ∈ (parSys X S b π).sub s) : f = 0 ∨ Shares s (endSub n n' K b) :=
  or_iff_not_imp_right.2 fun h => by rwa [parSys_bot h] at m

theorem valid_par : (parSys X S b π).Valid := by
  have v := (X.valid_sys : (high X S π {b}).Valid).res (par (endSub n n' K b)).subtype Subtype.val_injective
  refine ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun t s _ le f m => ?_, v.null_anti, fun γ s f m => ?_, v.null_act⟩ <;>
    obtain rfl | sh := parSys_cases m
  · exact zero_mem _
  · rwa [parSys_sub fun x hx => sh x (le hx), ← parSys_sub sh]
  · exact Submodule.zero_mem _
  · have e : CoordSubspace.move γ.1 (endSub n n' K b) = endSub n n' K b := γ.2
    rw [parSys_sub sh] at m
    have sh' := shares_move sh γ.1
    rw [e] at sh'
    rw [parSys_sub (by exact sh')]
    refine ⟨v.sub_act γ s f m.1, fun a ha => m.2 _ ?_⟩
    rwa [Set.mem_setOf_eq, Side.Allows, ← X.pos_move γ.1, e, mul_inv_cancel_left]

theorem IsStep.shapiro (h : IsStep X S π σ) (b) : (parSys X S b π).Valid ∧
    (parSys X S b π).IsMap (ends X S π {b}) Subtype.val id id ∧ Bijective ((parSys X S b π).map (ends X S π {b}) id id) := by
  have w : (ends X S π {b}).Valid := X.valid_rel
  have le (s) : (parSys X S b π).sub s ≤ (ends X S π {b}).sub s := fun f m => by
    obtain rfl | sh := parSys_cases m
    · exact zero_mem _
    · rw [parSys_sub sh] at m; exact ⟨m.1, fun a ha => m.2 a (ha _ sh)⟩
  have m : (parSys X S b π).IsMap (ends X S π {b}) Subtype.val id id := ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl, fun s _ f m => by rw [List.map_id]; exact le s m, fun s _ f _ m => by rw [List.map_id]; exact m⟩
  refine ⟨valid_par, m, injective_map m valid_par w le_rfl fun s γ ne a c => ?_, fun x => LinearMap.mem_range.1 ?_⟩
  · exact ⟨⟨γ, eq_of_shares (by simpa using ne) (shares_move (not_imp_comm.1 parSys_bot a) γ) (not_imp_comm.1 parSys_bot c)
      (Submodule.equivMapOfInjective γ.val.mulVecLin (mulVec_injective_of_isUnit γ.isUnit) _).finrank_eq.symm⟩, rfl⟩
  have std {s f a} (hf : f ∈ (ends X S π {b}).sub s) (ha : a ∈ X.alive (X.allow S (types n n' {b})) s) (ne : f a ≠ 0) :
      ∃ F, Shares s F ∧ Module.finrank K F = Module.finrank K (endSub n n' K b) ∧ ¬ X.Allows (X.allow S (types n n' ∅)) F a := by
    obtain ⟨_, rfl, -, F, sh, st⟩ := h.exists_std ha fun k => ne (hf.2 a k)
    exact ⟨F, sh, (h.finrank_of_std st).trans (h.finrank_of_std (isStd_cell h.lev (zero_mem _) 1)).symm, h.not_allows st⟩
  have key {s f} (ne : s ≠ []) (hf : f ∈ (ends X S π {b}).sub s) (sh : Shares s (endSub n n' K b)) :
      Sys.of _ s f ∈ LinearMap.range ((parSys X S b π).map (ends X S π {b}) id id) := by
    obtain ⟨f', c, z, e⟩ := h.exists_cut ∅ {b} (· = endSub n n' K b) (Shares s) hf.1 fun a k ha => not_not.1 fun nz =>
      let ⟨F, sh', e, no⟩ := std hf ha nz
      no (k F (eq_of_shares ne sh' sh e))
    have : f' ∈ (parSys X S b π).sub s := by rw [parSys_sub sh]; exact ⟨c, fun a ha => z a (forall_eq.2 ha)⟩
    refine ⟨_, (m.map_of this).trans ?_⟩
    rw [List.map_id]; exact of_congr (le s this) hf fun a ha => sub_eq_zero.2 (e a ha)
  refine Sys.Ch.ind' (zero_mem _) (fun s ne f hf => ?_) (fun _ _ => add_mem) x
  by_cases z : f ∈ (ends X S π {b}).null s
  · rw [Sys.of_null z]; exact zero_mem _
  obtain ⟨a, ha, nz⟩ := not_forall₂.1 z
  obtain ⟨F, sh, e, -⟩ := std hf ha nz
  obtain ⟨γ, e⟩ := exists_move e
  rw [← w.of_act γ hf]
  exact key (by simpa using ne) (w.sub_act γ s f hf) (e ▸ shares_move sh γ)

end ArtinAllFields.EF.Sh.Face
