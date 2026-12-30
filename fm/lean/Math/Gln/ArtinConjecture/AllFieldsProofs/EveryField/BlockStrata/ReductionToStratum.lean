import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Shapiro
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

theorem Kills.kills_mul_of_shortExact₂ {R Γ₁ Γ₂ Γ₃ I₁ I₂ I₃ A₁ A₂ A₃ : Type} [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃] {Φ : ArtinAllFields.Ch.Sys R Γ₁ I₁ A₁} {Ψ : ArtinAllFields.Ch.Sys R Γ₂ I₂ A₂} {Θ : ArtinAllFields.Ch.Sys R Γ₃ I₃ A₃}
    (hΨ : ArtinAllFields.Ch.IsDifferentialGraded R Ψ.Ch) {i : Φ.Ch →ₗ[R] Ψ.Ch} {q : Ψ.Ch →ₗ[R] Θ.Ch} (hi : ArtinAllFields.Ch.IsHom 0 i) (hq : ArtinAllFields.Ch.IsHom 0 q)
    (inj : Function.Injective i) (ex : Function.Exact i q) (su : Function.Surjective q) {a b : R}
    (ka : Kills Φ a) (kb : Kills Θ b) : Kills Ψ (a * b) := by
  intro z hz
  have hqz : ArtinAllFields.Ch.DifferentialGrading.d (q z) = 0 := by rw [hq.comm, hz, map_zero]
  obtain ⟨y'', hy''⟩ := kb (q z) hqz
  obtain ⟨y, rfl⟩ := su y''
  have hw : q (b • z - ArtinAllFields.Ch.DifferentialGrading.d y) = 0 := by
    rw [map_sub, map_smul, ← hq.comm, hy'', sub_self]
  obtain ⟨x, hx⟩ := (ex _).1 hw
  have hdx : ArtinAllFields.Ch.DifferentialGrading.d x = 0 := by
    apply inj
    rw [← hi.comm, hx, map_zero, map_sub, ArtinAllFields.Ch.Sys.d_smul, hz, smul_zero, hΨ.dd, sub_zero]
  obtain ⟨x', hx'⟩ := ka x hdx
  refine ⟨i x' + a • y, ?_⟩
  rw [map_add, ArtinAllFields.Ch.Sys.d_smul, hi.comm, hx', map_smul, hx, mul_smul, smul_sub, sub_add_cancel]

section
variable {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  (X : Side p K) {S : Set (Pl K)} {U : Subgroup (GA K N)} {π : Submodule R (GA K N → W)}

omit [Fact p.Prime] in
theorem alive_subset_alive_of_subset {A₁ A₂ : Set (Pos K)} (le : A₁ ⊆ A₂) (s : List (SubspaceFlagVertex K N)) : X.alive A₁ s ⊆ X.alive A₂ s :=
  fun _ ha F hF => (ha F hF).imp_right (.imp_right (le ·))

theorem exact_rel_triple {A₁ A₂ A : Set (Pos K)} (l₁ : A₁ ⊆ A₂) (l₂ : A₂ ⊆ A) :
    let i := (X.rel (coef S U π) A₂ A).map (X.rel (coef S U π) A₁ A) id id
    let q := (X.rel (coef S U π) A₁ A).map (X.rel (coef S U π) A₁ A₂) id id
    IsHom 0 i ∧ IsHom 0 q ∧ Function.Injective i ∧ Function.Exact i q ∧ Function.Surjective q := by
  intro i q
  have hi : (X.rel (coef S U π) A₂ A).IsMap (X.rel (coef S U π) A₁ A) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
      fun s _ f m => by
        simp only [List.map_id]
        exact ⟨m.1, mem_vanish.2 fun y hy => mem_vanish.1 m.2 y (alive_subset_alive_of_subset X l₁ s hy)⟩,
      fun _ _ _ _ z => by rwa [List.map_id]⟩
  have hq : (X.rel (coef S U π) A₁ A).IsMap (X.rel (coef S U π) A₁ A₂) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => by rwa [List.map_id],
      fun s _ f _ z => by
        simp only [List.map_id, id]
        exact mem_vanish.2 fun y hy => mem_vanish.1 z y (alive_subset_alive_of_subset X l₂ s hy)⟩
  have ei {s f} (m) : i (Sys.of _ s f) = Sys.of _ s f := (hi.map_of m).trans (by simp)
  have eq {s f} (m) : q (Sys.of _ s f) = Sys.of _ s f := (hq.map_of m).trans (by simp)
  refine ⟨hi.isHom X.valid_rel X.valid_rel, hq.isHom X.valid_rel X.valid_rel, ?_,
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range (Sys.hom_ext fun s _ f m => by
      have m' : f ∈ (X.rel (coef S U π) A₁ A).sub s := ⟨m.1, mem_vanish.2 fun y hy => mem_vanish.1 m.2 y (alive_subset_alive_of_subset X l₁ s hy)⟩
      rw [LinearMap.comp_apply, ei m, eq m', LinearMap.zero_apply]
      exact Sys.of_null m.2) ?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, hi.ker X.valid_rel X.valid_rel, Submodule.span_eq_bot]
    rintro _ ⟨s, f, -, z, rfl⟩
    exact Sys.of_null z
  · rw [hq.ker X.valid_rel X.valid_rel, Submodule.span_le]
    rintro _ ⟨s, f, m, z, rfl⟩
    exact ⟨_, ei ⟨m.1, z⟩⟩
  · induction y using Sys.Ch.ind with
    | of s f m => exact ⟨_, eq m⟩
    | add _ _ a b => exact (LinearMap.range q).add_mem a b
end

theorem lo_succ (s : Finset ℕ) (i : ℕ) : EndAndLeviPositions.lo s (i + 1) = EndAndLeviPositions.lo s i + if i ∈ s then 1 else 0 := by
  simp only [EndAndLeviPositions.lo, Finset.range_add_one]
  split_ifs with h
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (by simp)]
  · rw [Finset.inter_insert_of_notMem h, add_zero]

theorem mem_iff_of_lo {s s' : Finset ℕ} {i : ℕ} (e₀ : EndAndLeviPositions.lo s i = EndAndLeviPositions.lo s' i) (e₁ : EndAndLeviPositions.lo s (i + 1) = EndAndLeviPositions.lo s' (i + 1)) :
    i ∈ s ↔ i ∈ s' := by
  rw [lo_succ, lo_succ, e₀] at e₁
  constructor <;> intro h <;> by_contra h' <;> simp [h, h'] at e₁

theorem lo_jumps_comap {k : Type} [Field k] {N : ℕ} (U : CoordSubspace k N) (g : GL (Fin N) k) (c : ℕ)
    (hc : ∀ r s : Fin N, s.1 < c → c ≤ r.1 → g.1 r s = 0) :
    EndAndLeviPositions.lo (EndAndLeviPositions.jumps (U.comap g.1.mulVecLin)) c = EndAndLeviPositions.lo (EndAndLeviPositions.jumps U) c := by
  rw [EndAndLeviPositions.lo_jumps, EndAndLeviPositions.lo_jumps]
  have le : (EndAndLeviPositions.stp N k c).map g.1.mulVecLin ≤ EndAndLeviPositions.stp N k c := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, EndAndLeviPositions.mem_stp_iff_apply_eq_zero] at hx
    rw [EndAndLeviPositions.mem_stp_iff_apply_eq_zero]
    intro r hr
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s.1 < c
    · rw [hc r s hs hr, zero_mul]
    · rw [hx s (not_lt.1 hs), mul_zero]
  have inj : Function.Injective g.1.mulVecLin := by
    intro x y h
    have := congrArg (fun z => (g⁻¹ : GL (Fin N) k).1.mulVecLin z) h
    simpa [Matrix.mulVec_mulVec] using this
  have eqm : (EndAndLeviPositions.stp N k c).map g.1.mulVecLin = EndAndLeviPositions.stp N k c :=
    Submodule.eq_of_le_of_finrank_eq le (Submodule.equivMapOfInjective _ inj _).finrank_eq.symm
  have eqc : (EndAndLeviPositions.stp N k c).comap g.1.mulVecLin = EndAndLeviPositions.stp N k c := by
    conv_lhs => rw [← eqm]
    exact Submodule.comap_map_eq_of_injective inj _
  have e : U.comap g.1.mulVecLin ⊓ EndAndLeviPositions.stp N k c = (U ⊓ EndAndLeviPositions.stp N k c).comap g.1.mulVecLin := by
    rw [Submodule.comap_inf, eqc]
  rw [e, EndAndLeviPositions.finrank_pre]

section
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

omit [Fact p.Prime] in
theorem free_pos_tri (X : Side p K) (B : Blk N M K) {b : GA K N} {g : GA K M} {t : Fin N → (Af K)ˣ} (h : B.IsTri X b g t)
    (F : CoordSubspace K N) (a : GA K N) (v : Pl K) {i : ℕ} (hi : ¬ B.Has v i) : i ∈ X.pos F (a * b) v ↔ i ∈ X.pos F a v := by
  have cut : ∀ c, (c = i ∨ c = i + 1) → ∀ r s : Fin N, s.1 < c → c ≤ r.1 → (Lc.evG v b).1 r s = 0 := by
    intro c hc r s hs hr
    have hsr : s ≤ r := Fin.le_iff_val_le_val.2 (by omega)
    have rs : r ≠ s := fun e => by rw [e] at hr; omega
    have nb : ¬ (B.Has v r ∧ B.Has v s) := by
      rintro ⟨⟨hv, h1, h2⟩, ⟨-, h3, h4⟩⟩
      exact hi ⟨hv, by omega, by omega⟩
    have e := h.tri v r s hsr nb
    rw [Lc.nat_diag, Lc.val_diag, Matrix.diagonal_apply_ne _ rs, map_zero] at e
    exact e
  have inb : EndAndLeviPositions.localSubspaceInFrame X F (a * b) v = (EndAndLeviPositions.localSubspaceInFrame X F a v).comap (Lc.evG v b).1.mulVecLin := by
    rw [EndAndLeviPositions.localSubspaceInFrame_eq_comap, EndAndLeviPositions.localSubspaceInFrame_eq_comap, map_mul, Units.val_mul, Matrix.mulVecLin_mul, Submodule.comap_comp]
  have key : i ∈ EndAndLeviPositions.jumps (EndAndLeviPositions.localSubspaceInFrame X F (a * b) v) ↔ i ∈ EndAndLeviPositions.jumps (EndAndLeviPositions.localSubspaceInFrame X F a v) := by
    rw [inb]
    exact mem_iff_of_lo (lo_jumps_comap _ _ _ (cut i (.inl rfl))) (lo_jumps_comap _ _ _ (cut (i + 1) (.inr rfl)))
  rw [EndAndLeviPositions.pos_eq, EndAndLeviPositions.pos_eq]
  split_ifs <;> simp [Finset.mem_sdiff, key]
end

section keys
variable {p N M : ℕ} {K : Type} [Field K] (X : Side p K) (B : Blk N M K)

def Cut (v : Pl K) (c : ℕ) : Prop := ¬ (v ∈ B.V ∧ B.o v < c ∧ c < B.o v + M)

def SameKey (S : Set (Pl K)) (I I' : Pos K) : Prop :=
  ∀ v ∈ S, (I v).card = (I' v).card ∧ ∀ i, ¬ B.Has v i → (i ∈ I v ↔ i ∈ I' v)

def rk (T : Finset (Pl K)) (I : Pos K) : ℕ :=
  ∑ v ∈ T, ∑ c ∈ (Finset.range (N + 1)).filter (Cut B v), X.cnt v (I v) c

theorem cnt_eq (v : Pl K) (I : Finset ℕ) (c : ℕ) : X.cnt v I c = if v ∈ X.P then I.card - EndAndLeviPositions.lo I c else EndAndLeviPositions.lo I c := by
  have e : EndAndLeviPositions.lo I c = (I.filter (· < c)).card := by
    simp only [EndAndLeviPositions.lo]; congr 1; ext j; simp [and_comm]
  rw [e, Side.cnt]
  split_ifs with h
  · have := Finset.card_filter_add_card_filter_not (s := I) (· < c)
    simp only [h, not_true_eq_false, iff_false]
    omega
  · simp [h]

theorem lo_cut {v : Pl K} {I I' : Finset ℕ} (card : I.card = I'.card) (free : ∀ i, ¬ B.Has v i → (i ∈ I ↔ i ∈ I'))
    {c : ℕ} (hc : Cut B v c) : EndAndLeviPositions.lo I c = EndAndLeviPositions.lo I' c := by
  have fr : I.filter (fun j => ¬ B.Has v j) = I'.filter (fun j => ¬ B.Has v j) := by
    ext j; simp only [Finset.mem_filter]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by simpa [free j b] using a, b⟩
  have split (J : Finset ℕ) : EndAndLeviPositions.lo J c = ((J.filter (fun j => ¬ B.Has v j)).filter (· < c)).card +
      ((J.filter (fun j => B.Has v j)).filter (· < c)).card := by
    rw [← Finset.card_union_of_disjoint]
    · simp only [EndAndLeviPositions.lo]; congr 1; ext j; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro j a b; simp only [Finset.mem_filter] at a b; exact a.1.2 b.1.2
  have blk (J : Finset ℕ) : ((J.filter (fun j => B.Has v j)).filter (· < c)).card =
      if v ∈ B.V ∧ B.o v + M ≤ c then J.card - (J.filter (fun j => ¬ B.Has v j)).card else 0 := by
    have t := Finset.card_filter_add_card_filter_not (s := J) (fun j => B.Has v j)
    split_ifs with h
    · rw [Finset.filter_true_of_mem fun j hj => by
        have := (Finset.mem_filter.1 hj).2; unfold Blk.Has at this; omega]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj hjc
      obtain ⟨hv, h1, h2⟩ := (Finset.mem_filter.1 hj).2
      unfold Cut at hc
      have : ¬ (B.o v + M ≤ c) := fun q => h ⟨hv, q⟩
      exact hc ⟨hv, by omega, by omega⟩
  rw [split, split, blk, blk, fr, card]
end keys

section keys2
variable {p N M : ℕ} {K : Type} [Field K] [NumberField K] (X : Side p K) (B : Blk N M K)

omit [NumberField K] in
theorem lo_le_card (I : Finset ℕ) (c : ℕ) : EndAndLeviPositions.lo I c ≤ I.card :=
  Finset.card_le_card Finset.inter_subset_left

omit [NumberField K] in
theorem rk_eq_of_key {S : Set (Pl K)} {T : Finset (Pl K)} (hT : ∀ v ∈ T, v ∈ S) {I I' : Pos K} (h : SameKey B S I I') :
    rk X B T I = rk X B T I' := by
  unfold rk
  refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨card, free⟩ := h v (hT v hv)
  rw [cnt_eq, cnt_eq, lo_cut B card free (Finset.mem_filter.1 hc).2, card]

omit [NumberField K] in
theorem rk_mono {S : Set (Pl K)} {T : Finset (Pl K)} (hT : ∀ v ∈ T, v ∈ S) {I I' : Pos K} (h : X.Spec S I I') :
    rk X B T I ≤ rk X B T I' :=
  Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun c _ => (h v (hT v hv)).2 c

omit [NumberField K] in
theorem key_of_rk {S : Set (Pl K)} {T : Finset (Pl K)} (hT : ∀ v ∈ S, v ∈ T) (hT' : ∀ v ∈ T, v ∈ S) {I I' : Pos K}
    (h : X.Spec S I I') (e : rk X B T I = rk X B T I') (sI : ∀ v ∈ S, I v ⊆ Finset.range N)
    (sI' : ∀ v ∈ S, I' v ⊆ Finset.range N) : SameKey B S I I' := by
  intro v hv
  have card := (h v hv).1
  refine ⟨card, fun i hi => ?_⟩
  have e₁ := (Finset.sum_eq_sum_iff_of_le fun w hw => Finset.sum_le_sum fun c _ => (h w (hT' w hw)).2 c).1 e v (hT v hv)
  have e₂ := (Finset.sum_eq_sum_iff_of_le fun c _ => (h v hv).2 c).1 e₁
  have lo_eq : ∀ c, c ≤ N → Cut B v c → EndAndLeviPositions.lo (I v) c = EndAndLeviPositions.lo (I' v) c := by
    intro c hcN hc
    have q := e₂ c (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc⟩)
    rw [cnt_eq, cnt_eq, card] at q
    split_ifs at q with hP
    · have l1 := lo_le_card (I v) c
      have l2 := lo_le_card (I' v) c
      rw [card] at l1
      omega
    · exact q
  by_cases hN : i < N
  · have c1 : Cut B v i := fun ⟨hv', h1, h2⟩ => hi ⟨hv', by omega, by omega⟩
    have c2 : Cut B v (i + 1) := fun ⟨hv', h1, h2⟩ => hi ⟨hv', by omega, by omega⟩
    exact mem_iff_of_lo (lo_eq i hN.le c1) (lo_eq (i + 1) hN c2)
  · have a : i ∉ I v := fun m => hN (Finset.mem_range.1 (sI v hv m))
    have b : i ∉ I' v := fun m => hN (Finset.mem_range.1 (sI' v hv m))
    simp [a, b]

def finiteKey (S : Set (Pl K)) (I : Pos K) : S → Finset (Fin N) × Finset (Fin N) := fun v =>
  (Finset.univ.filter fun i : Fin N => i.1 ∈ I v.1 ∧ ¬ B.Has v.1 i.1, Finset.univ.filter fun i : Fin N => i.1 < (I v.1).card)

omit [NumberField K] in
theorem sameKey_of_finiteKey_eq {S : Set (Pl K)} {I I' : Pos K} (sI : ∀ v ∈ S, I v ⊆ Finset.range N ∧ (I v).card ≤ N)
    (sI' : ∀ v ∈ S, I' v ⊆ Finset.range N ∧ (I' v).card ≤ N) (e : finiteKey B S I = finiteKey B S I') : SameKey B S I I' := by
  intro v hv
  have e' := congrFun e ⟨v, hv⟩
  simp only [finiteKey, Prod.mk.injEq] at e'
  obtain ⟨e₁, e₂⟩ := e'
  have hcard : (I v).card = (I' v).card := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have m : (⟨(I v).card, by have := (sI' v hv).2; omega⟩ : Fin N) ∈
          Finset.univ.filter fun i : Fin N => i.1 < (I' v).card := by simp [l]
      rw [← e₂] at m
      simp at m
    · have m : (⟨(I' v).card, by have := (sI v hv).2; omega⟩ : Fin N) ∈
          Finset.univ.filter fun i : Fin N => i.1 < (I v).card := by simp [l]
      rw [e₂] at m
      simp at m
  refine ⟨hcard, fun i hi => ?_⟩
  by_cases hN : i < N
  · have := congrArg (fun s : Finset (Fin N) => (⟨i, hN⟩ : Fin N) ∈ s) e₁
    simpa [hi] using this
  · have a : i ∉ I v := fun m => hN (Finset.mem_range.1 ((sI v hv).1 m))
    have b : i ∉ I' v := fun m => hN (Finset.mem_range.1 ((sI' v hv).1 m))
    simp [a, b]
end keys2

section peel
variable {p N M : ℕ} [Fact p.Prime] {K R V : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup V] [Module R V]
  (X : Side p K) (B : Blk N M K) {S : Set (Pl K)} {U : Subgroup (GA K N)} {π : Submodule R (GA K N → V)}

omit [Fact p.Prime] in
theorem SameKey.trans' {I I' I'' : Pos K} (a : SameKey B S I I') (b : SameKey B S I' I'') : SameKey B S I I'' :=
  fun v hv => ⟨(a v hv).1.trans (b v hv).1, fun i hi => ((a v hv).2 i hi).trans ((b v hv).2 i hi)⟩

omit [Fact p.Prime] in
theorem SameKey.symm' {I I' : Pos K} (a : SameKey B S I I') : SameKey B S I' I :=
  fun v hv => ⟨(a v hv).1.symm, fun i hi => ((a v hv).2 i hi).symm⟩

omit [Fact p.Prime] in
theorem SameKey.rfl' {I : Pos K} : SameKey B S I I := fun _ _ => ⟨rfl, fun _ _ => Iff.rfl⟩

omit [Fact p.Prime] in
theorem spec_trans' {I J L : Pos K} (a : X.Spec S I J) (b : X.Spec S J L) : X.Spec S I L := fun v hv =>
  ⟨(a v hv).1.trans (b v hv).1, fun i => ((a v hv).2 i).trans ((b v hv).2 i)⟩

omit [Fact p.Prime] in
theorem spec_refl' (I : Pos K) : X.Spec S I I := fun _ _ => ⟨rfl, fun _ => le_rfl⟩

theorem fam_pos {F : CoordSubspace K N} (hb : F ≠ ⊥) (ht : F ≠ ⊤) (a : GA K N) : IsFamily N (X.pos F a) :=
  ⟨Module.finrank K F, Nat.pos_of_ne_zero fun z => hb (Submodule.finrank_eq_zero.1 z), by simpa using Submodule.finrank_lt ht,
    fun v => ⟨EndAndLeviPositions.pos_subset .., X.card_pos F a⟩⟩

omit [NumberField K] [Fact p.Prime] in
theorem fam_bounds {I : Pos K} (h : IsFamily N I) : ∀ v ∈ S, I v ⊆ Finset.range N ∧ (I v).card ≤ N := by
  obtain ⟨k, -, kN, f⟩ := h
  exact fun v _ => ⟨(f v).1, by rw [(f v).2]; omega⟩

theorem peel (fin : S.Finite) (c : R) (Lo Up : Set (Pos K))
    (hyp : ∀ A₁ A', X.IsSupp S A₁ → X.IsSupp S A' → B.Inv X A₁ → B.Inv X A' → Lo ⊆ A₁ → A₁ ⊆ A' → A' ⊆ Up →
      OneKey S B A₁ A' → Kills (X.rel (coef S U π) A₁ A') c) :
    ∀ m : ℕ, ∀ A₀ A, X.IsSupp S A₀ → X.IsSupp S A → B.Inv X A₀ → B.Inv X A → Lo ⊆ A₀ → A₀ ⊆ A → A ⊆ Up →
      (finiteKey B S '' {I ∈ A \ A₀ | IsFamily N I}).ncard ≤ m → Kills (X.rel (coef S U π) A₀ A) (c ^ m) := by
  have := fin.fintype
  set T := fin.toFinset
  have hT : ∀ v ∈ S, v ∈ T := fun v h => fin.mem_toFinset.2 h
  have hT' : ∀ v ∈ T, v ∈ S := fun v h => fin.mem_toFinset.1 h
  intro m
  induction m with
  | zero =>
    intro A₀ A s₀ sA j₀ jA lo le up hm
    have none : ∀ I ∈ A \ A₀, ¬ IsFamily N I := fun I hI hf => by
      have e := (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hm)
      exact (Set.eq_empty_iff_forall_notMem.1 e) _ ⟨I, ⟨hI, hf⟩, rfl⟩
    exact kills_rel_of_no_family X _ none _
  | succ m ih =>
    intro A₀ A s₀ sA j₀ jA lo le up hm
    by_cases ex : {I ∈ A \ A₀ | IsFamily N I}.Nonempty
    swap
    · exact kills_rel_of_no_family X _ (fun I hI hf => ex ⟨I, hI, hf⟩) _
    obtain ⟨c₀, ⟨hc, fc⟩, hmin⟩ : ∃ c₀ ∈ {I ∈ A \ A₀ | IsFamily N I}, ∀ J ∈ {I ∈ A \ A₀ | IsFamily N I},
        rk X B T c₀ ≤ rk X B T J :=
      ⟨Function.argminOn (rk X B T) _ ex, Function.argminOn_mem (rk X B T) _ ex, fun J hJ => Function.argminOn_le (rk X B T) _ hJ⟩
    let Rm : Set (Pos K) := {I | ∃ c', c' ∈ A \ A₀ ∧ IsFamily N c' ∧ SameKey B S c' c₀ ∧ X.Spec S I c'}
    let A₁ : Set (Pos K) := A \ Rm
    have f4 : ∀ I ∈ A₀, I ∉ Rm := fun I hI ⟨c', hc', _, _, sp⟩ => hc'.2 (s₀ I hI c' sp)
    have f3 : ∀ I ∈ A \ A₀, IsFamily N I → I ∈ Rm → SameKey B S I c₀ := by
      rintro I hI fI ⟨c', hc', fc', kc', sp⟩
      have e₁ := rk_eq_of_key X B hT' kc'
      have l₁ := rk_mono X B hT' sp
      have l₂ := hmin I ⟨hI, fI⟩
      have k := key_of_rk X B hT hT' sp (by omega) (fun v hv => (fam_bounds fI v hv).1) (fun v hv => (fam_bounds fc' v hv).1)
      exact k.trans' B kc'
    have s₁ : X.IsSupp S A₁ := fun I hI I' sp =>
      ⟨sA I hI.1 I' sp, fun ⟨c', hc', fc', kc', sp'⟩ => hI.2 ⟨c', hc', fc', kc', spec_trans' X sp sp'⟩⟩
    have le₀ : A₀ ⊆ A₁ := fun I hI => ⟨le hI, f4 I hI⟩
    have le₁ : A₁ ⊆ A := Set.sdiff_subset
    have j₁ : B.Inv X A₁ := by
      rintro F a b g t tri ⟨ha, hna⟩
      refine ⟨jA F a b g t tri ha, ?_⟩
      rintro ⟨c', hc', fc', kc', sp⟩
      have nS : ¬ X.Spec S (X.pos F a) c₀ := fun q => hna ⟨c₀, hc, fc, SameKey.rfl' B, q⟩
      obtain ⟨v, hv, -⟩ : ∃ v ∈ S, True := by
        by_contra h
        exact nS fun v hv => (h ⟨v, hv, trivial⟩).elim
      obtain ⟨k', k0, kN, fk⟩ := fc'
      have cardc := (sp v hv).1
      rw [X.card_pos F (a * b), (fk v).2] at cardc
      have hb : F ≠ ⊥ := fun e => by rw [e, finrank_bot] at cardc; omega
      have ht : F ≠ ⊤ := fun e => by rw [e, finrank_top, Module.finrank_fin_fun] at cardc; omega
      have n₀ : X.pos F (a * b) ∉ A₀ := fun m => hc'.2 (s₀ _ m c' sp)
      have k' : SameKey B S (X.pos F (a * b)) c₀ :=
        f3 _ ⟨jA F a b g t tri ha, n₀⟩ (fam_pos X hb ht _) ⟨c', hc', ⟨k', k0, kN, fk⟩, kc', sp⟩
      have kk : SameKey B S (X.pos F a) (X.pos F (a * b)) := fun w _ =>
        ⟨by rw [X.card_pos, X.card_pos], fun i hi => (free_pos_tri X B tri F a w hi).symm⟩
      have n₁ : X.pos F a ∉ A₀ := fun m => n₀ (j₀ F a b g t tri m)
      exact hna ⟨X.pos F a, ⟨ha, n₁⟩, fam_pos X hb ht a, kk.trans' B k', spec_refl' X _⟩
    have one : OneKey S B A₁ A := by
      intro I hI I' hI' fI fI' v hv
      have rI : I ∈ Rm := not_not.1 fun n => hI.2 ⟨hI.1, n⟩
      have rI' : I' ∈ Rm := not_not.1 fun n => hI'.2 ⟨hI'.1, n⟩
      have a := f3 I ⟨hI.1, fun m => f4 I m rI⟩ fI rI
      have b := f3 I' ⟨hI'.1, fun m => f4 I' m rI'⟩ fI' rI'
      exact (a.trans' B b.symm') v hv
    have small : (finiteKey B S '' {I ∈ A₁ \ A₀ | IsFamily N I}).ncard ≤ m := by
      have ss : finiteKey B S '' {I ∈ A₁ \ A₀ | IsFamily N I} ⊂ finiteKey B S '' {I ∈ A \ A₀ | IsFamily N I} := by
        refine ⟨Set.image_mono fun I h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, fun sub => ?_⟩
        obtain ⟨J, ⟨hJ, fJ⟩, eJ⟩ := sub ⟨c₀, ⟨hc, fc⟩, rfl⟩
        have kJ := sameKey_of_finiteKey_eq B (fam_bounds fJ) (fam_bounds fc) eJ
        exact hJ.1.2 ⟨J, ⟨hJ.1.1, hJ.2⟩, fJ, kJ, spec_refl' X J⟩
      exact Nat.lt_succ_iff.1 (lt_of_lt_of_le (Set.ncard_lt_ncard ss (Set.toFinite _)) hm)
    have k₁ := ih A₀ A₁ s₀ s₁ j₀ j₁ lo le₀ (le₁.trans up) small
    have k₂ := hyp A₁ A s₁ sA j₁ jA (lo.trans le₀) le₁ up one
    obtain ⟨hi, hq, inj, exq, su⟩ := exact_rel_triple (S := S) (U := U) (π := π) X le₀ le₁
    rw [pow_succ']
    exact Kills.kills_mul_of_shortExact₂ (Side.valid_rel X).isDifferentialGraded₂ hi hq inj exq su k₂ k₁
end peel

theorem Kills.of_bijective_symm {R Γ₁ Γ₂ I₁ I₂ A₁ A₂ : Type} [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂]
    [Module R A₂] {Φ : Sys R Γ₁ I₁ A₁} {Ψ : Sys R Γ₂ I₂ A₂} {f : Φ.Ch →ₗ[R] Ψ.Ch} (hf : IsHom 0 f) (b : Function.Bijective f)
    {c : R} (k : Kills Ψ c) : Kills Φ c := by
  intro z hz
  have hfz : DifferentialGrading.d (f z) = 0 := by rw [hf.comm, hz, map_zero]
  obtain ⟨y', hy'⟩ := k (f z) hfz
  obtain ⟨y, rfl⟩ := b.2 y'
  exact ⟨y, b.1 (by rw [← hf.comm, hy', map_smul])⟩

section inter
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) (B : Blk N M K) {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {V : Rep.{0} R (GA K M)}

theorem bijective_inter (fin : S.Finite) (finB : B.V.Finite) {A₀ A : Set (Pos K)} (s₀ : X.IsSupp S A₀) (sA : X.IsSupp S A)
    (j₀ : B.Inv X A₀) (jA : B.Inv X A) :
    IsHom 0 ((X.rel (blockCoefficients X S δ B V) A₀ A).map (X.rel (blockCoefficients X S δ B V) (A₀ ∩ A) A) id id) ∧
      Function.Bijective ((X.rel (blockCoefficients X S δ B V) A₀ A).map (X.rel (blockCoefficients X S δ B V) (A₀ ∩ A) A) id id) := by
  have alB : ∀ s : List (SubspaceFlagVertex K N), X.alive (A₀ ∩ A) s = X.alive A₀ s ∩ X.alive A s := fun s => by
    ext a
    refine ⟨fun h => ⟨fun F hF => alive_subset_alive_of_subset X Set.inter_subset_left s h F hF,
      fun F hF => alive_subset_alive_of_subset X Set.inter_subset_right s h F hF⟩, fun h F hF => ?_⟩
    rcases h.1 F hF with a₁ | a₁ | a₁
    · exact .inl a₁
    · exact .inr (.inl a₁)
    rcases h.2 F hF with a₂ | a₂ | a₂
    · exact .inl a₂
    · exact .inr (.inl a₂)
    exact .inr (.inr ⟨a₁, a₂⟩)
  have m : (X.rel (blockCoefficients X S δ B V) A₀ A).IsMap (X.rel (blockCoefficients X S δ B V) (A₀ ∩ A) A) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
      fun s _ f hf => by
        simp only [List.map_id]
        exact ⟨hf.1, mem_vanish.2 fun y hy => mem_vanish.1 hf.2 y (by rw [alB] at hy; exact hy.1)⟩,
      fun _ _ _ _ z => by rwa [List.map_id]⟩
  have cl : ∀ {A'}, X.IsSupp S A' → ∀ s : List (SubspaceFlagVertex K N), IsClosed (X.alive A' s) := fun h s => by
    simp only [Side.alive, Set.setOf_forall]
    exact isClosed_iInter fun F => isClosed_iInter fun _ => X.isClosed_allows fin h F
  have st : ∀ {A'}, X.IsSupp S A' → B.Inv X A' → ∀ s, ∀ a ∈ X.alive A' s, ∀ h ∈ StratumShapiroLemma.stab p S B, a * h ∈ X.alive A' s :=
    fun hA jA' s a ha h hh F hF => StratumShapiroLemma.allows_stab finB hA jA' hh (ha F hF)
  refine ⟨m.isHom X.valid_rel X.valid_rel, ?_, fun y => ?_⟩
  · rw [← LinearMap.ker_eq_bot, m.ker X.valid_rel X.valid_rel, Submodule.span_eq_bot]
    rintro _ ⟨s, f, -, z, rfl⟩
    exact Sys.of_null z
  · induction y using Sys.Ch.ind with
    | of s f hf =>
      obtain ⟨g, hg, gZ, gZ'⟩ := StratumShapiroLemma.split finB (cl s₀ s) (cl sA s) (st s₀ j₀ s) (st sA jA s) hf.1
        fun a h h' => mem_vanish.1 hf.2 a (by rw [alB]; exact ⟨h, h'⟩)
      have hgs : g ∈ (X.rel (blockCoefficients X S δ B V) A₀ A).sub s := ⟨hg, mem_vanish.2 gZ⟩
      refine ⟨Sys.of _ s g, ?_⟩
      rw [m.map_of hgs, List.map_id]
      have hg' : g ∈ (X.rel (blockCoefficients X S δ B V) (A₀ ∩ A) A).sub s :=
        ⟨hg, mem_vanish.2 fun y hy => gZ y (by rw [alB] at hy; exact hy.1)⟩
      have n : f - g ∈ (X.rel (blockCoefficients X S δ B V) (A₀ ∩ A) A).null s :=
        mem_vanish.2 fun a ha => by rw [Pi.sub_apply, gZ' a ha, sub_self]
      have := (Sys.isCo_of _).lin s |>.add _ hg' _ (sub_mem hf hg')
      rw [add_sub_cancel, Sys.of_null n, add_zero] at this
      exact this.symm
    | add x y a b =>
      obtain ⟨a, rfl⟩ := a
      obtain ⟨b, rfl⟩ := b
      exact ⟨a + b, map_add _ _ _⟩
end inter

theorem reduce_blk {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) (B : Blk N M K)
    (le : B.V ⊆ wild p K) (s : ℕ) : ∃ m : ℕ,
    ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] S (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ V : Rep.{0} R (GA K M), IsSmoothRep V → ∀ A₀ A, X.IsSupp S A₀ → X.IsSupp S A → B.Inv X A₀ → B.Inv X A → ∀ c : R,
    (∀ A₁ A', X.IsSupp S A₁ → X.IsSupp S A' → B.Inv X A₁ → B.Inv X A' → A₀ ∩ A ⊆ A₁ → A₁ ⊆ A' → A' ⊆ A →
      OneKey S B A₁ A' → Kills (X.rel (coef S (cong p K N) (indSub (parRel X S δ B) V)) A₁ A') c) →
    Kills (X.rel (coef S (cong p K N) (indSub (parRel X S δ B) V)) A₀ A) (c ^ m) := by
  refine ⟨(2 ^ N * 2 ^ N) ^ s, ?_⟩
  intro R _ _ _ S δ hδ hs V _ A₀ A s₀ sA j₀ jA c hyp
  have fin : S.Finite := hδ.lev.finite
  have finB : B.V.Finite := fin.subset (le.trans hδ.lev.wild)
  have s₀' : X.IsSupp S (A₀ ∩ A) := fun I hI I' sp => ⟨s₀ I hI.1 I' sp, sA I hI.2 I' sp⟩
  have j₀' : B.Inv X (A₀ ∩ A) := fun F a b g t tri hI => ⟨j₀ F a b g t tri hI.1, jA F a b g t tri hI.2⟩
  have := fin.fintype
  have bound : (finiteKey B S '' {I ∈ A \ (A₀ ∩ A) | IsFamily N I}).ncard ≤ (2 ^ N * 2 ^ N) ^ s := by
    refine (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have e : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [e]
    exact hs
  have k := peel X B (U := cong p K N) (π := indSub (parRel X S δ B) V) fin c (A₀ ∩ A) A hyp _ (A₀ ∩ A) A s₀' sA j₀' jA
    subset_rfl Set.inter_subset_right subset_rfl bound
  obtain ⟨hf, bij⟩ := bijective_inter X B (δ := δ) (V := V) fin finB s₀ sA j₀ jA
  exact Kills.of_bijective_symm hf bij k

end ArtinAllFieldsProofs.StrataBlockAnnihilation
