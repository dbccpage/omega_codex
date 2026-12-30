import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Basic
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function Matrix Module

variable {ι κ β R R' K : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [CommRing R] [CommRing R'] [Field K]

structure IsVec (w : (ι → κ) → K) : Prop where
  pluck : IsPluckerVector w
  ne : w ≠ 0

theorem monomialTensorAction_pluck (π : κ → κ) (ε : κ → R) (F : Matrix κ ι R) : monomialTensorAction π ε (pluckerVector₂ F) = pluckerVector₂ (of fun k j => ε k * F (π k) j) :=
  funext fun a => (det_mul_column (fun i => ε (a i)) (F.submatrix (π ∘ a) id)).symm

theorem mono_injective {π : κ → κ} {ε : κ → R} (hπ : Surjective π) (hε : ∀ k, IsUnit (ε k)) : Injective (mono π ε) := fun _ _ h =>
  funext (hπ.forall.2 fun k => (hε k).mul_left_cancel (congrFun h k))

namespace IsVec
variable {w w' : (ι → κ) → K} (h : IsVec w)
include h

theorem space_eq {c : K} {F} (e : w = c • Charts.pluckerVector₂ F) : space w = colSpan F := by
  obtain ⟨a, ha⟩ := ne_iff.1 h.ne
  subst e
  exact space_smul_pluckerVector₂ (left_ne_zero_of_mul ha).isUnit (right_ne_zero_of_mul ha).isUnit

theorem exists_frame : ∃ (c : K) (F : Matrix κ ι K), c ≠ 0 ∧ Injective F.mulVec ∧ w = c • Charts.pluckerVector₂ F := by
  obtain ⟨a, ha⟩ := ne_iff.1 h.ne
  have u : IsUnit (w a) := Ne.isUnit ha
  refine ⟨_, _, ha, fun x y e => ?_, h.pluck.eq_smul_pluckerVector₂ u⟩
  rw [← one_mulVec x, ← one_mulVec y, ← h.pluck.inverse_cols_submatrix u]
  exact congr($e ∘ a)

theorem finrank_space : finrank K (space w) = Fintype.card ι := by
  obtain ⟨c, F, -, i, e⟩ := h.exists_frame
  rw [h.space_eq e, colSpan, LinearMap.finrank_range_of_inj i]; simp

theorem eq_smul (h' : IsVec w') (le : space w' ≤ space w) : ∃ c : K, w' = c • w := by
  obtain ⟨c, F, n, -, e⟩ := h.exists_frame
  obtain ⟨c', F', -, -, e'⟩ := h'.exists_frame
  rw [h.space_eq e, h'.space_eq e'] at le
  obtain ⟨P, rfl⟩ := colSpan_le_iff.1 le
  exact ⟨c' * P.det / c, by rw [e, e', pluckerVector₂_mul, smul_smul, smul_smul, div_mul_cancel₀ _ n]⟩

theorem perm (a : ι → κ) (σ : Equiv.Perm ι) : w (a ∘ σ) = (σ.sign : ℤ) * w a := by
  obtain ⟨c, F, -, -, rfl⟩ := h.exists_frame
  exact (congrArg (c * ·) (det_permute σ (F.submatrix a id))).trans (mul_left_comm _ _ _)

theorem isVec_and_space_monomialTensorAction {π : κ → κ} {ε : κ → K} (hπ : Surjective π) (hε : ∀ k, IsUnit (ε k)) :
    IsVec (monomialTensorAction π ε w) ∧ space (monomialTensorAction π ε w) = (space w).map (mono π ε) := by
  obtain ⟨c, F, -, -, e⟩ := h.exists_frame
  have e' := congrArg (LagrangianBundles.monomialTensorAction π ε) e
  rw [monomialTensorAction_smul, monomialTensorAction_pluck] at e'
  obtain ⟨a, ha⟩ := ne_iff.1 h.ne
  obtain ⟨a, rfl⟩ := hπ.comp_left a
  have v : IsVec (LagrangianBundles.monomialTensorAction π ε w) := ⟨e' ▸ (isPlucker_pluckerVector₂ _).smul _,
    ne_iff.2 ⟨a, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => (hε _).ne_zero) ha⟩⟩
  refine ⟨v, ?_⟩
  rw [v.space_eq e', h.space_eq e, colSpan, colSpan, ← LinearMap.range_comp]
  congr 1; ext; simp

end IsVec

theorem flag_eq_map {w w' : Pair ι R} {f : _ →ₗ[R] _} (hf : Injective f) (h : ∀ t, space (w' t) = (space (w t)).map f) :
    ∀ b, flag w' b = (flag w b).map f
  | true => by simp only [flag, h, Submodule.map_sup]
  | false => by simp only [flag, h, Submodule.map_inf f hf]

theorem laplace (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) : ∑ σ : Equiv.Perm.ModSumCongr ι ι,
    (σ.out.sign : ℤ) • ((M.submatrix (σ.out ∘ .inl) .inl).det * (M.submatrix (σ.out ∘ .inr) .inr).det) = M.det := by
  have b : Bijective fun x : Equiv.Perm.ModSumCongr ι ι × _ => x.1.out * Equiv.Perm.sumCongrHom ι ι x.2 := by
    refine ⟨fun x y e => ?_, fun σ => ?_⟩
    · have k := congrArg (QuotientGroup.mk (s := (Equiv.Perm.sumCongrHom ι ι).range)) e
      dsimp only at k e
      rw [QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩), QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨_, rfl⟩),
        QuotientGroup.out_eq', QuotientGroup.out_eq'] at k
      exact Prod.ext k (Equiv.Perm.sumCongrHom_injective (mul_left_cancel (k ▸ e)))
    · obtain ⟨⟨_, x, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (Equiv.Perm.sumCongrHom ι ι).range σ
      exact ⟨(σ, x⁻¹), by simp only [e, map_inv, mul_inv_cancel_right]⟩
  rw [det_apply' M, ← b.sum_comp]
  simp only [Fintype.sum_prod_type, det_apply', Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp; ring

def big (F : Bool → Matrix κ ι R) : Matrix (Bool × κ) (ι ⊕ ι) R :=
  of fun k => Sum.elim (fun j => if k.1 then F true k.2 j else 0) (F false k.2)

omit [DecidableEq ι] in
theorem big_mulVec (F : Bool → Matrix κ ι R) (x b k) :
    (big F *ᵥ x) (b, k) = (if b then (F true *ᵥ (x ∘ .inl)) k else 0) + (F false *ᵥ (x ∘ .inr)) k := by
  simp [big, mulVec, dotProduct]

theorem tensor_pluck (F : Bool → Matrix (ι ⊕ ι) ι R) (X a) : tensor (fun t => pluckerVector₂ (F t)) X a = pluckerVector₂ (big F) fun j => (X j, a j) := by
  rw [pluckerVector₂, ← laplace, tensor]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · simp only [both, pluckerVector₂]; congr 3; ext; simp [big, h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [det_eq_zero_of_row_eq_zero i (by simp [big, hi])]; simp

def cut (X : β → Bool) (Ω : (β → κ) → R) (a : β → κ) (b : Bool) : Submodule R (κ → R) where
  carrier := {v | ∀ k, v k * Ω a = ∑ j with X j = b, v (a j) * Ω (update a j k)}
  add_mem' x y k := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, x k, y k]
  zero_mem' := by simp
  smul_mem' c v x k := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, x k, Finset.mul_sum]

theorem mem_cut {X : β → Bool} {Ω : (β → κ) → R} {a b v} :
    v ∈ cut X Ω a b ↔ ∀ k, v k * Ω a = ∑ j with X j = b, v (a j) * Ω (update a j k) := Iff.rfl

theorem cut_smul {c : R} (h : IsUnit c) (X : β → Bool) (Ω : (β → κ) → R) (a b) : cut X (c • Ω) a b = cut X Ω a b := by
  ext; simp only [mem_cut, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, h.mul_right_inj]

theorem map_mem_cut (f : R →+* R') {X : β → Bool} {Ω : (β → κ) → R} {a b v} (h : v ∈ cut X Ω a b) : f ∘ v ∈ cut X (f ∘ Ω) a b :=
  fun k => by simpa using congrArg f (h k)

theorem map_mem_cut_iff {f : R →+* R'} (hf : Injective f) {X : β → Bool} {Ω : (β → κ) → R} {a b v} :
    f ∘ v ∈ cut X (f ∘ Ω) a b ↔ v ∈ cut X Ω a b := ⟨fun h k => hf (by simpa using h k), map_mem_cut f⟩

def Alt (X : β → Bool) (Ω : (β → κ) → R) : Prop := ∀ a i j, i ≠ j → X i = X j → a i = a j → Ω a = 0

theorem Alt.sum {X : β → Bool} {Ω : (β → κ) → R} (h : Alt X Ω) (a i) (x : β → R) :
    ∑ j with X j = X i, x j * Ω (update a j (a i)) = x i * Ω a := by
  rw [Finset.sum_eq_single_of_mem i (by simp), update_eq_self]
  intro j hj n
  rw [h _ j i n (by simpa using hj) (by simp [n.symm]), mul_zero]

theorem Alt.col_mem {X : β → Bool} {Ω : (β → κ) → R} (h : Alt X Ω) (a i) : (fun k => Ω (update a i k)) ∈ cut X Ω a (X i) := fun k => by
  dsimp only
  rw [Finset.sum_eq_single_of_mem i (by simp), update_eq_self, mul_comm]
  intro j hj n
  rw [h _ j i n (by simpa using hj) (by simp [n]), zero_mul]

theorem cut_le {X : β → Bool} {Ω : (β → κ) → R} {a b} {W : Submodule R (κ → R)} (u : IsUnit (Ω a))
    (h : ∀ j, X j = b → (fun k => Ω (update a j k)) ∈ W) : cut X Ω a b ≤ W := fun v hv => by
  rw [← W.smul_mem_iff_of_isUnit u, show Ω a • v = ∑ j with X j = b, v (a j) • fun k => Ω (update a j k) from
    funext fun k => by simpa [mul_comm] using hv k]
  exact sum_mem fun j hj => W.smul_mem _ (h j (by simpa using hj))

omit [DecidableEq β] in
theorem exists_coords [Fintype κ] (W : Submodule K (κ → K)) (h : Fintype.card β = finrank K W) :
    ∃ a : β → κ, ∀ v ∈ W, v ∘ a = 0 → v = 0 := by
  let f (k) : Dual K W := LinearMap.proj k ∘ₗ W.subtype
  obtain ⟨α, a, ia, sp, li⟩ := exists_linearIndependent' K f
  let := Fintype.ofInjective a ia
  have top : Submodule.span K (Set.range f) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v n => by
    obtain ⟨k, hk⟩ := ne_iff.1 (Subtype.coe_injective.ne n); exact ⟨_, ⟨k, rfl⟩, hk⟩
  have c := finrank_span_eq_card li
  rw [sp, top, finrank_top, Subspace.dual_finrank_eq, ← h] at c
  let e := Fintype.equivOfCardEq c
  refine ⟨a ∘ e, fun v hv z => funext fun k => ?_⟩
  have : Dual.eval K W ⟨v, hv⟩ = 0 := LinearMap.ext_on_range (sp.trans top) (e.surjective.forall.2 (congrFun z))
  exact congr($this (f k))

section
variable {w : Pair ι K} (h : ∀ t, IsVec (w t)) {X : ι ⊕ ι → Bool} {r : ℕ} {a : ι ⊕ ι → ι ⊕ ι}
include h

theorem finrank_flag : finrank K (flag w true) + finrank K (flag w false) = Fintype.card ι + Fintype.card ι := by
  rw [flag, flag, Submodule.finrank_sup_add_finrank_inf_eq, (h _).finrank_space, (h _).finrank_space]

theorem exists_big : ∃ (c : K) (F : Bool → Matrix _ ι K), c ≠ 0 ∧ (∀ t, Injective (F t).mulVec) ∧ (∀ t, space (w t) = colSpan (F t)) ∧
    ∀ X a, tensor w X a = c * pluckerVector₂ (big F) fun j => (X j, a j) := by
  choose c F n i e using fun t => (h t).exists_frame
  exact ⟨_, F, mul_ne_zero (n true) (n false), i, fun t => (h t).space_eq (e t), fun X a => by
    rw [show w = _ from funext e, tensor_smul, ← tensor_pluck]; rfl⟩

theorem alt_tensor (X) : Alt X (tensor w X) := fun a i j n x y => by
  obtain ⟨c, F, -, -, -, e⟩ := exists_big h
  rw [e, pluckerVector₂, det_zero_of_row_eq n (by ext; simp [x, y]), mul_zero]

theorem tensor_ne_zero_iff : tensor w X a ≠ 0 ↔
    ∀ u ∈ space (w true), ∀ v ∈ space (w false), (∀ j, (if X j then u (a j) else 0) + v (a j) = 0) → u = 0 ∧ v = 0 := by
  obtain ⟨c, F, n, i, s, e⟩ := exists_big h
  rw [e, mul_ne_zero_iff_left n, pluckerVector₂, Ne, ← exists_mulVec_eq_zero_iff, s, s]
  constructor
  · rintro k _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z
    have : Sum.elim x y = 0 := by_contra fun n => k ⟨_, n, funext fun j => (big_mulVec F _ _ _).trans (z j)⟩
    rw [show x = 0 from congr($this ∘ .inl), show y = 0 from congr($this ∘ .inr)]; simp
  · rintro k ⟨x, n, z⟩
    obtain ⟨p, q⟩ := k _ ⟨x ∘ .inl, rfl⟩ _ ⟨x ∘ .inr, rfl⟩ fun j => (big_mulVec F _ _ _).symm.trans (congrFun z j)
    exact n (funext (Sum.rec (congrFun (i _ (p.trans (mulVec_zero _).symm))) (congrFun (i _ (q.trans (mulVec_zero _).symm)))))

theorem flag_eq_cut (hr : finrank K (flag w true) ≤ Fintype.card ι + r) (hX : Fits r X) (ha : tensor w X a ≠ 0) (b) :
    flag w b = cut X (tensor w X) a b := by
  have col (j) : ∃ u ∈ space (w true), ∃ v ∈ space (w false), (∀ k, tensor w X (update a j k) = (if X j then u k else 0) + v k) ∧
      ∀ i ≠ j, (if X i then u (a i) else 0) + v (a i) = 0 := by
    obtain ⟨c, F, -, -, s, e⟩ := exists_big h
    let x := c • fun i => ((big F).submatrix (fun j => (X j, a j)) id).adjugate i j
    have hx (k) : (big F *ᵥ x) k = c * pluckerVector₂ (big F) (update (fun j => (X j, a j)) j k) := by
      rw [mulVec_smul]; exact congr(c * $((cols_pluckerVector₂ (big F) fun j => (X j, a j)).symm) k j)
    refine ⟨F true *ᵥ (x ∘ .inl), (s _).ge ⟨_, rfl⟩, F false *ᵥ (x ∘ .inr), (s _).ge ⟨_, rfl⟩, fun k => ?_, fun i n => ?_⟩
    · rw [← big_mulVec, hx, e]; congr 2; ext1 i; exact apply_update (fun i k => (X i, k)) ..
    · rw [← big_mulVec, hx, (isPlucker_pluckerVector₂ _).alt (fun j => (X j, a j)) i j n, mul_zero]
  have alt := alt_tensor h X
  have top : flag w true = cut X (tensor w X) a true := by
    refine (Submodule.eq_of_le_of_finrank_le (cut_le ha.isUnit fun j hj => ?_) (hr.trans (hX.ge.trans ?_))).symm
    · obtain ⟨u, hu, v, hv, e, -⟩ := col j
      simp only [e, hj, if_true]; exact Submodule.add_mem_sup hu hv
    refine LinearIndependent.fintype_card_le_finrank (b := fun j : {j // X j} => ⟨fun k => tensor w X (update a j k), by
      simpa only [j.2] using alt.col_mem a j⟩) (Fintype.linearIndependent_iff.2 fun g e i => ?_)
    have := congr(($e).1 (a i))
    rw [Submodule.coe_sum, Finset.sum_apply, Fintype.sum_eq_single i] at this
    · simpa [ha] using this
    · intro j n
      have n := Subtype.coe_injective.ne n
      exact mul_eq_zero_of_right _ (alt _ j i n (j.2.trans i.2.symm) (by simp [n.symm]))
  cases b; swap; exact top
  have le : cut X (tensor w X) a false ≤ flag w false := cut_le ha.isUnit fun j hj => by
    obtain ⟨u, hu, v, hv, e, z⟩ := col j
    have : u + v = 0 := funext fun k => (mul_eq_zero_iff_right ha).1 <| (top.le (Submodule.add_mem_sup hu hv) k).trans <|
      Finset.sum_eq_zero fun i hi => mul_eq_zero_of_left (by
        have hi : X i = true := by simpa using hi
        simpa [hi] using z i (by rintro rfl; simp [hj] at hi)) _
    simp only [e, hj, Bool.false_eq_true, if_false, zero_add]
    exact ⟨(Submodule.add_mem_iff_right _ hu).1 (this ▸ zero_mem _), hv⟩
  refine le_antisymm (fun v hv => ?_) le
  have m : (∑ j with X j = false, v (a j) • fun k => tensor w X (update a j k)) ∈ cut X (tensor w X) a false :=
    sum_mem fun j hj => Submodule.smul_mem _ _ ((Finset.mem_filter.1 hj).2 ▸ alt.col_mem a j)
  have d := sub_mem (le m) (Submodule.smul_mem _ (tensor w X a) hv)
  have := ((tensor_ne_zero_iff h).1 ha _ (Submodule.neg_mem _ d.1) _ d.2 fun j => by
    have := alt.sum a j (v ∘ a)
    cases hj : X j <;> simp_all [mul_comm]).2
  rwa [sub_eq_zero.1 this, Submodule.smul_mem_iff _ ha] at m

theorem exists_tensor_ne_zero (hr : finrank K (flag w true) = Fintype.card ι + r) : ∃ X a, Fits r X ∧ tensor w X a ≠ 0 := by
  have fl := finrank_flag h
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (.univ : Finset (ι ⊕ ι))) (n := Fintype.card ι + r) (by simp; omega)
  obtain ⟨a, ha⟩ := exists_coords (β := s) (flag w true) (by simp [hs, hr])
  obtain ⟨b, hb⟩ := exists_coords (β := {j // j ∉ s}) (flag w false) (by simp [Fintype.card_subtype_compl, hs]; omega)
  refine ⟨(· ∈ s), fun j => if k : j ∈ s then a ⟨j, k⟩ else b ⟨j, k⟩, by simpa [Fits], (tensor_ne_zero_iff h).2 fun u hu v hv z => ?_⟩
  have e := ha _ (Submodule.add_mem_sup hu hv) (funext fun j => by simpa using z j)
  have := hb v ⟨(Submodule.add_mem_iff_right _ hu).1 (e ▸ zero_mem _), hv⟩ (funext fun j => by simpa [j.2] using z j)
  exact ⟨by simpa [this] using e, this⟩

theorem flag_eq_of_tensor {w' : Pair ι K} (h' : ∀ t, IsVec (w' t)) (hr : finrank K (flag w true) ≤ Fintype.card ι + r)
    (hr' : finrank K (flag w' true) ≤ Fintype.card ι + r) (hX : Fits r X) (ha : tensor w' X a ≠ 0) {π ε} (hπ : Surjective π)
    (hε : ∀ k, IsUnit (ε k)) {c : K} (e : tensor w' X = c • monomialTensorAction π ε (tensor w X)) (b) : flag w' b = (flag w b).map (mono π ε) := by
  have k := flag_eq_map (mono_injective hπ hε) fun t => ((h t).isVec_and_space_monomialTensorAction hπ hε).2
  rw [← tensor_monomialTensorAction] at e
  rw [flag_eq_cut h' hr' hX ha, ← k]
  rw [e] at ha ⊢
  rw [cut_smul (left_ne_zero_of_mul ha).isUnit, flag_eq_cut (fun t => ((h t).isVec_and_space_monomialTensorAction hπ hε).1) ?_ hX (right_ne_zero_of_mul ha)]
  rw [k]; exact (Submodule.finrank_map_le _ _).trans hr

end
end ArtinSoluble.L.LagrangianBundles
