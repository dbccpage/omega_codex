import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
noncomputable section
open Matrix Module
namespace ArtinAllFields.Cx.HeckeOperators
variable {k B M : Type} [Field k] [CommRing B] [AddCommMonoid M] {N n i : ℕ} {b c : Bool}

theorem rad_snoc (w x : Fin n → B) (t : B) :
    (rad b w).val *ᵥ Fin.snoc x t = if b then Fin.snoc (x + t • w) t else Fin.snoc x (w ⬝ᵥ x + t) := by
  ext i
  cases b <;> induction i using Fin.lastCases <;>
    simp [rad, radMat, blocks, mulVec, dotProduct, Fin.sum_univ_castSucc, one_apply, mul_comm]

theorem forall_snoc {α : Type} {P : (Fin (n + 1) → α) → Prop} : (∀ x, P x) ↔ ∀ x t, P (Fin.snoc x t) :=
  ⟨fun h _ _ => h _, fun h x => Fin.snoc_init_self x ▸ h _ _⟩

abbrev CoordinateSubspace₂ (k : Type) [Field k] (N : ℕ) : Type := Submodule k (Fin N → k)

def mv (g : GL (Fin N) k) (W : CoordinateSubspace₂ k N) : CoordinateSubspace₂ k N := W.comap g.val.mulVecLin
@[simp] theorem mem_mv {g : GL (Fin N) k} {W x} : x ∈ mv g W ↔ g.val *ᵥ x ∈ W := .rfl
theorem finrank_mv (g : GL (Fin N) k) (W) : finrank k (mv g W) = finrank k W :=
  ((LinearEquiv.ofInjectiveEndo g.val.mulVecLin (mulVec_injective_iff_isUnit.2 g.isUnit)).ofSubmodule' W).finrank_eq

theorem exists_mv {W Z : CoordinateSubspace₂ k N} (h : finrank k W = finrank k Z) : ∃ g, W = mv g Z := by
  let f := LinearEquiv.ofFinrankEq _ _ h
  obtain ⟨e, q⟩ := Submodule.exists_linearEquiv_restrict_eq f
  obtain ⟨g, hg⟩ : IsUnit e.toLinearMap.toMatrix' := mulVec_injective_iff_isUnit.1 fun x y h => by simpa using h
  refine ⟨g, Submodule.eq_of_le_of_finrank_eq (fun x m => ?_) (h.trans (finrank_mv ..).symm)⟩
  simpa [hg] using (q ⟨x, m⟩ ▸ (f _).2 : e x ∈ Z)

def pr (W : CoordinateSubspace₂ k n) (c : Bool) : CoordinateSubspace₂ k (n + 1) :=
  W.comap (.funLeft k k Fin.castSucc) ⊓ (if c then ⊤ else ⊥ : Submodule k k).comap (.proj (Fin.last n))
@[simp] theorem snoc_mem_prodSubspace {W : CoordinateSubspace₂ k n} {x t} : Fin.snoc x t ∈ pr W c ↔ x ∈ W ∧ (c ∨ t = 0) := by cases c <;> simp [pr, LinearMap.funLeft]
theorem finrank_prodSubspace (W : CoordinateSubspace₂ k n) (c) : finrank k (pr W c) = finrank k W + c.toNat := by
  obtain ⟨Z, m, d⟩ : ∃ Z : Submodule k k, (∀ t, t ∈ Z ↔ c ∨ t = 0) ∧ finrank k Z = c.toNat := by
    cases c; exacts [⟨⊥, by simp⟩, ⟨⊤, by simp⟩]
  rw [← d, ← finrank_prod]
  exact LinearEquiv.finrank_eq
    { toFun x := (⟨Fin.init x.1, x.2.1⟩, ⟨x.1 (.last n), (m _).2 (snoc_mem_prodSubspace.1 ((Fin.snoc_init_self x.1).symm ▸ x.2)).2⟩)
      invFun x := ⟨Fin.snoc x.1.1 x.2.1, snoc_mem_prodSubspace.2 ⟨x.1.2, (m _).1 x.2.2⟩⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := by simp, right_inv _ := by simp }

theorem exists_rad_move_prodSubspace_eq (b) (Z : CoordinateSubspace₂ k (n + 1)) : ∃ W c w, mv (rad b w) (pr W c) = Z := by
  let s : (Fin n → k) × k →ₗ[k] Fin (n + 1) → k := ⟨⟨fun x => Fin.snoc x.1 x.2, fun _ _ => by ext i; induction i using Fin.lastCases <;> simp⟩,
    fun _ _ => by ext i; induction i using Fin.lastCases <;> simp⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Submodule k ((Fin n → k) × k), ∀ x t, Fin.snoc x t ∈ Z ↔ (x, t) ∈ Y := ⟨Z.comap s, fun _ _ => .rfl⟩
  simp only [Submodule.ext_iff, forall_snoc (n := n), hY, mem_mv, rad_snoc]
  cases b
  · by_cases h : (0, 1) ∈ Y
    · exact ⟨Y.comap (.inl ..), true, 0, fun x t => by simpa using (Y.add_mem_iff_left (x := (x, 0)) (Y.smul_mem t h)).symm⟩
    obtain ⟨f, f1, f0⟩ := Y.exists_le_ker_of_notMem h
    obtain ⟨w, hw⟩ := (dotProductEquiv k (Fin n)).surjective ((f (0, 1))⁻¹ • f ∘ₗ .inl ..)
    have key {x t} (m : (x, t) ∈ Y) : w ⬝ᵥ x + t = 0 := by
      have : f ((x, 0) + t • (0, 1)) = 0 := f0 (by simpa)
      rw [map_add, map_smul, smul_eq_mul] at this
      rw [show w ⬝ᵥ x = (f (0, 1))⁻¹ * f (x, 0) from LinearMap.congr_fun hw x]
      field_simp; linear_combination this
    refine ⟨Y.map (.fst ..), false, w, fun x t => ?_⟩
    suffices (∃ t, (x, t) ∈ Y) ∧ w ⬝ᵥ x + t = 0 ↔ (x, t) ∈ Y by simpa
    exact ⟨fun ⟨⟨u, m⟩, e⟩ => add_left_cancel ((key m).trans e.symm) ▸ m, fun m => ⟨⟨t, m⟩, key m⟩⟩
  by_cases h : ∃ w, (w, -1) ∈ Y
  · obtain ⟨w, h⟩ := h
    exact ⟨Y.comap (.inl ..), true, w, fun x t => by simpa using Y.add_mem_iff_left (x := (x, t)) (Y.smul_mem t h)⟩
  refine ⟨Y.comap (.inl ..), false, 0, fun x t => ?_⟩
  by_cases e : t = 0
  · simp [e]
  · simp [e, show (x, t) ∉ Y from fun m => h ⟨-t⁻¹ • x, by simpa [e] using Y.smul_mem (-t⁻¹) m⟩]

theorem prodSubspace_inj {W W' : CoordinateSubspace₂ k n} {c' w w'} (h : mv (rad b w) (pr W c) = mv (rad b w') (pr W' c')) : W = W' ∧ c = c' := by
  have {W W' : CoordinateSubspace₂ k n} {c c' w w'} (h : mv (rad b w) (pr W c) ≤ mv (rad b w') (pr W' c')) : W ≤ W' ∧ (c → c') := by
    simp only [SetLike.le_def, forall_snoc (n := n), mem_mv, rad_snoc] at h
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, snoc_mem_prodSubspace] at h
    · exact ⟨fun x m => (h x (-(w ⬝ᵥ x)) (by simpa)).1, fun m => by simpa using (h 0 1 (by simpa)).2⟩
    · exact ⟨fun x m => by simpa using (h x 0 (by simpa)).1, fun m => by simpa using (h (-w) 1 (by simpa)).2⟩
  exact ⟨(this h.le).1.antisymm (this h.ge).1, Bool.eq_iff_iff.2 ⟨(this h.le).2, (this h.ge).2⟩⟩

theorem exists_stab (b) (W : CoordinateSubspace₂ k n) (c) : ∃ S : CoordinateSubspace₂ k n, (∀ w w', mv (rad b w) (pr W c) = mv (rad b w') (pr W c) ↔ w - w' ∈ S) ∧
    n - finrank k S = if b = c then if b then n - finrank k W else finrank k W else 0 := by
  simp only [Submodule.ext_iff, forall_snoc (n := n), mem_mv, rad_snoc]
  cases b <;> cases c
  · refine ⟨W.dualAnnihilator.comap (dotProductEquiv k (Fin n)).toLinearMap, fun w w' => ?_, ?_⟩
    · trans ∀ x ∈ W, w ⬝ᵥ x = w' ⬝ᵥ x
      · exact ⟨fun h x m => by simpa [m, add_neg_eq_zero] using h x (-(w' ⬝ᵥ x)), fun h => by simp +contextual [h]⟩
      · simp [sub_eq_zero]
    · have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      rw [(LinearEquiv.ofSubmodule' _ _).finrank_eq]
      simp at this ⊢; omega
  · exact ⟨⊤, by simp⟩
  · exact ⟨⊤, by simp +contextual⟩
  · refine ⟨W, fun w w' => ⟨fun h => by simpa [neg_add_eq_sub] using h (-w') 1, fun h x t => ?_⟩, rfl⟩
    simpa [smul_sub] using W.add_mem_iff_left (x := x + t • w') (W.smul_mem t h)

variable [Finite k]
variable (k) in
def gr (N i : ℕ) : Finset (CoordinateSubspace₂ k N) := (Set.toFinite {W : CoordinateSubspace₂ k N | finrank k W = i}).toFinset
@[simp] theorem mem_gr {W : CoordinateSubspace₂ k N} : W ∈ gr k N i ↔ finrank k W = i := Set.Finite.mem_toFinset _
@[simp] theorem gr_zero : gr k N 0 = {⊥} := by ext; simp
theorem le_of_gr {W : CoordinateSubspace₂ k N} (h : W ∈ gr k N i) : i ≤ N := by simpa [mem_gr.1 h] using W.finrank_le
theorem gr_big (h : N < i) : gr k N i = ∅ := Finset.eq_empty_of_forall_notMem fun _ m => (le_of_gr m).not_gt h

theorem sum_gr_succ (b) (ψ : CoordinateSubspace₂ k (n + 1) → M) (h : ∀ w W, ψ (mv (rad b w) W) = ψ W) : ∑ W ∈ gr k (n + 1) (i + 1), ψ W =
    Nat.card k ^ (if b then n - i else 0) • ∑ W ∈ gr k n i, ψ (pr W true) +
      Nat.card k ^ (if b then 0 else i + 1) • ∑ W ∈ gr k n (i + 1), ψ (pr W false) := by
  choose S hS d using exists_stab (k := k) (n := n) b
  have i1 (N) := Fintype.ofFinite (CoordinateSubspace₂ k N)
  have i2 (W c) : Fintype (_ ⧸ S W c) := @Fintype.ofFinite _ (.of_surjective _ (S W c).mkQ_surjective)
  have bij : Function.Bijective fun x : Σ W c, _ ⧸ S W c => mv (rad b x.2.2.out) (pr x.1 x.2.1) := by
    simp only [← Submodule.Quotient.eq] at hS
    refine ⟨fun ⟨W, c, w⟩ ⟨W', c', w'⟩ e => ?_, fun Z => ?_⟩
    · obtain ⟨rfl, rfl⟩ : W = W' ∧ c = c' := prodSubspace_inj e
      simpa [Submodule.Quotient.mk_out] using (hS ..).1 e
    · obtain ⟨W, c, w, rfl⟩ := exists_rad_move_prodSubspace_eq b Z
      exact ⟨⟨W, c, Submodule.Quotient.mk w⟩, (hS ..).2 (Submodule.Quotient.mk_out _)⟩
  have card (W c) : Fintype.card (_ ⧸ S W c) = Nat.card k ^ (n - finrank k (S W c)) := by
    rw [Fintype.card_eq_nat_card, natCard_eq_pow_finrank (K := k), Submodule.finrank_quotient, finrank_fin_fun]
  have e (N i) : gr k N i = Finset.univ.filter fun W : CoordinateSubspace₂ k N => finrank k W = i := by ext; simp
  simp only [Finset.smul_sum]
  simp only [e, Finset.sum_filter]
  rw [← Fintype.sum_bijective _ bij (fun x => bif finrank k x.1 + x.2.1.toNat == i + 1 then ψ (pr x.1 x.2.1) else 0) _
    fun x => by rw [finrank_mv, finrank_prodSubspace, h]; simp [Bool.cond_eq_ite], ← Finset.sum_add_distrib]
  have (f : CoordinateSubspace₂ k n → Bool → M) : ∑ x : Σ W c, _ ⧸ S W c, f x.1 x.2.1 = ∑ W, ∑ c, Fintype.card (_ ⧸ S W c) • f W c := by simp [Fintype.sum_sigma]
  rw [this fun W c => bif finrank k W + c.toNat == i + 1 then ψ (pr W c) else 0]
  simp only [Fintype.sum_sigma, finrank_mv, finrank_prodSubspace, h, Finset.sum_const, Finset.card_univ, card, d, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun W _ => ?_
  cases b <;> simp +contextual [Bool.cond_eq_ite]

open scoped Classical in
theorem card_le (Z : CoordinateSubspace₂ k N) : {W ∈ gr k N i | W ≤ Z}.card = (gr k (finrank k Z) i).card := by
  obtain ⟨f, inj, e⟩ : ∃ f : (Fin (finrank k Z) → k) →ₗ[k] _, Function.Injective f ∧ LinearMap.range f = Z :=
    ⟨Z.subtype ∘ₗ (finBasis k Z).equivFun.symm.toLinearMap, by simp [LinearEquiv.injective], by simp⟩
  have d (W : CoordinateSubspace₂ k _) := (W.equivMapOfInjective f inj).finrank_eq
  refine .symm (Finset.card_bij (fun W _ => W.map f) (fun W h => ?_) (fun _ _ _ _ h => Submodule.map_injective_of_injective inj h) fun W h => ?_)
  · exact Finset.mem_filter.2 ⟨mem_gr.2 ((d W).symm.trans (mem_gr.1 h)), LinearMap.map_le_range.trans e.le⟩
  obtain ⟨a, c⟩ := Finset.mem_filter.1 h
  have := Submodule.map_comap_eq_self (c.trans e.ge)
  exact ⟨_, by rw [mem_gr, d, this, mem_gr.1 a], this⟩

theorem moebius (le : n ≤ N) : ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Nat.card k ^ i.choose 2 * (gr k n i).card = if n = 0 then 1 else 0 := by
  obtain _ | n := n
  · simp [Finset.sum_range_succ', gr_big]
  have (m : ℕ) : ∑ i ∈ .range (m + 1), (-1 : ℤ) ^ i * Nat.card k ^ i.choose 2 * (gr k (n + 1) i).card =
      (-1) ^ m * Nat.card k ^ (m + 1).choose 2 * (gr k n m).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.card_eq_sum_ones (gr k (n + 1) _), sum_gr_succ false _ fun _ _ => rfl, Nat.choose_succ_succ' (m + 1)]
      simp; ring
  rw [this, gr_big le]; simp

end ArtinAllFields.Cx.HeckeOperators
